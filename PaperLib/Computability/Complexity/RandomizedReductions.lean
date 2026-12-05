module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.Oracle
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import PaperLib.Computability.Complexity.RandomizedReductionsCore1

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

public section

namespace PaperLib.Computability.Complexity.RandomizedReductions

/-!
# Downward Self-Reduction of 3-SAT from coRP Many-One to Zero-Error ZPP Turing Reductions

This module proves that:
1. `threeSATProblem` belongs to `PromiseNP` with respect to `encThreeCNF`, and `ThreeCNF.numVars`,
   `ThreeCNF.evalBits`, and `ThreeCNF.restrict` are computable in polynomial time.
2. Any one-sided error `coRP` many-one reduction from 3-SAT (`threeSATProblem`, encoded by
   `encThreeCNF`) to a promise problem `Q` upgrades to a zero-error `ZPP` Turing reduction
   (`ZPPTuringReducible encThreeCNF encB threeSATProblem Q`) against every consistent oracle,
   implemented by an explicit polynomial-time `WordQueryComp` program certified via
   `Cslib.Probability.IsOraclePPTOn`.
3. Any promise problem deterministically polynomial-time many-one reducible to 3-SAT inherits a
   zero-error `ZPP` Turing reduction to `Q`.

## References

* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press (2009), ISBN `978-0-521-42426-4`, DOI `10.1017/CBO9780511804090`, Zbl `1193.68112`.
-/

open Turing.MultiTapeTM
open Cslib.Probability

private abbrev RawClauseList := List (List (ℕ × Bool))

private abbrev RawThreeCNF := ℕ × RawClauseList

private abbrev encRawClauseList : RawClauseList ↪ List Bool :=
  encList (encList (encPair encUnary encBool))

private abbrev encRawThreeCNF : RawThreeCNF ↪ List Bool :=
  encPair encUnary encRawClauseList

private lemma computableInPolyTime_of_enc_eq {α β γ : Type}
    {encIn : α ↪ List Bool} {encMid : γ ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {g : α → γ}
    (hg : ComputableInPolyTime g encIn encMid)
    (heq : ∀ a, encOut (f a) = encMid (g a)) :
    ComputableInPolyTime f encIn encOut := by
  rcases hg with ⟨t, s, ht, hs, k, State, hFin, tm, htm⟩
  exact ⟨t, s, ht, hs, k, State, hFin, tm, fun a => by rw [heq a]; exact htm a⟩

/-! ### Section 1: Polynomial-Time Operations on 3-CNF Formulas and PromiseNP -/

private lemma rawThreeCNF_computable :
    ComputableInPolyTime rawThreeCNF encThreeCNF encRawThreeCNF :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The variable count `φ.numVars` is computable in unary in polynomial time from `encThreeCNF`. -/
lemma ThreeCNF.numVars_computable :
    ComputableInPolyTime ThreeCNF.numVars encThreeCNF encUnary :=
  rawThreeCNF_computable.fst'

private lemma rawClauses_computable :
    ComputableInPolyTime (fun φ => (rawThreeCNF φ).2) encThreeCNF encRawClauseList := by
  exact rawThreeCNF_computable.snd'

/-- The number of variables of a 3-CNF formula is strictly smaller than its encoded bit length. -/
lemma ThreeCNF.numVars_lt_length_encThreeCNF (φ : ThreeCNF) :
    φ.numVars < (encThreeCNF φ).length := by
  rw [encThreeCNF_apply, length_encPair, encUnary_apply, List.length_replicate]
  have h0 : (rawThreeCNF φ).1 = φ.numVars := rfl
  rw [h0]
  omega

/-- Evaluate a 3-CNF formula on a bit-list assignment `w : List Bool` (reading `false` past the
end of `w`). -/
def ThreeCNF.evalBits (φ : ThreeCNF) (w : List Bool) : Bool :=
  φ.clauses.all (fun c => c.any (fun l => w.getD l.1.1 false == l.2))

lemma ThreeCNF.eval_eq_evalBits (φ : ThreeCNF) (τ : Fin φ.numVars → Bool) :
    φ.eval τ = φ.evalBits (List.ofFn τ) := by
  rw [ThreeCNF.eval_def, ThreeCNF.evalBits]
  congr 1
  funext c
  rw [evalClause_def]
  congr 1
  funext l
  simp [List.getD_eq_getElem?_getD, l.1.2]

@[simp] lemma ThreeCNF.evalBits_ofFn (φ : ThreeCNF) (τ : Fin φ.numVars → Bool) :
    φ.evalBits (List.ofFn τ) = φ.eval τ :=
  (φ.eval_eq_evalBits τ).symm

lemma ThreeCNF.evalBits_eq_eval (φ : ThreeCNF) (w : List Bool) :
    φ.evalBits w = φ.eval (fun i : Fin φ.numVars => w.getD i.1 false) := by
  rw [ThreeCNF.eval_def, ThreeCNF.evalBits]
  rfl

private lemma evalBits_eq_raw (φ : ThreeCNF) (w : List Bool) :
    φ.evalBits w =
      (rawThreeCNF φ).2.all (fun c => c.any (fun l => w.getD l.1 false == l.2)) := by
  simp only [ThreeCNF.evalBits, rawThreeCNF_eq, List.all_map, Function.comp_def, List.any_map]

private lemma evalRawLit_computable :
    ComputableInPolyTime (fun p : List Bool × (ℕ × Bool) => p.1.getD p.2.1 false == p.2.2)
      (encPair encBits (encPair encUnary encBool)) encBool :=
  ComputableInPolyTime.beq
    (ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'.fst'
      ComputableInPolyTime.id'.snd'.fst' false)
    ComputableInPolyTime.id'.snd'.snd'

private lemma evalRawClause_computable :
    ComputableInPolyTime
      (fun p : List Bool × List (ℕ × Bool) => p.2.any (fun l => p.1.getD l.1 false == l.2))
      (encPair encBits (encList (encPair encUnary encBool))) encBool :=
  ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'.snd'
    (evalRawLit_computable.comp
      (ComputableInPolyTime.id'.fst'.fst'.prod ComputableInPolyTime.id'.snd'))

/-- Evaluating a 3-CNF formula on a bit-string assignment is computable in polynomial time. -/
lemma ThreeCNF.evalBits_computable :
    ComputableInPolyTime (fun p : ThreeCNF × List Bool => p.1.evalBits p.2)
      (encPair encThreeCNF encBits) encBool := by
  have hraw : ComputableInPolyTime
      (fun p : ThreeCNF × List Bool =>
        (rawThreeCNF p.1).2.all (fun c => c.any (fun l => p.2.getD l.1 false == l.2)))
      (encPair encThreeCNF encBits) encBool :=
    ComputableInPolyTime.allWithInput (rawClauses_computable.comp ComputableInPolyTime.id'.fst')
      (evalRawClause_computable.comp
        (ComputableInPolyTime.id'.fst'.snd'.prod ComputableInPolyTime.id'.snd'))
  have heq : (fun p : ThreeCNF × List Bool => p.1.evalBits p.2) =
      (fun p : ThreeCNF × List Bool =>
        (rawThreeCNF p.1).2.all (fun c => c.any (fun l => p.2.getD l.1 false == l.2))) :=
    funext fun p => evalBits_eq_raw p.1 p.2
  rw [heq]; exact hraw

/-- 3-SAT (`threeSATProblem`) belongs to `PromiseNP` with respect to `encThreeCNF`. -/
theorem threeSATProblem_isPromiseNP : IsPromiseNP encThreeCNF threeSATProblem := by
  rw [isPromiseNP_iff]
  refine ⟨Polynomial.X, fun p => p.1.evalBits p.2, ThreeCNF.evalBits_computable, ?_, ?_⟩
  · intro φ hφ
    rw [threeSATProblem_yes_iff, ThreeCNF.isSatisfiable_iff] at hφ
    rcases hφ with ⟨τ, hτ⟩
    have hlt := ThreeCNF.numVars_lt_length_encThreeCNF φ
    let w := List.ofFn τ ++ List.replicate ((encThreeCNF φ).length - φ.numVars) false
    refine ⟨w, ?_, ?_⟩
    · simp only [w, List.length_append, List.length_ofFn, List.length_replicate, Polynomial.eval_X]
      omega
    · have heval : φ.evalBits w = φ.eval τ := by
        rw [ThreeCNF.evalBits_eq_eval]
        congr 1; funext i
        have hi : i.1 < (List.ofFn τ).length := by simp [i.2]
        simp [w, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      dsimp only; rw [heval]; exact hτ
  · intro φ hφ w _
    rw [threeSATProblem_no_iff, ThreeCNF.isSatisfiable_iff] at hφ
    dsimp only; rw [ThreeCNF.evalBits_eq_eval]
    cases h : φ.eval (fun i : Fin φ.numVars => w.getD i.1 false)
    · rfl
    · exact absurd ⟨_, h⟩ hφ

private def rawRestrictClause (rc : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (rc.filter (fun l => l.1 != 0)).map (fun l => (l.1 - 1, l.2))

private def rawRestrictClauses (b : Bool) (rcs : RawClauseList) : RawClauseList :=
  (rcs.filter (fun rc => !(rc.any (fun l => (l.1 == 0) && (l.2 == b))))).map
    rawRestrictClause

private def rawRestrict (φ : ThreeCNF) (b : Bool) : RawThreeCNF :=
  (φ.numVars - 1,
    if φ.numVars == 0 then (rawThreeCNF φ).2 else rawRestrictClauses b (rawThreeCNF φ).2)

private lemma rawThreeCNF_restrict_eq (φ : ThreeCNF) (b : Bool) :
    rawThreeCNF (φ.restrict b) = rawRestrict φ b := by
  rcases φ with ⟨_ | n, cs, hw⟩
  · rw [ThreeCNF.restrict_zero]; rfl
  · rw [rawThreeCNF_restrict_succ]
    simp only [rawRestrict, Nat.add_sub_cancel, beq_iff_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, rawRestrictClauses, rawThreeCNF_eq]
    congr 1; clear hw
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.filterMap_cons, List.filter_cons]
      have hpred :
          ((c.map (fun l : Fin (n + 1) × Bool => (l.1.1, l.2))).any
            (fun l => (l.1 == 0) && (l.2 == b))) =
          c.any (fun l : Fin (n + 1) × Bool => decide (l.1 = 0 ∧ l.2 = b)) := by
        simp only [List.any_map]; congr 1
      by_cases hkeep : c.any (fun l : Fin (n + 1) × Bool => decide (l.1 = 0 ∧ l.2 = b)) = true
      · have hnone : restrictClause b c = none := by
          rw [restrictClause_def]; simp only [hkeep, ↓reduceIte]
        rw [hnone]; simp only [← hpred] at hkeep; simp [hkeep, ih]
      · have hfalse :
            c.any (fun l : Fin (n + 1) × Bool => decide (l.1 = 0 ∧ l.2 = b)) = false :=
          Bool.eq_false_iff.mpr hkeep
        let c' := c.filterMap fun l => l.1.cases none (fun j => some (j, l.2))
        have hsome : restrictClause b c = some c' := by
          rw [restrictClause_def]; simp only [hfalse, Bool.false_eq_true, ↓reduceIte, c']
        rw [hsome]; simp only [← hpred] at hfalse
        simp only [hfalse, Bool.not_false, ↓reduceIte, List.map_cons, ih, c']
        congr 1; dsimp only [rawRestrictClause]
        clear hpred hkeep hfalse hsome c'
        induction c with
        | nil => rfl
        | cons l c ihc =>
          cases l with | mk i bit => cases i using Fin.cases with
            | zero => simp only [List.filterMap_cons, Fin.cases_zero]; exact ihc
            | succ j => simp [ihc]

private lemma rawRestrictClause_computable :
    ComputableInPolyTime rawRestrictClause
      (encList (encPair encUnary encBool)) (encList (encPair encUnary encBool)) :=
  ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.filterWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.bne ComputableInPolyTime.id'.snd'.fst'
        (ComputableInPolyTime.const 0)))
    ((ComputableInPolyTime.unary_sub' ComputableInPolyTime.id'.snd'.fst'
      (ComputableInPolyTime.const 1)).prod ComputableInPolyTime.id'.snd'.snd')

private lemma rawRestrictClauses_computable :
    ComputableInPolyTime (fun p : Bool × RawClauseList => rawRestrictClauses p.1 p.2)
      (encPair encBool encRawClauseList) encRawClauseList := by
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.filterWithInput ComputableInPolyTime.id'.snd'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'.snd'
          (ComputableInPolyTime.bool_and.comp
            ((ComputableInPolyTime.unary_beq ComputableInPolyTime.id'.snd'.fst'
              (ComputableInPolyTime.const 0)).prod
              (ComputableInPolyTime.beq ComputableInPolyTime.id'.snd'.snd'
                ComputableInPolyTime.id'.fst'.fst'.fst'))))))
    (rawRestrictClause_computable.comp ComputableInPolyTime.id'.snd')

/-- Restricting variable `0` of a 3-CNF formula is computable in polynomial time. -/
lemma ThreeCNF.restrict_computable :
    ComputableInPolyTime (fun p : ThreeCNF × Bool => p.1.restrict p.2)
      (encPair encThreeCNF encBool) encThreeCNF := by
  refine computableInPolyTime_of_enc_eq (encMid := encRawThreeCNF)
    (g := fun p : ThreeCNF × Bool => rawRestrict p.1 p.2) ?_ ?_
  · have hnv := ThreeCNF.numVars_computable.comp
      (ComputableInPolyTime.id'.fst' :
        ComputableInPolyTime (fun p : ThreeCNF × Bool => p.1)
          (encPair encThreeCNF encBool) encThreeCNF)
    have hcs := rawClauses_computable.comp
      (ComputableInPolyTime.id'.fst' :
        ComputableInPolyTime (fun p : ThreeCNF × Bool => p.1)
          (encPair encThreeCNF encBool) encThreeCNF)
    exact (ComputableInPolyTime.unary_sub' hnv (ComputableInPolyTime.const 1)).prod
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq hnv (ComputableInPolyTime.const 0)) hcs
        (rawRestrictClauses_computable.comp (ComputableInPolyTime.id'.snd'.prod hcs)))
  · intro p; rw [encThreeCNF_apply, rawThreeCNF_restrict_eq]

private lemma length_encPair_unary_bool_le {a b : ℕ} (ha : a ≤ b) (bit : Bool) :
    (encPair encUnary encBool (a, bit)).length ≤
      (encPair encUnary encBool (b, bit)).length := by
  simp only [length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
    List.length_singleton]
  omega

private lemma length_encList_rawClause_restrict_le {n : ℕ} (b : Bool)
    (c : List (Fin (n + 1) × Bool)) {c' : List (Fin n × Bool)}
    (hc' : restrictClause b c = some c') :
    (encList (encPair encUnary encBool) (c'.map fun l => (l.1.1, l.2))).length ≤
      (encList (encPair encUnary encBool) (c.map fun l => (l.1.1, l.2))).length := by
  rw [restrictClause_def] at hc'
  split_ifs at hc' with h
  cases hc'
  clear h
  induction c with
    | nil => simp
    | cons l c ih =>
      simp only [List.filterMap_cons, List.map_cons, encList_cons, List.length_append]
      cases l with
      | mk i bit =>
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero]
          exact ih.trans (Nat.le_add_left _ _)
        | succ j =>
          simp only [Fin.cases_succ, List.map_cons, encList_cons, List.length_append,
            length_frame]
          have hle : (encPair encUnary encBool (j.1, bit)).length ≤
              (encPair encUnary encBool (j.succ.1, bit)).length :=
            length_encPair_unary_bool_le (by simp [Fin.val_succ]) bit
          omega

/-- Restricting a variable does not increase the binary encoding length `encThreeCNF`. -/
lemma ThreeCNF.length_encThreeCNF_restrict_le (φ : ThreeCNF) (b : Bool) :
    (encThreeCNF (φ.restrict b)).length ≤ (encThreeCNF φ).length := by
  rcases φ with ⟨_ | n, cs, hw⟩
  · rw [ThreeCNF.restrict_zero]
  · rw [encThreeCNF_apply, encThreeCNF_apply, rawThreeCNF_restrict_succ, rawThreeCNF_eq]
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    have hcs :
        (encList (encList (encPair encUnary encBool))
          ((cs.filterMap (restrictClause b)).map (List.map fun l => (l.1.1, l.2)))).length ≤
        (encList (encList (encPair encUnary encBool))
          (cs.map (List.map fun l => (l.1.1, l.2)))).length := by
      clear hw
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.filterMap_cons, List.map_cons, encList_cons, List.length_append]
        cases hrc : restrictClause b c with
        | none =>
          exact ih.trans (Nat.le_add_left _ _)
        | some c' =>
          simp only [List.map_cons, encList_cons, List.length_append, length_frame]
          have hc := length_encList_rawClause_restrict_le b c hrc
          omega
    omega

lemma canonFormula_length_encThreeCNF_le (φ : ThreeCNF) (i : ℕ) :
    (encThreeCNF (canonFormula φ i)).length ≤ (encThreeCNF φ).length := by
  induction i with
  | zero =>
    rw [canonFormula_zero]
  | succ i ih =>
    rw [canonFormula_succ]
    exact (ThreeCNF.length_encThreeCNF_restrict_le _ _).trans ih

/-! ### Section 2: Downward Self-Reduction Adaptive Oracle Programs -/

/-- Adaptive downward self-reduction search program that determines a candidate assignment of
length `k` for `ψ` (with `ψ.numVars = k`) using `testAt` at steps `step, ..., step + k - 1`. -/
def dsrSearchProg {β : Type*} (testAt : ℕ → ThreeCNF → OracleProg β Bool) :
    (k : ℕ) → (ψ : ThreeCNF) → ψ.numVars = k → ℕ → OracleProg β (Fin k → Bool)
  | 0, _, _, _ => .halt Fin.elim0
  | k + 1, ψ, h, step =>
    (testAt step (ψ.restrict false)).bind fun bFalse =>
      let b : Bool := !bFalse
      have h' : (ψ.restrict b).numVars = k := by
        rw [ψ.restrict_numVars, h]; rfl
      (dsrSearchProg testAt k (ψ.restrict b) h' (step + 1)).map (Fin.cons b)

@[simp] lemma dsrSearchProg_zero {β : Type*} (testAt : ℕ → ThreeCNF → OracleProg β Bool)
    (ψ : ThreeCNF) (h : ψ.numVars = 0) (step : ℕ) :
    dsrSearchProg testAt 0 ψ h step = .halt Fin.elim0 := by
  unfold dsrSearchProg; rfl

lemma dsrSearchProg_queryDepth_le {β : Type*} (testAt : ℕ → ThreeCNF → OracleProg β Bool)
    (d : ℕ) (hd : ∀ s ψ, (testAt s ψ).queryDepth ≤ d)
    (k : ℕ) (ψ : ThreeCNF) (h : ψ.numVars = k) (step : ℕ) :
    (dsrSearchProg testAt k ψ h step).queryDepth ≤ k * d := by
  induction k generalizing ψ step with
  | zero =>
    simp only [dsrSearchProg_zero, OracleProg.queryDepth_halt, Nat.zero_le]
  | succ k ih =>
    simp only [dsrSearchProg]
    refine le_trans (OracleProg.queryDepth_bind_le _ _ (k * d) fun bFalse => ?_) ?_
    · rw [OracleProg.queryDepth_map]
      exact ih _ _ _
    · have h2 : (testAt step (ψ.restrict false)).queryDepth ≤ d := hd step (ψ.restrict false)
      calc (testAt step (ψ.restrict false)).queryDepth + k * d
          ≤ d + k * d := Nat.add_le_add_right h2 (k * d)
        _ = (k + 1) * d := by ring

/-- If `testAt` agrees with the canonical satisfiable path at every step `0, ..., k - 1` starting
from `ψ` (where `ψ.IsSatisfiable`), then `dsrSearchProg` outputs a satisfying assignment for `ψ`.
-/
lemma dsrSearchProg_eval_satisfies {β : Type*} (O : β → Bool)
    (testAt : ℕ → ThreeCNF → OracleProg β Bool)
    (k : ℕ) (ψ : ThreeCNF) (h : ψ.numVars = k) (step : ℕ)
    (hsat : ψ.IsSatisfiable)
    (hstep : ∀ i : Fin k,
      (testAt (step + i.1) ((canonFormula ψ i.1).restrict false)).eval O =
        !canonBit (canonFormula ψ i.1)) :
    ψ.eval (castAssign h.symm ((dsrSearchProg testAt k ψ h step).eval O)) = true := by
  induction k generalizing ψ step with
  | zero =>
    exact (ThreeCNF.isSatisfiable_zero_iff ψ h).mp hsat
  | succ k ih =>
    have h0 : (testAt step (ψ.restrict false)).eval O = !canonBit ψ := by
      simpa [canonFormula_zero] using hstep 0
    simp only [dsrSearchProg, OracleProg.eval_bind, h0, Bool.not_not, OracleProg.eval_map]
    rw [← ThreeCNF.eval_restrict ψ h (canonBit ψ)]
    refine ih (ψ.restrict (canonBit ψ)) _ (step + 1) ?_ ?_
    · have h1 := canonFormula_isSatisfiable hsat 1 (by omega)
      rwa [canonFormula_succ, canonFormula_zero] at h1
    · intro i
      rw [canonFormula_succ_eq]
      have hi := hstep i.succ
      simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi

/-- Single-pass Las Vegas downward self-reduction program: tests `φ` at step `0`, immediately
returns `some false` if rejected, otherwise searches for a satisfying assignment and verifies it
before returning `some true` (or `none` on failure). -/
def dsrProg {β : Type*} (testAt : ℕ → ThreeCNF → OracleProg β Bool) (φ : ThreeCNF) :
    OracleProg β (Option Bool) :=
  (testAt 0 φ).bind fun b0 =>
    if !b0 then
      .halt (some false)
    else
      (dsrSearchProg testAt φ.numVars φ rfl 1).map fun τ =>
        if φ.eval τ then some true else none

lemma dsrProg_eval_of_test0_false {β : Type*} (O : β → Bool)
    (testAt : ℕ → ThreeCNF → OracleProg β Bool) (φ : ThreeCNF)
    (h0 : (testAt 0 φ).eval O = false) :
    (dsrProg testAt φ).eval O = some false := by
  simp [dsrProg, h0]

lemma dsrProg_eval_of_test0_true {β : Type*} (O : β → Bool)
    (testAt : ℕ → ThreeCNF → OracleProg β Bool) (φ : ThreeCNF)
    (h0 : (testAt 0 φ).eval O = true) :
    (dsrProg testAt φ).eval O =
      if φ.eval ((dsrSearchProg testAt φ.numVars φ rfl 1).eval O) then some true else none := by
  simp [dsrProg, h0]

lemma dsrProg_queryDepth_le {β : Type*} (testAt : ℕ → ThreeCNF → OracleProg β Bool)
    (d : ℕ) (hd : ∀ s ψ, (testAt s ψ).queryDepth ≤ d) (φ : ThreeCNF) :
    (dsrProg testAt φ).queryDepth ≤ (φ.numVars + 1) * d := by
  unfold dsrProg
  have h1 := OracleProg.queryDepth_bind_le (testAt 0 φ) (fun b0 =>
    if !b0 then
      .halt (some false)
    else
      (dsrSearchProg testAt φ.numVars φ rfl 1).map fun τ =>
        if φ.eval τ then some true else none) (φ.numVars * d) (by
    intro b0
    cases b0 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, OracleProg.queryDepth_halt, Nat.zero_le]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OracleProg.queryDepth_map]
      exact dsrSearchProg_queryDepth_le testAt d hd φ.numVars φ rfl 1)
  have h2 := hd 0 φ
  have h3 : d + φ.numVars * d = (φ.numVars + 1) * d := by ring
  omega

/-- Amplified oracle test used at step `step` of downward self-reduction on input `φ` and coin
tape `r`. -/
def dsrTestAt {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (φ : ThreeCNF)
    (r : Fin ((φ.numVars + 1) *
      ((qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) *
        pR.eval (encThreeCNF φ).length)) → Bool)
    (step : ℕ) (ψ : ThreeCNF) : OracleProg β Bool :=
  let reps := qR.eval (encThreeCNF φ).length * (φ.numVars + 2)
  let M := pR.eval (encThreeCNF φ).length
  if hstep : step < φ.numVars + 1 then
    if hsz : (encThreeCNF ψ).length ≤ (encThreeCNF φ).length then
      let block := splitBlock (φ.numVars + 1) (reps * M) r ⟨step, hstep⟩
      let qFn (j : ℕ) : β :=
        if hj : j < reps then
          let sub := splitBlock reps M block ⟨j, hj⟩
          have hle : R.coinCount ψ ≤ M :=
            le_trans (hpR ψ).2 (poly_eval_mono pR hsz)
          R.map (ψ, List.ofFn (takeCoins hle sub))
        else
          R.map (φ, List.ofFn (takeCoins (hpR φ).2 (fun _ => false)))
      ampQueryProg qFn reps
    else
      .halt false
  else
    .halt false

lemma dsrTestAt_eval_eq_true_iff {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (O : β → Bool) (φ ψ : ThreeCNF)
    (hsz : (encThreeCNF ψ).length ≤ (encThreeCNF φ).length)
    (step : ℕ) (hstep : step < φ.numVars + 1)
    (r : Fin ((φ.numVars + 1) *
      ((qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) *
        pR.eval (encThreeCNF φ).length)) → Bool) :
    (dsrTestAt R pR qR hpR φ r step ψ).eval O = true ↔
      ∀ j : Fin (qR.eval (encThreeCNF φ).length * (φ.numVars + 2)),
        O (R.map (ψ, List.ofFn (takeCoins (le_trans (hpR ψ).2 (poly_eval_mono pR hsz))
          (splitBlock (qR.eval (encThreeCNF φ).length * (φ.numVars + 2))
            (pR.eval (encThreeCNF φ).length)
            (splitBlock (φ.numVars + 1)
              ((qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) *
                pR.eval (encThreeCNF φ).length) r ⟨step, hstep⟩) j)))) = true := by
  unfold dsrTestAt
  simp only [dite_eq_left hstep, dite_eq_left hsz, ampQueryProg_eval_eq_true]
  refine forall_congr' fun j => ?_
  simp only [dite_eq_left j.2]

lemma dsrTestAt_queryDepth_le {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (φ : ThreeCNF)
    (r : Fin ((φ.numVars + 1) *
      ((qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) *
        pR.eval (encThreeCNF φ).length)) → Bool)
    (step : ℕ) (ψ : ThreeCNF) :
    (dsrTestAt R pR qR hpR φ r step ψ).queryDepth ≤
      qR.eval (encThreeCNF φ).length * (φ.numVars + 2) := by
  unfold dsrTestAt
  dsimp only
  split_ifs
  · exact ampQueryProg_queryDepth_le _ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

lemma dsrTestAt_sat_eval_true {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (O : β → Bool) (hO : Q.IsConsistentOracle O)
    (φ ψ : ThreeCNF) (hsz : (encThreeCNF ψ).length ≤ (encThreeCNF φ).length)
    (hsat : ψ.IsSatisfiable)
    (step : ℕ) (hstep : step < φ.numVars + 1)
    (r : Fin ((φ.numVars + 1) *
      ((qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) *
        pR.eval (encThreeCNF φ).length)) → Bool) :
    (dsrTestAt R pR qR hpR φ r step ψ).eval O = true := by
  rw [dsrTestAt_eval_eq_true_iff R pR qR hpR O φ ψ hsz step hstep r]
  intro i
  apply hO.1
  apply R.completeness
  rw [threeSATProblem_yes_iff]
  exact hsat

/-! ### Section 3: Compiled Word-Query Programs and Strict Oracle-PPT Realization -/

private abbrev DSRInput := ThreeCNF × List Bool

private abbrev DSRTestInput := DSRInput × (ℕ × ThreeCNF)

private abbrev DSRSearchState := ℕ × ThreeCNF × List Bool

private abbrev encDSRInput : DSRInput ↪ List Bool := encPair encThreeCNF encBits

private abbrev encDSRTestInput : DSRTestInput ↪ List Bool :=
  encPair encDSRInput (encPair encUnary encThreeCNF)

private abbrev encDSRSearchState : DSRSearchState ↪ List Bool :=
  encPair encUnary (encPair encThreeCNF encBits)

private def dsrCoinTape {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) (φ ψ : ThreeCNF) (rBits : List Bool) (step j : ℕ) : List Bool :=
  let reps := qR.eval (encThreeCNF φ).length * (φ.numVars + 2)
  let M := pR.eval (encThreeCNF φ).length
  ((((rBits.drop (step * (reps * M))).take (reps * M)).drop (j * M)).take M).take
    (R.coinCount ψ)

private lemma dsrCoinTape_computable {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) :
    ComputableInPolyTime
      (fun q : DSRTestInput × (ℕ × Bool) =>
        dsrCoinTape R pR qR q.1.1.1 q.1.2.2 q.1.1.2 q.1.2.1 (q.2.1 - 1))
      (encPair encDSRTestInput (encPair encUnary encBool)) encBits := by
  let encQ := encPair encDSRTestInput (encPair encUnary encBool)
  have hphi : ComputableInPolyTime (fun q : DSRTestInput × (ℕ × Bool) => q.1.1.1)
      encQ encThreeCNF := ComputableInPolyTime.id'.fst'.fst'.fst'
  have hrBits : ComputableInPolyTime (fun q : DSRTestInput × (ℕ × Bool) => q.1.1.2)
      encQ encBits := ComputableInPolyTime.id'.fst'.fst'.snd'
  have hstep : ComputableInPolyTime (fun q : DSRTestInput × (ℕ × Bool) => q.1.2.1)
      encQ encUnary := ComputableInPolyTime.id'.fst'.snd'.fst'
  have hpsi : ComputableInPolyTime (fun q : DSRTestInput × (ℕ × Bool) => q.1.2.2)
      encQ encThreeCNF := ComputableInPolyTime.id'.fst'.snd'.snd'
  have hj := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.id'.snd'.fst' :
      ComputableInPolyTime (fun q : DSRTestInput × (ℕ × Bool) => q.2.1) encQ encUnary)
    (ComputableInPolyTime.const 1)
  have hlenPhi := ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.encoding_comp hphi)
  have hnvPhi := ThreeCNF.numVars_computable.comp hphi
  have hreps := ComputableInPolyTime.unary_mul' ((ComputableInPolyTime.unary_eval qR).comp hlenPhi)
    (ComputableInPolyTime.unary_add' hnvPhi (ComputableInPolyTime.const 2))
  have hM := (ComputableInPolyTime.unary_eval pR).comp hlenPhi
  have hblockSz := ComputableInPolyTime.unary_mul' hreps hM
  have hblock := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hrBits (ComputableInPolyTime.unary_mul' hstep hblockSz))
    hblockSz
  have hsub := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hblock (ComputableInPolyTime.unary_mul' hj hM)) hM
  exact ComputableInPolyTime.bitsTakeWithInput hsub (R.coinCount_computable.comp hpsi)

private def dsrTestStepProg {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) (inp : DSRTestInput) (state : ℕ × Bool) :
    Cslib.Complexity.WordQueryComp Unit (ℕ × Bool) :=
  if state.2 && decide (0 < state.1) then do
    let queryWord := encB (R.map
      (inp.2.2, dsrCoinTape R pR qR inp.1.1 inp.2.2 inp.1.2 inp.2.1 (state.1 - 1)))
    let reply ← List.take 1 <$>
      Cslib.OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), queryWord)
    pure (state.1 - 1, reply == [true])
  else
    pure (state.1 - 1, state.2)

/-- Compiled word-query program realizing `dsrTestAt` on raw bit-list coin tapes. -/
def dsrTestWordProg {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) (inp : (ThreeCNF × List Bool) × (ℕ × ThreeCNF)) :
    Cslib.Complexity.WordQueryComp Unit Bool :=
  let φ := inp.1.1
  if decide (inp.2.1 < φ.numVars + 1) &&
      decide ((encThreeCNF inp.2.2).length ≤ (encThreeCNF φ).length) then
    let reps := qR.eval (encThreeCNF φ).length * (φ.numVars + 2)
    Prod.snd <$> Cslib.OracleComp.iterate reps (dsrTestStepProg R pR qR inp) (reps, true)
  else
    pure false

private def dsrSearchStepProg {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) (inp : DSRInput) (state : DSRSearchState) :
    Cslib.Complexity.WordQueryComp Unit DSRSearchState := do
  let bFalse ← dsrTestWordProg R pR qR (inp, (1 + state.1, state.2.1.restrict false))
  let b : Bool := !bFalse
  pure (state.1 + 1, state.2.1.restrict b, state.2.2 ++ [b])

/-- Compiled word-query program realizing `dsrSearchProg`. -/
def dsrSearchWordProg {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) (inp : ThreeCNF × List Bool) :
    Cslib.Complexity.WordQueryComp Unit (List Bool) :=
  (fun s : DSRSearchState => s.2.2) <$>
    Cslib.OracleComp.iterate inp.1.numVars (dsrSearchStepProg R pR qR inp) (0, inp.1, [])

/-- Compiled word-query program realizing a single pass of `dsrMachine` on `(φ, rBits)`. -/
def dsrWordProg {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) (inp : ThreeCNF × List Bool) :
    Cslib.Complexity.WordQueryComp Unit (Option Bool) := do
  let b0 ← dsrTestWordProg R pR qR (inp, (0, inp.1))
  if !b0 then
    pure (some false)
  else
    let bits ← dsrSearchWordProg R pR qR inp
    pure (if inp.1.evalBits bits then some true else none)

private lemma dsrTestStepProg_isOraclePPTOn {β : Type} {encB : β ↪ List Bool}
    {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) :
    IsOraclePPTOn (encPair encDSRTestInput (encPair encUnary encBool)) (encPair encUnary encBool)
      (fun pair => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
        (dsrTestStepProg R pR qR pair.1 pair.2)) := by
  let encQ := encPair encDSRTestInput (encPair encUnary encBool)
  have hpsi : ComputableInPolyTime (fun q : DSRTestInput × (ℕ × Bool) => q.1.2.2)
      encQ encThreeCNF := ComputableInPolyTime.id'.fst'.snd'.snd'
  have hrem : ComputableInPolyTime (fun q : DSRTestInput × (ℕ × Bool) => q.2.1)
      encQ encUnary := ComputableInPolyTime.id'.snd'.fst'
  have hacc : ComputableInPolyTime (fun q : DSRTestInput × (ℕ × Bool) => q.2.2)
      encQ encBool := ComputableInPolyTime.id'.snd'.snd'
  have hj := ComputableInPolyTime.unary_sub' hrem (ComputableInPolyTime.const 1)
  have hguard := ComputableInPolyTime.bool_and.comp
    (hacc.prod (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hrem))
  let queryWordFn : DSRTestInput × (ℕ × Bool) → List Bool := fun q =>
    encB (R.map (q.1.2.2, dsrCoinTape R pR qR q.1.1.1 q.1.2.2 q.1.1.2 q.1.2.1 (q.2.1 - 1)))
  have hreq := ComputableInPolyTime.encoding_comp
    (R.map_computable.comp (hpsi.prod (dsrCoinTape_computable R pR qR)))
  have hqry : IsOraclePPTOn (Operation := Unit) encQ encBits (fun q =>
      List.take 1 <$> Cslib.ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), queryWordFn q)) :=
    IsOraclePPTOn.query_take () hreq (ComputableInPolyTime.const 1)
  have htrue : IsOraclePPTOn (Operation := Unit) encQ (encPair encUnary encBool) (fun q =>
      (fun reply => (q.2.1 - 1, reply == [true])) <$>
        (List.take 1 <$> Cslib.ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), queryWordFn q))) := by
    refine IsOraclePPTOn.map_with hqry ?_
    have hreply := ComputableInPolyTime.beq
      (ComputableInPolyTime.id'.snd' :
        ComputableInPolyTime (fun p : (DSRTestInput × (ℕ × Bool)) × List Bool => p.2)
          (encPair encQ encBits) encBits)
      (ComputableInPolyTime.const [true])
    exact (hj.comp ComputableInPolyTime.id'.fst').prod hreply
  have hfalse : IsOraclePPTOn (Operation := Unit) encQ (encPair encUnary encBool)
      (fun q : DSRTestInput × (ℕ × Bool) => pure (q.2.1 - 1, q.2.2)) :=
    (hj.prod hacc).isOraclePPTOn
  refine IsOraclePPTOn.congr (IsOraclePPTOn.cond hguard htrue hfalse)
    fun pair State oracle s => ?_
  dsimp only [dsrTestStepProg]
  by_cases hc : (pair.2.2 && decide (0 < pair.2.1)) = true
  · simp [hc, queryWordFn, Cslib.OracleComp.interpret_map, Cslib.OracleComp.interpret_query]
  · simp [hc, Cslib.OracleComp.interpret_pure]

private lemma dsrTestWordProg_isOraclePPTOn {β : Type} {encB : β ↪ List Bool}
    {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) :
    IsOraclePPTOn encDSRTestInput encBool
      (fun inp => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
        (dsrTestWordProg R pR qR inp)) := by
  have hphi : ComputableInPolyTime (fun inp : DSRTestInput => inp.1.1)
      encDSRTestInput encThreeCNF := ComputableInPolyTime.id'.fst'.fst'
  have hstep : ComputableInPolyTime (fun inp : DSRTestInput => inp.2.1)
      encDSRTestInput encUnary := ComputableInPolyTime.id'.snd'.fst'
  have hpsi : ComputableInPolyTime (fun inp : DSRTestInput => inp.2.2)
      encDSRTestInput encThreeCNF := ComputableInPolyTime.id'.snd'.snd'
  have hlenPhi := ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.encoding_comp hphi)
  have hlenPsi := ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.encoding_comp hpsi)
  have hnvPhi := ThreeCNF.numVars_computable.comp hphi
  have hguard := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_lt' hstep
      (ComputableInPolyTime.unary_add' hnvPhi (ComputableInPolyTime.const 1))).prod
      (ComputableInPolyTime.unary_le' hlenPsi hlenPhi))
  have hreps := ComputableInPolyTime.unary_mul' ((ComputableInPolyTime.unary_eval qR).comp hlenPhi)
    (ComputableInPolyTime.unary_add' hnvPhi (ComputableInPolyTime.const 2))
  let countFn : DSRTestInput → ℕ := fun inp =>
    qR.eval (encThreeCNF inp.1.1).length * (inp.1.1.numVars + 2)
  let sizeFn : DSRTestInput → ℕ := fun inp => 2 * countFn inp + 2
  have hsize : PolyBounded (fun inp => (encDSRTestInput inp).length) sizeFn := by
    rcases hreps.polyBounded_length with ⟨f, hf, hle⟩
    rcases Cslib.polynomiallyBounded_iff_le.mp hf with ⟨c, d, hcd⟩
    refine ⟨fun n => 2 * f n + 2, Cslib.polynomiallyBounded_iff_le.mpr ⟨2 * c + 2, d, fun n => by
      have := hcd n; have : (1 : ℕ) ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos n)
      nlinarith⟩, fun inp => ?_⟩
    have h := hle inp; dsimp only [Function.comp_def] at h
    rw [encUnary_apply, List.length_replicate] at h
    dsimp only [sizeFn, countFn]; omega
  have hiter := IsOraclePPTOn.iterateWith_spec
    (input := encDSRTestInput) (stateEncoding := encPair encUnary encBool)
    (step := fun inp st => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
      (dsrTestStepProg R pR qR inp st))
    hreps (hreps.prod (ComputableInPolyTime.const true)) (dsrTestStepProg_isOraclePPTOn R pR qR)
    (fun inp _ st => st.1 ≤ countFn inp) (fun _ => le_rfl)
    (fun inp i st _ hst next hnext => by
      have hsub : next.1 ≤ st.1 := by
        dsimp only [dsrTestStepProg] at hnext
        split_ifs at hnext
        · simp only [Cslib.OracleComp.supportWith_interpret,
            Cslib.OracleComp.mem_supportWith_bind_iff,
            Cslib.OracleComp.mem_supportWith_map_iff,
            Cslib.OracleComp.supportWith_pure, Set.mem_singleton_iff] at hnext
          rcases hnext with ⟨_, _, hnx⟩; subst hnx; omega
        · simp only [Cslib.OracleComp.supportWith_interpret,
            Cslib.OracleComp.supportWith_pure, Set.mem_singleton_iff] at hnext
          subst hnext; omega
      exact hsub.trans hst)
    hsize
    (fun inp i st _ hst => by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
        List.length_singleton, sizeFn]
      omega)
  have hfalse : IsOraclePPTOn (Operation := Unit) encDSRTestInput encBool
      (fun _ : DSRTestInput => pure false) := (ComputableInPolyTime.const false).isOraclePPTOn
  refine IsOraclePPTOn.congr
    (IsOraclePPTOn.cond hguard (IsOraclePPTOn.map hiter.1 ComputableInPolyTime.id'.snd') hfalse)
    fun inp State oracle s => ?_
  dsimp only [dsrTestWordProg]
  simp only [Function.comp_def, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_succ_iff]
  split_ifs
  · simp [Cslib.OracleComp.interpret_map, Cslib.OracleComp.interpret_iterate]
  · simp [Cslib.OracleComp.interpret_pure]

private lemma dsrSearchStepProg_isOraclePPTOn {β : Type} {encB : β ↪ List Bool}
    {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) :
    IsOraclePPTOn (encPair encDSRInput encDSRSearchState) encDSRSearchState
      (fun pair => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
        (dsrSearchStepProg R pR qR pair.1 pair.2)) := by
  let encQ := encPair encDSRInput encDSRSearchState
  have harg : ComputableInPolyTime
      (fun q : DSRInput × DSRSearchState =>
        (q.1, (1 + q.2.1, q.2.2.1.restrict false))) encQ encDSRTestInput :=
    (ComputableInPolyTime.id'.fst').prod
      ((ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        ComputableInPolyTime.id'.snd'.fst').prod
        (ThreeCNF.restrict_computable.comp
          (ComputableInPolyTime.id'.snd'.snd'.fst'.prod (ComputableInPolyTime.const false))))
  have hcall := (dsrTestWordProg_isOraclePPTOn R pR qR).preprocess harg
  have hmap : IsOraclePPTOn encQ encDSRSearchState
      (fun q => (fun bFalse =>
        (q.2.1 + 1, q.2.2.1.restrict (!bFalse), q.2.2.2 ++ [!bFalse])) <$>
          Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
            (dsrTestWordProg R pR qR (q.1, (1 + q.2.1, q.2.2.1.restrict false)))) := by
    refine IsOraclePPTOn.map_with hcall ?_
    have hb := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.id'.snd' :
        ComputableInPolyTime (fun p : (DSRInput × DSRSearchState) × Bool => p.2)
          (encPair encQ encBool) encBool)
    exact (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.fst'.snd'.fst'
      (ComputableInPolyTime.const 1)).prod
      ((ThreeCNF.restrict_computable.comp
        (ComputableInPolyTime.id'.fst'.snd'.snd'.fst'.prod hb)).prod
        (ComputableInPolyTime.bitsAppend ComputableInPolyTime.id'.fst'.snd'.snd'.snd'
          (ComputableInPolyTime.bitsCons hb (ComputableInPolyTime.const []))))
  refine IsOraclePPTOn.congr hmap fun pair State oracle s => ?_
  dsimp only [dsrSearchStepProg]
  simp

private lemma dsrSearchWordProg_isOraclePPTOn {β : Type} {encB : β ↪ List Bool}
    {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) :
    IsOraclePPTOn encDSRInput encBits
      (fun inp => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
        (dsrSearchWordProg R pR qR inp)) := by
  have hcount : ComputableInPolyTime (fun inp : DSRInput => inp.1.numVars)
      encDSRInput encUnary := ThreeCNF.numVars_computable.comp ComputableInPolyTime.id'.fst'
  have hinit : ComputableInPolyTime (fun inp : DSRInput => (0, inp.1, ([] : List Bool)))
      encDSRInput encDSRSearchState :=
    (ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.id'.fst'.prod (ComputableInPolyTime.const []))
  let sizeFn : DSRInput → ℕ := fun inp => 5 * (encThreeCNF inp.1).length + 2
  have hsize : PolyBounded (fun inp => (encDSRInput inp).length) sizeFn := by
    refine ⟨fun n => 5 * n + 2, Cslib.polynomiallyBounded_iff_le.mpr ⟨7, 1, fun n => by nlinarith⟩,
      fun inp => ?_⟩
    have hlen := length_le_encPair_left encThreeCNF encBits inp
    dsimp only [sizeFn, encDSRInput]; omega
  have hiter := IsOraclePPTOn.iterateWith_spec
    (input := encDSRInput) (stateEncoding := encDSRSearchState)
    (step := fun inp st => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
      (dsrSearchStepProg R pR qR inp st))
    hcount hinit (dsrSearchStepProg_isOraclePPTOn R pR qR)
    (fun inp i st => st.1 = i ∧ (encThreeCNF st.2.1).length ≤ (encThreeCNF inp.1).length ∧
      st.2.2.length = i)
    (fun _ => ⟨rfl, le_rfl, rfl⟩)
    (fun inp i st hi ⟨h1, h2, h3⟩ next hnext => by
      dsimp only [dsrSearchStepProg] at hnext
      simp only [Cslib.OracleComp.supportWith_interpret,
        Cslib.OracleComp.mem_supportWith_bind_iff,
        Cslib.OracleComp.supportWith_pure, Set.mem_singleton_iff] at hnext
      rcases hnext with ⟨bFalse, _, hnx⟩; subst hnx
      exact ⟨by omega, (ThreeCNF.length_encThreeCNF_restrict_le _ _).trans h2, by simp [h3]⟩)
    hsize
    (fun inp i st hi ⟨h1, h2, h3⟩ => by
      have hnv := ThreeCNF.numVars_lt_length_encThreeCNF inp.1
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply, sizeFn]
      omega)
  refine IsOraclePPTOn.congr (IsOraclePPTOn.map hiter.1 ComputableInPolyTime.id'.snd'.snd')
    fun inp State oracle s => ?_
  simp [dsrSearchWordProg, Cslib.OracleComp.interpret_map, Cslib.OracleComp.interpret_iterate]

/-- The compiled downward self-reduction program `dsrWordProg` is strict oracle PPT. -/
theorem dsrWordProg_isOraclePPTOn {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) :
    IsOraclePPTOn (encPair encThreeCNF encBits) (encOption encBool)
      (fun inp => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
        (dsrWordProg R pR qR inp)) := by
  have hfirst := (dsrTestWordProg_isOraclePPTOn R pR qR).preprocess
    (ComputableInPolyTime.id'.prod
      ((ComputableInPolyTime.const 0).prod ComputableInPolyTime.id'.fst'))
  have hthen : IsOraclePPTOn (Operation := Unit) (encPair encDSRInput encBool) (encOption encBool)
      (fun _ => pure (some false)) := (ComputableInPolyTime.const (some false)).isOraclePPTOn
  have helse : IsOraclePPTOn (Operation := Unit) (encPair encDSRInput encBool) (encOption encBool)
      (fun pair => (fun bits => if pair.1.1.evalBits bits then some true else none) <$>
        Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
          (dsrSearchWordProg R pR qR pair.1)) := by
    refine IsOraclePPTOn.map_with
      ((dsrSearchWordProg_isOraclePPTOn R pR qR).preprocess ComputableInPolyTime.id'.fst') ?_
    have hfst : ComputableInPolyTime
        (fun p : (DSRInput × Bool) × List Bool => p.1.1.1)
        (encPair (encPair encDSRInput encBool) encBits) encThreeCNF :=
      ComputableInPolyTime.id'.fst'.fst'.fst'
    have hsnd : ComputableInPolyTime
        (fun p : (DSRInput × Bool) × List Bool => p.2)
        (encPair (encPair encDSRInput encBool) encBits) encBits :=
      ComputableInPolyTime.id'.snd'
    exact ComputableInPolyTime.ite' (ThreeCNF.evalBits_computable.comp (hfst.prod hsnd))
      (ComputableInPolyTime.const (some true)) (ComputableInPolyTime.const none)
  have hcond := IsOraclePPTOn.cond
    (ComputableInPolyTime.bool_not.comp ComputableInPolyTime.id'.snd') hthen helse
  have hbind := IsOraclePPTOn.bind_with
    (second := fun inp b => if !b then pure (some false) else
      (fun bits => if inp.1.evalBits bits then some true else none) <$>
        Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (dsrSearchWordProg R pR qR inp))
    hfirst hcond
  refine IsOraclePPTOn.congr hbind fun inp State oracle s => ?_
  dsimp only [dsrWordProg]
  simp only [Cslib.OracleComp.interpret_bind]
  refine congrArg (fun m => Cslib.ProbOracleComp.runWith oracle
    (Cslib.OracleComp.interpret Cslib.ProbOracleComp.query
      (dsrTestWordProg R pR qR (inp, (0, inp.1))) >>= m) s) (funext fun x => ?_)
  cases x <;> simp [Cslib.OracleComp.interpret_pure, Cslib.OracleComp.interpret_map]

private lemma dsrTestWordProg_eval {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (O : β → Bool) (φ ψ : ThreeCNF) (step : ℕ)
    (r : Fin ((φ.numVars + 1) *
      ((qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) *
        pR.eval (encThreeCNF φ).length)) → Bool) :
    Cslib.OracleComp.interpret (m := Id)
        (Cslib.Complexity.languageOracle (encB '' {b | O b = true}))
        (dsrTestWordProg R pR qR ((φ, List.ofFn r), (step, ψ))) =
      (dsrTestAt R pR qR hpR φ r step ψ).eval O := by
  classical
  dsimp only [dsrTestWordProg, dsrTestAt]
  by_cases hstep : step < φ.numVars + 1
  · by_cases hsz : (encThreeCNF ψ).length ≤ (encThreeCNF φ).length
    · simp only [hstep, hsz, decide_true, Bool.and_self, ↓reduceIte, dite_true,
        Cslib.OracleComp.interpret_map]
      let reps := qR.eval (encThreeCNF φ).length * (φ.numVars + 2)
      let M := pR.eval (encThreeCNF φ).length
      let block := splitBlock (φ.numVars + 1) (reps * M) r ⟨step, hstep⟩
      let qFn (j : ℕ) : β :=
        if hj : j < reps then
          R.map (ψ, List.ofFn (takeCoins (le_trans (hpR ψ).2 (poly_eval_mono pR hsz))
            (splitBlock reps M block ⟨j, hj⟩)))
        else R.map (φ, List.ofFn (takeCoins (hpR φ).2 (fun _ => false)))
      let handler := Cslib.Complexity.languageOracle (Operation := Unit) (encB '' {b | O b = true})
      have hfalse : ∀ k m : ℕ,
          (Cslib.OracleComp.interpret (m := Id) handler
            (Cslib.OracleComp.iterate k (dsrTestStepProg R pR qR ((φ, List.ofFn r), (step, ψ)))
              (m, false))).2 = false := by
        intro k; induction k with
        | zero => intro m; rfl
        | succ k ih =>
          intro m
          rw [Cslib.OracleComp.iterate_succ_bind, Cslib.OracleComp.interpret_bind]
          exact ih (m - 1)
      have hmain : ∀ k ≤ reps,
          (Cslib.OracleComp.interpret (m := Id) handler
            (Cslib.OracleComp.iterate k (dsrTestStepProg R pR qR ((φ, List.ofFn r), (step, ψ)))
              (k, true))).2 = (ampQueryProg qFn k).eval O := by
        intro k; induction k with
        | zero => intro _; simp only [ampQueryProg_zero, OracleProg.eval_halt]; rfl
        | succ k ih =>
          intro hk
          have hk' : k < reps := Nat.lt_of_succ_le hk
          rw [Cslib.OracleComp.iterate_succ_bind, Cslib.OracleComp.interpret_bind]
          have hstepEval :
              Cslib.OracleComp.interpret (m := Id) handler
                (dsrTestStepProg R pR qR ((φ, List.ofFn r), (step, ψ)) (k + 1, true)) =
                (k, O (qFn k)) := by
            dsimp only [dsrTestStepProg]
            simp only [Bool.true_and, decide_eq_true_eq, Nat.zero_lt_succ, ↓reduceIte]
            dsimp only [handler]
            simp only [Cslib.OracleComp.interpret_bind, Cslib.OracleComp.interpret_map,
              Cslib.OracleComp.interpret_query, Cslib.Complexity.languageOracle_apply,
              Nat.add_sub_cancel]
            have hqEq : qFn k = R.map (ψ, dsrCoinTape R pR qR φ ψ (List.ofFn r) step k) := by
              dsimp only [qFn, dsrCoinTape]
              simp only [hk', ↓reduceDIte, list_ofFn_takeCoins]
              rw [list_ofFn_splitBlock, list_ofFn_splitBlock]
            have hmem : encB (qFn k) ∈ encB '' {b | O b = true} ↔ O (qFn k) = true :=
              ⟨fun ⟨b, hb, heq⟩ => encB.injective heq ▸ hb, fun h => ⟨qFn k, h, rfl⟩⟩
            change (k, List.take 1 [decide (encB _ ∈ encB '' {b | O b = true})] == [true]) =
              (k, O (qFn k))
            rw [← hqEq]; congr 1; cases hO : O (qFn k) <;> simp [hmem, hO]
          change (Cslib.OracleComp.interpret (m := Id) handler
            (Cslib.OracleComp.iterate k (dsrTestStepProg R pR qR ((φ, List.ofFn r), (step, ψ)))
              (Cslib.OracleComp.interpret (m := Id) handler
                (dsrTestStepProg R pR qR ((φ, List.ofFn r), (step, ψ)) (k + 1, true))))).2 = _
          rw [hstepEval]
          simp only [ampQueryProg_succ, OracleProg.eval_query]
          cases hO : O (qFn k)
          · simp only [Bool.false_eq_true, ↓reduceIte, OracleProg.eval_halt]; exact hfalse k k
          · simp only [↓reduceIte]; exact ih (Nat.le_of_lt hk')
      exact hmain reps le_rfl
    · simp only [hstep, hsz, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, dite_false]
      rfl
  · simp only [hstep, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, dite_false,
      OracleProg.eval_halt]
    rfl

private lemma dsrSearchWordProg_eval {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (O : β → Bool) (φ : ThreeCNF)
    (r : Fin ((φ.numVars + 1) *
      ((qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) *
        pR.eval (encThreeCNF φ).length)) → Bool) :
    Cslib.OracleComp.interpret (m := Id)
        (Cslib.Complexity.languageOracle (encB '' {b | O b = true}))
        (dsrSearchWordProg R pR qR (φ, List.ofFn r)) =
      List.ofFn ((dsrSearchProg (dsrTestAt R pR qR hpR φ r) φ.numVars φ rfl 1).eval O) := by
  let handler := Cslib.Complexity.languageOracle (Operation := Unit) (encB '' {b | O b = true})
  have hmain : ∀ k (ψ : ThreeCNF) (h : ψ.numVars = k) (idx : ℕ) (bits : List Bool),
      (Cslib.OracleComp.interpret (m := Id) handler
        (Cslib.OracleComp.iterate k (dsrSearchStepProg R pR qR (φ, List.ofFn r))
          (idx, ψ, bits))).2.2 =
      bits ++ List.ofFn ((dsrSearchProg (dsrTestAt R pR qR hpR φ r) k ψ h (1 + idx)).eval O) := by
    intro k; induction k with
    | zero => intro ψ h idx bits; simp [dsrSearchProg, OracleProg.eval_halt]; rfl
    | succ k ih =>
      intro ψ h idx bits
      rw [Cslib.OracleComp.iterate_succ_bind, Cslib.OracleComp.interpret_bind]
      have hstep : Cslib.OracleComp.interpret (m := Id) handler
          (dsrSearchStepProg R pR qR (φ, List.ofFn r) (idx, ψ, bits)) =
          (idx + 1,
            ψ.restrict !((dsrTestAt R pR qR hpR φ r (1 + idx) (ψ.restrict false)).eval O),
            bits ++ [!((dsrTestAt R pR qR hpR φ r (1 + idx) (ψ.restrict false)).eval O)]) := by
        dsimp only [dsrSearchStepProg]
        simp only [Cslib.OracleComp.interpret_bind, Cslib.OracleComp.interpret_pure]
        change (idx + 1,
          ψ.restrict !(Cslib.OracleComp.interpret (m := Id) handler
            (dsrTestWordProg R pR qR ((φ, List.ofFn r), (1 + idx, ψ.restrict false)))),
          bits ++ [!(Cslib.OracleComp.interpret (m := Id) handler
            (dsrTestWordProg R pR qR ((φ, List.ofFn r), (1 + idx, ψ.restrict false))))]) = _
        rw [dsrTestWordProg_eval]
      change (Cslib.OracleComp.interpret (m := Id) handler
        (Cslib.OracleComp.iterate k (dsrSearchStepProg R pR qR (φ, List.ofFn r))
          (Cslib.OracleComp.interpret (m := Id) handler
            (dsrSearchStepProg R pR qR (φ, List.ofFn r) (idx, ψ, bits))))).2.2 = _
      rw [hstep]
      have h' : (ψ.restrict
          !((dsrTestAt R pR qR hpR φ r (1 + idx) (ψ.restrict false)).eval O)).numVars = k := by
        rw [ψ.restrict_numVars, h]; rfl
      have hrec := ih _ h' (idx + 1)
        (bits ++ [!((dsrTestAt R pR qR hpR φ r (1 + idx) (ψ.restrict false)).eval O)])
      have hact : 1 + (idx + 1) = (1 + idx) + 1 := by omega
      rw [hact] at hrec
      rw [hrec]
      simp [dsrSearchProg, OracleProg.eval_bind, OracleProg.eval_map]
  dsimp only [dsrSearchWordProg]
  rw [Cslib.OracleComp.interpret_map]
  exact hmain φ.numVars φ rfl 0 []

private lemma dsrWordProg_eval {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (O : β → Bool) (φ : ThreeCNF)
    (r : Fin ((φ.numVars + 1) *
      ((qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) *
        pR.eval (encThreeCNF φ).length)) → Bool) :
    Cslib.OracleComp.interpret (m := Id)
        (Cslib.Complexity.languageOracle (encB '' {b | O b = true}))
        (dsrWordProg R pR qR (φ, List.ofFn r)) =
      (dsrProg (dsrTestAt R pR qR hpR φ r) φ).eval O := by
  dsimp only [dsrWordProg, dsrProg]
  simp only [Cslib.OracleComp.interpret_bind]
  rw [dsrTestWordProg_eval R pR qR hpR O φ φ 0 r]
  simp only [OracleProg.eval_bind]
  cases h0 : (dsrTestAt R pR qR hpR φ r 0 φ).eval O
  · simp [OracleProg.eval_halt]; rfl
  · dsimp only [Bind.bind, Id.instMonad]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OracleProg.eval_map]
    change Cslib.OracleComp.interpret (m := Id)
      (Cslib.Complexity.languageOracle (Operation := Unit) (encB '' {b | O b = true}))
      (dsrSearchWordProg R pR qR (φ, List.ofFn r) >>= fun bits =>
        pure (if φ.evalBits bits then some true else none)) = _
    rw [Cslib.OracleComp.interpret_bind]
    dsimp only [Bind.bind, Id.instMonad]
    simp only [Cslib.OracleComp.interpret_pure]
    rw [dsrSearchWordProg_eval R pR qR hpR O φ r, ← ThreeCNF.eval_eq_evalBits]
    rfl

/-! ### Section 4: Main Downward Self-Reduction Theorem and Pullback -/

lemma dsrTestAt_unsat_prob_le {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (hqR1 : ∀ n, 1 ≤ qR.eval n)
    (hqRsound : ∀ ψ ∈ threeSATProblem.no,
      1 / ((qR.eval (encThreeCNF ψ).length : ℕ) : ℝ) ≤
        coinProb (fun r : Fin (R.coinCount ψ) → Bool => R.map (ψ, List.ofFn r) ∈ Q.no))
    (O : β → Bool) (hO : Q.IsConsistentOracle O)
    (φ ψ : ThreeCNF) (hsz : (encThreeCNF ψ).length ≤ (encThreeCNF φ).length)
    (hunsat : ¬ ψ.IsSatisfiable)
    (step : ℕ) (hstep : step < φ.numVars + 1) :
    coinProb (fun r => (dsrTestAt R pR qR hpR φ r step ψ).eval O = true) ≤
      1 / (4 * ((φ.numVars + 1 : ℕ) : ℝ)) := by
  let reps := qR.eval (encThreeCNF φ).length * (φ.numVars + 2)
  let M := pR.eval (encThreeCNF φ).length
  have hle : R.coinCount ψ ≤ M := le_trans (hpR ψ).2 (poly_eval_mono pR hsz)
  let F : (Fin M → Bool) → Prop :=
    fun sub => O (R.map (ψ, List.ofFn (takeCoins hle sub))) = true
  let E : (Fin (reps * M) → Bool) → Prop :=
    fun block => ∀ j : Fin reps, F (splitBlock reps M block j)
  have hev : (fun r : Fin ((φ.numVars + 1) * (reps * M)) → Bool =>
      (dsrTestAt R pR qR hpR φ r step ψ).eval O = true) =
      (fun r => E (splitBlock (φ.numVars + 1) (reps * M) r ⟨step, hstep⟩)) :=
    funext fun r => propext (dsrTestAt_eval_eq_true_iff R pR qR hpR O φ ψ hsz step hstep r)
  rw [hev]
  change coinProb (fun r => E (splitBlock (φ.numVars + 1) (reps * M) r ⟨step, hstep⟩)) ≤ _
  rw [coinProb_splitBlock, coinProb_splitBlock_forall]
  dsimp only [F]
  rw [coinProb_takeCoins hle (fun sub => O (R.map (ψ, List.ofFn sub)) = true)]
  have hsingle : coinProb (fun sub : Fin (R.coinCount ψ) → Bool =>
      O (R.map (ψ, List.ofFn sub)) = true) ≤
      1 - 1 / ((qR.eval (encThreeCNF φ).length : ℕ) : ℝ) := by
    have h1 : coinProb (fun sub : Fin (R.coinCount ψ) → Bool =>
        O (R.map (ψ, List.ofFn sub)) = true) ≤
        coinProb (fun sub : Fin (R.coinCount ψ) → Bool => ¬ (R.map (ψ, List.ofFn sub) ∈ Q.no)) := by
      refine coinProb_mono fun sub htrue hno => ?_
      rw [hO.2 _ hno] at htrue
      exact Bool.false_ne_true htrue
    rw [coinProb_not] at h1
    have h2 := hqRsound ψ ((threeSATProblem_no_iff ψ).mpr hunsat)
    have hq_le : ((qR.eval (encThreeCNF ψ).length : ℕ) : ℝ) ≤
        ((qR.eval (encThreeCNF φ).length : ℕ) : ℝ) := by
      exact_mod_cast poly_eval_mono qR hsz
    have hq_pos : (0 : ℝ) < ((qR.eval (encThreeCNF ψ).length : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hqR1 (encThreeCNF ψ).length))
    have h3 := one_div_le_one_div_of_le hq_pos hq_le
    linarith
  calc
    coinProb (fun sub => O (R.map (ψ, List.ofFn sub)) = true) ^ reps
        ≤ (1 - 1 / ((qR.eval (encThreeCNF φ).length : ℕ) : ℝ)) ^ reps :=
          pow_le_pow_left₀ (coinProb_nonneg _) hsingle reps
    _ ≤ 1 / (4 * ((φ.numVars + 1 : ℕ) : ℝ)) :=
          amp_error_bound (qR.eval (encThreeCNF φ).length) φ.numVars
            (hqR1 (encThreeCNF φ).length)

private noncomputable def dsrClockBound {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ) (φ : ThreeCNF) : ℕ :=
  let h := dsrWordProg_isOraclePPTOn R pR qR
  let c := h.2.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let d := h.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let coins := (φ.numVars + 1) *
    ((qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) * pR.eval (encThreeCNF φ).length)
  c * ((2 * (encThreeCNF φ).length + 1 + coins) + 1) ^ d

/-- Single-pass Las Vegas oracle machine constructed from a `coRP` many-one reduction `R` from
3-SAT to a promise problem `Q`, parameterized by polynomial bounds `pR` (for `R`'s runtime/coins)
and `qR` (for `R`'s inverse-polynomial soundness). -/
noncomputable def dsrMachine {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length) :
    ProbOracleMachine ThreeCNF β (Option Bool) where
  coinCount φ := (φ.numVars + 1) *
    ((qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) * pR.eval (encThreeCNF φ).length)
  timeBound φ := max ((φ.numVars + 1) * (qR.eval (encThreeCNF φ).length * (φ.numVars + 2)))
    (dsrClockBound R pR qR φ)
  prog φ r := dsrProg (dsrTestAt R pR qR hpR φ r) φ
  queryDepth_le φ r :=
    (dsrProg_queryDepth_le (dsrTestAt R pR qR hpR φ r) _
      (dsrTestAt_queryDepth_le R pR qR hpR φ r) φ).trans (le_max_left _ _)

lemma dsrMachine_isPolyTime {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length) :
    (dsrMachine R pR qR hpR).IsPolyTime encThreeCNF encB (encOption encBool) := by
  have hcoin : ComputableInPolyTime (dsrMachine R pR qR hpR).coinCount encThreeCNF encUnary := by
    have hlen := ComputableInPolyTime.encoding_length encThreeCNF
    have hnv := ThreeCNF.numVars_computable
    exact ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hnv (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' ((ComputableInPolyTime.unary_eval qR).comp hlen)
          (ComputableInPolyTime.unary_add' hnv (ComputableInPolyTime.const 2)))
        ((ComputableInPolyTime.unary_eval pR).comp hlen))
  refine ⟨hcoin, ?_, ?_⟩
  · let h := dsrWordProg_isOraclePPTOn R pR qR
    let c := h.2.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let d := h.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let coinPoly : Polynomial ℕ :=
      (Polynomial.X + Polynomial.C 1) * ((qR * (Polynomial.X + Polynomial.C 2)) * pR)
    let qPoly : Polynomial ℕ :=
      (Polynomial.X + Polynomial.C 1) * (qR * (Polynomial.X + Polynomial.C 2))
    let clockPoly : Polynomial ℕ :=
      Polynomial.C c *
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + coinPoly + Polynomial.C 1) ^ d
    refine ⟨qPoly + coinPoly + clockPoly, fun φ => ?_⟩
    have hnv : φ.numVars ≤ (encThreeCNF φ).length :=
      le_of_lt (ThreeCNF.numVars_lt_length_encThreeCNF φ)
    have hcoin_le : (dsrMachine R pR qR hpR).coinCount φ ≤
        coinPoly.eval (encThreeCNF φ).length := by
      simp only [dsrMachine, coinPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]; gcongr
    have hq_le : (φ.numVars + 1) * (qR.eval (encThreeCNF φ).length * (φ.numVars + 2)) ≤
        qPoly.eval (encThreeCNF φ).length := by
      simp only [qPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]; gcongr
    have hclk_le : dsrClockBound R pR qR φ ≤ clockPoly.eval (encThreeCNF φ).length := by
      dsimp only [dsrClockBound]
      simp only [clockPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      change c * ((2 * (encThreeCNF φ).length + 1 +
          (dsrMachine R pR qR hpR).coinCount φ) + 1) ^ d ≤ _
      gcongr
    change max _ (dsrClockBound R pR qR φ) ≤ _ ∧ (dsrMachine R pR qR hpR).coinCount φ ≤ _
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact ⟨max_le (hq_le.trans (by omega)) (hclk_le.trans (by omega)), hcoin_le.trans (by omega)⟩
  · let h := dsrWordProg_isOraclePPTOn R pR qR
    let k := h.2.choose
    let Control := h.2.choose_spec.choose
    let hFin := h.2.choose_spec.choose_spec.choose
    let machine := h.2.choose_spec.choose_spec.choose_spec.choose
    let c := h.2.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let d := h.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hrun := h.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    refine ⟨dsrWordProg R pR qR, k, Control, hFin, machine, c, d,
      fun φ r O => dsrWordProg_eval R pR qR hpR O φ r, hrun, fun φ r => ?_⟩
    have hlen : (encPair encThreeCNF encBits (φ, List.ofFn r)).length =
        2 * (encThreeCNF φ).length + 1 + (dsrMachine R pR qR hpR).coinCount φ := by
      rw [length_encPair, encBits_apply, List.length_ofFn]
    rw [hlen]; exact le_max_right _ _

lemma dsrMachine_isZeroError {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (O : β → Bool) (hO : Q.IsConsistentOracle O) :
    (dsrMachine R pR qR hpR).IsZeroError threeSATProblem O := by
  constructor
  · intro φ hφ r
    rw [threeSATProblem_yes_iff] at hφ
    have h0 := dsrTestAt_sat_eval_true R pR qR hpR O hO φ φ le_rfl hφ 0 (Nat.zero_lt_succ _) r
    dsimp only [dsrMachine]
    rw [dsrProg_eval_of_test0_true O _ φ h0]
    split_ifs <;> simp
  · intro φ hφ r
    rw [threeSATProblem_no_iff, ThreeCNF.isSatisfiable_iff] at hφ
    have hno : ∀ τ : Fin φ.numVars → Bool, φ.eval τ = false := fun τ => by
      cases h : φ.eval τ with | false => rfl | true => exact absurd ⟨τ, h⟩ hφ
    dsimp only [dsrMachine]
    cases h0 : (dsrTestAt R pR qR hpR φ r 0 φ).eval O
    · rw [dsrProg_eval_of_test0_false O _ φ h0]; simp
    · rw [dsrProg_eval_of_test0_true O _ φ h0, hno]; simp

lemma dsrMachine_failProb_unsat {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (hqR1 : ∀ n, 1 ≤ qR.eval n)
    (hqRsound : ∀ ψ ∈ threeSATProblem.no,
      1 / ((qR.eval (encThreeCNF ψ).length : ℕ) : ℝ) ≤
        coinProb (fun r : Fin (R.coinCount ψ) → Bool => R.map (ψ, List.ofFn r) ∈ Q.no))
    (O : β → Bool) (hO : Q.IsConsistentOracle O)
    (φ : ThreeCNF) (hunsat : ¬ φ.IsSatisfiable) :
    (dsrMachine R pR qR hpR).failProb O φ ≤ 1 / 4 := by
  refine le_trans ?_ (le_trans
    (dsrTestAt_unsat_prob_le R pR qR hpR hqR1 hqRsound O hO φ φ le_rfl hunsat 0
      (Nat.zero_lt_succ φ.numVars)) ?_)
  · rw [ProbOracleMachine.failProb_eq]
    dsimp only [dsrMachine]
    refine coinProb_mono fun r hr => ?_
    cases hb : (dsrTestAt R pR qR hpR φ r 0 φ).eval O
    · rw [dsrProg_eval_of_test0_false O _ φ hb] at hr; cases hr
    · rfl
  · refine one_div_le_one_div_of_le (by norm_num) ?_
    have h1 : (1 : ℝ) ≤ ((φ.numVars + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos φ.numVars
    linarith

lemma dsrMachine_failProb_sat {β : Type} {encB : β ↪ List Bool} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encThreeCNF encB threeSATProblem Q)
    (pR qR : Polynomial ℕ)
    (hpR : ∀ ψ, R.timeBound ψ ≤ pR.eval (encThreeCNF ψ).length ∧
      R.coinCount ψ ≤ pR.eval (encThreeCNF ψ).length)
    (hqR1 : ∀ n, 1 ≤ qR.eval n)
    (hqRsound : ∀ ψ ∈ threeSATProblem.no,
      1 / ((qR.eval (encThreeCNF ψ).length : ℕ) : ℝ) ≤
        coinProb (fun r : Fin (R.coinCount ψ) → Bool => R.map (ψ, List.ofFn r) ∈ Q.no))
    (O : β → Bool) (hO : Q.IsConsistentOracle O)
    (φ : ThreeCNF) (hsat : φ.IsSatisfiable) :
    (dsrMachine R pR qR hpR).failProb O φ ≤ 1 / 4 := by
  rw [ProbOracleMachine.failProb_eq]
  dsimp only [dsrMachine]
  refine le_trans (coinProb_mono (F := fun r => ∃ i : Fin φ.numVars,
      (dsrTestAt R pR qR hpR φ r (1 + i.1) ((canonFormula φ i.1).restrict false)).eval O ≠
        !canonBit (canonFormula φ i.1)) fun r hr => ?_) ((coinProb_exists_le _).trans ?_)
  · by_contra hno
    push Not at hno
    have h0 := dsrTestAt_sat_eval_true R pR qR hpR O hO φ φ le_rfl hsat 0 (Nat.zero_lt_succ _) r
    have hsat_res : φ.eval ((dsrSearchProg (dsrTestAt R pR qR hpR φ r) φ.numVars φ rfl 1).eval O) =
        true :=
      dsrSearchProg_eval_satisfies O (dsrTestAt R pR qR hpR φ r) φ.numVars φ rfl 1 hsat hno
    rw [dsrProg_eval_of_test0_true O _ φ h0, hsat_res] at hr
    cases hr
  refine le_trans (Finset.sum_le_sum (g := fun _ : Fin φ.numVars =>
      1 / (4 * ((φ.numVars + 1 : ℕ) : ℝ))) fun i _ => ?_) ?_
  · have hsz' : (encThreeCNF ((canonFormula φ i.1).restrict false)).length ≤
        (encThreeCNF φ).length :=
      (ThreeCNF.length_encThreeCNF_restrict_le _ _).trans
        (canonFormula_length_encThreeCNF_le φ i.1)
    have hstep : 1 + i.1 < φ.numVars + 1 := by omega
    by_cases hsat_i : ((canonFormula φ i.1).restrict false).IsSatisfiable
    · have hzero : coinProb (fun r => (dsrTestAt R pR qR hpR φ r (1 + i.1)
          ((canonFormula φ i.1).restrict false)).eval O ≠ !canonBit (canonFormula φ i.1)) = 0 := by
        refine coinProb_eq_zero_of_forall_not fun r => ?_
        have ht := dsrTestAt_sat_eval_true R pR qR hpR O hO φ
          ((canonFormula φ i.1).restrict false) hsz' hsat_i (1 + i.1) hstep r
        rw [ht, (canonBit_eq_false_iff _).mpr hsat_i]; simp
      rw [hzero]; positivity
    · have hprob := dsrTestAt_unsat_prob_le R pR qR hpR hqR1 hqRsound O hO φ
        ((canonFormula φ i.1).restrict false) hsz' hsat_i (1 + i.1) hstep
      refine le_trans (coinProb_mono fun r hr => ?_) hprob
      rw [(canonBit_eq_true_iff _).mpr hsat_i] at hr
      simp only [Bool.not_true, ne_eq] at hr
      exact Bool.eq_true_of_not_eq_false hr
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; linarith

/-- Downward self-reduction theorem: any one-sided error `coRP` many-one reduction from 3-SAT to
a promise problem `Q` upgrades to a zero-error `ZPP` Turing reduction from 3-SAT to `Q` against
every oracle consistent with `Q`. -/
theorem zppTuringReducible_threeSAT_of_coRPManyOneReducible {β : Type} {encB : β ↪ List Bool}
    (Q : PromiseProblem β)
    (hred : CoRPManyOneReducible encThreeCNF encB threeSATProblem Q) :
    ZPPTuringReducible encThreeCNF encB threeSATProblem Q := by
  rcases hred with ⟨R⟩
  rcases R.polyBound with ⟨pR, hpR⟩
  rcases R.soundness with ⟨qR, hqR1, hqRsound⟩
  obtain ⟨R', _⟩ := zppTuringReduction_of_quarter_fail encThreeCNF encB threeSATProblem Q
    (dsrMachine R pR qR hpR) (dsrMachine_isPolyTime R pR qR hpR)
    (fun O hO => dsrMachine_isZeroError R pR qR hpR O hO)
    (fun O hO φ _ => by
      by_cases hsat : φ.IsSatisfiable
      · exact dsrMachine_failProb_sat R pR qR hpR hqR1 hqRsound O hO φ hsat
      · exact dsrMachine_failProb_unsat R pR qR hpR hqR1 hqRsound O hO φ hsat)
  exact ⟨R'⟩

/-- Downward self-reduction theorem for inverse-polynomial-error `coRP` many-one reductions from
3-SAT to a promise problem `Q`. -/
theorem zppTuringReducible_threeSAT_of_invPolyErr_coRPManyOneReducible {β : Type}
    {encB : β ↪ List Bool} (Q : PromiseProblem β)
    (hred : Nonempty (InvPolyErrCoRPManyOneReduction encThreeCNF encB threeSATProblem Q)) :
    ZPPTuringReducible encThreeCNF encB threeSATProblem Q :=
  zppTuringReducible_threeSAT_of_coRPManyOneReducible Q
    ⟨hred.some.toCoRPManyOneReduction⟩

/-- Pulling back a `ZPP` Turing reduction along a deterministic polynomial-time many-one
reduction: any promise problem (such as an NP promise problem) that deterministically reduces to
3-SAT inherits a zero-error `ZPP` Turing reduction to `Q` against every consistent oracle. -/
theorem zppTuringReducible_of_polyManyOne_threeSAT {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseProblem α) (Q : PromiseProblem β)
    (hnp : PolyManyOneReducible encA encThreeCNF P threeSATProblem)
    (hred : CoRPManyOneReducible encThreeCNF encB threeSATProblem Q) :
    ZPPTuringReducible encA encB P Q := by
  rcases hnp with ⟨f⟩
  rcases hred with ⟨R⟩
  rcases R.polyBound with ⟨pR, hpR⟩
  rcases R.soundness with ⟨qR, hqR1, hqRsound⟩
  let M := dsrMachine R pR qR hpR
  rcases dsrMachine_isPolyTime R pR qR hpR with ⟨hcoinM, ⟨pM, hpM⟩, _⟩
  have hprep : ComputableInPolyTime (fun p : α × List Bool => (f.map p.1, p.2))
      (encPair encA encBits) (encPair encThreeCNF encBits) :=
    (f.computable.comp ComputableInPolyTime.id'.fst').prod ComputableInPolyTime.id'.snd'
  rcases (dsrWordProg_isOraclePPTOn R pR qR).preprocess hprep with
    ⟨_, k', Control', hFin', machine', c', d', hrun'⟩
  rcases f.exists_sizePoly with ⟨sizePoly, hsize⟩
  let M' : ProbOracleMachine α β (Option Bool) :=
    { coinCount := fun x => M.coinCount (f.map x)
      timeBound := fun x => max (M.timeBound (f.map x))
        (c' * ((2 * (encA x).length + 1 + M.coinCount (f.map x)) + 1) ^ d')
      prog := fun x r => M.prog (f.map x) r
      queryDepth_le := fun x r => (M.queryDepth_le (f.map x) r).trans (le_max_left _ _) }
  have hbound' : ∃ p' : Polynomial ℕ, ∀ x,
      M'.timeBound x ≤ p'.eval (encA x).length ∧ M'.coinCount x ≤ p'.eval (encA x).length := by
    let pCoin := pM.comp sizePoly
    let pClk : Polynomial ℕ :=
      Polynomial.C c' *
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + pCoin + Polynomial.C 1) ^ d'
    refine ⟨pCoin + pClk, fun x => ?_⟩
    have hm := hpM (f.map x)
    have hs := poly_eval_mono pM (hsize x)
    have hc_le : M.coinCount (f.map x) ≤ pCoin.eval (encA x).length := by
      rw [Polynomial.eval_comp]; exact hm.2.trans hs
    have ht_le : M.timeBound (f.map x) ≤ pCoin.eval (encA x).length := by
      rw [Polynomial.eval_comp]; exact hm.1.trans hs
    have hclk_le : c' * ((2 * (encA x).length + 1 + M.coinCount (f.map x)) + 1) ^ d' ≤
        pClk.eval (encA x).length := by
      simp only [pClk, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]; gcongr
    simp only [M', Polynomial.eval_add]
    exact ⟨max_le (ht_le.trans (by omega)) (hclk_le.trans (by omega)), hc_le.trans (by omega)⟩
  have hpoly' : M'.IsPolyTime encA encB (encOption encBool) := by
    refine ⟨hcoinM.comp f.computable, hbound',
      ⟨fun p => dsrWordProg R pR qR (f.map p.1, p.2), k', Control', hFin', machine', c', d',
        fun x r O => dsrWordProg_eval R pR qR hpR O (f.map x) r, hrun', fun x r => ?_⟩⟩
    have hlen : (encPair encA encBits (x, List.ofFn r)).length =
        2 * (encA x).length + 1 + M.coinCount (f.map x) := by
      rw [length_encPair, encBits_apply, List.length_ofFn]
    rw [hlen]; exact le_max_right _ _
  obtain ⟨R', _⟩ := zppTuringReduction_of_quarter_fail encA encB P Q M' hpoly'
    (fun O hO =>
      ⟨fun x hx => (dsrMachine_isZeroError R pR qR hpR O hO).1 (f.map x) (f.map_yes x hx),
       fun x hx => (dsrMachine_isZeroError R pR qR hpR O hO).2 (f.map x) (f.map_no x hx)⟩)
    (fun O hO x hx => by
      rcases hx with hx | hx
      · have hy := f.map_yes x hx; rw [threeSATProblem_yes_iff] at hy
        exact dsrMachine_failProb_sat R pR qR hpR hqR1 hqRsound O hO (f.map x) hy
      · have hn := f.map_no x hx; rw [threeSATProblem_no_iff] at hn
        exact dsrMachine_failProb_unsat R pR qR hpR hqR1 hqRsound O hO (f.map x) hn)
  exact ⟨R'⟩

/-! ### Section 5: Non-Vacuity Examples -/

private def sampleSatFormula : ThreeCNF where
  numVars := 2
  clauses := [[(0, true), (1, false), (0, true)], [(0, false), (1, true), (1, false)]]
  width_le := by
    intro c hc; rcases (by simpa using hc : c = _ ∨ c = _) with rfl | rfl <;> decide

private def sampleUnsatFormula : ThreeCNF where
  numVars := 2
  clauses := [[(0, true), (1, true), (0, true)], [(0, true), (1, false), (0, true)],
    [(0, false), (1, true), (0, false)], [(0, false), (1, false), (0, false)]]
  width_le := by
    intro c hc; rcases (by simpa using hc : c = _ ∨ c = _ ∨ c = _ ∨ c = _) with
      rfl | rfl | rfl | rfl <;> decide

private lemma sampleSatFormula_yes : sampleSatFormula ∈ threeSATProblem.yes := by
  rw [threeSATProblem_yes_iff, ThreeCNF.isSatisfiable_iff]
  exact ⟨fun _ => true, by rw [ThreeCNF.eval_def]; simp [sampleSatFormula, evalClause_def]⟩

private lemma sampleUnsatFormula_no : sampleUnsatFormula ∈ threeSATProblem.no := by
  rw [threeSATProblem_no_iff, ThreeCNF.isSatisfiable_iff]
  rintro ⟨τ, hτ⟩
  have h : ∀ a b : Bool, sampleUnsatFormula.eval ![a, b] = false := by decide
  have hτ' : τ = ![τ ⟨0, by decide⟩, τ ⟨1, by decide⟩] :=
    funext fun i => by fin_cases i <;> rfl
  rw [hτ', h] at hτ; cases hτ

example : sampleSatFormula ∈ threeSATProblem.yes := sampleSatFormula_yes

example : sampleUnsatFormula ∈ threeSATProblem.no := sampleUnsatFormula_no

private noncomputable def oneCoinInvPolyErrCoRP :
    InvPolyErrCoRPManyOneReduction encThreeCNF encThreeCNF threeSATProblem threeSATProblem :=
  let hcoin : ComputableInPolyTime (fun _ : ThreeCNF => 1) encThreeCNF encUnary :=
    ComputableInPolyTime.const 1
  let hmap : ComputableInPolyTime
      (fun p : ThreeCNF × List Bool => if p.2.getD 0 false then p.1 else sampleSatFormula)
      (encPair encThreeCNF encBits) encThreeCNF :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'.snd'
        (ComputableInPolyTime.const 0) false)
      ComputableInPolyTime.id'.fst' (ComputableInPolyTime.const sampleSatFormula)
  let htb := computable_timeBound_of_computableInPolyTime encThreeCNF encThreeCNF hcoin hmap
  { coinCount := fun _ => 1
    coinCount_computable := hcoin
    timeBound := htb.choose
    map := fun p => if p.2.getD 0 false then p.1 else sampleSatFormula
    computable := ⟨hmap, htb.choose_spec⟩
    completeness := fun φ hφ r => by dsimp only; split_ifs <;> simp [hφ, sampleSatFormula_yes]
    invPolyErr := ⟨Polynomial.C 2, fun _ => by simp, fun φ hφ => by
      have heq : (fun r : Fin 1 → Bool =>
          (if (List.ofFn r).getD 0 false then φ else sampleSatFormula) ∉ threeSATProblem.no) =
          (fun r : Fin 1 → Bool => r 0 = false) := by
        funext r; cases hr : r 0
        · simpa [List.getD_eq_getElem?_getD, hr] using
            fun hno => Set.disjoint_left.mp threeSATProblem.disjoint sampleSatFormula_yes hno
        · simp [List.getD_eq_getElem?_getD, hr, hφ]
      dsimp only; rw [heq, coinProb_single_eq]; norm_num⟩ }

private def boolToThreeSAT :
    PolyManyOneReduction encBool encThreeCNF
      (PromiseProblem.ofLanguage {b : Bool | b = true}) threeSATProblem where
  map b := if b then sampleSatFormula else sampleUnsatFormula
  computable := ComputableInPolyTime.ite' ComputableInPolyTime.id'
    (ComputableInPolyTime.const sampleSatFormula) (ComputableInPolyTime.const sampleUnsatFormula)
  map_yes b hb := by subst hb; exact sampleSatFormula_yes
  map_no b hb := by
    have : b = false := Bool.eq_false_iff.mpr hb; subst this; exact sampleUnsatFormula_no

example : ZPPTuringReducible encThreeCNF encThreeCNF threeSATProblem threeSATProblem :=
  zppTuringReducible_threeSAT_of_coRPManyOneReducible threeSATProblem
    ⟨oneCoinInvPolyErrCoRP.toCoRPManyOneReduction⟩

example : ZPPTuringReducible encThreeCNF encThreeCNF threeSATProblem threeSATProblem :=
  zppTuringReducible_threeSAT_of_invPolyErr_coRPManyOneReducible threeSATProblem
    ⟨oneCoinInvPolyErrCoRP⟩

example : ZPPTuringReducible encBool encThreeCNF
    (PromiseProblem.ofLanguage {b : Bool | b = true}) threeSATProblem :=
  zppTuringReducible_of_polyManyOne_threeSAT encBool encThreeCNF _ threeSATProblem
    ⟨boolToThreeSAT⟩ ⟨oneCoinInvPolyErrCoRP.toCoRPManyOneReduction⟩

end PaperLib.Computability.Complexity.RandomizedReductions

