/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Optimization.Combinatorial.UnrelatedMachineRounding.PhaseTwo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Deterministic Multi-Tape Polynomial Time for Phase 2

This module certifies deterministic multi-tape Turing machine polynomial-time computability
(`Turing.MultiTapeTM.ComputableInPolyTime`) for Phase 2 (`phase2Assign`) of the
Lenstra–Shmoys–Tardos (1990) LP rounding algorithm under standard Lean axioms.

## Main results

- `PaperLib.Optimization.UnrelatedMachineRounding.phase2Assign_computableInPolyTime`:
  deterministic multi-tape polynomial-time certificate for `phase2Assign`.

## References

- J. K. Lenstra, D. B. Shmoys, and É. Tardos, *Approximation algorithms for scheduling unrelated
  parallel machines*, Mathematical Programming **46** (1990), 259–271,
  `doi:10.1007/BF01585745`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Springer, 2012,
  `doi:10.1007/3-540-29297-7`.
-/

public section

namespace PaperLib.Optimization.UnrelatedMachineRounding

open Turing.MultiTapeTM ComputableInPolyTime

section Phase2PolyTime

open scoped MatchingInput BipartiteMatchState ReachState TraceState

attribute [local irreducible] encUnary encBool MatchingInput.enc BipartiteMatchState.enc
  ReachState.enc TraceState.enc

@[local fun_prop]
private theorem adjAt_poly {α : Type} {encIn : α ↪ List Bool}
    {G : α → List (List Bool)} {i j : α → ℕ}
    (hG : ComputableInPolyTime G encIn (encList (encList encBool)))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a ↦ adjAt (G a) (i a) (j a)) encIn encBool := by
  change ComputableInPolyTime (fun a ↦ ((G a).getD (i a) []).getD (j a) false) encIn encBool
  fun_prop

@[local fun_prop]
private theorem degG_poly {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {G : α → List (List Bool)} {i : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hG : ComputableInPolyTime G encIn (encList (encList encBool)))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a ↦ degG (m a) (G a) (i a)) encIn encUnary := by
  have hr : ComputableInPolyTime (fun a ↦ List.range (m a)) encIn (encList encUnary) :=
    range.comp hm
  have hf : ComputableInPolyTime
      (fun a ↦ (List.range (m a)).filter fun j ↦ adjAt (G a) (i a) j)
      encIn (encList encUnary) := by
    refine filterWithInput hr ?_
    exact adjAt_poly (hG.comp (fst _ _)) (hi.comp (fst _ _)) (snd _ _)
  exact (length encUnary).comp hf

@[local fun_prop]
private theorem initMatch_poly {α : Type} {encIn : α ↪ List Bool} {n m : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun a ↦ initMatch (n a) (m a)) encIn BipartiteMatchState.enc := by
  change ComputableInPolyTime
    (fun a ↦ ⟨List.replicate (n a) none, List.replicate (m a) none⟩) encIn BipartiteMatchState.enc
  fun_prop

@[local fun_prop]
private theorem initReach_poly {α : Type} {encIn : α ↪ List Bool} {n m i₀ : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hi₀ : ComputableInPolyTime i₀ encIn encUnary) :
    ComputableInPolyTime (fun a ↦ initReach (n a) (m a) (i₀ a)) encIn ReachState.enc := by
  change ComputableInPolyTime
    (fun a ↦ ⟨(List.range (n a)).map fun i ↦ decide (i = i₀ a),
      List.replicate (n a) none, List.replicate (m a) false, List.replicate (m a) none⟩)
    encIn ReachState.enc
  fun_prop

@[local fun_prop]
private theorem relaxRound_poly :
    ComputableInPolyTime
      (fun p : (MatchingInput × BipartiteMatchState) × ReachState ↦
        relaxRound p.1.1 p.1.2 p.2)
      (encPair (encPair MatchingInput.enc BipartiteMatchState.enc) ReachState.enc)
      ReachState.enc := by
  change ComputableInPolyTime
    (fun p : (MatchingInput × BipartiteMatchState) × ReachState ↦
      let inp := p.1.1
      let st := p.1.2
      let rs := p.2
      let newParentR := (List.range inp.numMachines).map fun j ↦
        if rs.reachRight.getD j false then rs.parentRight.getD j none
        else (List.range inp.numJobs).find? fun i ↦
          rs.reachLeft.getD i false && adjAt inp.adj i j
      let newReachR := (List.range inp.numMachines).map fun j ↦
        rs.reachRight.getD j false ||
          ((List.range inp.numJobs).find? fun i ↦
            rs.reachLeft.getD i false && adjAt inp.adj i j).isSome
      let newParentL := (List.range inp.numJobs).map fun i ↦
        if rs.reachLeft.getD i false then rs.parentLeft.getD i none
        else (List.range inp.numMachines).find? fun j ↦
          newReachR.getD j false && (st.rightMatch.getD j none == some i)
      let newReachL := (List.range inp.numJobs).map fun i ↦
        rs.reachLeft.getD i false ||
          ((List.range inp.numMachines).find? fun j ↦
            newReachR.getD j false && (st.rightMatch.getD j none == some i)).isSome
      ReachState.mk newReachL newParentL newReachR newParentR) _ _
  fun_prop

@[local fun_prop]
private theorem traceStep_poly :
    ComputableInPolyTime
      (fun p : ((MatchingInput × ReachState) × TraceState) ↦
        traceStep p.1.1.numJobs p.1.1.numMachines p.1.2 p.2)
      (encPair (encPair MatchingInput.enc ReachState.enc) TraceState.enc)
      TraceState.enc := by
  change ComputableInPolyTime
    (fun p : ((MatchingInput × ReachState) × TraceState) ↦
      let n := p.1.1.numJobs
      let m := p.1.1.numMachines
      let rs := p.1.2
      let ts := p.2
      ts.cursor.elim ts fun j ↦
        (rs.parentRight.getD j none).elim ts fun i ↦
          let nextC := rs.parentLeft.getD i none
          let mL' := (List.range n).map fun i' ↦
            if i' == i then some j else ts.matching.leftMatch.getD i' none
          let mR' := (List.range m).map fun j' ↦
            if j' == j then some i else ts.matching.rightMatch.getD j' none
          TraceState.mk nextC ⟨mL', mR'⟩) _ _
  fun_prop

private theorem encOption_encUnary_length_le {o : Option ℕ} {b : ℕ}
    (h : ∀ v, o = some v → v ≤ b) : (encOption encUnary o).length ≤ b + 1 := by
  cases o with
  | none =>
    simp [encOption_none]
  | some v =>
    have hv := h v rfl
    simp [encOption_some, encUnary_apply]
    omega

private theorem encReachState_length_le {n m : ℕ} {rs : ReachState}
    (hRL : rs.reachLeft.length ≤ n) (hPL : rs.parentLeft.length ≤ n)
    (hRR : rs.reachRight.length ≤ m) (hPR : rs.parentRight.length ≤ m)
    (hbPL : ∀ o ∈ rs.parentLeft, ∀ v, o = some v → v ≤ m)
    (hbPR : ∀ o ∈ rs.parentRight, ∀ v, o = some v → v ≤ n) :
    (ReachState.enc rs).length ≤
      2 * (n * 3) + 2 * (n * (2 * (m + 1) + 1)) +
        2 * (m * 3) + m * (2 * (n + 1) + 1) + 3 := by
  have h1 : (encList encBool rs.reachLeft).length ≤ n * 3 := by
    refine (length_encList_le encBool rs.reachLeft (b := 1) fun b _ ↦ by simp).trans ?_
    exact Nat.mul_le_mul_right 3 hRL
  have h2 : (encList (encOption encUnary) rs.parentLeft).length ≤ n * (2 * (m + 1) + 1) := by
    refine (length_encList_le (encOption encUnary) rs.parentLeft (b := m + 1)
      fun o ho ↦ encOption_encUnary_length_le (hbPL o ho)).trans ?_
    exact Nat.mul_le_mul_right _ hPL
  have h3 : (encList encBool rs.reachRight).length ≤ m * 3 := by
    refine (length_encList_le encBool rs.reachRight (b := 1) fun b _ ↦ by simp).trans ?_
    exact Nat.mul_le_mul_right 3 hRR
  have h4 : (encList (encOption encUnary) rs.parentRight).length ≤ m * (2 * (n + 1) + 1) := by
    refine (length_encList_le (encOption encUnary) rs.parentRight (b := n + 1)
      fun o ho ↦ encOption_encUnary_length_le (hbPR o ho)).trans ?_
    exact Nat.mul_le_mul_right _ hPR
  rw [ReachState.enc_apply]
  dsimp only [ReachState.encFields]
  rw [length_encPair, length_encPair, length_encPair]
  dsimp only
  omega

private theorem matchingInput_numJobs_le (inp : MatchingInput) :
    inp.numJobs ≤ (MatchingInput.enc inp).length := by
  simpa [encUnary_apply] using MatchingInput.enc_numJobs_length_le inp

private theorem matchingInput_numMachines_le (inp : MatchingInput) :
    inp.numMachines ≤ (MatchingInput.enc inp).length := by
  simpa [encUnary_apply] using MatchingInput.enc_numMachines_length_le inp

private theorem relaxLoop_poly :
    ComputableInPolyTime
      (fun p : (MatchingInput × BipartiteMatchState) × ℕ ↦
        (relaxRound p.1.1 p.1.2)^[p.1.1.numJobs]
          (initReach p.1.1.numJobs p.1.1.numMachines p.2))
      (encPair (encPair MatchingInput.enc BipartiteMatchState.enc) encUnary)
      ReachState.enc := by
  let inv : ((MatchingInput × BipartiteMatchState) × ℕ) → ℕ → ReachState → Prop :=
    fun p _ rs ↦
      rs.reachLeft.length = p.1.1.numJobs ∧
      rs.parentLeft.length = p.1.1.numJobs ∧
      rs.reachRight.length = p.1.1.numMachines ∧
      rs.parentRight.length = p.1.1.numMachines ∧
      (∀ o ∈ rs.parentLeft, ∀ v, o = some v → v ≤ p.1.1.numMachines) ∧
      (∀ o ∈ rs.parentRight, ∀ v, o = some v → v ≤ p.1.1.numJobs)
  let sz : ((MatchingInput × BipartiteMatchState) × ℕ) → ℕ := fun p ↦
    2 * (p.1.1.numJobs * 3) + 2 * (p.1.1.numJobs * (2 * (p.1.1.numMachines + 1) + 1)) +
      2 * (p.1.1.numMachines * 3) + p.1.1.numMachines * (2 * (p.1.1.numJobs + 1) + 1) + 3
  refine (iterateWith_spec (par := fun p : (MatchingInput × BipartiteMatchState) × ℕ ↦ p.1)
    (count := fun p ↦ p.1.1.numJobs)
    (init := fun p ↦ initReach p.1.1.numJobs p.1.1.numMachines p.2)
    (step := fun q rs ↦ relaxRound q.1 q.2 rs)
    (by fun_prop) (by fun_prop) (by fun_prop) relaxRound_poly
    inv ?_ ?_ (size := sz) ?_ ?_).1
  · intro p
    exact initReach_bounds p.1.1.numJobs p.1.1.numMachines p.2
  · intro p _ rs _ h
    exact relaxRound_bounds p.1.1 p.1.2 h.2.2.2.2.1 h.2.2.2.2.2
  · growth_poly
  · intro p _ rs _ h
    exact encReachState_length_le h.1.le h.2.1.le h.2.2.1.le h.2.2.2.1.le
      h.2.2.2.2.1 h.2.2.2.2.2

private theorem traceLoop_poly :
    ComputableInPolyTime
      (fun q : ((MatchingInput × BipartiteMatchState) × ReachState) × ℕ ↦
        (traceStep q.1.1.1.numJobs q.1.1.1.numMachines q.1.2)^[q.1.1.1.numJobs]
          ⟨some q.2, q.1.1.2⟩)
      (encPair (encPair (encPair MatchingInput.enc BipartiteMatchState.enc) ReachState.enc)
        encUnary)
      TraceState.enc := by
  let encQ :=
    encPair (encPair (encPair MatchingInput.enc BipartiteMatchState.enc) ReachState.enc) encUnary
  let inv : (((MatchingInput × BipartiteMatchState) × ReachState) × ℕ) → ℕ → TraceState → Prop :=
    fun q _ ts ↦
      let L := (encQ q).length + 1
      (encOption encUnary ts.cursor).length ≤ L ∧
      ts.matching.leftMatch.length ≤ L ∧
      ts.matching.rightMatch.length ≤ L ∧
      (∀ o ∈ ts.matching.leftMatch, (encOption encUnary o).length ≤ L) ∧
      (∀ o ∈ ts.matching.rightMatch, (encOption encUnary o).length ≤ L)
  let sz : (((MatchingInput × BipartiteMatchState) × ReachState) × ℕ) → ℕ :=
    fun q ↦
      2 * ((encQ q).length + 1) +
        2 * (((encQ q).length + 1) * (2 * ((encQ q).length + 1) + 1)) +
        ((encQ q).length + 1) * (2 * ((encQ q).length + 1) + 1) + 3
  refine (iterateWith_spec
    (encIn := encQ) (encPar := encPair MatchingInput.enc ReachState.enc)
    (par := fun q : ((MatchingInput × BipartiteMatchState) × ReachState) × ℕ ↦ (q.1.1.1, q.1.2))
    (count := fun q ↦ q.1.1.1.numJobs)
    (init := fun q ↦ ⟨some q.2, q.1.1.2⟩)
    (step := fun par ts ↦ traceStep par.1.numJobs par.1.numMachines par.2 ts)
    (by fun_prop) (by fun_prop) (by fun_prop) traceStep_poly
    inv ?_ ?_ (size := sz) ?_ ?_).1
  · intro q
    have hst : (BipartiteMatchState.enc q.1.1.2).length ≤ (encQ q).length := by
      have h1 := length_le_encPair_left
        (encPair (encPair MatchingInput.enc BipartiteMatchState.enc) ReachState.enc) encUnary q
      have h2 := length_le_encPair_left
        (encPair MatchingInput.enc BipartiteMatchState.enc) ReachState.enc q.1
      have h3 := length_le_encPair_right MatchingInput.enc BipartiteMatchState.enc q.1.1
      exact h3.trans (h2.trans h1)
    have hmL : (encList (encOption encUnary) q.1.1.2.leftMatch).length ≤
        (BipartiteMatchState.enc q.1.1.2).length :=
      BipartiteMatchState.enc_leftMatch_length_le q.1.1.2
    have hmR : (encList (encOption encUnary) q.1.1.2.rightMatch).length ≤
        (BipartiteMatchState.enc q.1.1.2).length :=
      BipartiteMatchState.enc_rightMatch_length_le q.1.1.2
    have hj : (encOption encUnary (some q.2)).length ≤ (encQ q).length + 1 := by
      have h1 := length_le_encPair_right
        (encPair (encPair MatchingInput.enc BipartiteMatchState.enc) ReachState.enc) encUnary q
      simp only [encOption_some, List.length_cons]
      exact Nat.add_le_add_right h1 1
    refine ⟨hj, ?_, ?_, ?_, ?_⟩
    · exact (SizedListEncoding.length_le (encA := encOption encUnary) _).trans
        (hmL.trans (hst.trans (Nat.le_succ _)))
    · exact (SizedListEncoding.length_le (encA := encOption encUnary) _).trans
        (hmR.trans (hst.trans (Nat.le_succ _)))
    · intro o ho
      exact (SizedListEncoding.length_elem_le (encA := encOption encUnary) _ o ho).trans
        (hmL.trans (hst.trans (Nat.le_succ _)))
    · intro o ho
      exact (SizedListEncoding.length_elem_le (encA := encOption encUnary) _ o ho).trans
        (hmR.trans (hst.trans (Nat.le_succ _)))
  · intro q _ ts _ h
    have hrs : (ReachState.enc q.1.2).length ≤ (encQ q).length := by
      have h1 := length_le_encPair_left
        (encPair (encPair MatchingInput.enc BipartiteMatchState.enc) ReachState.enc) encUnary q
      have h2 := length_le_encPair_right
        (encPair MatchingInput.enc BipartiteMatchState.enc) ReachState.enc q.1
      exact h2.trans h1
    have hpL := ReachState.enc_parentLeft_length_le q.1.2
    have hpR := ReachState.enc_parentRight_length_le q.1.2
    have hmi : (MatchingInput.enc q.1.1.1).length ≤ (encQ q).length := by
      have h1 := length_le_encPair_left
        (encPair (encPair MatchingInput.enc BipartiteMatchState.enc) ReachState.enc) encUnary q
      have h2 := length_le_encPair_left
        (encPair MatchingInput.enc BipartiteMatchState.enc) ReachState.enc q.1
      have h3 := length_le_encPair_left MatchingInput.enc BipartiteMatchState.enc q.1.1
      exact h3.trans (h2.trans h1)
    obtain ⟨hcur', hL', hR', hbL', hbR'⟩ := traceStep_preserves
      (n := q.1.1.1.numJobs) (m := q.1.1.1.numMachines) (rs := q.1.2) (ts := ts)
      (P_L := fun o ↦ (encOption encUnary o).length ≤ (encQ q).length + 1)
      (P_R := fun o ↦ (encOption encUnary o).length ≤ (encQ q).length + 1)
      (by simp [encOption_none]) (by simp [encOption_none])
      (fun o ho ↦ (SizedListEncoding.length_elem_le (encA := encOption encUnary) _ o ho).trans
        (hpL.trans (hrs.trans (Nat.le_succ _))))
      (fun o ho ↦ (SizedListEncoding.length_elem_le (encA := encOption encUnary) _ o ho).trans
        (hpR.trans (hrs.trans (Nat.le_succ _))))
      h.1 h.2.2.2.1 h.2.2.2.2
    exact ⟨hcur',
      hL'.elim (·.le.trans h.2.1)
        (·.le.trans ((matchingInput_numJobs_le q.1.1.1).trans (hmi.trans (Nat.le_succ _)))),
      hR'.elim (·.le.trans h.2.2.1)
        (·.le.trans ((matchingInput_numMachines_le q.1.1.1).trans (hmi.trans (Nat.le_succ _)))),
      hbL', hbR'⟩
  · have hL : PolyBounded (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length + 1) :=
      PolyBounded.self.add (.const 1)
    have hW : PolyBounded (fun q ↦ (encQ q).length) (fun q ↦ 2 * ((encQ q).length + 1) + 1) :=
      ((PolyBounded.const 2).mul hL).add (.const 1)
    have hProd : PolyBounded (fun q ↦ (encQ q).length)
        (fun q ↦ ((encQ q).length + 1) * (2 * ((encQ q).length + 1) + 1)) :=
      hL.mul hW
    exact (((((PolyBounded.const 2).mul hL).add ((PolyBounded.const 2).mul hProd)).add hProd).add
      (.const 3))
  · intro q _ ts _ h
    rw [TraceState.enc_apply]
    dsimp only [TraceState.encFields]
    rw [length_encPair, BipartiteMatchState.enc_apply]
    dsimp only [BipartiteMatchState.encFields]
    rw [length_encPair]
    have h1 := length_encList_le (encOption encUnary) ts.matching.leftMatch h.2.2.2.1
    have h2 := length_encList_le (encOption encUnary) ts.matching.rightMatch h.2.2.2.2
    have hL1 := Nat.mul_le_mul_right (2 * ((encQ q).length + 1) + 1) h.2.1
    have hL2 := Nat.mul_le_mul_right (2 * ((encQ q).length + 1) + 1) h.2.2.1
    dsimp only [sz]
    omega

@[local fun_prop]
private theorem optionIsNone {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {value : α → Option β} (hvalue : ComputableInPolyTime value encA (encOption encB)) :
    ComputableInPolyTime (fun a ↦ (value a).isNone) encA encBool := by
  convert bool_not.comp (optionIsSome hvalue) using 1
  funext a
  cases h : value a <;> simp [h]

@[local fun_prop]
private theorem augStep_poly :
    ComputableInPolyTime
      (fun p : (MatchingInput × BipartiteMatchState) × ℕ ↦ augStep p.1.1 p.1.2 p.2)
      (encPair (encPair MatchingInput.enc BipartiteMatchState.enc) encUnary)
      BipartiteMatchState.enc := by
  let encP := encPair (encPair MatchingInput.enc BipartiteMatchState.enc) encUnary
  have hinp : ComputableInPolyTime (fun p : (MatchingInput × BipartiteMatchState) × ℕ ↦ p.1.1)
      encP MatchingInput.enc := by fun_prop
  have hst : ComputableInPolyTime (fun p : (MatchingInput × BipartiteMatchState) × ℕ ↦ p.1.2)
      encP BipartiteMatchState.enc := by fun_prop
  have hi0 : ComputableInPolyTime (fun p : (MatchingInput × BipartiteMatchState) × ℕ ↦ p.2)
      encP encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun p : (MatchingInput × BipartiteMatchState) × ℕ ↦
        !decide (2 ≤ degG p.1.1.numMachines p.1.1.adj p.2) ||
          (p.1.2.leftMatch.getD p.2 none).isSome)
      encP encBool := by fun_prop
  have hrs : ComputableInPolyTime
      (fun p : (MatchingInput × BipartiteMatchState) × ℕ ↦
        (relaxRound p.1.1 p.1.2)^[p.1.1.numJobs]
          (initReach p.1.1.numJobs p.1.1.numMachines p.2))
      encP ReachState.enc := relaxLoop_poly
  have hjOpt : ComputableInPolyTime
      (fun p : (MatchingInput × BipartiteMatchState) × ℕ ↦
        (List.range p.1.1.numMachines).find? fun j ↦
          ((relaxRound p.1.1 p.1.2)^[p.1.1.numJobs]
            (initReach p.1.1.numJobs p.1.1.numMachines p.2)).reachRight.getD j false &&
            (p.1.2.rightMatch.getD j none).isNone)
      encP (encOption encUnary) := by
    refine findWithInput (range.comp (by fun_prop)) ?_
    have hrs' : ComputableInPolyTime
        (fun q : ((MatchingInput × BipartiteMatchState) × ℕ) × ℕ ↦
          (relaxRound q.1.1.1 q.1.1.2)^[q.1.1.1.numJobs]
            (initReach q.1.1.1.numJobs q.1.1.1.numMachines q.1.2))
        (encPair encP encUnary) ReachState.enc := hrs.comp (fst encP encUnary)
    fun_prop
  have hbody : ComputableInPolyTime
      (fun q : ((MatchingInput × BipartiteMatchState) × ℕ) × ℕ ↦
        ((traceStep q.1.1.1.numJobs q.1.1.1.numMachines
            ((relaxRound q.1.1.1 q.1.1.2)^[q.1.1.1.numJobs]
              (initReach q.1.1.1.numJobs q.1.1.1.numMachines q.1.2)))^[q.1.1.1.numJobs]
          ⟨some q.2, q.1.1.2⟩).matching)
      (encPair encP encUnary) BipartiteMatchState.enc := by
    have htr : ComputableInPolyTime
        (fun q : ((MatchingInput × BipartiteMatchState) × ℕ) × ℕ ↦
          (traceStep q.1.1.1.numJobs q.1.1.1.numMachines
              ((relaxRound q.1.1.1 q.1.1.2)^[q.1.1.1.numJobs]
                (initReach q.1.1.1.numJobs q.1.1.1.numMachines q.1.2)))^[q.1.1.1.numJobs]
            ⟨some q.2, q.1.1.2⟩)
        (encPair encP encUnary) TraceState.enc :=
      traceLoop_poly.comp
        ((((hinp.comp (fst encP encUnary)).prod (hst.comp (fst encP encUnary))).prod
          (hrs.comp (fst encP encUnary))).prod (snd encP encUnary))
    fun_prop
  exact ite' hcond hst (optionElimWithInput hjOpt hst hbody)

private def MatchSizeInv (inp : MatchingInput) (st : BipartiteMatchState) : Prop :=
  st.leftMatch.length = inp.numJobs ∧
  st.rightMatch.length = inp.numMachines ∧
  (∀ o ∈ st.leftMatch, ∀ v, o = some v → v ≤ inp.numMachines) ∧
  (∀ o ∈ st.rightMatch, ∀ v, o = some v → v ≤ inp.numJobs)

@[local fun_prop]
private theorem phase2MatchState_poly :
    ComputableInPolyTime phase2MatchState MatchingInput.enc BipartiteMatchState.enc := by
  let inv : MatchingInput → List ℕ → BipartiteMatchState → Prop :=
    fun inp _ st ↦ MatchSizeInv inp st
  let sz : MatchingInput → ℕ := fun inp ↦
    2 * (inp.numJobs * (2 * (inp.numMachines + 1) + 1)) + 1 +
      inp.numMachines * (2 * (inp.numJobs + 1) + 1)
  have hfold := foldlWith_spec (par := id)
    (list := fun inp : MatchingInput ↦ List.range inp.numJobs)
    (init := fun inp : MatchingInput ↦ initMatch inp.numJobs inp.numMachines)
    (step := fun inp st i₀ ↦ augStep inp st i₀)
    id' (by fun_prop) (by fun_prop) augStep_poly
    inv ?_ ?_ (size := sz) ?_ ?_
  · exact hfold.1
  · intro inp
    exact initMatch_bounds inp.numJobs inp.numMachines
  · intro inp _ st i₀ _ h
    exact augStep_bounds inp i₀ h.1 h.2.1 h.2.2.1 h.2.2.2
  · growth_poly
  · intro inp _ st _ h
    rw [BipartiteMatchState.enc_apply]
    dsimp only [BipartiteMatchState.encFields]
    rw [length_encPair]
    have h1 : (encList (encOption encUnary) st.leftMatch).length ≤
        st.leftMatch.length * (2 * (inp.numMachines + 1) + 1) :=
      length_encList_le (encOption encUnary) st.leftMatch fun o ho ↦
        encOption_encUnary_length_le (h.2.2.1 o ho)
    have h2 : (encList (encOption encUnary) st.rightMatch).length ≤
        st.rightMatch.length * (2 * (inp.numJobs + 1) + 1) :=
      length_encList_le (encOption encUnary) st.rightMatch fun o ho ↦
        encOption_encUnary_length_le (h.2.2.2 o ho)
    rw [h.1] at h1
    rw [h.2.1] at h2
    dsimp only [sz]
    omega

/-- **Polynomial-time computability of Phase 2**:
`phase2Assign` is computable in deterministic polynomial time on a multi-tape Turing machine. -/
@[fun_prop]
theorem phase2Assign_computableInPolyTime :
    ComputableInPolyTime phase2Assign MatchingInput.enc (encList encUnary) := by
  change ComputableInPolyTime
    (fun inp : MatchingInput ↦
      let st := phase2MatchState inp
      (List.range inp.numJobs).map fun i ↦
        if degG inp.numMachines inp.adj i == 1 then
          ((List.range inp.numMachines).find? fun j ↦ adjAt inp.adj i j).getD 0
        else
          (st.leftMatch.getD i none).getD 0)
    MatchingInput.enc (encList encUnary)
  fun_prop

end Phase2PolyTime

end PaperLib.Optimization.UnrelatedMachineRounding
