/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Bipartite Alternating-Path Matching on Sparse Supports (Phase 2)

This module formalizes the algorithm and correctness proof for Phase 2 of the
Lenstra–Shmoys–Tardos (1990) LP rounding algorithm: given unary dimensions `n, m` and a Boolean
adjacency matrix `G` satisfying `deg_G(i) ≥ 1` for all `i < n` and Hall's condition on jobs of
degree at least `2`, degree-`1` jobs are assigned directly to their unique neighbor while jobs of
degree at least `2` are matched injectively via `n` rounds of layered alternating-path
augmentation under standard Lean axioms. The deterministic multi-tape polynomial-time certificate is
proved in `PaperLib.Optimization.Combinatorial.UnrelatedMachineRounding.PhaseTwoComplexity`.

## Main definitions

- `PaperLib.Optimization.UnrelatedMachineRounding.MatchingInput`: bipartite adjacency input
  `(numJobs, numMachines, adj)`.
- `PaperLib.Optimization.UnrelatedMachineRounding.BipartiteMatchState`: partial matching arrays
  `(leftMatch, rightMatch)`.
- `PaperLib.Optimization.UnrelatedMachineRounding.ReachState`: BFS reachability and parent arrays.
- `PaperLib.Optimization.UnrelatedMachineRounding.TraceState`: alternating-path trace state.
- `PaperLib.Optimization.UnrelatedMachineRounding.phase2MatchState`: iterative augmenting-path
  matching over `i₀ = 0, ..., n - 1`.
- `PaperLib.Optimization.UnrelatedMachineRounding.phase2Assign`: final integral machine
  assignment `List ℕ` of length `n`.

## Main results

- `PaperLib.Optimization.UnrelatedMachineRounding.augStep_spec`: single-pass preservation of the
  symmetric partial-matching invariant and coverage of job `i₀` of degree at least `2`.
- `PaperLib.Optimization.UnrelatedMachineRounding.phase2MatchState_prefix_spec`: per-prefix
  partial-matching invariant and coverage of all jobs `i < k` of degree at least `2`.
- `PaperLib.Optimization.UnrelatedMachineRounding.phase2Assign_spec`: full correctness of Phase 2
  (symmetric partial-matching invariant, coverage of all degree-`≥ 2` jobs, valid machine indices,
  support edges, and injectivity on jobs of degree at least `2`).

## References

- J. K. Lenstra, D. B. Shmoys, and É. Tardos, *Approximation algorithms for scheduling unrelated
  parallel machines*, Mathematical Programming **46** (1990), 259–271,
  `doi:10.1007/BF01585745`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Springer, 2012,
  `doi:10.1007/3-540-29297-7`.
-/

public section

namespace PaperLib.Optimization.UnrelatedMachineRounding

open Turing.MultiTapeTM

section Phase2Definitions

/-- Input for Phase 2 bipartite matching: unary job and machine counts and a row-major Boolean
adjacency table `adj`. -/
@[ext]
structure MatchingInput where
  /-- Number of jobs `n`. -/
  numJobs : ℕ
  /-- Number of machines `m`. -/
  numMachines : ℕ
  /-- Row-major `n × m` Boolean adjacency matrix. -/
  adj : List (List Bool)
  deriving Repr, DecidableEq

namespace MatchingInput

/-- Binary multi-tape encoding of `MatchingInput` with unary dimensions and framed Boolean rows. -/
enc_structure enc : MatchingInput where
  numJobs : encUnary,
  numMachines : encUnary,
  adj : (encList (encList encBool))

end MatchingInput

/-- Total Boolean lookup `(i, j)` in a row-major adjacency table `G`, defaulting to `false`. -/
@[expose]
def adjAt (G : List (List Bool)) (i j : ℕ) : Bool :=
  (G.getD i []).getD j false

/-- Support degree `|{j < m | G_{ij} = true}|` of job `i`. -/
@[expose]
def degG (m : ℕ) (G : List (List Bool)) (i : ℕ) : ℕ :=
  ((List.range m).filter fun j ↦ adjAt G i j).length

/-- Partial bipartite matching represented by optional partner arrays on left and right. -/
@[ext]
structure BipartiteMatchState where
  /-- Assigned machine `some j` for each job `i < n`, or `none`. -/
  leftMatch : List (Option ℕ)
  /-- Assigned job `some i` for each machine `j < m`, or `none`. -/
  rightMatch : List (Option ℕ)
  deriving Repr, DecidableEq

namespace BipartiteMatchState

/-- Binary multi-tape encoding of `BipartiteMatchState`. -/
enc_structure enc : BipartiteMatchState where
  leftMatch : (encList (encOption encUnary)),
  rightMatch : (encList (encOption encUnary))

end BipartiteMatchState

/-- BFS reachability flags and parent pointers for alternating-path search. -/
@[ext]
structure ReachState where
  /-- Left-side reachability flags `R_L`. -/
  reachLeft : List Bool
  /-- Left-side parent machine pointers `P_L`. -/
  parentLeft : List (Option ℕ)
  /-- Right-side reachability flags `R_R`. -/
  reachRight : List Bool
  /-- Right-side parent job pointers `P_R`. -/
  parentRight : List (Option ℕ)
  deriving Repr, DecidableEq

namespace ReachState

/-- Binary multi-tape encoding of `ReachState`. -/
enc_structure enc : ReachState where
  reachLeft : (encList encBool),
  parentLeft : (encList (encOption encUnary)),
  reachRight : (encList encBool),
  parentRight : (encList (encOption encUnary))

end ReachState

/-- State of backward alternating-path augmentation trace. -/
@[ext]
structure TraceState where
  /-- Current right-side machine cursor `c`. -/
  cursor : Option ℕ
  /-- Current partial matching `(M_L, M_R)`. -/
  matching : BipartiteMatchState
  deriving Repr, DecidableEq

namespace TraceState

/-- Binary multi-tape encoding of `TraceState`. -/
enc_structure enc : TraceState where
  cursor : (encOption encUnary),
  matching : BipartiteMatchState.enc

end TraceState

/-- Initial empty partial matching on `n` jobs and `m` machines. -/
@[expose]
def initMatch (n m : ℕ) : BipartiteMatchState :=
  ⟨List.replicate n none, List.replicate m none⟩

/-- Initial reachability state rooted at job `i₀`. -/
@[expose]
def initReach (n m i₀ : ℕ) : ReachState :=
  ⟨(List.range n).map fun i ↦ decide (i = i₀),
   List.replicate n none,
   List.replicate m false,
   List.replicate m none⟩

/-- One alternating-path BFS relaxation round: expand left-to-right along `G` edges, then
right-to-left along current matching edges in `st.rightMatch`. -/
@[expose]
def relaxRound (inp : MatchingInput) (st : BipartiteMatchState) (rs : ReachState) : ReachState :=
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
  ⟨newReachL, newParentL, newReachR, newParentR⟩

/-- One step of backward alternating-path trace from `ts.cursor`. -/
@[expose]
def traceStep (n m : ℕ) (rs : ReachState) (ts : TraceState) : TraceState :=
  ts.cursor.elim ts fun j ↦
    (rs.parentRight.getD j none).elim ts fun i ↦
      let nextC := rs.parentLeft.getD i none
      let mL' := (List.range n).map fun i' ↦
        if i' == i then some j else ts.matching.leftMatch.getD i' none
      let mR' := (List.range m).map fun j' ↦
        if j' == j then some i else ts.matching.rightMatch.getD j' none
      ⟨nextC, ⟨mL', mR'⟩⟩

/-- Single augmentation pass for job `i₀`: if `i₀` has degree at least `2` and is unmatched, run
`n` relaxation rounds, locate the least reachable unmatched machine `j*`, and augment along its
parent chain in `n` trace steps. -/
@[expose]
def augStep (inp : MatchingInput) (st : BipartiteMatchState) (i₀ : ℕ) : BipartiteMatchState :=
  if !(decide (2 ≤ degG inp.numMachines inp.adj i₀)) || (st.leftMatch.getD i₀ none).isSome then st
  else
    let rs := (relaxRound inp st)^[inp.numJobs] (initReach inp.numJobs inp.numMachines i₀)
    let jOpt := (List.range inp.numMachines).find? fun j ↦
      rs.reachRight.getD j false && (st.rightMatch.getD j none).isNone
    jOpt.elim st fun jStar ↦
      ((traceStep inp.numJobs inp.numMachines rs)^[inp.numJobs] ⟨some jStar, st⟩).matching

/-- Full Phase 2 matching over all jobs `0, ..., numJobs - 1`. -/
@[expose]
def phase2MatchState (inp : MatchingInput) : BipartiteMatchState :=
  (List.range inp.numJobs).foldl (augStep inp) (initMatch inp.numJobs inp.numMachines)

/-- Output assignment list of length `inp.numJobs`: degree-`1` jobs take their unique positive
neighbor, while jobs of degree at least `2` take their matched machine from `phase2MatchState`. -/
@[expose]
def phase2Assign (inp : MatchingInput) : List ℕ :=
  let st := phase2MatchState inp
  (List.range inp.numJobs).map fun i ↦
    if degG inp.numMachines inp.adj i == 1 then
      ((List.range inp.numMachines).find? fun j ↦ adjAt inp.adj i j).getD 0
    else
      (st.leftMatch.getD i none).getD 0

end Phase2Definitions

section Phase2SizeHelpers

/-- Degree of job `i` expressed as the cardinality of its filtered `Finset.range m` neighborhood. -/
theorem degG_eq_card_filter (m : ℕ) (G : List (List Bool)) (i : ℕ) :
    degG m G i = ((Finset.range m).filter fun j ↦ adjAt G i j).card := by
  dsimp only [degG]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext j
  simp

/-- Length and entry bounds for the initial empty matching `initMatch n m`. -/
theorem initMatch_bounds (n m : ℕ) :
    let st := initMatch n m
    st.leftMatch.length = n ∧
    st.rightMatch.length = m ∧
    (∀ o ∈ st.leftMatch, ∀ v, o = some v → v ≤ m) ∧
    (∀ o ∈ st.rightMatch, ∀ v, o = some v → v ≤ n) := by
  refine ⟨List.length_replicate, List.length_replicate, fun o ho v hv ↦ ?_, fun o ho v hv ↦ ?_⟩
  · simp only [initMatch, List.mem_replicate] at ho; rw [ho.2] at hv; cases hv
  · simp only [initMatch, List.mem_replicate] at ho; rw [ho.2] at hv; cases hv

/-- Length and parent-entry bounds for the initial BFS reachability state `initReach n m i₀`. -/
theorem initReach_bounds (n m i₀ : ℕ) :
    let rs := initReach n m i₀
    rs.reachLeft.length = n ∧
    rs.parentLeft.length = n ∧
    rs.reachRight.length = m ∧
    rs.parentRight.length = m ∧
    (∀ o ∈ rs.parentLeft, ∀ v, o = some v → v ≤ m) ∧
    (∀ o ∈ rs.parentRight, ∀ v, o = some v → v ≤ n) := by
  refine ⟨by simp [initReach], by simp [initReach], by simp [initReach], by simp [initReach],
    fun o ho v hv ↦ ?_, fun o ho v hv ↦ ?_⟩
  · simp only [initReach, List.mem_replicate] at ho; rw [ho.2] at hv; cases hv
  · simp only [initReach, List.mem_replicate] at ho; rw [ho.2] at hv; cases hv

/-- Length and parent-entry bounds preserved by one BFS relaxation round `relaxRound inp st rs`. -/
theorem relaxRound_bounds (inp : MatchingInput) (st : BipartiteMatchState) {rs : ReachState}
    (hbL : ∀ o ∈ rs.parentLeft, ∀ v, o = some v → v ≤ inp.numMachines)
    (hbR : ∀ o ∈ rs.parentRight, ∀ v, o = some v → v ≤ inp.numJobs) :
    let rs' := relaxRound inp st rs
    rs'.reachLeft.length = inp.numJobs ∧
    rs'.parentLeft.length = inp.numJobs ∧
    rs'.reachRight.length = inp.numMachines ∧
    rs'.parentRight.length = inp.numMachines ∧
    (∀ o ∈ rs'.parentLeft, ∀ v, o = some v → v ≤ inp.numMachines) ∧
    (∀ o ∈ rs'.parentRight, ∀ v, o = some v → v ≤ inp.numJobs) := by
  refine ⟨by simp [relaxRound], by simp [relaxRound], by simp [relaxRound], by simp [relaxRound],
    fun o ho v hv ↦ ?_, fun o ho v hv ↦ ?_⟩
  · simp only [relaxRound, List.mem_map, List.mem_range] at ho
    obtain ⟨i, _, rfl⟩ := ho
    split_ifs at hv
    · by_cases hilt : i < rs.parentLeft.length
      · rw [List.getD_eq_getElem _ _ hilt] at hv
        exact hbL _ (List.getElem_mem hilt) v hv
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hilt)] at hv; cases hv
    · have hmem := List.mem_of_find?_eq_some hv
      simp only [List.mem_range] at hmem; omega
  · simp only [relaxRound, List.mem_map, List.mem_range] at ho
    obtain ⟨j, _, rfl⟩ := ho
    split_ifs at hv
    · by_cases hjlt : j < rs.parentRight.length
      · rw [List.getD_eq_getElem _ _ hjlt] at hv
        exact hbR _ (List.getElem_mem hjlt) v hv
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hjlt)] at hv; cases hv
    · have hmem := List.mem_of_find?_eq_some hv
      simp only [List.mem_range] at hmem; omega

/-- Predicate and length preservation under one backward trace step `traceStep n m rs ts`. -/
theorem traceStep_preserves {n m : ℕ} {rs : ReachState} {ts : TraceState}
    {P_L P_R : Option ℕ → Prop} (hnoneL : P_L none) (hnoneR : P_R none)
    (hpL : ∀ o ∈ rs.parentLeft, P_L o) (hpR : ∀ o ∈ rs.parentRight, P_R o)
    (hcur : P_L ts.cursor)
    (hL : ∀ o ∈ ts.matching.leftMatch, P_L o) (hR : ∀ o ∈ ts.matching.rightMatch, P_R o) :
    let ts' := traceStep n m rs ts
    P_L ts'.cursor ∧
    (ts'.matching.leftMatch.length = ts.matching.leftMatch.length ∨
      ts'.matching.leftMatch.length = n) ∧
    (ts'.matching.rightMatch.length = ts.matching.rightMatch.length ∨
      ts'.matching.rightMatch.length = m) ∧
    (∀ o ∈ ts'.matching.leftMatch, P_L o) ∧
    (∀ o ∈ ts'.matching.rightMatch, P_R o) := by
  cases hcur_eq : ts.cursor with
  | none =>
    have hc : traceStep n m rs ts = ts := by dsimp only [traceStep]; rw [hcur_eq]; rfl
    rw [hc]; exact ⟨hcur, Or.inl rfl, Or.inl rfl, hL, hR⟩
  | some j =>
    cases hpr : rs.parentRight.getD j none with
    | none =>
      have hc : traceStep n m rs ts = ts := by
        dsimp only [traceStep]; rw [hcur_eq]; dsimp only [Option.elim_some]; rw [hpr]; rfl
      rw [hc]; exact ⟨hcur, Or.inl rfl, Or.inl rfl, hL, hR⟩
    | some i =>
      have hstep_eq : traceStep n m rs ts =
          ⟨rs.parentLeft.getD i none,
           ⟨(List.range n).map (fun i' ↦
              if i' == i then some j else ts.matching.leftMatch.getD i' none),
            (List.range m).map (fun j' ↦
              if j' == j then some i else ts.matching.rightMatch.getD j' none)⟩⟩ := by
        dsimp only [traceStep]; rw [hcur_eq]; dsimp only [Option.elim_some]; rw [hpr]; rfl
      dsimp only; rw [hstep_eq]
      refine ⟨?_, Or.inr (by simp), Or.inr (by simp), fun o ho ↦ ?_, fun o ho ↦ ?_⟩
      · by_cases hilt : i < rs.parentLeft.length
        · rw [List.getD_eq_getElem _ _ hilt]; exact hpL _ (List.getElem_mem hilt)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hilt)]; exact hnoneL
      · simp only [List.mem_map, List.mem_range] at ho
        obtain ⟨i', _, rfl⟩ := ho
        split_ifs
        · simpa [hcur_eq] using hcur
        · by_cases hilt : i' < ts.matching.leftMatch.length
          · rw [List.getD_eq_getElem _ _ hilt]; exact hL _ (List.getElem_mem hilt)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hilt)]; exact hnoneL
      · simp only [List.mem_map, List.mem_range] at ho
        obtain ⟨j', _, rfl⟩ := ho
        split_ifs
        · have hjlt : j < rs.parentRight.length := by
            by_contra hge
            rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hpr; cases hpr
          have hmem : some i ∈ rs.parentRight := by
            rw [← hpr, List.getD_eq_getElem _ _ hjlt]; exact List.getElem_mem hjlt
          exact hpR _ hmem
        · by_cases hjlt : j' < ts.matching.rightMatch.length
          · rw [List.getD_eq_getElem _ _ hjlt]; exact hR _ (List.getElem_mem hjlt)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hjlt)]; exact hnoneR

/-- Length and entry bounds preserved by a single augmentation pass `augStep inp st i₀`. -/
theorem augStep_bounds (inp : MatchingInput) {st : BipartiteMatchState} (i₀ : ℕ)
    (hL : st.leftMatch.length = inp.numJobs) (hR : st.rightMatch.length = inp.numMachines)
    (hbL : ∀ o ∈ st.leftMatch, ∀ v, o = some v → v ≤ inp.numMachines)
    (hbR : ∀ o ∈ st.rightMatch, ∀ v, o = some v → v ≤ inp.numJobs) :
    let st' := augStep inp st i₀
    st'.leftMatch.length = inp.numJobs ∧
    st'.rightMatch.length = inp.numMachines ∧
    (∀ o ∈ st'.leftMatch, ∀ v, o = some v → v ≤ inp.numMachines) ∧
    (∀ o ∈ st'.rightMatch, ∀ v, o = some v → v ≤ inp.numJobs) := by
  dsimp only [augStep]
  split_ifs
  · exact ⟨hL, hR, hbL, hbR⟩
  · set rs := (relaxRound inp st)^[inp.numJobs] (initReach inp.numJobs inp.numMachines i₀)
    have hrs : (∀ o ∈ rs.parentLeft, ∀ v, o = some v → v ≤ inp.numMachines) ∧
        (∀ o ∈ rs.parentRight, ∀ v, o = some v → v ≤ inp.numJobs) := by
      have hloop : ∀ t : ℕ,
          let rs_t := (relaxRound inp st)^[t] (initReach inp.numJobs inp.numMachines i₀)
          (∀ o ∈ rs_t.parentLeft, ∀ v, o = some v → v ≤ inp.numMachines) ∧
          (∀ o ∈ rs_t.parentRight, ∀ v, o = some v → v ≤ inp.numJobs) := fun t ↦ by
        induction t with
        | zero =>
          have h0 := initReach_bounds inp.numJobs inp.numMachines i₀
          exact ⟨h0.2.2.2.2.1, h0.2.2.2.2.2⟩
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          have h1 := relaxRound_bounds inp st ih.1 ih.2
          exact ⟨h1.2.2.2.2.1, h1.2.2.2.2.2⟩
      exact hloop inp.numJobs
    cases hjOpt : (List.range inp.numMachines).find? fun j ↦
        rs.reachRight.getD j false && (st.rightMatch.getD j none).isNone with
    | none => exact ⟨hL, hR, hbL, hbR⟩
    | some jStar =>
      have hjStar_lt : jStar < inp.numMachines := by
        simpa using List.mem_of_find?_eq_some hjOpt
      have htrace : ∀ t : ℕ,
          let ts := (traceStep inp.numJobs inp.numMachines rs)^[t] ⟨some jStar, st⟩
          (∀ v, ts.cursor = some v → v ≤ inp.numMachines) ∧
          ts.matching.leftMatch.length = inp.numJobs ∧
          ts.matching.rightMatch.length = inp.numMachines ∧
          (∀ o ∈ ts.matching.leftMatch, ∀ v, o = some v → v ≤ inp.numMachines) ∧
          (∀ o ∈ ts.matching.rightMatch, ∀ v, o = some v → v ≤ inp.numJobs) := fun t ↦ by
        induction t with
        | zero =>
          exact ⟨fun v hv ↦ by cases hv; exact hjStar_lt.le, hL, hR, hbL, hbR⟩
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          obtain ⟨hcur', hL', hR', hbL', hbR'⟩ := traceStep_preserves
            (P_L := fun o ↦ ∀ v, o = some v → v ≤ inp.numMachines)
            (P_R := fun o ↦ ∀ v, o = some v → v ≤ inp.numJobs)
            (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
            hrs.1 hrs.2 ih.1 ih.2.2.2.1 ih.2.2.2.2
          exact ⟨hcur', hL'.elim (·.trans ih.2.1) id, hR'.elim (·.trans ih.2.2.1) id, hbL', hbR'⟩
      exact (htrace inp.numJobs).2

end Phase2SizeHelpers

section Phase2Combinatorics

private def MatchInv (n m : ℕ) (G : List (List Bool)) (st : BipartiteMatchState) : Prop :=
  st.leftMatch.length = n ∧
  st.rightMatch.length = m ∧
  (∀ i j, st.leftMatch.getD i none = some j →
    i < n ∧ j < m ∧ st.rightMatch.getD j none = some i ∧
    2 ≤ degG m G i ∧ adjAt G i j = true) ∧
  (∀ j i, st.rightMatch.getD j none = some i →
    i < n ∧ j < m ∧ st.leftMatch.getD i none = some j)

private theorem matchInv_init (n m : ℕ) (G : List (List Bool)) :
    MatchInv n m G (initMatch n m) := by
  refine ⟨List.length_replicate, List.length_replicate, fun i j h ↦ ?_, fun j i h ↦ ?_⟩
  · exfalso
    by_cases hi : i < n
    · simp [initMatch, List.getD_eq_getElem?_getD, hi] at h
    · simp [initMatch, List.getD_eq_getElem?_getD, hi] at h
  · exfalso
    by_cases hj : j < m
    · simp [initMatch, List.getD_eq_getElem?_getD, hj] at h
    · simp [initMatch, List.getD_eq_getElem?_getD, hj] at h

private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private structure ReachInv (n m i₀ : ℕ) (G : List (List Bool)) (st : BipartiteMatchState)
    (r : ℕ) (rs : ReachState) : Prop where
  lenRL : rs.reachLeft.length = n
  lenPL : rs.parentLeft.length = n
  lenRR : rs.reachRight.length = m
  lenPR : rs.parentRight.length = m
  rootR : rs.reachLeft.getD i₀ false = true
  rootP : rs.parentLeft.getD i₀ none = none
  degL : ∀ i < n, rs.reachLeft.getD i false = true → 2 ≤ degG m G i
  unreachL : ∀ i < n, rs.reachLeft.getD i false = false → rs.parentLeft.getD i none = none
  unreachR : ∀ j < m, rs.reachRight.getD j false = false → rs.parentRight.getD j none = none
  edgeR : ∀ j < m, rs.reachRight.getD j false = true →
    ∃ i < n, rs.parentRight.getD j none = some i ∧
      rs.reachLeft.getD i false = true ∧ adjAt G i j = true
  edgeL : ∀ i < n, rs.reachLeft.getD i false = true → i ≠ i₀ →
    ∃ j < m, rs.parentLeft.getD i none = some j ∧
      rs.reachRight.getD j false = true ∧ st.rightMatch.getD j none = some i
  layers : ∃ (lL lR : ℕ → ℕ),
    lL i₀ = 0 ∧
    (∀ j < m, rs.reachRight.getD j false = true →
      ∀ i, rs.parentRight.getD j none = some i → lL i < lR j ∧ lR j < 2 * r) ∧
    (∀ i < n, rs.reachLeft.getD i false = true → i ≠ i₀ →
      ∀ j, rs.parentLeft.getD i none = some j → lR j < lL i ∧ lL i ≤ 2 * r)

private theorem reachInv_init (n m i₀ : ℕ) (G : List (List Bool)) (st : BipartiteMatchState)
    (hi₀ : i₀ < n) (hdeg : 2 ≤ degG m G i₀) :
    ReachInv n m i₀ G st 0 (initReach n m i₀) := by
  refine ⟨by simp [initReach], by simp [initReach], by simp [initReach],
    by simp [initReach], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initReach, hi₀]
  · simp [initReach, hi₀]
  · intro i hi hreach
    simp only [initReach, getD_map_range n _ false hi, decide_eq_true_eq] at hreach
    exact hreach ▸ hdeg
  · intro i hi _
    simp [initReach, hi]
  · intro j hj _
    simp [initReach, hj]
  · intro j hj hreach
    simp [initReach, hj] at hreach
  · intro i hi hreach hne
    simp only [initReach, getD_map_range n _ false hi, decide_eq_true_eq] at hreach
    exact absurd hreach hne
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, rfl, fun j hj hreach ↦ ?_, fun i hi hreach hne ↦ ?_⟩
    · simp [initReach, hj] at hreach
    · simp only [initReach, getD_map_range n _ false hi, decide_eq_true_eq] at hreach
      exact absurd hreach hne

private theorem reachInv_step {inp : MatchingInput} {st : BipartiteMatchState} {i₀ r : ℕ}
    {rs : ReachState} (hm : MatchInv inp.numJobs inp.numMachines inp.adj st)
    (hinv : ReachInv inp.numJobs inp.numMachines i₀ inp.adj st r rs) :
    ReachInv inp.numJobs inp.numMachines i₀ inp.adj st (r + 1) (relaxRound inp st rs) := by
  let n := inp.numJobs
  let m := inp.numMachines
  let G := inp.adj
  let rs' := relaxRound inp st rs
  have hlenRL' : rs'.reachLeft.length = n := by simp [rs', relaxRound, n]
  have hlenPL' : rs'.parentLeft.length = n := by simp [rs', relaxRound, n]
  have hlenRR' : rs'.reachRight.length = m := by simp [rs', relaxRound, m]
  have hlenPR' : rs'.parentRight.length = m := by simp [rs', relaxRound, m]
  have hgetRR' : ∀ j < m, rs'.reachRight.getD j false =
      (rs.reachRight.getD j false ||
        ((List.range n).find? fun i ↦ rs.reachLeft.getD i false && adjAt G i j).isSome) :=
    fun j hj ↦ getD_map_range m _ false hj
  have hgetPR' : ∀ j < m, rs'.parentRight.getD j none =
      (if rs.reachRight.getD j false then rs.parentRight.getD j none
       else (List.range n).find? fun i ↦ rs.reachLeft.getD i false && adjAt G i j) :=
    fun j hj ↦ getD_map_range m _ none hj
  have hgetRL' : ∀ i < n, rs'.reachLeft.getD i false =
      (rs.reachLeft.getD i false ||
        ((List.range m).find? fun j ↦
          rs'.reachRight.getD j false && (st.rightMatch.getD j none == some i)).isSome) :=
    fun i hi ↦ getD_map_range n _ false hi
  have hgetPL' : ∀ i < n, rs'.parentLeft.getD i none =
      (if rs.reachLeft.getD i false then rs.parentLeft.getD i none
       else (List.range m).find? fun j ↦
         rs'.reachRight.getD j false && (st.rightMatch.getD j none == some i)) :=
    fun i hi ↦ getD_map_range n _ none hi
  have hi₀_lt : i₀ < n := by
    by_contra hge
    have hge' : rs.reachLeft.length ≤ i₀ := hinv.lenRL.symm ▸ Nat.le_of_not_lt hge
    have hfalse : rs.reachLeft.getD i₀ false = false := List.getD_eq_default _ _ hge'
    rw [hinv.rootR] at hfalse
    cases hfalse
  have hrootR' : rs'.reachLeft.getD i₀ false = true := by
    rw [hgetRL' i₀ hi₀_lt, hinv.rootR]
    rfl
  have hrootP' : rs'.parentLeft.getD i₀ none = none := by
    simp only [hgetPL' i₀ hi₀_lt, hinv.rootR, ↓reduceIte, hinv.rootP]
  have hedgeR' : ∀ j < m, rs'.reachRight.getD j false = true →
      ∃ i < n, rs'.parentRight.getD j none = some i ∧
        rs.reachLeft.getD i false = true ∧ adjAt G i j = true := by
    intro j hj hreach
    rw [hgetRR' j hj] at hreach
    rw [hgetPR' j hj]
    by_cases hold : rs.reachRight.getD j false = true
    · simp only [hold, ↓reduceIte]
      obtain ⟨i, hi, hp, hrl, hadj⟩ := hinv.edgeR j hj hold
      exact ⟨i, hi, hp, hrl, hadj⟩
    · have hold_f : rs.reachRight.getD j false = false := Bool.eq_false_iff.mpr hold
      simp only [hold_f, Bool.false_or, Option.isSome_iff_exists] at hreach
      obtain ⟨i, hi_find⟩ := hreach
      have hmem := List.mem_of_find?_eq_some hi_find
      have hpred := List.find?_some hi_find
      simp only [List.mem_range, Bool.and_eq_true] at hmem hpred
      simp only [hold_f, Bool.false_eq_true, ↓reduceIte, hi_find]
      exact ⟨i, hmem, rfl, hpred.1, hpred.2⟩
  have hedgeR'_lift : ∀ j < m, rs'.reachRight.getD j false = true →
      ∃ i < n, rs'.parentRight.getD j none = some i ∧
        rs'.reachLeft.getD i false = true ∧ adjAt G i j = true := by
    intro j hj hreach
    obtain ⟨i, hi, hp, hrl, hadj⟩ := hedgeR' j hj hreach
    refine ⟨i, hi, hp, ?_, hadj⟩
    rw [hgetRL' i hi, hrl]
    rfl
  have hedgeL' : ∀ i < n, rs'.reachLeft.getD i false = true → i ≠ i₀ →
      ∃ j < m, rs'.parentLeft.getD i none = some j ∧
        rs'.reachRight.getD j false = true ∧ st.rightMatch.getD j none = some i := by
    intro i hi hreach hne
    rw [hgetRL' i hi] at hreach
    rw [hgetPL' i hi]
    by_cases hold : rs.reachLeft.getD i false = true
    · simp only [hold, ↓reduceIte]
      obtain ⟨j, hj, hp, hrr, hrm⟩ := hinv.edgeL i hi hold hne
      refine ⟨j, hj, hp, ?_, hrm⟩
      rw [hgetRR' j hj, hrr]
      rfl
    · have hold_f : rs.reachLeft.getD i false = false := Bool.eq_false_iff.mpr hold
      simp only [hold_f, Bool.false_or, Option.isSome_iff_exists] at hreach
      obtain ⟨j, hj_find⟩ := hreach
      have hmem := List.mem_of_find?_eq_some hj_find
      have hpred := List.find?_some hj_find
      simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq] at hmem hpred
      simp only [hold_f, Bool.false_eq_true, ↓reduceIte, hj_find]
      exact ⟨j, hmem, rfl, hpred.1, hpred.2⟩
  have hdegL' : ∀ i < n, rs'.reachLeft.getD i false = true → 2 ≤ degG m G i := by
    intro i hi hreach
    by_cases heq : i = i₀
    · subst heq; exact hinv.degL i hi hinv.rootR
    · by_cases hold : rs.reachLeft.getD i false = true
      · exact hinv.degL i hi hold
      · obtain ⟨j, _, _, _, hrm⟩ := hedgeL' i hi hreach heq
        have hlm := (hm.2.2.2 j i hrm).2.2
        exact (hm.2.2.1 i j hlm).2.2.2.1
  have hunreachL' : ∀ i < n, rs'.reachLeft.getD i false = false →
      rs'.parentLeft.getD i none = none := by
    intro i hi hfalse
    rw [hgetRL' i hi, Bool.or_eq_false_iff] at hfalse
    rw [hgetPL' i hi]
    simp only [hfalse.1, Bool.false_eq_true, ↓reduceIte]
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hfalse.2)
  have hunreachR' : ∀ j < m, rs'.reachRight.getD j false = false →
      rs'.parentRight.getD j none = none := by
    intro j hj hfalse
    rw [hgetRR' j hj, Bool.or_eq_false_iff] at hfalse
    rw [hgetPR' j hj]
    simp only [hfalse.1, Bool.false_eq_true, ↓reduceIte]
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hfalse.2)
  refine ⟨hlenRL', hlenPL', hlenRR', hlenPR', hrootR', hrootP', hdegL',
    hunreachL', hunreachR', hedgeR'_lift, hedgeL', ?_⟩
  obtain ⟨lL, lR, hl0, hlR, hlL⟩ := hinv.layers
  let lL' : ℕ → ℕ := fun i ↦ if rs.reachLeft.getD i false then lL i else 2 * r + 2
  let lR' : ℕ → ℕ := fun j ↦ if rs.reachRight.getD j false then lR j else 2 * r + 1
  refine ⟨lL', lR', ?_, ?_, ?_⟩
  · simp only [lL', hinv.rootR, ↓reduceIte, hl0]
  · intro j hj hreach i hp
    rw [hgetPR' j hj] at hp
    by_cases hold : rs.reachRight.getD j false = true
    · simp only [hold, ↓reduceIte] at hp
      obtain ⟨i', _, hp', hrl, _⟩ := hinv.edgeR j hj hold
      have hrl' : rs.reachLeft.getD i false = true := by
        rw [hp'] at hp; cases Option.some.inj hp; exact hrl
      have hpair := hlR j hj hold i hp
      simp only [lL', lR', hrl', hold, ↓reduceIte]
      omega
    · have hold_f : rs.reachRight.getD j false = false := Bool.eq_false_iff.mpr hold
      simp only [hold_f, Bool.false_eq_true, ↓reduceIte] at hp
      have hpred := List.find?_some hp
      simp only [Bool.and_eq_true] at hpred
      simp only [lL', lR', hpred.1, hold_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hi₀ : i = i₀
      · subst hi₀; rw [hl0]; omega
      · have hmem := List.mem_of_find?_eq_some hp
        simp only [List.mem_range] at hmem
        obtain ⟨j', _, hp', _, _⟩ := hinv.edgeL i hmem hpred.1 hi₀
        have hli := (hlL i hmem hpred.1 hi₀ j' hp').2
        omega
  · intro i hi hreach hne j hp
    rw [hgetPL' i hi] at hp
    by_cases hold : rs.reachLeft.getD i false = true
    · simp only [hold, ↓reduceIte] at hp
      obtain ⟨_, hj, hp', hrr, _⟩ := hinv.edgeL i hi hold hne
      have hpair := hlL i hi hold hne j hp
      simp only [lL', lR', hold, ↓reduceIte]
      have hrr' : rs.reachRight.getD j false = true := by
        rw [hp'] at hp; cases Option.some.inj hp; exact hrr
      simp only [hrr', ↓reduceIte]
      omega
    · have hold_f : rs.reachLeft.getD i false = false := Bool.eq_false_iff.mpr hold
      simp only [hold_f, Bool.false_eq_true, ↓reduceIte] at hp
      have hmem := List.mem_of_find?_eq_some hp
      have hpred := List.find?_some hp
      simp only [List.mem_range, Bool.and_eq_true] at hmem hpred
      simp only [lL', lR', hold_f, Bool.false_eq_true, ↓reduceIte]
      by_cases holdR : rs.reachRight.getD j false = true
      · simp only [holdR, ↓reduceIte]
        obtain ⟨i', hi', hp', _, _⟩ := hinv.edgeR j hmem holdR
        have hlj := (hlR j hmem holdR i' hp').2
        omega
      · simp only [Bool.eq_false_iff.mpr holdR, Bool.false_eq_true, ↓reduceIte]
        omega

private theorem reachInv_iter {inp : MatchingInput} {st : BipartiteMatchState} {i₀ : ℕ}
    (hm : MatchInv inp.numJobs inp.numMachines inp.adj st)
    (hi₀ : i₀ < inp.numJobs) (hdeg : 2 ≤ degG inp.numMachines inp.adj i₀) :
    ∀ r : ℕ, ReachInv inp.numJobs inp.numMachines i₀ inp.adj st r
      ((relaxRound inp st)^[r] (initReach inp.numJobs inp.numMachines i₀))
  | 0 => reachInv_init inp.numJobs inp.numMachines i₀ inp.adj st hi₀ hdeg
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact reachInv_step hm (reachInv_iter hm hi₀ hdeg r)

private theorem reachLeft_mono_step {inp : MatchingInput} {st : BipartiteMatchState}
    {rs : ReachState} {i : ℕ} (hi : i < inp.numJobs) (h : rs.reachLeft.getD i false = true) :
    (relaxRound inp st rs).reachLeft.getD i false = true := by
  dsimp only [relaxRound]
  rw [getD_map_range _ _ _ hi, h]
  rfl

private theorem reachRight_mono_step {inp : MatchingInput} {st : BipartiteMatchState}
    {rs : ReachState} {j : ℕ} (hj : j < inp.numMachines) (h : rs.reachRight.getD j false = true) :
    (relaxRound inp st rs).reachRight.getD j false = true := by
  dsimp only [relaxRound]
  rw [getD_map_range _ _ _ hj, h]
  rfl

private theorem exists_unmatched_of_hall {inp : MatchingInput} {st : BipartiteMatchState}
    {i₀ : ℕ} (hm : MatchInv inp.numJobs inp.numMachines inp.adj st)
    (hi₀ : i₀ < inp.numJobs) (hdeg : 2 ≤ degG inp.numMachines inp.adj i₀)
    (hunm : st.leftMatch.getD i₀ none = none)
    (hhall : ∀ S : Finset ℕ, (∀ i ∈ S, i < inp.numJobs ∧ 2 ≤ degG inp.numMachines inp.adj i) →
      S.card ≤ (S.biUnion fun i ↦
        (Finset.range inp.numMachines).filter fun j ↦ adjAt inp.adj i j).card) :
    ∃ j < inp.numMachines,
      ((relaxRound inp st)^[inp.numJobs]
        (initReach inp.numJobs inp.numMachines i₀)).reachRight.getD j false = true ∧
      st.rightMatch.getD j none = none := by
  let n := inp.numJobs
  let m := inp.numMachines
  let G := inp.adj
  let rsAt (r : ℕ) := (relaxRound inp st)^[r] (initReach n m i₀)
  let Sr (r : ℕ) : Finset ℕ := (Finset.range n).filter fun i ↦ (rsAt r).reachLeft.getD i false
  have hstep_claim : ∀ r : ℕ,
      (∃ j < m, (rsAt (r + 1)).reachRight.getD j false = true ∧ st.rightMatch.getD j none = none) ∨
      (Sr r).card < (Sr (r + 1)).card := by
    intro r
    by_cases hfound : ∃ j < m,
        (rsAt (r + 1)).reachRight.getD j false = true ∧ st.rightMatch.getD j none = none
    · exact Or.inl hfound
    · right
      have hsub : Sr r ⊆ Sr (r + 1) := by
        intro i hi
        simp only [Sr, Finset.mem_filter, Finset.mem_range] at hi ⊢
        refine ⟨hi.1, ?_⟩
        dsimp only [rsAt] at hi ⊢
        rw [Function.iterate_succ_apply']
        exact reachLeft_mono_step hi.1 hi.2
      by_contra hnotlt
      have hcard_eq : (Sr r).card = (Sr (r + 1)).card :=
        le_antisymm (Finset.card_le_card hsub) (Nat.le_of_not_lt hnotlt)
      have hSr_eq : Sr r = Sr (r + 1) := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      let Tr1 : Finset ℕ := (Finset.range m).filter fun j ↦ (rsAt (r + 1)).reachRight.getD j false
      have hinv_r := reachInv_iter hm hi₀ hdeg r
      have hN_sub : ((Sr r).biUnion fun i ↦
          (Finset.range m).filter fun j ↦ adjAt G i j) ⊆ Tr1 := by
        intro j hj
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Sr, Tr1] at hj ⊢
        obtain ⟨i, ⟨hi_lt, hreach_i⟩, hj_lt, hadj⟩ := hj
        refine ⟨hj_lt, ?_⟩
        dsimp only [rsAt]
        rw [Function.iterate_succ_apply']
        dsimp only [relaxRound]
        rw [getD_map_range m _ false hj_lt]
        by_cases hold : (rsAt r).reachRight.getD j false = true
        · dsimp only [rsAt] at hold
          simp only [hold, Bool.true_or]
        · have hne : ((List.range n).find? fun i' ↦
              (rsAt r).reachLeft.getD i' false && adjAt G i' j).isSome = true := by
            rw [Option.isSome_iff_exists]
            by_contra hnone
            have hfind_none : ((List.range n).find? fun i' ↦
                (rsAt r).reachLeft.getD i' false && adjAt G i' j) = none := by
              cases hopt : (List.range n).find?
                  (fun i' ↦ (rsAt r).reachLeft.getD i' false && adjAt G i' j) with
              | none => rfl
              | some v => exact absurd ⟨v, hopt⟩ hnone
            have hfail := List.find?_eq_none.mp hfind_none i (List.mem_range.mpr hi_lt)
            rw [hreach_i, hadj] at hfail
            simp at hfail
          dsimp only [rsAt] at hne
          rw [hne, Bool.or_true]
      have hmatched_Tr1 : ∀ j ∈ Tr1, ∃ i ∈ Sr r, i ≠ i₀ ∧ st.rightMatch.getD j none = some i := by
        intro j hj
        simp only [Tr1, Finset.mem_filter, Finset.mem_range] at hj
        have hnotnone : st.rightMatch.getD j none ≠ none := fun hnone ↦
          hfound ⟨j, hj.1, hj.2, hnone⟩
        obtain ⟨i, hi_eq⟩ := Option.ne_none_iff_exists'.mp hnotnone
        have hi_in_Sr1 : i ∈ Sr (r + 1) := by
          have hi_lt := (hm.2.2.2 j i hi_eq).1
          simp only [Sr, Finset.mem_filter, Finset.mem_range]
          refine ⟨hi_lt, ?_⟩
          dsimp only [rsAt]
          rw [Function.iterate_succ_apply']
          dsimp only [relaxRound]
          rw [getD_map_range n _ false hi_lt]
          have hsome : ((List.range m).find? fun j' ↦
              (rsAt (r + 1)).reachRight.getD j' false &&
                (st.rightMatch.getD j' none == some i)).isSome = true := by
            rw [Option.isSome_iff_exists]
            by_contra hnone
            have hfind_none : ((List.range m).find? fun j' ↦
                (rsAt (r + 1)).reachRight.getD j' false &&
                  (st.rightMatch.getD j' none == some i)) = none := by
              cases hopt : (List.range m).find?
                  (fun j' ↦ (rsAt (r + 1)).reachRight.getD j' false &&
                    (st.rightMatch.getD j' none == some i)) with
              | none => rfl
              | some v => exact absurd ⟨v, hopt⟩ hnone
            have hfail := List.find?_eq_none.mp hfind_none j (List.mem_range.mpr hj.1)
            rw [hj.2, hi_eq] at hfail
            simp at hfail
          dsimp only [rsAt] at hsome
          rw [Function.iterate_succ_apply'] at hsome
          dsimp only [relaxRound, n, m, G] at hsome
          rw [hsome, Bool.or_true]
        have hi_in_Sr : i ∈ Sr r := hSr_eq ▸ hi_in_Sr1
        have hne_i₀ : i ≠ i₀ := by
          intro heq
          rw [heq] at hi_eq
          have hlm := (hm.2.2.2 j i₀ hi_eq).2.2
          rw [hunm] at hlm
          cases hlm
        exact ⟨i, hi_in_Sr, hne_i₀, hi_eq⟩
      have hTr1_card : Tr1.card ≤ (Sr r).card - 1 := by
        have hmap_sub : Tr1.card ≤ (Sr r \ {i₀}).card := by
          refine Finset.card_le_card_of_injOn (fun j ↦ (st.rightMatch.getD j none).getD 0)
            (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
          · obtain ⟨i, hiSr, hne, hi_eq⟩ := hmatched_Tr1 j hj
            dsimp only
            rw [hi_eq, Option.getD_some]
            exact Finset.mem_sdiff.mpr ⟨hiSr, Finset.notMem_singleton.mpr hne⟩
          · obtain ⟨i₁, _, _, h1⟩ := hmatched_Tr1 j₁ hj₁
            obtain ⟨i₂, _, _, h2⟩ := hmatched_Tr1 j₂ hj₂
            dsimp only at heq
            rw [h1, h2] at heq
            simp only [Option.getD_some] at heq
            have hL1 := (hm.2.2.2 j₁ i₁ h1).2.2
            have hL2 := (hm.2.2.2 j₂ i₂ h2).2.2
            subst heq
            rw [hL1] at hL2
            exact Option.some.inj hL2
        have hi₀_mem : i₀ ∈ Sr r :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀, hinv_r.rootR⟩
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi₀_mem),
          Finset.card_singleton] at hmap_sub
        exact hmap_sub
      have hSr_hall := hhall (Sr r) fun i hi ↦ by
        simp only [Sr, Finset.mem_filter, Finset.mem_range] at hi
        exact ⟨hi.1, hinv_r.degL i hi.1 hi.2⟩
      have hi₀_mem : i₀ ∈ Sr r :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀, hinv_r.rootR⟩
      have hcard_pos : 1 ≤ (Sr r).card := Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
      have hN_card := Finset.card_le_card hN_sub
      dsimp only [m, G] at hN_card hTr1_card
      omega
  have hind : ∀ r : ℕ,
      (∃ j < m, (rsAt r).reachRight.getD j false = true ∧ st.rightMatch.getD j none = none) ∨
      r + 1 ≤ (Sr r).card := by
    intro r
    induction r with
    | zero =>
      right
      have hinv0 := reachInv_iter hm hi₀ hdeg 0
      have hi₀_mem : i₀ ∈ Sr 0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀, hinv0.rootR⟩
      exact Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
    | succ r ih =>
      rcases ih with ⟨j, hj, hreach, hnone⟩ | hle
      · left
        refine ⟨j, hj, ?_, hnone⟩
        dsimp only [rsAt] at hreach ⊢
        rw [Function.iterate_succ_apply']
        exact reachRight_mono_step hj hreach
      · rcases hstep_claim r with hfound | hlt
        · exact Or.inl hfound
        · right; omega
  rcases hind n with hfound | hle
  · exact hfound
  · have hsub : Sr n ⊆ Finset.range n := Finset.filter_subset _ _
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_range n)
    omega

private structure TraceInv (n m i₀ : ℕ) (G : List (List Bool)) (st₀ : BipartiteMatchState)
    (rs : ReachState) (lL lR : ℕ → ℕ) (t : ℕ) (ts : TraceState) : Prop where
  lenL : ts.matching.leftMatch.length = n
  lenR : ts.matching.rightMatch.length = m
  keepMatched : ∀ i < n, (st₀.leftMatch.getD i none).isSome →
    (ts.matching.leftMatch.getD i none).isSome
  cursorOk : match ts.cursor with
    | none => MatchInv n m G ts.matching ∧ (ts.matching.leftMatch.getD i₀ none).isSome
    | some j =>
      j < m ∧ rs.reachRight.getD j false = true ∧
      ts.matching.leftMatch.getD i₀ none = none ∧
      lR j < 2 * (n - t) ∧
      (∀ i' j', ts.matching.leftMatch.getD i' none = some j' →
        i' < n ∧ j' < m ∧ j' ≠ j ∧ ts.matching.rightMatch.getD j' none = some i' ∧
        2 ≤ degG m G i' ∧ adjAt G i' j' = true) ∧
      (∀ j' i', j' ≠ j → ts.matching.rightMatch.getD j' none = some i' →
        i' < n ∧ j' < m ∧ ts.matching.leftMatch.getD i' none = some j') ∧
      (∀ j' < m, rs.reachRight.getD j' false = true → lR j' ≤ lR j →
        ts.matching.rightMatch.getD j' none = st₀.rightMatch.getD j' none) ∧
      (∀ i' < n, rs.reachLeft.getD i' false = true → lL i' ≤ lR j →
        ts.matching.leftMatch.getD i' none = st₀.leftMatch.getD i' none)

private theorem traceInv_init {n m i₀ : ℕ} {G : List (List Bool)} {st₀ : BipartiteMatchState}
    {rs : ReachState} {lL lR : ℕ → ℕ}
    (hm : MatchInv n m G st₀) (hinv : ReachInv n m i₀ G st₀ n rs)
    (hlR : ∀ j < m, rs.reachRight.getD j false = true →
      ∀ i, rs.parentRight.getD j none = some i → lL i < lR j ∧ lR j < 2 * n)
    {jStar : ℕ} (hjStar : jStar < m) (hreach : rs.reachRight.getD jStar false = true)
    (hunmR : st₀.rightMatch.getD jStar none = none)
    (hunmL : st₀.leftMatch.getD i₀ none = none) :
    TraceInv n m i₀ G st₀ rs lL lR 0 ⟨some jStar, st₀⟩ := by
  refine ⟨hm.1, hm.2.1, fun i _ h ↦ h, ?_⟩
  obtain ⟨i, _, hp, _, _⟩ := hinv.edgeR jStar hjStar hreach
  have hlt : lR jStar < 2 * (n - 0) := by simpa using (hlR jStar hjStar hreach i hp).2
  refine ⟨hjStar, hreach, hunmL, hlt, ?_, ?_, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  · intro i' j' hlm
    have hspec := hm.2.2.1 i' j' hlm
    have hne : j' ≠ jStar := by
      rintro rfl
      rw [hunmR] at hspec
      cases hspec.2.2.1
    exact ⟨hspec.1, hspec.2.1, hne, hspec.2.2.1, hspec.2.2.2⟩
  · intro j' i' _ hrm
    exact hm.2.2.2 j' i' hrm

private theorem traceInv_step {n m i₀ : ℕ} {G : List (List Bool)} {st₀ : BipartiteMatchState}
    {rs : ReachState} {lL lR : ℕ → ℕ}
    (hm₀ : MatchInv n m G st₀) (hinv : ReachInv n m i₀ G st₀ n rs)
    (hlR : ∀ j < m, rs.reachRight.getD j false = true →
      ∀ i, rs.parentRight.getD j none = some i → lL i < lR j ∧ lR j < 2 * n)
    (hlL : ∀ i < n, rs.reachLeft.getD i false = true → i ≠ i₀ →
      ∀ j, rs.parentLeft.getD i none = some j → lR j < lL i ∧ lL i ≤ 2 * n)
    {t : ℕ} {ts : TraceState} (ht : TraceInv n m i₀ G st₀ rs lL lR t ts) :
    TraceInv n m i₀ G st₀ rs lL lR (t + 1) (traceStep n m rs ts) := by
  cases hcur : ts.cursor with
  | none =>
    have hc : traceStep n m rs ts = ts := by simp [traceStep, hcur]
    rw [hc]
    have hnone := ht.cursorOk
    rw [hcur] at hnone
    refine ⟨ht.lenL, ht.lenR, ht.keepMatched, ?_⟩
    simpa [hcur] using hnone
  | some j =>
    have hc := ht.cursorOk
    rw [hcur] at hc
    obtain ⟨hj, hreachJ, hunmI₀, hj_layer, hL_inv, hR_inv, hkeepR, hkeepL⟩ := hc
    obtain ⟨i, hi, hpR, hreachI, hadj⟩ := hinv.edgeR j hj hreachJ
    have hstep_eq : traceStep n m rs ts =
        ⟨rs.parentLeft.getD i none,
         ⟨(List.range n).map (fun i' ↦
            if i' == i then some j else ts.matching.leftMatch.getD i' none),
          (List.range m).map (fun j' ↦
            if j' == j then some i else ts.matching.rightMatch.getD j' none)⟩⟩ := by
      dsimp only [traceStep]
      rw [hcur]
      dsimp only [Option.elim_some]
      rw [hpR]
      rfl
    rw [hstep_eq]
    let mL' := (List.range n).map fun i' ↦
      if i' == i then some j else ts.matching.leftMatch.getD i' none
    let mR' := (List.range m).map fun j' ↦
      if j' == j then some i else ts.matching.rightMatch.getD j' none
    have hlenL' : mL'.length = n := by simp [mL']
    have hlenR' : mR'.length = m := by simp [mR']
    have hmL'_lt : ∀ i' < n, mL'.getD i' none =
        if i' == i then some j else ts.matching.leftMatch.getD i' none :=
      fun i' hi' ↦ getD_map_range n _ none hi'
    have hmR'_lt : ∀ j' < m, mR'.getD j' none =
        if j' == j then some i else ts.matching.rightMatch.getD j' none :=
      fun j' hj' ↦ getD_map_range m _ none hj'
    have hkeepM' : ∀ a < n, (st₀.leftMatch.getD a none).isSome → (mL'.getD a none).isSome := by
      intro a ha hsome
      rw [hmL'_lt a ha]
      by_cases hai : a = i
      · simp [hai]
      · simp only [beq_iff_eq, hai, ↓reduceIte]
        exact ht.keepMatched a ha hsome
    have hdegI : 2 ≤ degG m G i := hinv.degL i hi hreachI
    have hlayer_i : lL i < lR j := (hlR j hj hreachJ i hpR).1
    have hL_same_i : ts.matching.leftMatch.getD i none = st₀.leftMatch.getD i none :=
      hkeepL i hi hreachI (Nat.le_of_lt hlayer_i)
    refine ⟨hlenL', hlenR', hkeepM', ?_⟩
    by_cases hi₀ : i = i₀
    · subst hi₀
      have hpL0 : rs.parentLeft.getD i none = none := hinv.rootP
      rw [hpL0]
      dsimp only
      refine ⟨⟨hlenL', hlenR', ?_, ?_⟩, ?_⟩
      · intro i' j' hlm
        by_cases hi'_lt : i' < n
        · rw [hmL'_lt i' hi'_lt] at hlm
          by_cases heq : i' = i
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlm
            subst hlm
            refine ⟨hi, hj, ?_, hdegI, hadj⟩
            rw [hmR'_lt j hj]
            simp only [beq_self_eq_true, ↓reduceIte]
          · simp only [beq_iff_eq, heq, ↓reduceIte] at hlm
            have hspec := hL_inv i' j' hlm
            refine ⟨hspec.1, hspec.2.1, ?_, hspec.2.2.2.2⟩
            rw [hmR'_lt j' hspec.2.1]
            simp only [beq_iff_eq, hspec.2.2.1, ↓reduceIte, hspec.2.2.2.1]
        · have hnone : mL'.getD i' none = none :=
            List.getD_eq_default _ _ (hlenL'.symm ▸ Nat.le_of_not_lt hi'_lt)
          rw [hlm] at hnone
          cases hnone
      · intro j' i' hrm
        by_cases hj'_lt : j' < m
        · rw [hmR'_lt j' hj'_lt] at hrm
          by_cases heq : j' = j
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hrm
            subst hrm
            refine ⟨hi, hj, ?_⟩
            rw [hmL'_lt i hi]
            simp only [beq_self_eq_true, ↓reduceIte]
          · simp only [beq_iff_eq, heq, ↓reduceIte] at hrm
            have hspec := hR_inv j' i' heq hrm
            refine ⟨hspec.1, hspec.2.1, ?_⟩
            rw [hmL'_lt i' hspec.1]
            have hne_i : i' ≠ i := by
              rintro rfl
              rw [hunmI₀] at hspec
              cases hspec.2.2
            simp only [beq_iff_eq, hne_i, ↓reduceIte, hspec.2.2]
        · have hnone : mR'.getD j' none = none :=
            List.getD_eq_default _ _ (hlenR'.symm ▸ Nat.le_of_not_lt hj'_lt)
          rw [hrm] at hnone
          cases hnone
      · rw [hmL'_lt i hi]
        simp only [beq_self_eq_true, ↓reduceIte, Option.isSome_some]
    · obtain ⟨jNext, hjNext, hpL, hreachNext, hrmNext⟩ := hinv.edgeL i hi hreachI hi₀
      rw [hpL]
      dsimp only
      have hlayer_next : lR jNext < lL i := (hlL i hi hreachI hi₀ jNext hpL).1
      have hne_j : jNext ≠ j := fun h ↦ by
        subst h
        exact Nat.lt_irrefl _ (lt_trans hlayer_next hlayer_i)
      have hst0_i : st₀.leftMatch.getD i none = some jNext := (hm₀.2.2.2 jNext i hrmNext).2.2
      have hts_i : ts.matching.leftMatch.getD i none = some jNext := hL_same_i.trans hst0_i
      have hne_i_i₀ : i ≠ i₀ := hi₀
      refine ⟨hjNext, hreachNext, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmL'_lt i₀ (by
          by_contra hge
          have hfalse : rs.reachLeft.getD i₀ false = false :=
            List.getD_eq_default _ _ (hinv.lenRL.symm ▸ Nat.le_of_not_lt hge)
          rw [hinv.rootR] at hfalse
          cases hfalse)]
        simp only [beq_iff_eq, Ne.symm hne_i_i₀, ↓reduceIte, hunmI₀]
      · omega
      · intro i' j' hlm
        by_cases hi'_lt : i' < n
        · rw [hmL'_lt i' hi'_lt] at hlm
          by_cases heq : i' = i
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlm
            subst hlm
            refine ⟨hi, hj, Ne.symm hne_j, ?_, hdegI, hadj⟩
            rw [hmR'_lt j hj]
            simp only [beq_self_eq_true, ↓reduceIte]
          · simp only [beq_iff_eq, heq, ↓reduceIte] at hlm
            have hspec := hL_inv i' j' hlm
            have hj'_ne_next : j' ≠ jNext := by
              rintro rfl
              have hrm1 := hspec.2.2.2.1
              have hrm2 : ts.matching.rightMatch.getD j' none = some i := by
                rw [hkeepR j' hjNext hreachNext (Nat.le_of_lt (lt_trans hlayer_next hlayer_i))]
                exact hrmNext
              rw [hrm1] at hrm2
              exact heq (Option.some.inj hrm2)
            refine ⟨hspec.1, hspec.2.1, hj'_ne_next, ?_, hspec.2.2.2.2⟩
            rw [hmR'_lt j' hspec.2.1]
            simp only [beq_iff_eq, hspec.2.2.1, ↓reduceIte, hspec.2.2.2.1]
        · have hnone : mL'.getD i' none = none :=
            List.getD_eq_default _ _ (hlenL'.symm ▸ Nat.le_of_not_lt hi'_lt)
          rw [hlm] at hnone
          cases hnone
      · intro j' i' hne_next hrm
        by_cases hj'_lt : j' < m
        · rw [hmR'_lt j' hj'_lt] at hrm
          by_cases heq : j' = j
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hrm
            subst hrm
            refine ⟨hi, hj, ?_⟩
            rw [hmL'_lt i hi]
            simp only [beq_self_eq_true, ↓reduceIte]
          · simp only [beq_iff_eq, heq, ↓reduceIte] at hrm
            have hspec := hR_inv j' i' heq hrm
            have hi'_ne : i' ≠ i := by
              rintro rfl
              rw [hts_i] at hspec
              exact hne_next (Option.some.inj hspec.2.2).symm
            refine ⟨hspec.1, hspec.2.1, ?_⟩
            rw [hmL'_lt i' hspec.1]
            simp only [beq_iff_eq, hi'_ne, ↓reduceIte, hspec.2.2]
        · have hnone : mR'.getD j' none = none :=
            List.getD_eq_default _ _ (hlenR'.symm ▸ Nat.le_of_not_lt hj'_lt)
          rw [hrm] at hnone
          cases hnone
      · intro j' hj' hreach' hle
        rw [hmR'_lt j' hj']
        have hne_j' : j' ≠ j := fun h ↦ by
          subst h
          exact Nat.lt_irrefl _ (lt_of_le_of_lt hle (lt_trans hlayer_next hlayer_i))
        simp only [beq_iff_eq, hne_j', ↓reduceIte]
        exact hkeepR j' hj' hreach' (le_trans hle (le_of_lt (lt_trans hlayer_next hlayer_i)))
      · intro i' hi' hreach' hle
        rw [hmL'_lt i' hi']
        have hne_i' : i' ≠ i := fun h ↦ by
          subst h
          exact Nat.lt_irrefl _ (lt_of_le_of_lt hle hlayer_next)
        simp only [beq_iff_eq, hne_i', ↓reduceIte]
        exact hkeepL i' hi' hreach' (le_trans hle (le_of_lt (lt_trans hlayer_next hlayer_i)))

private theorem augStep_spec_aux {inp : MatchingInput} {st : BipartiteMatchState} {i₀ : ℕ}
    (hm : MatchInv inp.numJobs inp.numMachines inp.adj st)
    (hi₀ : i₀ < inp.numJobs)
    (hhall : ∀ S : Finset ℕ, (∀ i ∈ S, i < inp.numJobs ∧ 2 ≤ degG inp.numMachines inp.adj i) →
      S.card ≤ (S.biUnion fun i ↦
        (Finset.range inp.numMachines).filter fun j ↦ adjAt inp.adj i j).card) :
    let st' := augStep inp st i₀
    MatchInv inp.numJobs inp.numMachines inp.adj st' ∧
    (∀ i < inp.numJobs, (st.leftMatch.getD i none).isSome → (st'.leftMatch.getD i none).isSome) ∧
    (2 ≤ degG inp.numMachines inp.adj i₀ → (st'.leftMatch.getD i₀ none).isSome) := by
  dsimp only
  by_cases hcond : !(decide (2 ≤ degG inp.numMachines inp.adj i₀)) ||
      (st.leftMatch.getD i₀ none).isSome
  · have haug : augStep inp st i₀ = st := by
      dsimp only [augStep]
      simp only [hcond, ↓reduceIte]
    rw [haug]
    refine ⟨hm, fun _ _ h ↦ h, fun hdeg ↦ ?_⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hcond
    rcases hcond with hlt | hsome
    · exact absurd hdeg (not_le_of_gt hlt)
    · exact hsome
  · have hcond_f : (!(decide (2 ≤ degG inp.numMachines inp.adj i₀)) ||
        (st.leftMatch.getD i₀ none).isSome) = false := Bool.eq_false_iff.mpr hcond
    have hdeg : 2 ≤ degG inp.numMachines inp.adj i₀ := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hcond_f
      exact hcond_f.1
    have hunm : st.leftMatch.getD i₀ none = none :=
      Option.isNone_iff_eq_none.mp
        (Option.isSome_eq_false_iff.mp (Bool.or_eq_false_iff.mp hcond_f).2)
    have haug : augStep inp st i₀ =
        let rs := (relaxRound inp st)^[inp.numJobs] (initReach inp.numJobs inp.numMachines i₀)
        let jOpt := (List.range inp.numMachines).find? fun j ↦
          rs.reachRight.getD j false && (st.rightMatch.getD j none).isNone
        jOpt.elim st fun jStar ↦
          ((traceStep inp.numJobs inp.numMachines rs)^[inp.numJobs] ⟨some jStar, st⟩).matching := by
      dsimp only [augStep]
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    rw [haug]
    dsimp only
    let rs := (relaxRound inp st)^[inp.numJobs] (initReach inp.numJobs inp.numMachines i₀)
    have hinv : ReachInv inp.numJobs inp.numMachines i₀ inp.adj st inp.numJobs rs :=
      reachInv_iter hm hi₀ hdeg inp.numJobs
    obtain ⟨jEx, hjEx, hreachEx, hnoneEx⟩ := exists_unmatched_of_hall hm hi₀ hdeg hunm hhall
    have hjOpt_ne : ((List.range inp.numMachines).find? fun j ↦
        rs.reachRight.getD j false && (st.rightMatch.getD j none).isNone) ≠ none := by
      intro hnone
      have hfail := List.find?_eq_none.mp hnone jEx (List.mem_range.mpr hjEx)
      rw [hreachEx, hnoneEx] at hfail
      simp at hfail
    obtain ⟨jStar, hjStar_eq⟩ := Option.ne_none_iff_exists'.mp hjOpt_ne
    rw [hjStar_eq]
    dsimp only [Option.elim_some]
    have hjStar_lt : jStar < inp.numMachines := by
      have hmem := List.mem_of_find?_eq_some hjStar_eq
      simpa using hmem
    have hjStar_pred := List.find?_some hjStar_eq
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hjStar_pred
    obtain ⟨lL, lR, _, hlR, hlL⟩ := hinv.layers
    have htrace : ∀ t : ℕ, TraceInv inp.numJobs inp.numMachines i₀ inp.adj st rs lL lR t
        ((traceStep inp.numJobs inp.numMachines rs)^[t] ⟨some jStar, st⟩) := by
      intro t
      induction t with
      | zero => exact traceInv_init hm hinv hlR hjStar_lt hjStar_pred.1 hjStar_pred.2 hunm
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact traceInv_step hm hinv hlR hlL ih
    have hfinal := htrace inp.numJobs
    cases hcur : ((traceStep inp.numJobs inp.numMachines rs)^[inp.numJobs]
        ⟨some jStar, st⟩).cursor with
    | none =>
      have hok := hfinal.cursorOk
      rw [hcur] at hok
      exact ⟨hok.1, hfinal.keepMatched, fun _ ↦ hok.2⟩
    | some j =>
      exfalso
      have hok := hfinal.cursorOk
      rw [hcur] at hok
      omega

/-- **Single-pass correctness of Phase 2 augmentation**:
given a valid symmetric partial matching `st` of shape `(n, m)` and a job `i₀ < n`, under Hall's
condition on jobs of degree at least `2`, `augStep inp st i₀` preserves array lengths, the
symmetric partial-matching invariant, edge validity, and all previously matched jobs, and covers
job `i₀` whenever `deg_G(i₀) ≥ 2`. -/
theorem augStep_spec (inp : MatchingInput) (st : BipartiteMatchState) (i₀ : ℕ)
    (hlenL : st.leftMatch.length = inp.numJobs)
    (hlenR : st.rightMatch.length = inp.numMachines)
    (hsym : ∀ i j, st.leftMatch.getD i none = some j ↔ st.rightMatch.getD j none = some i)
    (hedge : ∀ i j, st.leftMatch.getD i none = some j →
      i < inp.numJobs ∧ j < inp.numMachines ∧ 2 ≤ degG inp.numMachines inp.adj i ∧
        adjAt inp.adj i j = true)
    (hi₀ : i₀ < inp.numJobs)
    (hhall : ∀ S : Finset ℕ, (∀ i ∈ S, i < inp.numJobs ∧ 2 ≤ degG inp.numMachines inp.adj i) →
      S.card ≤ (S.biUnion fun i ↦
        (Finset.range inp.numMachines).filter fun j ↦ adjAt inp.adj i j).card) :
    let st' := augStep inp st i₀
    st'.leftMatch.length = inp.numJobs ∧
    st'.rightMatch.length = inp.numMachines ∧
    (∀ i j, st'.leftMatch.getD i none = some j ↔ st'.rightMatch.getD j none = some i) ∧
    (∀ i j, st'.leftMatch.getD i none = some j →
      i < inp.numJobs ∧ j < inp.numMachines ∧ 2 ≤ degG inp.numMachines inp.adj i ∧
        adjAt inp.adj i j = true) ∧
    (∀ i < inp.numJobs, (st.leftMatch.getD i none).isSome → (st'.leftMatch.getD i none).isSome) ∧
    (2 ≤ degG inp.numMachines inp.adj i₀ → (st'.leftMatch.getD i₀ none).isSome) := by
  have hm : MatchInv inp.numJobs inp.numMachines inp.adj st :=
    ⟨hlenL, hlenR,
      fun i j hlm ↦ let ⟨hi, hj, hdeg, hadj⟩ := hedge i j hlm
        ⟨hi, hj, (hsym i j).mp hlm, hdeg, hadj⟩,
      fun j i hrm ↦ let hlm := (hsym i j).mpr hrm
        let ⟨hi, hj, _, _⟩ := hedge i j hlm; ⟨hi, hj, hlm⟩⟩
  obtain ⟨hm', hkeep, hnew⟩ := augStep_spec_aux hm hi₀ hhall
  exact ⟨hm'.1, hm'.2.1,
    fun i j ↦ ⟨fun hlm ↦ (hm'.2.2.1 i j hlm).2.2.1, fun hrm ↦ (hm'.2.2.2 j i hrm).2.2⟩,
    fun i j hlm ↦ let ⟨hi, hj, _, hdeg, hadj⟩ := hm'.2.2.1 i j hlm; ⟨hi, hj, hdeg, hadj⟩,
    hkeep, hnew⟩

/-- **Per-pass invariant and coverage of Phase 2**:
for every `k ≤ inp.numJobs`, after running augmentation passes `0, ..., k - 1`, the partial
matching state has lengths `(n, m)`, satisfies the symmetric partial-matching and edge-validity
invariants, and covers every job `i < k` of degree at least `2`. -/
theorem phase2MatchState_prefix_spec (inp : MatchingInput) (k : ℕ) (hk : k ≤ inp.numJobs)
    (hhall : ∀ S : Finset ℕ, (∀ i ∈ S, i < inp.numJobs ∧ 2 ≤ degG inp.numMachines inp.adj i) →
      S.card ≤ (S.biUnion fun i ↦
        (Finset.range inp.numMachines).filter fun j ↦ adjAt inp.adj i j).card) :
    let st := (List.range k).foldl (augStep inp) (initMatch inp.numJobs inp.numMachines)
    st.leftMatch.length = inp.numJobs ∧
    st.rightMatch.length = inp.numMachines ∧
    (∀ i j, st.leftMatch.getD i none = some j ↔ st.rightMatch.getD j none = some i) ∧
    (∀ i j, st.leftMatch.getD i none = some j →
      i < inp.numJobs ∧ j < inp.numMachines ∧ 2 ≤ degG inp.numMachines inp.adj i ∧
        adjAt inp.adj i j = true) ∧
    (∀ i < k, 2 ≤ degG inp.numMachines inp.adj i → (st.leftMatch.getD i none).isSome) := by
  induction k with
  | zero =>
    have hm0 := matchInv_init inp.numJobs inp.numMachines inp.adj
    exact ⟨hm0.1, hm0.2.1,
      fun i j ↦ ⟨fun h ↦ (hm0.2.2.1 i j h).2.2.1, fun h ↦ (hm0.2.2.2 j i h).2.2⟩,
      fun i j h ↦ let ⟨hi, hj, _, hd, ha⟩ := hm0.2.2.1 i j h; ⟨hi, hj, hd, ha⟩,
      fun i hi _ ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨hlenL, hlenR, hsym, hedge, hcov⟩ := ih (Nat.le_of_succ_le hk)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hlenL', hlenR', hsym', hedge', hkeep, hnew⟩ :=
      augStep_spec inp _ k hlenL hlenR hsym hedge hk hhall
    refine ⟨hlenL', hlenR', hsym', hedge', fun i hi hdeg ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
    · exact hkeep i (lt_trans hi_lt hk) (hcov i hi_lt hdeg)
    · exact hnew hdeg

/-- **Correctness of Phase 2**:
assuming every job `i < n` has `deg_G(i) ≥ 1` and Hall's condition holds on subsets of jobs
with degree at least `2`, `phase2MatchState` produces a valid symmetric partial matching of shape
`(n, m)` covering all jobs of degree at least `2`, and `phase2Assign` returns a valid assignment
list `σ` of length `n` with `σ[i] < m`, `G_{i, σ[i]} = true` for all `i < n`, and `σ` injective
on `{i < n | deg_G(i) ≥ 2}`. -/
theorem phase2Assign_spec (inp : MatchingInput)
    (hdegPos : ∀ i < inp.numJobs, 1 ≤ degG inp.numMachines inp.adj i)
    (hhall : ∀ S : Finset ℕ, (∀ i ∈ S, i < inp.numJobs ∧ 2 ≤ degG inp.numMachines inp.adj i) →
      S.card ≤ (S.biUnion fun i ↦
        (Finset.range inp.numMachines).filter fun j ↦ adjAt inp.adj i j).card) :
    let st := phase2MatchState inp
    let σ := phase2Assign inp
    st.leftMatch.length = inp.numJobs ∧
    st.rightMatch.length = inp.numMachines ∧
    (∀ i j, st.leftMatch.getD i none = some j ↔ st.rightMatch.getD j none = some i) ∧
    (∀ i j, st.leftMatch.getD i none = some j →
      i < inp.numJobs ∧ j < inp.numMachines ∧ 2 ≤ degG inp.numMachines inp.adj i ∧
        adjAt inp.adj i j = true) ∧
    (∀ i < inp.numJobs, 2 ≤ degG inp.numMachines inp.adj i → (st.leftMatch.getD i none).isSome) ∧
    σ.length = inp.numJobs ∧
    (∀ i < inp.numJobs, σ.getD i 0 < inp.numMachines ∧ adjAt inp.adj i (σ.getD i 0) = true) ∧
    (∀ i₁ i₂, i₁ < inp.numJobs → i₂ < inp.numJobs →
      2 ≤ degG inp.numMachines inp.adj i₁ → 2 ≤ degG inp.numMachines inp.adj i₂ →
      σ.getD i₁ 0 = σ.getD i₂ 0 → i₁ = i₂) := by
  obtain ⟨hlenL, hlenR, hsym, hedge, hcov_fin⟩ :=
    phase2MatchState_prefix_spec inp inp.numJobs le_rfl hhall
  dsimp only
  have hst_eq : phase2MatchState inp =
      (List.range inp.numJobs).foldl (augStep inp) (initMatch inp.numJobs inp.numMachines) := rfl
  rw [← hst_eq] at hlenL hlenR hsym hedge hcov_fin
  refine ⟨hlenL, hlenR, hsym, hedge, hcov_fin, by simp [phase2Assign],
    fun i hi ↦ ?_, fun i₁ i₂ hi₁ hi₂ hd₁ hd₂ heq ↦ ?_⟩
  · rw [phase2Assign, getD_map_range inp.numJobs _ 0 hi]
    by_cases h1 : degG inp.numMachines inp.adj i = 1
    · simp only [beq_iff_eq, h1, ↓reduceIte]
      have hne : ((List.range inp.numMachines).filter fun j ↦ adjAt inp.adj i j) ≠ [] := by
        intro hemp
        have h0 : degG inp.numMachines inp.adj i = 0 := by simp [degG, hemp]
        omega
      obtain ⟨j₀, hj₀_mem⟩ := List.exists_mem_of_ne_nil _ hne
      simp only [List.mem_filter, List.mem_range] at hj₀_mem
      have hfind_ne : ((List.range inp.numMachines).find? fun j ↦ adjAt inp.adj i j) ≠ none := by
        intro hnone
        have hfail := List.find?_eq_none.mp hnone j₀ (List.mem_range.mpr hj₀_mem.1)
        exact absurd hj₀_mem.2 hfail
      obtain ⟨j, hj_find⟩ := Option.ne_none_iff_exists'.mp hfind_ne
      rw [hj_find, Option.getD_some]
      have hmem := List.mem_of_find?_eq_some hj_find
      have hpred := List.find?_some hj_find
      simp only [List.mem_range] at hmem
      exact ⟨hmem, hpred⟩
    · have h2 : 2 ≤ degG inp.numMachines inp.adj i := by
        have hpos := hdegPos i hi
        omega
      simp only [beq_iff_eq, h1, ↓reduceIte]
      obtain ⟨j, hj_eq⟩ := Option.isSome_iff_exists.mp (hcov_fin i hi h2)
      rw [hj_eq, Option.getD_some]
      have hspec := hedge i j hj_eq
      exact ⟨hspec.2.1, hspec.2.2.2⟩
  · rw [phase2Assign, getD_map_range inp.numJobs _ 0 hi₁,
      getD_map_range inp.numJobs _ 0 hi₂] at heq
    have hne1 : degG inp.numMachines inp.adj i₁ ≠ 1 := by omega
    have hne2 : degG inp.numMachines inp.adj i₂ ≠ 1 := by omega
    simp only [beq_iff_eq, hne1, hne2, ↓reduceIte] at heq
    obtain ⟨j₁, hj₁⟩ := Option.isSome_iff_exists.mp (hcov_fin i₁ hi₁ hd₁)
    obtain ⟨j₂, hj₂⟩ := Option.isSome_iff_exists.mp (hcov_fin i₂ hi₂ hd₂)
    rw [hj₁, hj₂, Option.getD_some, Option.getD_some] at heq
    have hrm1 := (hsym i₁ j₁).mp hj₁
    have hrm2 := (hsym i₂ j₂).mp hj₂
    rw [heq, hrm2] at hrm1
    exact (Option.some.inj hrm1).symm

end Phase2Combinatorics

end PaperLib.Optimization.UnrelatedMachineRounding

