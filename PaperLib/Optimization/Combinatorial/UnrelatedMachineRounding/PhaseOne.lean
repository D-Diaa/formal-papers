/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Optimization.Combinatorial.UnrelatedMachineRounding.Basic

import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Common-Denominator Support Reduction over `ℚ` (Phase 1)

This module formalizes the algorithm and correctness proof for Phase 1 of the
Lenstra–Shmoys–Tardos (1990) LP rounding algorithm on finitely encoded rational instances over `ℚ`.
Starting from a common-denominator integer representation `(N₀, D₀)` of the fractional assignment
`x`, Phase 1 iterates `n * m` times: each step builds the support-restricted constraint matrix
`A_{p, E}`, computes a kernel basis via fraction-free Bareiss–Jordan elimination, clears
denominators, selects the minimum-ratio pivot by integer cross-multiplication, and updates `(N, D)`.
The accompanying bit-length bounds and deterministic multi-tape polynomial-time certificates are
proved in `PaperLib.Optimization.Combinatorial.UnrelatedMachineRounding.PhaseOneComplexity`.

## Main definitions

- `PaperLib.Optimization.UnrelatedMachineRounding.RationalRoundingInstance`: finitely encoded
  rational instance `(numJobs, numMachines, procTimes, capacities, assignment)`.
- `PaperLib.Optimization.UnrelatedMachineRounding.IsWellFormedFeasible`: rectangular shape,
  nonnegativity, and fractional feasibility predicate.
- `PaperLib.Optimization.UnrelatedMachineRounding.Phase1State`: common-denominator state
  `(numTable, denom)`.
- `PaperLib.Optimization.UnrelatedMachineRounding.initPhase1`, `supportList`,
  `constraintRatTable`, `phase1Step`, `phase1Run`, `phase1Support`: common-denominator support
  reduction algorithm.

## Main results

- `PaperLib.Optimization.UnrelatedMachineRounding.phase1Iterate_spec`: per-iterate feasibility,
  bounded numerators `N^{(t)}_{ij} ≤ D_t`, support inclusion, preserved machine loads, and the
  single-step kernel/support-decrease dichotomy for every step `t`.
- `PaperLib.Optimization.UnrelatedMachineRounding.phase1Support_spec`: final-iterate correctness,
  `ker (supportConstraintMap) = ⊥` at termination, and support graph equivalence under standard
  Lean axioms.

## References

- J. K. Lenstra, D. B. Shmoys, and É. Tardos, *Approximation algorithms for scheduling unrelated
  parallel machines*, Mathematical Programming **46** (1990), 259–271,
  `doi:10.1007/BF01585745`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Springer, 2012,
  `doi:10.1007/3-540-29297-7`.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003.
-/

public section

namespace PaperLib.Optimization.UnrelatedMachineRounding

open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

section Phase1Definitions

/-- Finitely encoded rational rounding instance `(n, m, p, C, x)` over `ℚ`. -/
@[ext]
structure RationalRoundingInstance where
  /-- Number of jobs `n`. -/
  numJobs : ℕ
  /-- Number of machines `m`. -/
  numMachines : ℕ
  /-- Row-major `n × m` rational processing-time table `p`. -/
  procTimes : List (List ℚ)
  /-- Rational machine capacity list `C` of length `m`. -/
  capacities : List ℚ
  /-- Row-major `n × m` rational fractional assignment table `x`. -/
  assignment : List (List ℚ)
  deriving Repr, DecidableEq

namespace RationalRoundingInstance

/-- Binary multi-tape encoding of `RationalRoundingInstance` with unary dimensions and framed
binary rational tables. -/
enc_structure enc : RationalRoundingInstance where
  numJobs : encUnary,
  numMachines : encUnary,
  procTimes : (encList (encList encRat)),
  capacities : (encList encRat),
  assignment : (encList (encList encRat))

end RationalRoundingInstance

/-- Total entry lookup `p_{ij}` in `inst.procTimes`, defaulting to `0`. -/
@[expose]
def procAt (inst : RationalRoundingInstance) (i j : ℕ) : ℚ :=
  (inst.procTimes.getD i []).getD j 0

/-- Total entry lookup `C_j` in `inst.capacities`, defaulting to `0`. -/
@[expose]
def capAt (inst : RationalRoundingInstance) (j : ℕ) : ℚ :=
  inst.capacities.getD j 0

/-- Total entry lookup `x_{ij}` in `inst.assignment`, defaulting to `0`. -/
@[expose]
def assignAt (inst : RationalRoundingInstance) (i j : ℕ) : ℚ :=
  (inst.assignment.getD i []).getD j 0

/-- Processing-time matrix view `Fin n → Fin m → ℚ`. -/
@[expose]
def procFun (inst : RationalRoundingInstance) : Fin inst.numJobs → Fin inst.numMachines → ℚ :=
  fun i j ↦ procAt inst i.val j.val

/-- Capacity vector view `Fin m → ℚ`. -/
@[expose]
def capFun (inst : RationalRoundingInstance) : Fin inst.numMachines → ℚ :=
  fun j ↦ capAt inst j.val

/-- Fractional assignment matrix view `Fin n → Fin m → ℚ`. -/
@[expose]
def assignFun (inst : RationalRoundingInstance) :
    Fin inst.numJobs → Fin inst.numMachines → ℚ :=
  fun i j ↦ assignAt inst i.val j.val

/-- Well-formedness and fractional feasibility of a rational rounding instance. -/
@[expose]
def IsWellFormedFeasible (inst : RationalRoundingInstance) : Prop :=
  inst.procTimes.length = inst.numJobs ∧
  (∀ r ∈ inst.procTimes, r.length = inst.numMachines) ∧
  inst.capacities.length = inst.numMachines ∧
  inst.assignment.length = inst.numJobs ∧
  (∀ r ∈ inst.assignment, r.length = inst.numMachines) ∧
  (∀ i : Fin inst.numJobs, ∀ j : Fin inst.numMachines, 0 ≤ procAt inst i.val j.val) ∧
  (∀ j : Fin inst.numMachines, 0 ≤ capAt inst j.val) ∧
  IsFeasibleFractional (procFun inst) (capFun inst) (assignFun inst)

/-- Common-denominator integer state `(N, D)` used in Phase 1. -/
@[ext]
structure Phase1State where
  /-- Row-major `n × m` table of integer numerators `N_{ij}`. -/
  numTable : List (List ℕ)
  /-- Positive common denominator `D`. -/
  denom : ℕ
  deriving Repr, DecidableEq

namespace Phase1State

/-- Binary multi-tape encoding of `Phase1State` using binary naturals `encNat`. -/
enc_structure enc : Phase1State where
  numTable : (encList (encList encNat)),
  denom : encNat

end Phase1State

/-- Rational fractional assignment matrix `N_{ij} / D` represented by a `Phase1State`. -/
@[expose]
def stateAssignFun (n m : ℕ) (st : Phase1State) : Fin n → Fin m → ℚ :=
  fun i j ↦ (((st.numTable.getD i.val []).getD j.val 0 : ℕ) : ℚ) / (st.denom : ℚ)

/-- Phase 1 initialization: compute `D₀ = ∏_{i,j} x_{ij}.den` and
`(N₀)_{ij} = max(x_{ij}.num, 0) * (D₀ / x_{ij}.den)`. -/
@[expose]
def initPhase1 (n m : ℕ) (x : List (List ℚ)) : Phase1State :=
  let entries := (List.range n).flatMap fun i ↦
    (List.range m).map fun j ↦ (x.getD i []).getD j 0
  let d0 := Cslib.LinearAlgebra.rowDenomProd entries
  let num0 := (List.range n).map fun i ↦
    (List.range m).map fun j ↦
      let q := (x.getD i []).getD j 0
      q.num.toNat * (d0 / q.den)
  ⟨num0, d0⟩

/-- Lexicographically ordered list of positive-support pairs `(i, j)` with `N_{ij} > 0`. -/
@[expose]
def supportList (n m : ℕ) (numTable : List (List ℕ)) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun i ↦ (List.range m).map fun j ↦ (i, j)).filter
    fun p ↦ decide (0 < (numTable.getD p.1 []).getD p.2 0)

/-- Support-restricted constraint matrix `A_{p, E}` of shape `(n + m) × E.length` as a
`RatTable`. -/
@[expose]
def constraintRatTable (n m : ℕ) (proc : List (List ℚ)) (E : List (ℕ × ℕ)) :
    Cslib.LinearAlgebra.RatTable :=
  let jobRows := (List.range n).map fun i ↦
    E.map fun e ↦ if e.1 == i then (1 : ℚ) else 0
  let machRows := (List.range m).map fun j ↦
    E.map fun e ↦ if e.2 == j then (proc.getD e.1 []).getD j 0 else 0
  ⟨n + m, E.length, jobRows ++ machRows⟩

/-- Single common-denominator pivot step of Phase 1. -/
@[expose]
def phase1Step (n m : ℕ) (proc : List (List ℚ)) (st : Phase1State) : Phase1State :=
  let E := supportList n m st.numTable
  let basis := Cslib.LinearAlgebra.ratKernelBasis (constraintRatTable n m proc E)
  basis.head?.elim st fun d ↦
    let dInt := Cslib.LinearAlgebra.clearRow d
    let negIdxs := (List.range E.length).filter fun r ↦ decide (dInt.getD r 0 < 0)
    negIdxs.head?.elim st fun r0 ↦
      let rStar := negIdxs.foldl (fun best r ↦
        let eBest := E.getD best (0, 0)
        let eCur := E.getD r (0, 0)
        let nBest := (st.numTable.getD eBest.1 []).getD eBest.2 0
        let nCur := (st.numTable.getD eCur.1 []).getD eCur.2 0
        let qBest := (-dInt.getD best 0).toNat
        let qCur := (-dInt.getD r 0).toNat
        if decide (nCur * qBest < nBest * qCur) then r else best) r0
      let eStar := E.getD rStar (0, 0)
      let nStar := (st.numTable.getD eStar.1 []).getD eStar.2 0
      let qStar := (-dInt.getD rStar 0).toNat
      let d' := st.denom * qStar
      let pairs := E.zip dInt
      let num' := (List.range n).map fun i ↦
        (List.range m).map fun j ↦
          let nIJ := (st.numTable.getD i []).getD j 0
          let entryOpt := pairs.find? fun p ↦ (p.1.1 == i) && (p.1.2 == j)
          entryOpt.elim 0 fun p ↦
            (Int.ofNat (nIJ * qStar) + Int.ofNat nStar * p.2).toNat
      ⟨num', d'⟩

/-- Phase 1 common-denominator loop running `n * m` pivot steps. -/
@[expose]
def phase1Run (n m : ℕ) (proc x : List (List ℚ)) : Phase1State :=
  (phase1Step n m proc)^[n * m] (initPhase1 n m x)

/-- Final `n × m` Boolean support matrix output by Phase 1. -/
@[expose]
def phase1Support (n m : ℕ) (proc x : List (List ℚ)) : List (List Bool) :=
  let st := phase1Run n m proc x
  (List.range n).map fun i ↦
    (List.range m).map fun j ↦
      decide (0 < (st.numTable.getD i []).getD j 0)

end Phase1Definitions

section Phase1SizeHelpers

/-- Row count of `constraintRatTable`. -/
@[simp]
theorem constraintRatTable_numRows (n m : ℕ) (proc : List (List ℚ)) (E : List (ℕ × ℕ)) :
    (constraintRatTable n m proc E).numRows = n + m :=
  rfl

/-- Column count of `constraintRatTable`. -/
@[simp]
theorem constraintRatTable_numCols (n m : ℕ) (proc : List (List ℚ)) (E : List (ℕ × ℕ)) :
    (constraintRatTable n m proc E).numCols = E.length :=
  rfl

/-- Job-row matrix entry of `constraintRatTable`. -/
theorem constraintRatTable_toMatrix_inl {n m : ℕ} {proc : List (List ℚ)}
    {E : List (ℕ × ℕ)} (i : Fin n) (r : Fin E.length) :
    (constraintRatTable n m proc E).toMatrix ⟨i.val, by simp; omega⟩
      ⟨r.val, by simp⟩ =
      if E[r.val].1 == i.val then 1 else 0 := by
  rw [Cslib.RowTable.toMatrix_apply]
  dsimp only [Cslib.RowTable.entry, constraintRatTable]
  have hi : i.val < ((List.range n).map fun i' ↦ E.map fun e ↦
      if e.1 == i' then (1 : ℚ) else 0).length := by simp
  have houter : i.val < (((List.range n).map fun i' ↦ E.map fun e ↦
      if e.1 == i' then (1 : ℚ) else 0) ++ (List.range m).map fun j ↦
      E.map fun e ↦ if e.2 == j then (proc.getD e.1 []).getD j 0 else 0).length := by
    simp; omega
  rw [List.getD_eq_getElem _ _ houter, List.getElem_append_left hi]
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp [r.isLt])]
  simp

/-- Machine-row matrix entry of `constraintRatTable`. -/
theorem constraintRatTable_toMatrix_inr {n m : ℕ} {proc : List (List ℚ)}
    {E : List (ℕ × ℕ)} (j : Fin m) (r : Fin E.length) :
    (constraintRatTable n m proc E).toMatrix ⟨n + j.val, by simp⟩
      ⟨r.val, by simp⟩ =
      if E[r.val].2 == j.val then (proc.getD E[r.val].1 []).getD j.val 0 else 0 := by
  rw [Cslib.RowTable.toMatrix_apply]
  dsimp only [Cslib.RowTable.entry, constraintRatTable]
  have hlen : ((List.range n).map fun i' ↦ E.map fun e ↦
      if e.1 == i' then (1 : ℚ) else 0).length = n := by simp
  have houter : n + j.val < (((List.range n).map fun i' ↦ E.map fun e ↦
      if e.1 == i' then (1 : ℚ) else 0) ++ (List.range m).map fun j' ↦
      E.map fun e ↦ if e.2 == j' then (proc.getD e.1 []).getD j' 0 else 0).length := by
    simp
  rw [List.getD_eq_getElem _ _ houter, List.getElem_append_right (by omega)]
  simp only [hlen, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp [r.isLt])]
  simp

private theorem length_flatMap_range_map {α : Type*} (n m : ℕ) (f : ℕ → ℕ → α) :
    ((List.range n).flatMap fun i ↦ (List.range m).map (f i)).length = n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
      List.length_range, Nat.succ_mul]

/-- The support edge list has length at most `n * m`. -/
theorem supportList_length_le (n m : ℕ) (numTable : List (List ℕ)) :
    (supportList n m numTable).length ≤ n * m :=
  (List.length_filter_le _ _).trans (length_flatMap_range_map n m Prod.mk).le

private theorem supportList_nodup (n m : ℕ) (numTable : List (List ℕ)) :
    (supportList n m numTable).Nodup := by
  refine List.Nodup.filter _ ?_
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro i _
    exact List.Nodup.map (fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2) List.nodup_range
  · refine List.nodup_range.imp fun {i₁ i₂} hne ↦ List.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [List.mem_map, List.mem_range] at hp₁ hp₂
    obtain ⟨j₁, _, rfl⟩ := hp₁
    obtain ⟨j₂, _, hEq⟩ := hp₂
    exact hne (Prod.ext_iff.mp hEq).1.symm

private theorem mem_supportList_iff {n m : ℕ} {numTable : List (List ℕ)} {p : ℕ × ℕ} :
    p ∈ supportList n m numTable ↔
      p.1 < n ∧ p.2 < m ∧ 0 < (numTable.getD p.1 []).getD p.2 0 := by
  rcases p with ⟨i, j⟩
  simp [supportList, and_assoc]

private theorem mem_ratKernelBasis_length (M : Cslib.LinearAlgebra.RatTable) {v : List ℚ}
    (hv : v ∈ Cslib.LinearAlgebra.ratKernelBasis M) : v.length = M.numCols := by
  simp only [Cslib.LinearAlgebra.ratKernelBasis, Cslib.LinearAlgebra.rationalElim,
    List.mem_map] at hv
  obtain ⟨j, _, rfl⟩ := hv
  simp only [Cslib.LinearAlgebra.buildKernelVec, List.length_map, List.length_range]
  exact (Cslib.LinearAlgebra.bareissElim_inv
    (Cslib.LinearAlgebra.clearDenoms_wellFormed M)).dims.2

private theorem rowDenomProd_le_pow_nat {r : List ℚ} {B : ℕ} (hB : ∀ q ∈ r, q.den ≤ B) :
    Cslib.LinearAlgebra.rowDenomProd r ≤ B ^ r.length := by
  rw [show Cslib.LinearAlgebra.rowDenomProd r = (r.map Rat.den).prod by
    simp [Cslib.LinearAlgebra.rowDenomProd, List.prod_eq_foldl, List.foldl_map]]
  induction r with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hB q (by simp)) (ih fun q' hq' ↦ hB q' (by simp [hq']))

/-- Shape and arithmetic magnitude bounds for `initPhase1` under a uniform entry bound `B`. -/
theorem initPhase1_size_bounds {n m B : ℕ} {x : List (List ℚ)}
    (hx : ∀ i < n, ∀ j < m,
      ((x.getD i []).getD j 0).num.natAbs ≤ B ∧ ((x.getD i []).getD j 0).den ≤ B) :
    let st := initPhase1 n m x
    st.numTable.length = n ∧
    (∀ row ∈ st.numTable, row.length = m) ∧
    st.denom ≤ B ^ (n * m) ∧
    ∀ row ∈ st.numTable, ∀ a ∈ row, a ≤ B ^ (n * m + 1) := by
  dsimp only [initPhase1]
  let entries := (List.range n).flatMap fun i ↦ (List.range m).map fun j ↦ (x.getD i []).getD j 0
  let d0 := Cslib.LinearAlgebra.rowDenomProd entries
  have hd0_le : d0 ≤ B ^ (n * m) := by
    have h1 := rowDenomProd_le_pow_nat (r := entries) (B := B) fun q hq ↦ by
      simp only [entries, List.mem_flatMap, List.mem_map, List.mem_range] at hq
      obtain ⟨i, hi, j, hj, rfl⟩ := hq; exact (hx i hi j hj).2
    rwa [length_flatMap_range_map] at h1
  refine ⟨by simp, ?_, hd0_le, ?_⟩
  · intro row hrow
    simp only [List.mem_map, List.mem_range] at hrow; obtain ⟨_, _, rfl⟩ := hrow; simp
  · intro row hrow a ha
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨i, hi, rfl⟩ := hrow
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    set q := (x.getD i []).getD j 0
    have hnum_le : q.num.toNat ≤ B := by have h1 : q.num.natAbs ≤ B := (hx i hi j hj).1; omega
    exact (Nat.mul_le_mul hnum_le ((Nat.div_le_self d0 q.den).trans hd0_le)).trans_eq
      (pow_succ' B (n * m)).symm

end Phase1SizeHelpers

section Phase1Combinatorics

private def Phase1Inv (inst : RationalRoundingInstance) (st : Phase1State) : Prop :=
  st.numTable.length = inst.numJobs ∧
  (∀ r ∈ st.numTable, r.length = inst.numMachines) ∧
  0 < st.denom ∧
  IsFeasibleFractional (procFun inst) (capFun inst)
    (stateAssignFun inst.numJobs inst.numMachines st) ∧
  supportEdges (stateAssignFun inst.numJobs inst.numMachines st) ⊆
    supportEdges (assignFun inst) ∧
  (∀ j : Fin inst.numMachines,
    ∑ i : Fin inst.numJobs,
      procFun inst i j * stateAssignFun inst.numJobs inst.numMachines st i j =
      ∑ i : Fin inst.numJobs, procFun inst i j * assignFun inst i j)

private theorem initPhase1_inv (inst : RationalRoundingInstance) (hwf : IsWellFormedFeasible inst) :
    Phase1Inv inst (initPhase1 inst.numJobs inst.numMachines inst.assignment) := by
  let entries := (List.range inst.numJobs).flatMap fun i ↦
    (List.range inst.numMachines).map fun j ↦ (inst.assignment.getD i []).getD j 0
  let d0 := Cslib.LinearAlgebra.rowDenomProd entries
  have hd0_pos : 0 < d0 := Cslib.LinearAlgebra.rowDenomProd_pos entries
  have hx_nonneg : ∀ i : Fin inst.numJobs, ∀ j : Fin inst.numMachines,
      0 ≤ (assignAt inst i.val j.val).num := by
    intro i j
    exact Rat.num_nonneg.mpr (hwf.2.2.2.2.2.2.2.1 i j)
  have hmem_entries : ∀ (i : Fin inst.numJobs) (j : Fin inst.numMachines),
      assignAt inst i.val j.val ∈ entries := by
    intro i j
    simp only [entries, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨i.val, i.isLt, j.val, j.isLt, rfl⟩
  have hstate_eq : stateAssignFun inst.numJobs inst.numMachines
      (initPhase1 inst.numJobs inst.numMachines inst.assignment) = assignFun inst := by
    ext i j
    simp only [stateAssignFun, initPhase1, assignFun, assignAt]
    have hrow1 : ((List.range inst.numJobs).map fun i ↦ (List.range inst.numMachines).map fun j ↦
          ((inst.assignment.getD i []).getD j 0).num.toNat *
            (d0 / ((inst.assignment.getD i []).getD j 0).den)).getD i.val [] =
        (List.range inst.numMachines).map fun j ↦
          ((inst.assignment.getD i.val []).getD j 0).num.toNat *
            (d0 / ((inst.assignment.getD i.val []).getD j 0).den) := by
      rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    rw [hrow1, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
    set q := (inst.assignment.getD i.val []).getD j.val 0
    have hq_nonneg : 0 ≤ q.num := hx_nonneg i j
    have hdvd : q.den ∣ d0 := Cslib.LinearAlgebra.den_dvd_rowDenomProd (hmem_entries i j)
    have hnum_cast : (q.num.toNat : ℚ) = (q.num : ℚ) := by
      have : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hq_nonneg
      exact_mod_cast this
    have hdiv_cast : ((d0 / q.den : ℕ) : ℚ) = (d0 : ℚ) / (q.den : ℚ) :=
      Nat.cast_div hdvd (Nat.cast_ne_zero.mpr q.den_nz)
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    change ((q.num.toNat * (d0 / q.den) : ℕ) : ℚ) / (d0 : ℚ) = q
    rw [Nat.cast_mul, hnum_cast, hdiv_cast]
    have hd0_ne : (d0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0_pos.ne'
    calc
      (q.num : ℚ) * ((d0 : ℚ) / (q.den : ℚ)) / (d0 : ℚ)
          = ((q.num : ℚ) / (q.den : ℚ)) * ((d0 : ℚ) / (d0 : ℚ)) := by ring
      _ = q * 1 := by rw [hq_eq, div_self hd0_ne]
      _ = q := mul_one q
  refine ⟨by simp [initPhase1], ?_, hd0_pos, ?_, ?_, ?_⟩
  · intro r hr
    simp only [initPhase1, List.mem_map, List.mem_range] at hr
    obtain ⟨i, _, rfl⟩ := hr
    simp
  · rw [hstate_eq]
    exact hwf.2.2.2.2.2.2.2
  · rw [hstate_eq]
  · intro j
    rw [hstate_eq]

private theorem supportList_eq_supportEdges_iff {n m : ℕ} {st : Phase1State} (hd : 0 < st.denom) :
    ∀ (i : Fin n) (j : Fin m),
      (i.val, j.val) ∈ supportList n m st.numTable ↔
        (i, j) ∈ supportEdges (stateAssignFun n m st) := by
  intro i j
  rw [mem_supportList_iff, mem_supportEdges, stateAssignFun]
  refine ⟨fun ⟨_, _, hpos⟩ ↦ ?_, fun hpos ↦ ⟨i.isLt, j.isLt, ?_⟩⟩
  · exact div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hd)
  · refine Nat.pos_of_ne_zero fun hz ↦ ?_
    rw [hz] at hpos
    simp at hpos

private theorem supportConstraintMap_ker_iff {n m : ℕ} {proc : List (List ℚ)}
    {st : Phase1State} (hd : 0 < st.denom)
    (p : Fin n → Fin m → ℚ)
    (hp : ∀ (i : Fin n) (j : Fin m), p i j = (proc.getD i.val []).getD j.val 0)
    (x : Fin n → Fin m → ℚ)
    (hx : x = stateAssignFun n m st) :
    let E := supportList n m st.numTable
    let A := (constraintRatTable n m proc E).toMatrix
    ∃ (σ : Fin E.length ≃ ↥(supportEdges x)),
      (∀ r : Fin E.length,
        ((σ r).1.1.val, (σ r).1.2.val) = E[r.val]) ∧
      (∀ v : Fin E.length → ℚ,
        v ∈ LinearMap.ker A.mulVecLin ↔
          (v ∘ σ.symm) ∈ LinearMap.ker (supportConstraintMap p (supportEdges x))) := by
  intro E A
  have hmem : ∀ r : Fin E.length,
      (E[r.val].1 < n ∧ E[r.val].2 < m) ∧
      (⟨E[r.val].1, (mem_supportList_iff.mp (List.getElem_mem r.isLt)).1⟩,
       ⟨E[r.val].2, (mem_supportList_iff.mp (List.getElem_mem r.isLt)).2.1⟩) ∈
        supportEdges x := by
    intro r
    have h := mem_supportList_iff.mp (List.getElem_mem r.isLt)
    refine ⟨⟨h.1, h.2.1⟩, ?_⟩
    rw [hx]
    exact (supportList_eq_supportEdges_iff hd ⟨E[r.val].1, h.1⟩ ⟨E[r.val].2, h.2.1⟩).mp
      (List.getElem_mem r.isLt)
  let toFun : Fin E.length → ↥(supportEdges x) := fun r ↦
    ⟨(⟨E[r.val].1, (hmem r).1.1⟩, ⟨E[r.val].2, (hmem r).1.2⟩), (hmem r).2⟩
  let invFun : ↥(supportEdges x) → Fin E.length := fun e ↦
    ⟨E.idxOf (e.1.1.val, e.1.2.val), by
      apply List.idxOf_lt_length_iff.mpr
      have he : 0 < stateAssignFun n m st e.1.1 e.1.2 := by
        rw [← hx]
        exact mem_supportEdges.mp e.2
      exact (supportList_eq_supportEdges_iff hd e.1.1 e.1.2).mpr (mem_supportEdges.mpr he)⟩
  have hnodup : E.Nodup := supportList_nodup n m st.numTable
  let σ : Fin E.length ≃ ↥(supportEdges x) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun r ↦ by
        ext
        exact hnodup.idxOf_getElem r.val r.isLt
      right_inv := fun e ↦ by
        ext <;> simp [toFun, invFun, List.getElem_idxOf] }
  refine ⟨σ, fun r ↦ rfl, fun v ↦ ?_⟩
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    ext s
    cases s with
    | inl i =>
      rw [supportConstraintMap_inl]
      have hrow := congrFun hv ⟨i.val, by simp [constraintRatTable]; omega⟩
      simp only [Pi.zero_apply] at hrow
      change dotProduct (A ⟨i.val, by simp [constraintRatTable]; omega⟩) v = 0 at hrow
      suffices hsum : (∑ e : ↥(supportEdges x), if e.1.1 = i then (v ∘ σ.symm) e else 0) =
          dotProduct (A ⟨i.val, by simp [constraintRatTable]; omega⟩) v from hsum.trans hrow
      dsimp only [dotProduct]
      refine Fintype.sum_equiv σ.symm
        (fun e ↦ if e.1.1 = i then (v ∘ σ.symm) e else 0)
        (fun r ↦ A ⟨i.val, by simp [constraintRatTable]; omega⟩ r * v r) fun e ↦ ?_
      dsimp only [Function.comp_apply]
      have hEntry : A ⟨i.val, by simp [constraintRatTable]; omega⟩
          ⟨(σ.symm e).val, by simp [constraintRatTable]⟩ =
          if E[(σ.symm e).val].1 == i.val then 1 else 0 :=
        @constraintRatTable_toMatrix_inl n m proc E i (σ.symm e)
      change (if e.1.1 = i then v (σ.symm e) else 0) =
        A ⟨i.val, by simp [constraintRatTable]; omega⟩
          ⟨(σ.symm e).val, by simp [constraintRatTable]⟩ * v (σ.symm e)
      rw [hEntry]
      have hσe : (e.1.1.val, e.1.2.val) = E[(σ.symm e).val] :=
        (congrArg (fun u ↦ (u.1.1.val, u.1.2.val)) (σ.apply_symm_apply e)).symm
      rw [← hσe]
      by_cases h : e.1.1 = i
      · simp [h]
      · have hne : e.1.1.val ≠ i.val := fun hc ↦ h (Fin.ext hc)
        simp [h, hne]
    | inr j =>
      rw [supportConstraintMap_inr]
      have hrow := congrFun hv ⟨n + j.val, by simp [constraintRatTable]⟩
      simp only [Pi.zero_apply] at hrow
      change dotProduct (A ⟨n + j.val, by simp [constraintRatTable]⟩) v = 0 at hrow
      suffices hsum :
          (∑ e : ↥(supportEdges x), if e.1.2 = j then p e.1.1 j * (v ∘ σ.symm) e else 0) =
          dotProduct (A ⟨n + j.val, by simp [constraintRatTable]⟩) v from hsum.trans hrow
      dsimp only [dotProduct]
      refine Fintype.sum_equiv σ.symm
        (fun e ↦ if e.1.2 = j then p e.1.1 j * (v ∘ σ.symm) e else 0)
        (fun r ↦ A ⟨n + j.val, by simp [constraintRatTable]⟩ r * v r) fun e ↦ ?_
      dsimp only [Function.comp_apply]
      have hEntry : A ⟨n + j.val, by simp [constraintRatTable]⟩
          ⟨(σ.symm e).val, by simp [constraintRatTable]⟩ =
          if E[(σ.symm e).val].2 == j.val then
            (proc.getD E[(σ.symm e).val].1 []).getD j.val 0
          else 0 :=
        @constraintRatTable_toMatrix_inr n m proc E j (σ.symm e)
      change (if e.1.2 = j then p e.1.1 j * v (σ.symm e) else 0) =
        A ⟨n + j.val, by simp [constraintRatTable]⟩
          ⟨(σ.symm e).val, by simp [constraintRatTable]⟩ * v (σ.symm e)
      rw [hEntry]
      have hσe : (e.1.1.val, e.1.2.val) = E[(σ.symm e).val] :=
        (congrArg (fun u ↦ (u.1.1.val, u.1.2.val)) (σ.apply_symm_apply e)).symm
      rw [← hσe]
      by_cases h : e.1.2 = j
      · simp [h, hp e.1.1 j]
      · have hne : e.1.2.val ≠ j.val := fun hc ↦ h (Fin.ext hc)
        simp [h, hne]
  · intro hv
    ext r_idx
    have hr_lt : r_idx.val < n + m := by simpa [A, constraintRatTable] using r_idx.isLt
    simp only [Pi.zero_apply]
    by_cases hi : r_idx.val < n
    · have hrow := congrFun hv (Sum.inl ⟨r_idx.val, hi⟩)
      rw [supportConstraintMap_inl] at hrow
      simp only [Pi.zero_apply] at hrow
      change dotProduct (A r_idx) v = 0
      rw [← hrow]
      dsimp only [dotProduct]
      refine Fintype.sum_equiv σ _ _ fun r ↦ ?_
      dsimp only [Function.comp_apply]
      rw [σ.symm_apply_apply r]
      have heq := @constraintRatTable_toMatrix_inl n m proc E ⟨r_idx.val, hi⟩ r
      change A r_idx r * v r = if (σ r).1.1 = ⟨r_idx.val, hi⟩ then v r else 0
      have hr_eq : r_idx = ⟨r_idx.val, by simp [constraintRatTable]; omega⟩ := Fin.ext rfl
      rw [show A r_idx r = (constraintRatTable n m proc E).toMatrix
        ⟨r_idx.val, by simp [constraintRatTable]; omega⟩
        ⟨r.val, by simp [constraintRatTable]⟩ from rfl, heq]
      change (if E[r.val].1 == r_idx.val then (1 : ℚ) else 0) * v r =
        if (⟨E[r.val].1, _⟩ : Fin n) = ⟨r_idx.val, hi⟩ then v r else 0
      by_cases h : E[r.val].1 = r_idx.val
      · simp [h]
      · simp [h, Fin.ext_iff]
    · have hj : r_idx.val - n < m := by omega
      have hrow := congrFun hv (Sum.inr ⟨r_idx.val - n, hj⟩)
      rw [supportConstraintMap_inr] at hrow
      simp only [Pi.zero_apply] at hrow
      change dotProduct (A r_idx) v = 0
      rw [← hrow]
      dsimp only [dotProduct]
      refine Fintype.sum_equiv σ _ _ fun r ↦ ?_
      dsimp only [Function.comp_apply]
      rw [σ.symm_apply_apply r]
      have heq := @constraintRatTable_toMatrix_inr n m proc E ⟨r_idx.val - n, hj⟩ r
      have hsplit : n + (r_idx.val - n) = r_idx.val := by omega
      change A r_idx r * v r = if (σ r).1.2 = ⟨r_idx.val - n, hj⟩ then p (σ r).1.1 _ * v r else 0
      have hA : A r_idx r = (constraintRatTable n m proc E).toMatrix
          ⟨n + (r_idx.val - n), by simp [constraintRatTable, hj]⟩
          ⟨r.val, by simp [constraintRatTable]⟩ := by
        congr 1; exact Fin.ext (by simp [hsplit])
      rw [hA, heq]
      change (if E[r.val].2 == r_idx.val - n then (proc.getD E[r.val].1 []).getD (r_idx.val - n) 0
          else 0) * v r =
        if (⟨E[r.val].2, _⟩ : Fin m) = ⟨r_idx.val - n, hj⟩ then
          p ⟨E[r.val].1, _⟩ ⟨r_idx.val - n, hj⟩ * v r
        else 0
      by_cases h : E[r.val].2 = r_idx.val - n
      · simp [h, hp]
      · simp [h, Fin.ext_iff]

private theorem foldl_min_ratio {α : Type*} (f : α → ℕ × ℕ) (l : List α) (a₀ : α)
    (hpos : ∀ a ∈ a₀ :: l, 0 < (f a).2) :
    let best := l.foldl
      (fun b a ↦ if decide ((f a).1 * (f b).2 < (f b).1 * (f a).2) then a else b) a₀
    best ∈ a₀ :: l ∧ ∀ a ∈ a₀ :: l, (f best).1 * (f a).2 ≤ (f a).1 * (f best).2 := by
  induction l generalizing a₀ with
  | nil =>
    simp
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · have hpos' : ∀ a ∈ x :: xs, 0 < (f a).2 := fun a ha ↦ hpos a (by simp [ha])
      obtain ⟨hmem, hmin⟩ := ih x hpos'
      refine ⟨List.mem_cons_of_mem a₀ hmem, fun a ha ↦ ?_⟩
      rcases List.mem_cons.mp ha with ha_eq | ha'
      · rw [ha_eq]
        have hx := hmin x (by simp)
        have hlt' : (f x).1 * (f a₀).2 < (f a₀).1 * (f x).2 := by simpa using hlt
        set b := xs.foldl _ x
        have hb2 : 0 < (f b).2 := hpos' b hmem
        have h1 : (f b).1 * (f x).2 * (f a₀).2 ≤ (f x).1 * (f b).2 * (f a₀).2 :=
          Nat.mul_le_mul_right _ hx
        have h2 : (f x).1 * (f a₀).2 * (f b).2 ≤ (f a₀).1 * (f x).2 * (f b).2 :=
          Nat.mul_le_mul_right _ hlt'.le
        have h3 : (f b).1 * (f a₀).2 * (f x).2 ≤ (f a₀).1 * (f b).2 * (f x).2 := by
          linarith
        exact Nat.le_of_mul_le_mul_right h3 (hpos' x (by simp))
      · exact hmin a ha'
    · have hpos' : ∀ a ∈ a₀ :: xs, 0 < (f a).2 := fun a ha ↦ by
        rcases List.mem_cons.mp ha with ha_eq | ha'
        · rw [ha_eq]; exact hpos a₀ (by simp)
        · exact hpos a (by simp [ha'])
      obtain ⟨hmem, hmin⟩ := ih a₀ hpos'
      refine ⟨?_, fun a ha ↦ ?_⟩
      · rcases List.mem_cons.mp hmem with hm_eq | hmem'
        · rw [hm_eq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem a₀ (List.mem_cons_of_mem x hmem')
      · rcases List.mem_cons.mp ha with ha_eq | ha'
        · rw [ha_eq]; exact hmin a₀ (by simp)
        · rcases List.mem_cons.mp ha' with ha_eq' | ha''
          · rw [ha_eq']
            have hge : (f a₀).1 * (f x).2 ≤ (f x).1 * (f a₀).2 := by
              simpa using hlt
            have hx := hmin a₀ (by simp)
            set b := xs.foldl _ a₀
            have h1 : (f b).1 * (f a₀).2 * (f x).2 ≤ (f a₀).1 * (f b).2 * (f x).2 :=
              Nat.mul_le_mul_right _ hx
            have h2 : (f a₀).1 * (f x).2 * (f b).2 ≤ (f x).1 * (f a₀).2 * (f b).2 :=
              Nat.mul_le_mul_right _ hge
            have h3 : (f b).1 * (f x).2 * (f a₀).2 ≤ (f x).1 * (f b).2 * (f a₀).2 := by
              linarith
            exact Nat.le_of_mul_le_mul_right h3 (hpos a₀ (by simp))
          · exact hmin a (by simp [ha''])

private theorem phase1Step_cons_update (inst : RationalRoundingInstance)
    {st st' : Phase1State} (hinv : Phase1Inv inst st)
    (dInt : List ℤ)
    (hdInt_len : dInt.length = (supportList inst.numJobs inst.numMachines st.numTable).length)
    (σ : Fin (supportList inst.numJobs inst.numMachines st.numTable).length ≃
      ↥(supportEdges (stateAssignFun inst.numJobs inst.numMachines st)))
    (hσE : ∀ r : Fin (supportList inst.numJobs inst.numMachines st.numTable).length,
      ((σ r).1.1.val, (σ r).1.2.val) =
        (supportList inst.numJobs inst.numMachines st.numTable)[r.val]'r.isLt)
    (hkerS_mem :
      ((fun r : Fin (supportList inst.numJobs inst.numMachines st.numTable).length ↦
          ((dInt.getD r.val 0 : ℤ) : ℚ)) ∘ σ.symm) ∈
        LinearMap.ker (supportConstraintMap (procFun inst)
          (supportEdges (stateAssignFun inst.numJobs inst.numMachines st))))
    (rStar : ℕ)
    (hrStar_lt : rStar < (supportList inst.numJobs inst.numMachines st.numTable).length)
    (hrStar_neg : dInt.getD rStar 0 < 0)
    (hrStar_min : ∀ r : ℕ, r < (supportList inst.numJobs inst.numMachines st.numTable).length →
      dInt.getD r 0 < 0 →
      (let E := supportList inst.numJobs inst.numMachines st.numTable
       let eStar := E.getD rStar (0, 0)
       let nStar := (st.numTable.getD eStar.1 []).getD eStar.2 0
       let qStar := (-dInt.getD rStar 0).toNat
       let e := E.getD r (0, 0)
       nStar * (-dInt.getD r 0).toNat ≤ (st.numTable.getD e.1 []).getD e.2 0 * qStar))
    (hst'_eq : st' =
      (let E := supportList inst.numJobs inst.numMachines st.numTable
       let eStar := E.getD rStar (0, 0)
       let nStar := (st.numTable.getD eStar.1 []).getD eStar.2 0
       let qStar := (-dInt.getD rStar 0).toNat
       ⟨(List.range inst.numJobs).map fun i ↦ (List.range inst.numMachines).map fun j ↦
          let nIJ := (st.numTable.getD i []).getD j 0
          let entryOpt := (E.zip dInt).find? fun p ↦ (p.1.1 == i) && (p.1.2 == j)
          entryOpt.elim 0 fun p ↦
            (Int.ofNat (nIJ * qStar) + Int.ofNat nStar * p.2).toNat,
        st.denom * qStar⟩)) :
    Phase1Inv inst st' ∧
    (LinearMap.ker (supportConstraintMap (procFun inst)
      (supportEdges (stateAssignFun inst.numJobs inst.numMachines st))) = ⊥ ∧ st' = st ∨
     (supportEdges (stateAssignFun inst.numJobs inst.numMachines st')).card <
       (supportEdges (stateAssignFun inst.numJobs inst.numMachines st)).card) := by
  let n := inst.numJobs
  let m := inst.numMachines
  let E := supportList n m st.numTable
  let vInt : Fin E.length → ℚ := fun r ↦ ((dInt.getD r.val 0 : ℤ) : ℚ)
  let eStar := E.getD rStar (0, 0)
  let nStar := (st.numTable.getD eStar.1 []).getD eStar.2 0
  let qStar := (-dInt.getD rStar 0).toNat
  have hqStar_pos : 0 < qStar := by omega
  have hqStar_cast : (qStar : ℤ) = -dInt.getD rStar 0 := Int.toNat_of_nonneg (by omega)
  let d' := st.denom * qStar
  have hd'_pos : 0 < d' := Nat.mul_pos hinv.2.2.1 hqStar_pos
  have hzip_find_none : ∀ (i : Fin n) (j : Fin m),
      (i.val, j.val) ∉ E →
      ((E.zip dInt).find? fun p ↦ (p.1.1 == i.val) && (p.1.2 == j.val)) = none := by
    intro i j hnot
    rw [List.find?_eq_none]
    intro p hp
    have hp1 : p.1 ∈ E := (List.of_mem_zip hp).1
    intro hbeq
    simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
    have hp_eq : p.1 = (i.val, j.val) := Prod.ext hbeq.1 hbeq.2
    exact hnot (hp_eq ▸ hp1)
  have hzip_find_some : ∀ r : Fin E.length,
      ((E.zip dInt).find? fun p ↦
        (p.1.1 == (E[r.val]'r.isLt).1) && (p.1.2 == (E[r.val]'r.isLt).2)) =
        some (E[r.val]'r.isLt, dInt[r.val]'(hdInt_len.symm ▸ r.isLt)) := by
    intro r
    have hnodup := supportList_nodup n m st.numTable
    have hmem_zip : (E[r.val]'r.isLt, dInt[r.val]'(hdInt_len.symm ▸ r.isLt)) ∈ E.zip dInt := by
      have hrl : r.val < (E.zip dInt).length := by
        rw [List.length_zip, hdInt_len, min_self]
        exact r.isLt
      have hz : (E[r.val]'r.isLt, dInt[r.val]'(hdInt_len.symm ▸ r.isLt)) =
          (E.zip dInt)[r.val]'hrl := by
        simp [List.getElem_zip]
      rw [hz]
      exact List.getElem_mem hrl
    have hne : ((E.zip dInt).find? fun p ↦
        (p.1.1 == (E[r.val]'r.isLt).1) && (p.1.2 == (E[r.val]'r.isLt).2)) ≠ none := by
      intro hn
      have h := List.find?_eq_none.mp hn
        (E[r.val]'r.isLt, dInt[r.val]'(hdInt_len.symm ▸ r.isLt)) hmem_zip
      simp at h
    obtain ⟨p, hp_eq⟩ := Option.ne_none_iff_exists'.mp hne
    have hp_mem := List.mem_of_find?_eq_some hp_eq
    have hp_pred := List.find?_some hp_eq
    simp only [Bool.and_eq_true, beq_iff_eq] at hp_pred
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp_mem
    have hkE : k < E.length := by
      rw [List.length_zip, hdInt_len, min_self] at hk
      exact hk
    rw [List.getElem_zip] at hpk
    have hEk : E[k]'hkE = E[r.val]'r.isLt := Prod.ext
      (by rw [← hpk] at hp_pred; exact hp_pred.1)
      (by rw [← hpk] at hp_pred; exact hp_pred.2)
    have hkr : k = r.val := (List.Nodup.getElem_inj_iff hnodup).mp hEk
    subst hkr
    rw [hp_eq, ← hpk]
  have hnonneg_update : ∀ r : Fin E.length,
      0 ≤ Int.ofNat ((st.numTable.getD (E[r.val]'r.isLt).1 []).getD
          (E[r.val]'r.isLt).2 0 * qStar) +
        Int.ofNat nStar * (dInt[r.val]'(hdInt_len.symm ▸ r.isLt)) := by
    intro r
    have hdI_lt : r.val < dInt.length := hdInt_len.symm ▸ r.isLt
    by_cases hr_neg : dInt[r.val]'hdI_lt < 0
    · have hr_negD : dInt.getD r.val 0 < 0 := by
        rwa [List.getD_eq_getElem dInt 0 hdI_lt]
      have hmin := hrStar_min r.val r.isLt hr_negD
      dsimp only at hmin
      rw [List.getD_eq_getElem E (0, 0) r.isLt, List.getD_eq_getElem dInt 0 hdI_lt] at hmin
      have hcast : ((-dInt[r.val]'hdI_lt).toNat : ℤ) = -dInt[r.val]'hdI_lt :=
        Int.toNat_of_nonneg (by omega)
      have hratZ : ((nStar * (-dInt[r.val]'hdI_lt).toNat : ℕ) : ℤ) ≤
          (((st.numTable.getD (E[r.val]'r.isLt).1 []).getD
            (E[r.val]'r.isLt).2 0 * qStar : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hmin
      rw [Nat.cast_mul, Nat.cast_mul, hcast] at hratZ
      calc (0 : ℤ)
          ≤ Int.ofNat ((st.numTable.getD (E[r.val]'r.isLt).1 []).getD
              (E[r.val]'r.isLt).2 0 * qStar) -
              Int.ofNat nStar * (-dInt[r.val]'hdI_lt) := by
            rw [Int.ofNat_eq_natCast, Nat.cast_mul, Int.ofNat_eq_natCast]
            exact Int.sub_nonneg.mpr hratZ
        _ = Int.ofNat ((st.numTable.getD (E[r.val]'r.isLt).1 []).getD
              (E[r.val]'r.isLt).2 0 * qStar) +
              Int.ofNat nStar * (dInt[r.val]'hdI_lt) := by
            rw [mul_neg, sub_neg_eq_add]
    · have hdge : 0 ≤ dInt[r.val]'hdI_lt := by omega
      have hmul1 : 0 ≤ (((st.numTable.getD (E[r.val]'r.isLt).1 []).getD
          (E[r.val]'r.isLt).2 0 * qStar : ℕ) : ℤ) := Int.natCast_nonneg _
      have hmul2 : 0 ≤ (nStar : ℤ) * dInt[r.val]'hdI_lt :=
        mul_nonneg (Int.natCast_nonneg _) hdge
      exact add_nonneg hmul1 hmul2
  have hstate_update : ∀ (i : Fin n) (j : Fin m),
      stateAssignFun n m st' i j =
        stateAssignFun n m st i j +
          if h : (i, j) ∈ supportEdges (stateAssignFun n m st) then
            ((nStar : ℚ) / ((st.denom : ℚ) * (qStar : ℚ))) *
              (vInt ∘ σ.symm) ⟨(i, j), h⟩
          else 0 := by
    intro i j
    rw [hst'_eq, stateAssignFun]
    dsimp only
    have hrow_map : ((List.range n).map fun i ↦ (List.range m).map fun j ↦
          let nIJ := (st.numTable.getD i []).getD j 0
          let entryOpt := (E.zip dInt).find? fun p ↦ (p.1.1 == i) && (p.1.2 == j)
          entryOpt.elim 0 fun p ↦
            (Int.ofNat (nIJ * qStar) + Int.ofNat nStar * p.2).toNat).getD i.val [] =
        (List.range m).map fun j ↦
          let nIJ := (st.numTable.getD i.val []).getD j 0
          let entryOpt := (E.zip dInt).find? fun p ↦ (p.1.1 == i.val) && (p.1.2 == j)
          entryOpt.elim 0 fun p ↦
            (Int.ofNat (nIJ * qStar) + Int.ofNat nStar * p.2).toNat := by
      rw [List.getD_eq_getElem _ _ (by simp [n, i.isLt]), List.getElem_map, List.getElem_range]
    rw [hrow_map, List.getD_eq_getElem _ _ (by simp [m, j.isLt]),
      List.getElem_map, List.getElem_range]
    by_cases hE_mem : (i, j) ∈ supportEdges (stateAssignFun n m st)
    · simp only [hE_mem, ↓reduceDIte]
      let r := σ.symm ⟨(i, j), hE_mem⟩
      have hr_E : E[r.val]'r.isLt = (i.val, j.val) := by
        have := σ.apply_symm_apply ⟨(i, j), hE_mem⟩
        have h1 := hσE r
        rw [this] at h1
        exact h1.symm
      have hfind := hzip_find_some r
      rw [hr_E] at hfind
      rw [hfind]
      simp only [Option.elim_some]
      have hnonneg := hnonneg_update r
      have hnat_cast :
          (((Int.ofNat ((st.numTable.getD i.val []).getD j.val 0 * qStar) +
              Int.ofNat nStar * (dInt[r.val]'(hdInt_len.symm ▸ r.isLt))).toNat : ℕ) : ℚ) =
            (((st.numTable.getD i.val []).getD j.val 0 : ℕ) : ℚ) * (qStar : ℚ) +
              (nStar : ℚ) * (dInt[r.val]'(hdInt_len.symm ▸ r.isLt) : ℚ) := by
        have hz : ((Int.ofNat ((st.numTable.getD i.val []).getD j.val 0 * qStar) +
            Int.ofNat nStar * (dInt[r.val]'(hdInt_len.symm ▸ r.isLt))).toNat : ℤ) =
            Int.ofNat ((st.numTable.getD i.val []).getD j.val 0 * qStar) +
              Int.ofNat nStar * (dInt[r.val]'(hdInt_len.symm ▸ r.isLt)) :=
          Int.toNat_of_nonneg (by simpa [hr_E] using hnonneg)
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hz
        have hq := congrArg (Int.cast (R := ℚ)) hz
        push_cast at hq ⊢
        exact hq
      rw [hnat_cast]
      have hd_ne : (st.denom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hinv.2.2.1.ne'
      have hq_ne : (qStar : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqStar_pos.ne'
      have hv_eq : (vInt ∘ σ.symm) ⟨(i, j), hE_mem⟩ =
          (dInt[r.val]'(hdInt_len.symm ▸ r.isLt) : ℚ) := by
        change ((dInt.getD r.val 0 : ℤ) : ℚ) =
          (dInt[r.val]'(hdInt_len.symm ▸ r.isLt) : ℚ)
        rw [List.getD_eq_getElem dInt 0 (hdInt_len.symm ▸ r.isLt)]
      rw [hv_eq, stateAssignFun]
      change ((((st.numTable.getD i.val []).getD j.val 0 : ℕ) : ℚ) * (qStar : ℚ) +
          (nStar : ℚ) * (dInt[r.val]'(hdInt_len.symm ▸ r.isLt) : ℚ)) /
          ((st.denom * qStar : ℕ) : ℚ) = _
      push_cast
      field_simp [hd_ne, hq_ne]
    · simp only [hE_mem, ↓reduceDIte]
      have hnotE : (i.val, j.val) ∉ E := by
        intro hc
        exact hE_mem ((supportList_eq_supportEdges_iff hinv.2.2.1 i j).mp hc)
      rw [hzip_find_none i j hnotE]
      simp only [Option.elim_none, Nat.cast_zero, zero_div, add_zero]
      have hxz : stateAssignFun n m st i j = 0 := by
        have := hE_mem
        rw [mem_supportEdges, stateAssignFun] at this
        have hnn : 0 ≤ stateAssignFun n m st i j := hinv.2.2.2.1.1 i j
        rw [stateAssignFun] at hnn
        exact le_antisymm (not_lt.mp this) hnn
      exact hxz.symm
  have hloads_eq : ∀ j : Fin m,
      ∑ i : Fin n, procFun inst i j * stateAssignFun n m st' i j =
        ∑ i : Fin n, procFun inst i j * stateAssignFun n m st i j := by
    intro j
    have hker_j : supportConstraintMap (procFun inst) (supportEdges (stateAssignFun n m st))
        (vInt ∘ σ.symm) (Sum.inr j) = 0 := congrFun hkerS_mem (Sum.inr j)
    calc
      ∑ i : Fin n, procFun inst i j * stateAssignFun n m st' i j
          = ∑ i : Fin n, (procFun inst i j * stateAssignFun n m st i j +
              ((nStar : ℚ) / ((st.denom : ℚ) * (qStar : ℚ))) *
                if h : (i, j) ∈ supportEdges (stateAssignFun n m st) then
                  procFun inst i j * (vInt ∘ σ.symm) ⟨(i, j), h⟩
                else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hstate_update i j, mul_add]
            congr 1
            split_ifs <;> ring
      _ = (∑ i : Fin n, procFun inst i j * stateAssignFun n m st i j) +
            ((nStar : ℚ) / ((st.denom : ℚ) * (qStar : ℚ))) *
              ∑ i : Fin n, if h : (i, j) ∈ supportEdges (stateAssignFun n m st) then
                procFun inst i j * (vInt ∘ σ.symm) ⟨(i, j), h⟩
              else 0 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ i : Fin n, procFun inst i j * stateAssignFun n m st i j := by
            rw [← supportConstraintMap_inr_eq_sum_fiber, hker_j, mul_zero, add_zero]
  have hfeas : IsFeasibleFractional (procFun inst) (capFun inst) (stateAssignFun n m st') := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [stateAssignFun]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hker_i : supportConstraintMap (procFun inst) (supportEdges (stateAssignFun n m st))
          (vInt ∘ σ.symm) (Sum.inl i) = 0 := congrFun hkerS_mem (Sum.inl i)
      calc
        ∑ j : Fin m, stateAssignFun n m st' i j
            = ∑ j : Fin m, (stateAssignFun n m st i j +
                ((nStar : ℚ) / ((st.denom : ℚ) * (qStar : ℚ))) *
                  if h : (i, j) ∈ supportEdges (stateAssignFun n m st) then
                    (vInt ∘ σ.symm) ⟨(i, j), h⟩
                  else 0) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hstate_update i j]
                split_ifs <;> ring
        _ = (∑ j : Fin m, stateAssignFun n m st i j) +
              ((nStar : ℚ) / ((st.denom : ℚ) * (qStar : ℚ))) *
                ∑ j : Fin m, if h : (i, j) ∈ supportEdges (stateAssignFun n m st) then
                  (vInt ∘ σ.symm) ⟨(i, j), h⟩
                else 0 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 1 + ((nStar : ℚ) / ((st.denom : ℚ) * (qStar : ℚ))) * 0 := by
              rw [hinv.2.2.2.1.2.1 i, ← supportConstraintMap_inl_eq_sum_fiber, hker_i]
        _ = 1 := by ring
    · rw [hloads_eq j]
      exact hinv.2.2.2.1.2.2 j
  have heStar_mem : E[rStar]'hrStar_lt ∈ E := List.getElem_mem hrStar_lt
  have heStar_bounds := mem_supportList_iff.mp heStar_mem
  let eStarFin : Fin n × Fin m :=
    (⟨(E[rStar]'hrStar_lt).1, heStar_bounds.1⟩, ⟨(E[rStar]'hrStar_lt).2, heStar_bounds.2.1⟩)
  have heStar_edge : eStarFin ∈ supportEdges (stateAssignFun n m st) :=
    (supportList_eq_supportEdges_iff hinv.2.2.1 eStarFin.1 eStarFin.2).mp heStar_mem
  have hsub_erase :
      supportEdges (stateAssignFun n m st') ⊆
        (supportEdges (stateAssignFun n m st)).erase eStarFin := by
    intro ⟨i, j⟩ hij
    rw [mem_supportEdges] at hij
    rw [Finset.mem_erase, mem_supportEdges]
    have hij_old : (i, j) ∈ supportEdges (stateAssignFun n m st) := by
      by_contra hnot
      have hz := hstate_update i j
      simp only [hnot, ↓reduceDIte] at hz
      have hxz : stateAssignFun n m st i j = 0 := by
        have hnn := hinv.2.2.2.1.1 i j
        rw [mem_supportEdges] at hnot
        exact le_antisymm (not_lt.mp hnot) hnn
      rw [hxz, add_zero] at hz
      linarith
    refine ⟨?_, by simpa [mem_supportEdges] using hij_old⟩
    intro heq
    have hup := hstate_update eStarFin.1 eStarFin.2
    simp only [heStar_edge, ↓reduceDIte] at hup
    have hσ_star : σ ⟨rStar, hrStar_lt⟩ = ⟨eStarFin, heStar_edge⟩ := by
      have h1 := hσE ⟨rStar, hrStar_lt⟩
      exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h1)) (Fin.ext (congrArg Prod.snd h1)))
    have hv_star : (vInt ∘ σ.symm) ⟨eStarFin, heStar_edge⟩ = -(qStar : ℚ) := by
      have hsymm : σ.symm ⟨eStarFin, heStar_edge⟩ = ⟨rStar, hrStar_lt⟩ := by
        rw [← hσ_star, σ.symm_apply_apply]
      simp only [Function.comp_apply, hsymm, vInt]
      have h1 : (qStar : ℤ) = -dInt.getD rStar 0 := hqStar_cast
      have h2 : dInt.getD rStar 0 = -(qStar : ℤ) := by omega
      rw [h2]
      simp
    have hx_star : stateAssignFun n m st eStarFin.1 eStarFin.2 =
        (nStar : ℚ) / (st.denom : ℚ) := by
      dsimp only [stateAssignFun, eStarFin, nStar, eStar]
      rw [List.getD_eq_getElem E (0, 0) hrStar_lt]
    have hd_ne : (st.denom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hinv.2.2.1.ne'
    have hq_ne : (qStar : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqStar_pos.ne'
    have hzero_star : stateAssignFun n m st' eStarFin.1 eStarFin.2 = 0 := by
      rw [hup, hv_star, hx_star]
      field_simp [hd_ne, hq_ne]
      ring
    rw [heq] at hij
    linarith
  have hcard_lt : (supportEdges (stateAssignFun n m st')).card <
      (supportEdges (stateAssignFun n m st)).card := by
    refine (Finset.card_le_card hsub_erase).trans_lt ?_
    exact Finset.card_erase_lt_of_mem heStar_edge
  have hst'_rows : st'.numTable.length = n ∧ ∀ row ∈ st'.numTable, row.length = m := by
    rw [hst'_eq]
    refine ⟨by simp [n], fun row hrow ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    simp [m]
  have hsub_orig : supportEdges (stateAssignFun n m st') ⊆ supportEdges (assignFun inst) :=
    hsub_erase.trans ((Finset.erase_subset _ _).trans hinv.2.2.2.2.1)
  have hloads_orig : ∀ j : Fin m,
      ∑ i : Fin n, procFun inst i j * stateAssignFun n m st' i j =
        ∑ i : Fin n, procFun inst i j * assignFun inst i j :=
    fun j ↦ (hloads_eq j).trans (hinv.2.2.2.2.2 j)
  refine ⟨⟨hst'_rows.1, hst'_rows.2, ?_, hfeas, hsub_orig, hloads_orig⟩, Or.inr hcard_lt⟩
  rw [hst'_eq]
  exact hd'_pos

private theorem phase1Step_inv_and_progress (inst : RationalRoundingInstance)
    {st : Phase1State} (hinv : Phase1Inv inst st) :
    let st' := phase1Step inst.numJobs inst.numMachines inst.procTimes st
    Phase1Inv inst st' ∧
    (LinearMap.ker (supportConstraintMap (procFun inst)
      (supportEdges (stateAssignFun inst.numJobs inst.numMachines st))) = ⊥ ∧ st' = st ∨
     (supportEdges (stateAssignFun inst.numJobs inst.numMachines st')).card <
       (supportEdges (stateAssignFun inst.numJobs inst.numMachines st)).card) := by
  intro st'
  set n := inst.numJobs
  set m := inst.numMachines
  set E := supportList n m st.numTable
  set M := constraintRatTable n m inst.procTimes E
  set basis := Cslib.LinearAlgebra.ratKernelBasis M
  have hspec := Cslib.LinearAlgebra.rationalElim_spec M
  obtain ⟨σ, hσE, hker_iff⟩ := supportConstraintMap_ker_iff hinv.2.2.1 (procFun inst)
    (fun _ _ ↦ rfl) (stateAssignFun n m st) rfl
  cases hbasis : basis with
  | nil =>
    have hst_eq : st' = st := by
      dsimp only [st', phase1Step]
      rw [show Cslib.LinearAlgebra.ratKernelBasis
        (constraintRatTable n m inst.procTimes (supportList n m st.numTable)) = [] from hbasis]
      rfl
    have hkerM : LinearMap.ker M.toMatrix.mulVecLin = ⊥ := by
      have hlen : (Cslib.LinearAlgebra.rationalElim M).kernelBasis.length = 0 := by
        change basis.length = 0
        rw [hbasis, List.length_nil]
      have hspan := hspec.2.2.2.2.2.2.2.2.2.2.2.2
      rw [← hspan]
      apply Submodule.span_eq_bot.mpr
      rintro y ⟨idx, _⟩
      exact absurd idx.isLt (by omega)
    have hkerS : LinearMap.ker (supportConstraintMap (procFun inst)
        (supportEdges (stateAssignFun n m st))) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro d hd
      have hdk : (fun r : Fin M.numCols ↦ d (σ ⟨r.val, by
          simpa [M, constraintRatTable] using r.isLt⟩)) ∈ LinearMap.ker M.toMatrix.mulVecLin := by
        change (d ∘ σ : Fin E.length → ℚ) ∈
          LinearMap.ker (constraintRatTable n m inst.procTimes E).toMatrix.mulVecLin
        rw [hker_iff]
        convert hd using 1
        ext e
        simp
      rw [hkerM, Submodule.mem_bot] at hdk
      ext e
      have h := congrFun hdk ⟨(σ.symm e).val, by
        change (σ.symm e).val < E.length
        exact (σ.symm e).isLt⟩
      simpa using h
    rw [hst_eq]
    exact ⟨hinv, Or.inl ⟨hkerS, rfl⟩⟩
  | cons d rest =>
    have hd_mem : d ∈ Cslib.LinearAlgebra.ratKernelBasis M := by
      change d ∈ basis
      rw [hbasis]
      simp
    have hd_len : d.length = E.length := by
      simpa [M, constraintRatTable] using mem_ratKernelBasis_length M hd_mem
    let v : Fin E.length → ℚ := fun r ↦ d.getD r.val 0
    have hv_ker : v ∈ LinearMap.ker M.toMatrix.mulVecLin := by
      have hspan := hspec.2.2.2.2.2.2.2.2.2.2.2.2
      rw [← hspan]
      apply Submodule.subset_span
      refine ⟨⟨0, by change 0 < basis.length; rw [hbasis]; simp⟩, ?_⟩
      ext r
      change (basis[0]'(by rw [hbasis]; simp)).getD r.val 0 = d.getD r.val 0
      simp [hbasis]
    have hv_ne : v ≠ 0 := by
      have hli := hspec.2.2.2.2.2.2.2.2.2.2.2.1
      have h0 : (fun j : Fin M.numCols ↦
          ((Cslib.LinearAlgebra.rationalElim M).kernelBasis[0]'(by
            change 0 < basis.length; rw [hbasis]; simp)).getD j.val 0) ≠ 0 :=
        hli.ne_zero ⟨0, by change 0 < basis.length; rw [hbasis]; simp⟩
      have hbasis0 : ((Cslib.LinearAlgebra.rationalElim M).kernelBasis[0]'(by
          change 0 < basis.length; rw [hbasis]; simp)) = d := by
        change basis[0]'(by rw [hbasis]; simp) = d
        simp [hbasis]
      intro hzero
      apply h0
      ext j
      have hzj := congrFun hzero ⟨j.val, by simpa [M, constraintRatTable] using j.isLt⟩
      dsimp only [v] at hzj
      rw [hbasis0]
      exact hzj
    let dInt := Cslib.LinearAlgebra.clearRow d
    let Md := Cslib.LinearAlgebra.rowDenomProd d
    have hMd_pos : 0 < Md := Cslib.LinearAlgebra.rowDenomProd_pos d
    have hdInt_len : dInt.length = E.length := by simp [dInt, Cslib.LinearAlgebra.clearRow, hd_len]
    have hdInt_cast : ∀ r : Fin E.length, ((dInt.getD r.val 0 : ℤ) : ℚ) = (Md : ℚ) * v r := by
      intro r
      have hr_d : r.val < d.length := hd_len.symm ▸ r.isLt
      have hr_dI : r.val < dInt.length := hdInt_len.symm ▸ r.isLt
      rw [List.getD_eq_getElem dInt 0 hr_dI]
      simp only [dInt, Cslib.LinearAlgebra.clearRow, List.getElem_map]
      dsimp only [v]
      rw [List.getD_eq_getElem d 0 hr_d]
      exact Cslib.LinearAlgebra.cast_clearRow_mem (List.getElem_mem hr_d)
    let vInt : Fin E.length → ℚ := fun r ↦ ((dInt.getD r.val 0 : ℤ) : ℚ)
    have hvInt_eq : vInt = (Md : ℚ) • v := by
      ext r
      exact hdInt_cast r
    have hvInt_ker : vInt ∈ LinearMap.ker M.toMatrix.mulVecLin := by
      rw [hvInt_eq]
      exact Submodule.smul_mem _ _ hv_ker
    have hvInt_ne : vInt ≠ 0 := by
      rw [hvInt_eq]
      exact smul_ne_zero (Nat.cast_ne_zero.mpr hMd_pos.ne') hv_ne
    have hkerS_mem : (vInt ∘ σ.symm) ∈ LinearMap.ker (supportConstraintMap (procFun inst)
        (supportEdges (stateAssignFun n m st))) := (hker_iff vInt).mp hvInt_ker
    have hkerS_ne : (vInt ∘ σ.symm) ≠ 0 := by
      intro hz
      apply hvInt_ne
      ext r
      simpa using congrFun hz (σ r)
    obtain ⟨eNeg, heNeg⟩ := exists_neg_of_mem_ker_ne_zero hkerS_mem hkerS_ne
    let negIdxs := (List.range E.length).filter fun r ↦ decide (dInt.getD r 0 < 0)
    have hneg_r : (σ.symm eNeg).val ∈ negIdxs := by
      simp only [negIdxs, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨(σ.symm eNeg).isLt, ?_⟩
      have : ((dInt.getD (σ.symm eNeg).val 0 : ℤ) : ℚ) < 0 := heNeg
      exact_mod_cast this
    have hneg_ne : negIdxs ≠ [] := List.ne_nil_of_mem hneg_r
    obtain ⟨r0, restNeg, hneg_eq⟩ := List.exists_cons_of_ne_nil hneg_ne
    have hneg_pos : ∀ r ∈ r0 :: restNeg, 0 < (-dInt.getD r 0).toNat := by
      intro r hr
      have hr' : r ∈ negIdxs := hneg_eq ▸ hr
      simp only [negIdxs, List.mem_filter, List.mem_range, decide_eq_true_eq] at hr'
      omega
    let fRatio : ℕ → ℕ × ℕ := fun r ↦
      let e := E.getD r (0, 0)
      ((st.numTable.getD e.1 []).getD e.2 0, (-dInt.getD r 0).toNat)
    obtain ⟨hrStar_mem, hrStar_min⟩ := foldl_min_ratio fRatio restNeg r0 hneg_pos
    let rStar := restNeg.foldl (fun best r ↦
      if decide ((fRatio r).1 * (fRatio best).2 < (fRatio best).1 * (fRatio r).2) then r
      else best) r0
    have hrStar_in : rStar ∈ negIdxs := hneg_eq ▸ hrStar_mem
    have hrStar_lt_neg : rStar < E.length ∧ dInt.getD rStar 0 < 0 := by
      simpa [negIdxs] using hrStar_in
    have hst'_eq : st' =
        (let eStar := E.getD rStar (0, 0)
         let nStar := (st.numTable.getD eStar.1 []).getD eStar.2 0
         let qStar := (-dInt.getD rStar 0).toNat
         ⟨(List.range n).map fun i ↦ (List.range m).map fun j ↦
            let nIJ := (st.numTable.getD i []).getD j 0
            let entryOpt := (E.zip dInt).find? fun p ↦ (p.1.1 == i) && (p.1.2 == j)
            entryOpt.elim 0 fun p ↦
              (Int.ofNat (nIJ * qStar) + Int.ofNat nStar * p.2).toNat,
          st.denom * qStar⟩) := by
      dsimp only [st', phase1Step]
      rw [show Cslib.LinearAlgebra.ratKernelBasis
        (constraintRatTable n m inst.procTimes
          (supportList n m st.numTable)) = d :: rest from hbasis]
      dsimp only [List.head?_cons, Option.elim_some]
      rw [show (List.range (supportList n m st.numTable).length).filter
        (fun r ↦ decide ((Cslib.LinearAlgebra.clearRow d).getD r 0 < 0)) =
        r0 :: restNeg from hneg_eq]
      dsimp only [List.head?_cons, Option.elim_some, List.foldl_cons]
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    refine phase1Step_cons_update inst hinv dInt hdInt_len σ hσE hkerS_mem rStar
      hrStar_lt_neg.1 hrStar_lt_neg.2 (fun r hr hneg ↦ ?_) hst'_eq
    have hr_in : r ∈ r0 :: restNeg := by
      rw [← hneg_eq]
      simp only [negIdxs, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hr, hneg⟩
    exact hrStar_min r hr_in

private theorem phase1Step_preserves_zero_ker (inst : RationalRoundingInstance)
    {st : Phase1State} (hinv : Phase1Inv inst st)
    (hker : LinearMap.ker (supportConstraintMap (procFun inst)
      (supportEdges (stateAssignFun inst.numJobs inst.numMachines st))) = ⊥) :
    phase1Step inst.numJobs inst.numMachines inst.procTimes st = st := by
  set E := supportList inst.numJobs inst.numMachines st.numTable
  set M := constraintRatTable inst.numJobs inst.numMachines inst.procTimes E
  obtain ⟨σ, _, hker_iff⟩ := supportConstraintMap_ker_iff hinv.2.2.1 (procFun inst)
    (fun _ _ ↦ rfl) (stateAssignFun inst.numJobs inst.numMachines st) rfl
  have hspec := Cslib.LinearAlgebra.rationalElim_spec M
  have hkerM : LinearMap.ker M.toMatrix.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h1 : (v ∘ σ.symm) ∈ LinearMap.ker (supportConstraintMap (procFun inst)
        (supportEdges (stateAssignFun inst.numJobs inst.numMachines st))) := (hker_iff v).mp hv
    rw [hker, Submodule.mem_bot] at h1
    ext r
    let r' : Fin E.length := ⟨r.val, by simpa [M, constraintRatTable] using r.isLt⟩
    have hr := congrFun h1 (σ r')
    change v (σ.symm (σ r')) = 0 at hr
    rw [σ.symm_apply_apply] at hr
    exact hr
  have hbasis_len : (Cslib.LinearAlgebra.ratKernelBasis M).length = 0 := by
    change (Cslib.LinearAlgebra.rationalElim M).kernelBasis.length = 0
    have hspan := hspec.2.2.2.2.2.2.2.2.2.2.2.2
    have hli := hspec.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hkerM] at hspan
    by_contra hne
    have hpos : 0 < (Cslib.LinearAlgebra.rationalElim M).kernelBasis.length :=
      Nat.pos_of_ne_zero hne
    let v0 : Fin M.numCols → ℚ := fun j ↦
      (Cslib.LinearAlgebra.rationalElim M).kernelBasis[0].getD j.val 0
    have hv0_mem : v0 ∈ (⊥ : Submodule ℚ (Fin M.numCols → ℚ)) := by
      rw [← hspan]
      exact Submodule.subset_span ⟨⟨0, hpos⟩, rfl⟩
    rw [Submodule.mem_bot] at hv0_mem
    exact hli.ne_zero ⟨0, hpos⟩ hv0_mem
  have hnil : Cslib.LinearAlgebra.ratKernelBasis M = [] := List.length_eq_zero_iff.mp hbasis_len
  dsimp only [phase1Step]
  rw [show Cslib.LinearAlgebra.ratKernelBasis (constraintRatTable inst.numJobs inst.numMachines
    inst.procTimes (supportList inst.numJobs inst.numMachines st.numTable)) = [] from hnil]
  rfl

/-- Shape and arithmetic growth bounds for a single `phase1Step` under a uniform kernel-basis
entry bound `Bp ≥ 1`. -/
theorem phase1Step_size_bounds {n m Bp D M : ℕ} {proc : List (List ℚ)} {st : Phase1State}
    (hBp : 1 ≤ Bp)
    (hker : ∀ E : List (ℕ × ℕ), E.length ≤ n * m →
      ∀ v ∈ Cslib.LinearAlgebra.ratKernelBasis (constraintRatTable n m proc E),
        ∀ q ∈ v, q.num.natAbs ≤ Bp ∧ q.den ≤ Bp)
    (hrows : st.numTable.length = n)
    (hcols : ∀ row ∈ st.numTable, row.length = m)
    (hD : st.denom ≤ D)
    (hM : ∀ row ∈ st.numTable, ∀ a ∈ row, a ≤ M) :
    let st' := phase1Step n m proc st
    st'.numTable.length = n ∧
    (∀ row ∈ st'.numTable, row.length = m) ∧
    st'.denom ≤ D * Bp ^ (n * m + 1) ∧
    ∀ row ∈ st'.numTable, ∀ a ∈ row, a ≤ M * (2 * Bp ^ (n * m + 1)) := by
  have hBp_pow : 1 ≤ Bp ^ (n * m + 1) := Nat.one_le_pow _ _ hBp
  have hstay : st.numTable.length = n ∧ (∀ row ∈ st.numTable, row.length = m) ∧
      st.denom ≤ D * Bp ^ (n * m + 1) ∧
      ∀ row ∈ st.numTable, ∀ a ∈ row, a ≤ M * (2 * Bp ^ (n * m + 1)) :=
    ⟨hrows, hcols, hD.trans (Nat.le_mul_of_pos_right D hBp_pow), fun r hr a ha ↦
      (hM r hr a ha).trans (Nat.le_mul_of_pos_right M (by omega))⟩
  set E := supportList n m st.numTable
  set T := constraintRatTable n m proc E
  set basis := Cslib.LinearAlgebra.ratKernelBasis T
  cases hbasis : basis with
  | nil =>
    have heq : phase1Step n m proc st = st := by
      dsimp only [phase1Step]
      rw [show Cslib.LinearAlgebra.ratKernelBasis
        (constraintRatTable n m proc (supportList n m st.numTable)) = [] from hbasis]; rfl
    simpa [heq] using hstay
  | cons d rest =>
    have hd_mem : d ∈ Cslib.LinearAlgebra.ratKernelBasis T := by
      change d ∈ basis; rw [hbasis]; simp
    have hd_len : d.length = E.length := by simpa [T] using mem_ratKernelBasis_length T hd_mem
    have hE_le : E.length ≤ n * m := supportList_length_le n m st.numTable
    have hq_bd := hker E hE_le d hd_mem
    let dInt := Cslib.LinearAlgebra.clearRow d
    let Md := Cslib.LinearAlgebra.rowDenomProd d
    have hMd_le : Md ≤ Bp ^ (n * m) :=
      (rowDenomProd_le_pow_nat fun q hq ↦ (hq_bd q hq).2).trans
        (Nat.pow_le_pow_right hBp (hd_len ▸ hE_le))
    have hdInt_bd : ∀ z ∈ dInt, z.natAbs ≤ Bp ^ (n * m + 1) := by
      intro z hz
      simp only [dInt, Cslib.LinearAlgebra.clearRow, List.mem_map] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      have hmul := Nat.mul_le_mul (hq_bd q hq).1 ((Nat.div_le_self Md q.den).trans hMd_le)
      refine (le_of_eq ?_).trans (hmul.trans (le_of_eq (pow_succ' Bp (n * m)).symm))
      rw [Int.natAbs_mul, Int.ofNat_eq_natCast, Int.natAbs_natCast]
    let negIdxs := (List.range E.length).filter fun r ↦ decide (dInt.getD r 0 < 0)
    cases hneg : negIdxs with
    | nil =>
      have heq : phase1Step n m proc st = st := by
        dsimp only [phase1Step]
        rw [show Cslib.LinearAlgebra.ratKernelBasis
          (constraintRatTable n m proc (supportList n m st.numTable)) = d :: rest from hbasis]
        simp only [List.head?_cons, Option.elim_some]
        rw [show (List.range E.length).filter (fun r ↦ decide (dInt.getD r 0 < 0)) = [] from hneg]
        rfl
      simpa [heq] using hstay
    | cons r0 restNeg =>
      let fRat : ℕ → ℕ × ℕ := fun r ↦
        ((st.numTable.getD (E.getD r (0, 0)).1 []).getD (E.getD r (0, 0)).2 0,
          (-dInt.getD r 0).toNat)
      have hfpos : ∀ r ∈ r0 :: restNeg, 0 < (fRat r).2 := by
        intro r hr
        have hmem : r ∈ negIdxs := by rw [hneg]; exact hr
        simp only [negIdxs, List.mem_filter, decide_eq_true_eq] at hmem
        dsimp only [fRat]; omega
      obtain ⟨hrStar_mem, _⟩ := foldl_min_ratio fRat restNeg r0 hfpos
      let rStar := restNeg.foldl
        (fun b a ↦ if decide ((fRat a).1 * (fRat b).2 < (fRat b).1 * (fRat a).2) then a else b) r0
      have hrStar_in : rStar ∈ negIdxs := by rw [hneg]; exact hrStar_mem
      have hrStar_lt : rStar < dInt.length := by
        simp only [negIdxs, List.mem_filter, List.mem_range] at hrStar_in
        have hdI : dInt.length = E.length := by simp [dInt, Cslib.LinearAlgebra.clearRow, hd_len]
        omega
      let qStar := (-dInt.getD rStar 0).toNat
      have hqStar_le : qStar ≤ Bp ^ (n * m + 1) := by
        have hmem : dInt.getD rStar 0 ∈ dInt := by
          rw [List.getD_eq_getElem _ _ hrStar_lt]; exact List.getElem_mem hrStar_lt
        have hz := hdInt_bd _ hmem
        dsimp only [qStar]; omega
      have hst_entry_le : ∀ i j, (st.numTable.getD i []).getD j 0 ≤ M := fun i j ↦ by
        by_cases hi : i < st.numTable.length
        · rw [List.getD_eq_getElem _ _ hi]
          by_cases hj : j < st.numTable[i].length
          · rw [List.getD_eq_getElem _ _ hj]
            exact hM _ (List.getElem_mem hi) _ (List.getElem_mem hj)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; exact Nat.zero_le _
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact Nat.zero_le _
      let pairs := E.zip dInt
      have hstep_eq : phase1Step n m proc st =
          ⟨(List.range n).map fun i ↦ (List.range m).map fun j ↦
            let nIJ := (st.numTable.getD i []).getD j 0
            (pairs.find? fun p ↦ (p.1.1 == i) && (p.1.2 == j)).elim 0 fun p ↦
              (Int.ofNat (nIJ * qStar) + Int.ofNat
                ((st.numTable.getD (E.getD rStar (0, 0)).1 []).getD
                  (E.getD rStar (0, 0)).2 0) * p.2).toNat,
           st.denom * qStar⟩ := by
        dsimp only [phase1Step]
        rw [show Cslib.LinearAlgebra.ratKernelBasis
          (constraintRatTable n m proc (supportList n m st.numTable)) = d :: rest from hbasis]
        simp only [List.head?_cons, Option.elim_some]
        rw [show (List.range E.length).filter (fun r ↦ decide (dInt.getD r 0 < 0)) =
          r0 :: restNeg from hneg]
        simp only [List.head?_cons, Option.elim_some, List.foldl_cons, ite_self]; rfl
      dsimp only; rw [hstep_eq]
      refine ⟨by simp, fun row hrow ↦ ?_, Nat.mul_le_mul hD hqStar_le, fun row hrow a ha ↦ ?_⟩
      · simp only [List.mem_map, List.mem_range] at hrow; obtain ⟨_, _, rfl⟩ := hrow; simp
      · simp only [List.mem_map, List.mem_range] at hrow
        obtain ⟨i, _, rfl⟩ := hrow
        simp only [List.mem_map, List.mem_range] at ha
        obtain ⟨j, _, rfl⟩ := ha
        cases hfind : pairs.find? fun p ↦ (p.1.1 == i) && (p.1.2 == j) with
        | none => exact Nat.zero_le _
        | some p =>
          simp only [Option.elim_some]
          have hp2_le : p.2.natAbs ≤ Bp ^ (n * m + 1) :=
            hdInt_bd p.2 (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).2
          set eStar := E.getD rStar (0, 0)
          set nStar := (st.numTable.getD eStar.1 []).getD eStar.2 0
          set nIJ := (st.numTable.getD i []).getD j 0
          have htoNat : (Int.ofNat (nIJ * qStar) + Int.ofNat nStar * p.2).toNat ≤
              nIJ * qStar + nStar * p.2.natAbs := Int.toNat_le.mpr <| by
            simpa using Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left
              (Int.le_natAbs (a := p.2)) (Int.natCast_nonneg nStar)) (Int.ofNat (nIJ * qStar))
          have h1 := Nat.mul_le_mul (hst_entry_le i j) hqStar_le
          have h2 := Nat.mul_le_mul (hst_entry_le eStar.1 eStar.2) hp2_le
          linarith

/-- **Per-iterate correctness and single-step dichotomy of Phase 1**:
for every iterate `t : ℕ`, `(N^{(t)}, D_t)` has shape `n × m`, positive denominator `D_t > 0`,
bounded numerators `N^{(t)}_{ij} ≤ D_t`, and yields a feasible fractional assignment `x^{(t)}`
with `supportEdges x^{(t)} ⊆ supportEdges x` and preserved machine loads; moreover, at step `t`,
either `ker (supportConstraintMap p E(x^{(t)})) = ⊥` and `(N^{(t+1)}, D_{t+1}) = (N^{(t)}, D_t)`,
or `|E(x^{(t+1)})| + 1 ≤ |E(x^{(t)})|`. -/
theorem phase1Iterate_spec (inst : RationalRoundingInstance) (hwf : IsWellFormedFeasible inst)
    (t : ℕ) :
    let st_t := (phase1Step inst.numJobs inst.numMachines inst.procTimes)^[t]
      (initPhase1 inst.numJobs inst.numMachines inst.assignment)
    let st_next := phase1Step inst.numJobs inst.numMachines inst.procTimes st_t
    let x_t := stateAssignFun inst.numJobs inst.numMachines st_t
    let x_next := stateAssignFun inst.numJobs inst.numMachines st_next
    st_t.numTable.length = inst.numJobs ∧
    (∀ row ∈ st_t.numTable, row.length = inst.numMachines) ∧
    0 < st_t.denom ∧
    (∀ i : Fin inst.numJobs, ∀ j : Fin inst.numMachines,
      (st_t.numTable.getD i.val []).getD j.val 0 ≤ st_t.denom) ∧
    IsFeasibleFractional (procFun inst) (capFun inst) x_t ∧
    supportEdges x_t ⊆ supportEdges (assignFun inst) ∧
    (∀ j : Fin inst.numMachines,
      ∑ i : Fin inst.numJobs, procFun inst i j * x_t i j =
        ∑ i : Fin inst.numJobs, procFun inst i j * assignFun inst i j) ∧
    ((LinearMap.ker (supportConstraintMap (procFun inst) (supportEdges x_t)) = ⊥ ∧
        st_next = st_t) ∨
      (supportEdges x_next).card + 1 ≤ (supportEdges x_t).card) := by
  have hinv_all : ∀ s : ℕ,
      Phase1Inv inst ((phase1Step inst.numJobs inst.numMachines inst.procTimes)^[s]
        (initPhase1 inst.numJobs inst.numMachines inst.assignment)) := fun s ↦ by
    induction s with
    | zero => exact initPhase1_inv inst hwf
    | succ s ih => rw [Function.iterate_succ_apply']; exact (phase1Step_inv_and_progress inst ih).1
  have hinv_t := hinv_all t
  refine ⟨hinv_t.1, hinv_t.2.1, hinv_t.2.2.1, fun i j ↦ ?_, hinv_t.2.2.2.1, hinv_t.2.2.2.2.1,
    hinv_t.2.2.2.2.2, (phase1Step_inv_and_progress inst hinv_t).2⟩
  have hle1 : stateAssignFun inst.numJobs inst.numMachines
      ((phase1Step inst.numJobs inst.numMachines inst.procTimes)^[t]
        (initPhase1 inst.numJobs inst.numMachines inst.assignment)) i j ≤ 1 := by
    rw [← hinv_t.2.2.2.1.2.1 i]
    exact Finset.single_le_sum (fun j' _ ↦ hinv_t.2.2.2.1.1 i j') (Finset.mem_univ j)
  exact_mod_cast (div_le_one (Nat.cast_pos.mpr hinv_t.2.2.1)).mp hle1

/-- **Final-iterate correctness of Phase 1**:
after `n * m` pivot steps, the terminal state `(N^*, D^*) = phase1Run ...` satisfies `0 < D^*`,
`N^*_{ij} ≤ D^*`, yields a feasible fractional assignment `x^*` with `supportEdges x^* ⊆
supportEdges x`, preserved machine loads, and `ker (supportConstraintMap p E(x^*)) = ⊥`, and the
output Boolean matrix `G = phase1Support ...` has shape `n × m` and agrees with
`supportEdges x^*`. -/
theorem phase1Support_spec (inst : RationalRoundingInstance) (hwf : IsWellFormedFeasible inst) :
    let st := phase1Run inst.numJobs inst.numMachines inst.procTimes inst.assignment
    let xStar := stateAssignFun inst.numJobs inst.numMachines st
    let G := phase1Support inst.numJobs inst.numMachines inst.procTimes inst.assignment
    0 < st.denom ∧
    (∀ i : Fin inst.numJobs, ∀ j : Fin inst.numMachines,
      (st.numTable.getD i.val []).getD j.val 0 ≤ st.denom) ∧
    G.length = inst.numJobs ∧
    (∀ row ∈ G, row.length = inst.numMachines) ∧
    IsFeasibleFractional (procFun inst) (capFun inst) xStar ∧
    supportEdges xStar ⊆ supportEdges (assignFun inst) ∧
    (∀ j : Fin inst.numMachines,
      ∑ i : Fin inst.numJobs, procFun inst i j * xStar i j =
        ∑ i : Fin inst.numJobs, procFun inst i j * assignFun inst i j) ∧
    LinearMap.ker (supportConstraintMap (procFun inst) (supportEdges xStar)) = ⊥ ∧
    (∀ (i : Fin inst.numJobs) (j : Fin inst.numMachines),
      (G.getD i.val []).getD j.val false = true ↔ (i, j) ∈ supportEdges xStar) := by
  have hloop : ∀ t : ℕ,
      let st_t := (phase1Step inst.numJobs inst.numMachines inst.procTimes)^[t]
        (initPhase1 inst.numJobs inst.numMachines inst.assignment)
      Phase1Inv inst st_t ∧
      (LinearMap.ker (supportConstraintMap (procFun inst)
        (supportEdges (stateAssignFun inst.numJobs inst.numMachines st_t))) = ⊥ ∨
       (supportEdges (stateAssignFun inst.numJobs inst.numMachines st_t)).card + t ≤
         (supportEdges (stateAssignFun inst.numJobs inst.numMachines
           (initPhase1 inst.numJobs inst.numMachines inst.assignment))).card) := fun t ↦ by
    induction t with
    | zero => exact ⟨initPhase1_inv inst hwf, Or.inr (by simp)⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hinv_t, hprog_t⟩ := ih
      obtain ⟨hinv', hstep'⟩ := phase1Step_inv_and_progress inst hinv_t
      refine ⟨hinv', ?_⟩
      rcases hprog_t with hbot | hcard
      · rw [phase1Step_preserves_zero_ker inst hinv_t hbot]; exact Or.inl hbot
      · rcases hstep' with ⟨hbot, heq⟩ | hlt
        · rw [heq]; exact Or.inl hbot
        · right; omega
  obtain ⟨_, hprog_fin⟩ := hloop (inst.numJobs * inst.numMachines)
  obtain ⟨_, _, hpos, hleD, hfeas, hsub, hloads, _⟩ :=
    phase1Iterate_spec inst hwf (inst.numJobs * inst.numMachines)
  have hker_fin : LinearMap.ker (supportConstraintMap (procFun inst)
      (supportEdges (stateAssignFun inst.numJobs inst.numMachines
        ((phase1Step inst.numJobs inst.numMachines inst.procTimes)^[inst.numJobs *
          inst.numMachines] (initPhase1 inst.numJobs inst.numMachines inst.assignment))))) = ⊥ := by
    rcases hprog_fin with hbot | hle
    · exact hbot
    · have hcard0 : (supportEdges (stateAssignFun inst.numJobs inst.numMachines
          (initPhase1 inst.numJobs inst.numMachines inst.assignment))).card ≤
          inst.numJobs * inst.numMachines :=
        (Finset.card_le_univ _).trans (by simp [Fintype.card_prod])
      have hcard_zero : (supportEdges (stateAssignFun inst.numJobs inst.numMachines
          ((phase1Step inst.numJobs inst.numMachines inst.procTimes)^[inst.numJobs *
            inst.numMachines] (initPhase1 inst.numJobs inst.numMachines inst.assignment)))).card =
          0 := by omega
      exact (Submodule.eq_bot_iff _).mpr fun d _ ↦ funext fun ⟨e, he⟩ ↦
        absurd (Finset.card_eq_zero.mp hcard_zero ▸ he) (Finset.notMem_empty e)
  refine ⟨hpos, hleD, by simp [phase1Support], fun row hrow ↦ ?_, hfeas, hsub, hloads, hker_fin,
    fun i j ↦ ?_⟩
  · simp only [phase1Support, List.mem_map, List.mem_range] at hrow
    obtain ⟨_, _, rfl⟩ := hrow; simp
  · dsimp only [phase1Support]
    have hrow1 : ((List.range inst.numJobs).map fun i ↦ (List.range inst.numMachines).map fun j ↦
          decide (0 < ((phase1Run inst.numJobs inst.numMachines inst.procTimes
            inst.assignment).numTable.getD i []).getD j 0)).getD i.val [] =
        (List.range inst.numMachines).map fun j ↦
          decide (0 < ((phase1Run inst.numJobs inst.numMachines inst.procTimes
            inst.assignment).numTable.getD i.val []).getD j 0) := by
      rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    rw [hrow1, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
    simp only [decide_eq_true_eq]
    have hpos' :
        0 < (phase1Run inst.numJobs inst.numMachines inst.procTimes inst.assignment).denom := hpos
    rw [← supportList_eq_supportEdges_iff hpos' i j, mem_supportList_iff]
    simp [i.isLt, j.isLt]

end Phase1Combinatorics

end PaperLib.Optimization.UnrelatedMachineRounding
