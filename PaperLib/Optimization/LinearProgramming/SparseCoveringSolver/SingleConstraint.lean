/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.RealRAM.Basic
public import PaperLib.Optimization.LinearProgramming.SparseCoveringSolver.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Single-Constraint Sparse Covering Solver on a Two-Bank Real-RAM

This module constructs and verifies the single-constraint sparse covering LP solver fragment
`singleConstraintProg` (together with the shared `zeroLoop` and `infeasibleProg` fragments) on the
two-bank Real-RAM, proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Program fragments**: `zeroInit`, `zeroBody`, `infeasibleProg`, `setupBase`, `zeroAccBody`,
   `setupAndZeroAccProg`, `accumInit`, `accumBody`, `accumEntriesProg`, `findBestInit`,
   `loadAandTest`, `computeRatio`, `updateBestBody`, `checkBetterBody`, `posABody`, `stepJ`,
   `findBestBody`, `findBestJProg`, `saveXStar`, `writeBestStep`, `writeBest`, `emitFeasProg`,
   `emitSingleResultProg`, and `singleConstraintProg`.
2. **Compositional correctness and linear step bounds**: `zeroLoop_exitsAt`,
   `setupAndZeroAccProg_exitsAt`, `accumEntriesProg_exitsAt`, `findBestJProg_exitsAt`, and
   `singleConstraintProg_exitsAt`.
-/

public section

namespace PaperLib.Optimization.SparseCoveringSolver

open PaperLib.Computability.RealRAM

/-! ### 1. Program Fragments for Zeroing and Single-Constraint Solving -/

/-- Loop initialization for zeroing `rmem[0 .. n - 1]`. -/
@[expose] def zeroInit : List Instr :=
  [.iConst 3 0, .iLt 5 3 1]

/-- Loop body for zeroing `rmem[0 .. n - 1]` using `rmem[2] = 0`. -/
@[expose] def zeroBody : List Instr :=
  [.rStore 3 2, .iAdd 3 3 10, .iLt 5 3 1]

/-- Infeasibility reporting fragment: sets `imem[0] := 0`. -/
@[expose] def infeasibleProg : List Instr :=
  [.iConst 0 0]

lemma infeasibleProg_def : infeasibleProg = [.iConst 0 0] := rfl

@[simp] lemma infeasibleProg_length : infeasibleProg.length = 1 := rfl

/-- Computes `cBase = imem[15] = 16 + m`, `valBase = imem[14] = 16 + m + n`,
`base = imem[6] = 16 + m + n + N`, and initializes loop `j = 0 .. n - 1`. -/
@[expose] def setupBase : List Instr :=
  [.iAdd 15 12 0, .iAdd 14 15 1, .iAdd 6 14 2, .iConst 3 0, .iLt 5 3 1]

/-- Loop body for zeroing the accumulator array `rmem[base .. base + n - 1]`. -/
@[expose] def zeroAccBody : List Instr :=
  [.iAdd 4 6 3, .rStore 4 2, .iAdd 3 3 10, .iLt 5 3 1]

/-- Sub-block 2a: initializes base pointers and zeros `rmem[base .. base + n - 1]`. -/
@[expose] def setupAndZeroAccProg : List Instr :=
  seq setupBase (whileNZ 5 zeroAccBody)

/-- Initialization for the sparse-entry accumulation loop (`k = 0 .. N - 1`). -/
@[expose] def accumInit : List Instr :=
  [.iConst 3 0, .iLt 5 3 2]

/-- Loop body accumulating `rmem[base + e_k.col] += e_k.val`. -/
@[expose] def accumBody : List Instr :=
  [.iMul 9 11 3, .iAdd 9 9 12, .iAdd 9 9 10, .iLoad 9 9,
   .iAdd 9 6 9, .rLoad 3 9, .iAdd 4 14 3, .rLoad 1 4,
   .rAdd 3 3 1, .rStore 9 3, .iAdd 3 3 10, .iLt 5 3 2]

/-- Sub-block 2b: accumulates all `N` sparse entries into `rmem[base .. base + n - 1]`. -/
@[expose] def accumEntriesProg : List Instr :=
  seq accumInit (whileNZ 5 accumBody)

/-- Initialization for the minimum-ratio scan over columns `j = 0 .. n - 1`. -/
@[expose] def findBestInit : List Instr :=
  [.iConst 7 0, .iConst 8 0, .iConst 3 0, .iLt 5 3 1]

/-- Loads `A_{0, j} = rmem[base + j]` into `rmem[3]` and sets `imem[4] := (0 < A_{0, j})`. -/
@[expose] def loadAandTest : List Instr :=
  [.iAdd 4 6 3, .rLoad 3 4, .rLt 4 2 3]

/-- Computes `ratio = rmem[4] = c_j / A_{0, j}` assuming `0 < A_{0, j}`. -/
@[expose] def computeRatio : List Instr :=
  [.iAdd 9 15 3, .rLoad 1 9, .rDiv 4 1 3]

/-- Updates `found := 1`, `bestJ := j`, and `bestRatio := ratio`. -/
@[expose] def updateBestBody : List Instr :=
  [.iConst 7 1, .iMov 8 3, .rMov 5 4]

/-- Compares `ratio < bestRatio` and updates if strictly smaller. -/
@[expose] def checkBetterBody : List Instr :=
  seq [.rLt 9 4 5] (ifZero 9 [] updateBestBody)

/-- Body executed when `0 < A_{0, j}`. -/
@[expose] def posABody : List Instr :=
  seq computeRatio (ifZero 7 updateBestBody checkBetterBody)

/-- Loop step increment for column index `j`. -/
@[expose] def stepJ : List Instr :=
  [.iAdd 3 3 10, .iLt 5 3 1]

/-- Loop body for the minimum-ratio scan. -/
@[expose] def findBestBody : List Instr :=
  seq loadAandTest (seq (ifZero 4 [] posABody) stepJ)

/-- Sub-block 2c: scans `j = 0 .. n - 1` to find a column minimizing `c_j / A_{0, j}`. -/
@[expose] def findBestJProg : List Instr :=
  seq findBestInit (whileNZ 5 findBestBody)

/-- Computes `b_0 / A_{0, bestJ}`, saves it into `rmem[base + bestJ]`, and initializes
zeroing of `rmem[0 .. n - 1]`. -/
@[expose] def saveXStar : List Instr :=
  [.iAdd 4 6 8, .rLoad 3 4, .rLoad 1 12, .rDiv 1 1 3,
   .rStore 4 1, .iConst 3 0, .iLt 5 3 1]

/-- Copies `rmem[base + bestJ]` into `rmem[bestJ]` via `rmem[1]` and computes
`imem[9] := bestJ - 1`. -/
@[expose] def writeBestStep : List Instr :=
  [.iAdd 4 6 8, .rLoad 1 4, .rStore 8 1, .iSub 9 8 10]

/-- Copies `rmem[base + bestJ]` into `rmem[bestJ]`, clears scratch `rmem[1]` when `bestJ ≠ 1`,
and sets `imem[0] := 1`. -/
@[expose] def writeBest : List Instr :=
  seq writeBestStep (seq (ifZero 9 [] [.rConst 1 0]) [.iConst 0 1])

/-- Emits the single-coordinate optimal primal vector when `found = 1`. -/
@[expose] def emitFeasProg : List Instr :=
  seq saveXStar (seq (whileNZ 5 zeroBody) writeBest)

/-- Sub-block 2d: emits `imem[0] := 0` if `found = 0`, else the optimal primal solution. -/
@[expose] def emitSingleResultProg : List Instr :=
  ifZero 7 [.iConst 0 0] emitFeasProg

/-- Single-constraint solver (`m = 1`, `N > 0`, `b_0 > 0`). -/
@[expose] def singleConstraintProg : List Instr :=
  seq setupAndZeroAccProg (seq accumEntriesProg (seq findBestJProg emitSingleResultProg))

/-! ### 2. Straight-Line Fragment Exit Lemmas -/

lemma zeroInit_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s', ExitsAt zeroInit s 2 s' ∧
      s'.rmem = s.rmem ∧ s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧
      s'.imem 2 = s.imem 2 ∧ s'.imem 3 = 0 ∧
      s'.imem 5 = (if (0 : ℤ) < s.imem 1 then 1 else 0) ∧ s'.imem 10 = s.imem 10 ∧
      s'.imem 6 = s.imem 6 ∧ s'.imem 8 = s.imem 8 := by
  have hSL : IsStraightLine zeroInit := by unfold zeroInit; trivial
  refine ⟨execList zeroInit s, exitsAt_of_isStraightLine hSL hs hh, by simp [zeroInit],
    by simp [zeroInit], by simp [zeroInit], by simp [zeroInit], by simp [zeroInit],
    by simp [zeroInit], by simp [zeroInit], by simp [zeroInit], by simp [zeroInit]⟩

private lemma zeroBody_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (dst : ℕ) (hdst : (s.imem 3).natAbs = dst) :
    ∃ s', ExitsAt zeroBody s 3 s' ∧
      s'.rmem dst = s.rmem 2 ∧ (∀ addr, addr ≠ dst → s'.rmem addr = s.rmem addr) ∧
      s'.imem 1 = s.imem 1 ∧ s'.imem 3 = s.imem 3 + s.imem 10 ∧
      s'.imem 5 = (if s.imem 3 + s.imem 10 < s.imem 1 then 1 else 0) ∧
      s'.imem 6 = s.imem 6 ∧ s'.imem 8 = s.imem 8 ∧ s'.imem 10 = s.imem 10 ∧
      s'.writtenR ⊆ s.writtenR ∪ {dst} ∧ s'.writtenI ⊆ s.writtenI ∪ {3, 5} := by
  have hSL : IsStraightLine zeroBody := by unfold zeroBody; trivial
  refine ⟨execList zeroBody s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [zeroBody, hdst], fun addr hne ↦ by simp [zeroBody, hdst, hne],
    by simp [zeroBody], by simp [zeroBody], by simp [zeroBody],
    by simp [zeroBody], by simp [zeroBody], by simp [zeroBody], ?_, ?_⟩
  · intro x hx
    simp only [zeroBody, execList_cons, execList_nil, execInstr_rStore, execInstr_iAdd,
      execInstr_iLt, State.writeI_writtenR, State.writeR_writtenR, hdst, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  · intro x hx
    simp only [zeroBody, execList_cons, execList_nil, execInstr_rStore, execInstr_iAdd,
      execInstr_iLt, State.writeI_writtenI, State.writeR_writtenI, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

private lemma setupBase_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s', ExitsAt setupBase s 5 s' ∧
      s'.rmem = s.rmem ∧ s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧
      s'.imem 2 = s.imem 2 ∧ s'.imem 3 = 0 ∧
      s'.imem 5 = (if (0 : ℤ) < s.imem 1 then 1 else 0) ∧
      s'.imem 6 = (s.imem 12 + s.imem 0) + s.imem 1 + s.imem 2 ∧
      s'.imem 10 = s.imem 10 ∧ s'.imem 11 = s.imem 11 ∧ s'.imem 12 = s.imem 12 ∧
      s'.imem 14 = (s.imem 12 + s.imem 0) + s.imem 1 ∧ s'.imem 15 = s.imem 12 + s.imem 0 ∧
      (∀ a ≥ 16, s'.imem a = s.imem a) := by
  have hSL : IsStraightLine setupBase := by unfold setupBase; trivial
  refine ⟨execList setupBase s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [setupBase], by simp [setupBase], by simp [setupBase], by simp [setupBase],
    by simp [setupBase], by simp [setupBase], by simp [setupBase], by simp [setupBase],
    by simp [setupBase], by simp [setupBase], by simp [setupBase], by simp [setupBase],
    fun a ha ↦ ?_⟩
  have h15 : a ≠ 15 := by omega
  have h14 : a ≠ 14 := by omega
  have h6 : a ≠ 6 := by omega
  have h3 : a ≠ 3 := by omega
  have h5 : a ≠ 5 := by omega
  simp [setupBase, h15, h14, h6, h3, h5]

private lemma zeroAccBody_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (dst : ℕ) (hdst : (s.imem 6 + s.imem 3).natAbs = dst) :
    ∃ s', ExitsAt zeroAccBody s 4 s' ∧
      s'.rmem dst = s.rmem 2 ∧ (∀ addr, addr ≠ dst → s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧ s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = s.imem 3 + s.imem 10 ∧
      s'.imem 5 = (if s.imem 3 + s.imem 10 < s.imem 1 then 1 else 0) ∧
      s'.imem 6 = s.imem 6 ∧ s'.imem 10 = s.imem 10 ∧ s'.imem 11 = s.imem 11 ∧
      s'.imem 12 = s.imem 12 ∧ s'.imem 14 = s.imem 14 ∧ s'.imem 15 = s.imem 15 ∧
      (∀ a ≥ 16, s'.imem a = s.imem a) ∧
      s'.writtenR ⊆ s.writtenR ∪ {dst} ∧ s'.writtenI ⊆ s.writtenI ∪ {3, 4, 5} := by
  have hSL : IsStraightLine zeroAccBody := by unfold zeroAccBody; trivial
  refine ⟨execList zeroAccBody s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [zeroAccBody, hdst], fun addr hne ↦ by simp [zeroAccBody, hdst, hne],
    by simp [zeroAccBody], by simp [zeroAccBody], by simp [zeroAccBody],
    by simp [zeroAccBody], by simp [zeroAccBody], by simp [zeroAccBody],
    by simp [zeroAccBody], by simp [zeroAccBody], by simp [zeroAccBody],
    by simp [zeroAccBody], by simp [zeroAccBody], fun a ha ↦ ?_, ?_, ?_⟩
  · have h4 : a ≠ 4 := by omega
    have h3 : a ≠ 3 := by omega
    have h5 : a ≠ 5 := by omega
    simp [zeroAccBody, h4, h3, h5]
  · intro x hx
    simp only [zeroAccBody, execList_cons, execList_nil, execInstr_iAdd, execInstr_rStore,
      execInstr_iLt, State.writeI_writtenR, State.writeR_writtenR, State.writeI_imem,
      Function.update_self, hdst, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton] at hx ⊢
    tauto
  · intro x hx
    simp only [zeroAccBody, execList_cons, execList_nil, execInstr_iAdd, execInstr_rStore,
      execInstr_iLt, State.writeI_writtenI, State.writeR_writtenI, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

private lemma accumInit_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s', ExitsAt accumInit s 2 s' ∧
      s'.rmem = s.rmem ∧ s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧
      s'.imem 2 = s.imem 2 ∧ s'.imem 3 = 0 ∧
      s'.imem 5 = (if (0 : ℤ) < s.imem 2 then 1 else 0) ∧ s'.imem 6 = s.imem 6 ∧
      s'.imem 10 = s.imem 10 ∧ s'.imem 11 = s.imem 11 ∧ s'.imem 12 = s.imem 12 ∧
      s'.imem 14 = s.imem 14 ∧ s'.imem 15 = s.imem 15 ∧ (∀ a ≥ 16, s'.imem a = s.imem a) := by
  have hSL : IsStraightLine accumInit := by unfold accumInit; trivial
  refine ⟨execList accumInit s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [accumInit], by simp [accumInit], by simp [accumInit], by simp [accumInit],
    by simp [accumInit], by simp [accumInit], by simp [accumInit], by simp [accumInit],
    by simp [accumInit], by simp [accumInit], by simp [accumInit], by simp [accumInit],
    fun a ha ↦ ?_⟩
  have h3 : a ≠ 3 := by omega
  have h5 : a ≠ 5 := by omega
  simp [accumInit, h3, h5]

private lemma accumBody_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (colAddr valAddr accAddr : ℕ)
    (hcol : (s.imem 11 * s.imem 3 + s.imem 12 + s.imem 10).natAbs = colAddr)
    (hval : (s.imem 14 + s.imem 3).natAbs = valAddr)
    (hacc : (s.imem 6 + s.imem colAddr).natAbs = accAddr)
    (hcol_gt : 9 < colAddr) (hacc_gt : 9 < accAddr) (hval_gt : 9 < valAddr) :
    ∃ s', ExitsAt accumBody s 12 s' ∧
      s'.rmem accAddr = s.rmem accAddr + s.rmem valAddr ∧
      (∀ addr, addr ≠ 1 → addr ≠ 3 → addr ≠ accAddr → s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧ s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = s.imem 3 + s.imem 10 ∧
      s'.imem 5 = (if s.imem 3 + s.imem 10 < s.imem 2 then 1 else 0) ∧
      s'.imem 6 = s.imem 6 ∧ s'.imem 10 = s.imem 10 ∧ s'.imem 11 = s.imem 11 ∧
      s'.imem 12 = s.imem 12 ∧ s'.imem 14 = s.imem 14 ∧ s'.imem 15 = s.imem 15 ∧
      (∀ a ≥ 16, s'.imem a = s.imem a) ∧
      s'.writtenR ⊆ s.writtenR ∪ {1, 3, accAddr} ∧
      s'.writtenI ⊆ s.writtenI ∪ {3, 4, 5, 9} := by
  have hSL : IsStraightLine accumBody := by unfold accumBody; trivial
  refine ⟨execList accumBody s, exitsAt_of_isStraightLine hSL hs hh, ?_⟩
  have hcol_ne9 : colAddr ≠ 9 := by omega
  have hacc_ne3 : accAddr ≠ 3 := by omega
  have hval_ne3 : valAddr ≠ 3 := by omega
  have hacc_eq : (execList accumBody s).rmem accAddr = s.rmem accAddr + s.rmem valAddr := by
    simp [accumBody, hcol, hcol_ne9, hacc, hval, hval_ne3]
  have hother : ∀ addr, addr ≠ 1 → addr ≠ 3 → addr ≠ accAddr →
      (execList accumBody s).rmem addr = s.rmem addr := by
    intro addr h1 h3 hA
    simp [accumBody, hcol, hcol_ne9, hacc, h1, h3, hA]
  refine ⟨hacc_eq, hother, by simp [accumBody], by simp [accumBody], by simp [accumBody],
    by simp [accumBody], by simp [accumBody], by simp [accumBody], by simp [accumBody],
    by simp [accumBody], by simp [accumBody], by simp [accumBody], by simp [accumBody],
    fun a ha ↦ ?_, ?_, ?_⟩
  · have h9 : a ≠ 9 := by omega
    have h4 : a ≠ 4 := by omega
    have h3 : a ≠ 3 := by omega
    have h5 : a ≠ 5 := by omega
    simp [accumBody, h9, h4, h3, h5]
  · intro x hx
    simp only [accumBody, execList_cons, execList_nil, execInstr_iMul, execInstr_iAdd,
      execInstr_iLoad, execInstr_rLoad, execInstr_rAdd, execInstr_rStore, execInstr_iLt,
      State.writeI_writtenR, State.writeR_writtenR, State.writeI_imem, State.writeR_imem,
      Function.update_self, Function.update_of_ne (by decide : (12 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (10 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 4),
      Function.update_of_ne hcol_ne9, hcol, hacc,
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  · intro x hx
    simp only [accumBody, execList_cons, execList_nil, execInstr_iMul, execInstr_iAdd,
      execInstr_iLoad, execInstr_rLoad, execInstr_rAdd, execInstr_rStore, execInstr_iLt,
      State.writeI_writtenI, State.writeR_writtenI,
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

private lemma findBestInit_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s', ExitsAt findBestInit s 4 s' ∧
      s'.rmem = s.rmem ∧ s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧
      s'.imem 2 = s.imem 2 ∧ s'.imem 3 = 0 ∧
      s'.imem 5 = (if (0 : ℤ) < s.imem 1 then 1 else 0) ∧ s'.imem 6 = s.imem 6 ∧
      s'.imem 7 = 0 ∧ s'.imem 8 = 0 ∧ s'.imem 10 = s.imem 10 ∧
      s'.imem 12 = s.imem 12 ∧ s'.imem 15 = s.imem 15 := by
  have hSL : IsStraightLine findBestInit := by unfold findBestInit; trivial
  exact ⟨execList findBestInit s, exitsAt_of_isStraightLine hSL hs hh, by simp [findBestInit]⟩

private lemma loadAandTest_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (aAddr : ℕ) (haAddr : (s.imem 6 + s.imem 3).natAbs = aAddr) :
    ∃ s', ExitsAt loadAandTest s 3 s' ∧
      s'.rmem 3 = s.rmem aAddr ∧ (∀ addr, addr ≠ 3 → s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧ s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = s.imem 3 ∧ s'.imem 4 = (if s.rmem 2 < s.rmem aAddr then 1 else 0) ∧
      s'.imem 5 = s.imem 5 ∧ s'.imem 6 = s.imem 6 ∧ s'.imem 7 = s.imem 7 ∧
      s'.imem 8 = s.imem 8 ∧ s'.imem 10 = s.imem 10 ∧ s'.imem 12 = s.imem 12 ∧
      s'.imem 15 = s.imem 15 ∧
      s'.writtenR ⊆ s.writtenR ∪ {3} ∧ s'.writtenI ⊆ s.writtenI ∪ {4} := by
  have hSL : IsStraightLine loadAandTest := by unfold loadAandTest; trivial
  refine ⟨execList loadAandTest s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [loadAandTest, haAddr], fun addr hne ↦ by simp [loadAandTest, hne],
    by simp [loadAandTest], by simp [loadAandTest], by simp [loadAandTest],
    by simp [loadAandTest], by simp [loadAandTest, haAddr], by simp [loadAandTest],
    by simp [loadAandTest], by simp [loadAandTest], by simp [loadAandTest],
    by simp [loadAandTest], by simp [loadAandTest], by simp [loadAandTest], ?_, ?_⟩
  · intro x hx
    simp only [loadAandTest, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rLt, State.writeI_writtenR, State.writeR_writtenR, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  · intro x hx
    simp only [loadAandTest, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rLt, State.writeI_writtenI, State.writeR_writtenI, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

private lemma computeRatio_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (cAddr : ℕ) (hcAddr : (s.imem 15 + s.imem 3).natAbs = cAddr) :
    ∃ s', ExitsAt computeRatio s 3 s' ∧
      s'.rmem 4 = s.rmem cAddr / s.rmem 3 ∧
      (∀ addr, addr ≠ 1 → addr ≠ 4 → s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧ s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = s.imem 3 ∧ s'.imem 5 = s.imem 5 ∧ s'.imem 6 = s.imem 6 ∧
      s'.imem 7 = s.imem 7 ∧ s'.imem 8 = s.imem 8 ∧ s'.imem 10 = s.imem 10 ∧
      s'.imem 12 = s.imem 12 ∧ s'.imem 15 = s.imem 15 ∧
      s'.writtenR ⊆ s.writtenR ∪ {1, 4} ∧ s'.writtenI ⊆ s.writtenI ∪ {9} := by
  have hSL : IsStraightLine computeRatio := by unfold computeRatio; trivial
  refine ⟨execList computeRatio s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [computeRatio, hcAddr], fun addr h1 h4 ↦ by simp [computeRatio, h1, h4],
    by simp [computeRatio], by simp [computeRatio], by simp [computeRatio],
    by simp [computeRatio], by simp [computeRatio], by simp [computeRatio],
    by simp [computeRatio], by simp [computeRatio], by simp [computeRatio],
    by simp [computeRatio], by simp [computeRatio], ?_, ?_⟩
  · intro x hx
    simp only [computeRatio, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rDiv, State.writeI_writtenR, State.writeR_writtenR, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  · intro x hx
    simp only [computeRatio, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rDiv, State.writeI_writtenI, State.writeR_writtenI, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

private lemma updateBestBody_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s', ExitsAt updateBestBody s 3 s' ∧
      s'.rmem 5 = s.rmem 4 ∧ (∀ addr, addr ≠ 5 → s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧ s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = s.imem 3 ∧ s'.imem 5 = s.imem 5 ∧ s'.imem 6 = s.imem 6 ∧
      s'.imem 7 = 1 ∧ s'.imem 8 = s.imem 3 ∧ s'.imem 10 = s.imem 10 ∧
      s'.imem 12 = s.imem 12 ∧ s'.imem 15 = s.imem 15 ∧
      s'.writtenR ⊆ s.writtenR ∪ {5} ∧ s'.writtenI ⊆ s.writtenI ∪ {7, 8} := by
  have hSL : IsStraightLine updateBestBody := by unfold updateBestBody; trivial
  refine ⟨execList updateBestBody s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [updateBestBody], fun addr h5 ↦ by simp [updateBestBody, h5],
    by simp [updateBestBody], by simp [updateBestBody], by simp [updateBestBody],
    by simp [updateBestBody], by simp [updateBestBody], by simp [updateBestBody],
    by simp [updateBestBody], by simp [updateBestBody], by simp [updateBestBody],
    by simp [updateBestBody], by simp [updateBestBody], ?_, ?_⟩
  · intro x hx
    simp only [updateBestBody, execList_cons, execList_nil, execInstr_iConst, execInstr_iMov,
      execInstr_rMov, State.writeI_writtenR, State.writeR_writtenR, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  · intro x hx
    simp only [updateBestBody, execList_cons, execList_nil, execInstr_iConst, execInstr_iMov,
      execInstr_rMov, State.writeI_writtenI, State.writeR_writtenI, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

private lemma stepJ_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s', ExitsAt stepJ s 2 s' ∧
      s'.rmem = s.rmem ∧ s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧
      s'.imem 2 = s.imem 2 ∧ s'.imem 3 = s.imem 3 + s.imem 10 ∧
      s'.imem 5 = (if s.imem 3 + s.imem 10 < s.imem 1 then 1 else 0) ∧
      s'.imem 6 = s.imem 6 ∧ s'.imem 7 = s.imem 7 ∧ s'.imem 8 = s.imem 8 ∧
      s'.imem 10 = s.imem 10 ∧ s'.imem 12 = s.imem 12 ∧ s'.imem 15 = s.imem 15 ∧
      s'.writtenR ⊆ s.writtenR ∧ s'.writtenI ⊆ s.writtenI ∪ {3, 5} := by
  have hSL : IsStraightLine stepJ := by unfold stepJ; trivial
  refine ⟨execList stepJ s, exitsAt_of_isStraightLine hSL hs hh, by simp [stepJ],
    by simp [stepJ], by simp [stepJ], by simp [stepJ], by simp [stepJ], by simp [stepJ],
    by simp [stepJ], by simp [stepJ], by simp [stepJ], by simp [stepJ], by simp [stepJ],
    by simp [stepJ], ?_, ?_⟩
  · simp [stepJ]
  · intro x hx
    simp only [stepJ, execList_cons, execList_nil, execInstr_iAdd, execInstr_iLt,
      State.writeI_writtenI, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

private lemma saveXStar_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (dstAddr bAddr : ℕ)
    (hdst : (s.imem 6 + s.imem 8).natAbs = dstAddr) (hb : (s.imem 12).natAbs = bAddr)
    (hb_eq : bAddr = 16) :
    ∃ s', ExitsAt saveXStar s 7 s' ∧
      s'.rmem dstAddr = s.rmem bAddr / s.rmem dstAddr ∧
      (∀ addr, addr ≠ 1 → addr ≠ 3 → addr ≠ dstAddr → s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧ s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = 0 ∧ s'.imem 5 = (if (0 : ℤ) < s.imem 1 then 1 else 0) ∧
      s'.imem 6 = s.imem 6 ∧ s'.imem 8 = s.imem 8 ∧ s'.imem 10 = s.imem 10 := by
  have hSL : IsStraightLine saveXStar := by unfold saveXStar; trivial
  refine ⟨execList saveXStar s, exitsAt_of_isStraightLine hSL hs hh, ?_⟩
  have hb_ne3 : bAddr ≠ 3 := by omega
  have hval : (execList saveXStar s).rmem dstAddr = s.rmem bAddr / s.rmem dstAddr := by
    simp [saveXStar, hdst, hb, hb_ne3]
  have hother : ∀ addr, addr ≠ 1 → addr ≠ 3 → addr ≠ dstAddr →
      (execList saveXStar s).rmem addr = s.rmem addr := by
    intro addr h1 h3 hd
    simp [saveXStar, hdst, h1, h3, hd]
  exact ⟨hval, hother, by simp [saveXStar], by simp [saveXStar], by simp [saveXStar],
    by simp [saveXStar], by simp [saveXStar], by simp [saveXStar], by simp [saveXStar],
    by simp [saveXStar]⟩

private lemma writeBestStep_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (srcAddr bestAddr : ℕ)
    (hsrc : (s.imem 6 + s.imem 8).natAbs = srcAddr) (hbest : (s.imem 8).natAbs = bestAddr) :
    ∃ s', ExitsAt writeBestStep s 4 s' ∧
      s'.rmem bestAddr = s.rmem srcAddr ∧
      (∀ addr, addr ≠ 1 → addr ≠ bestAddr → s'.rmem addr = s.rmem addr) ∧
      s'.imem 8 = s.imem 8 ∧ s'.imem 9 = s.imem 8 - s.imem 10 := by
  have hSL : IsStraightLine writeBestStep := by unfold writeBestStep; trivial
  refine ⟨execList writeBestStep s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [writeBestStep, hsrc, hbest],
    fun addr h1 hb ↦ by simp [writeBestStep, hsrc, hbest, h1, hb],
    by simp [writeBestStep], by simp [writeBestStep]⟩

private lemma writeBest_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (srcAddr bestAddr : ℕ)
    (hsrc : (s.imem 6 + s.imem 8).natAbs = srcAddr)
    (hbest_val : s.imem 8 = bestAddr) (hi10 : s.imem 10 = 1) (hne : srcAddr ≠ bestAddr) :
    ∃ t s', ExitsAt writeBest s t s' ∧ t ≤ 8 ∧
      s'.rmem bestAddr = s.rmem srcAddr ∧
      (∀ addr, addr ≠ bestAddr → (addr = 1 → bestAddr ≠ 1 → s'.rmem 1 = 0) ∧
        (addr ≠ 1 → s'.rmem addr = s.rmem addr)) ∧
      s'.imem 0 = 1 := by
  have hbest : (s.imem 8).natAbs = bestAddr := by rw [hbest_val]; exact Int.natAbs_natCast bestAddr
  obtain ⟨s1, hE1, hs1_best, hs1_other, _, hs1_i9⟩ :=
    writeBestStep_exitsAt hs hh srcAddr bestAddr hsrc hbest
  have hs1_9val : s1.imem 9 = (bestAddr : ℤ) - 1 := by rw [hs1_i9, hbest_val, hi10]
  have hSL1 : IsStraightLine ([] : List Instr) := trivial
  have hSL2 : IsStraightLine [.rConst 1 0] := trivial
  have hIf : ∃ t2 s2,
      ExitsAt (ifZero 9 [] [.rConst 1 0]) { s1 with pc := 0 } t2 s2 ∧ t2 ≤ 3 ∧
      s2.rmem bestAddr = s.rmem srcAddr ∧ (bestAddr ≠ 1 → s2.rmem 1 = 0) ∧
      (∀ addr, addr ≠ 1 → addr ≠ bestAddr → s2.rmem addr = s.rmem addr) := by
    by_cases hb1 : bestAddr = 1
    · subst hb1
      have h9eq0 : ({ s1 with pc := 0 } : State).imem 9 = 0 := by rw [hs1_9val]; ring
      have hEnil := exitsAt_of_isStraightLine hSL1
        (s := { s1 with pc := 0, steps := s1.steps + 1 }) rfl hE1.2.2.2
      have hE2 := ifZero_exitsAt_then (pThen := []) (pElse := [.rConst 1 0])
        (s := { s1 with pc := 0 }) rfl hE1.2.2.2 h9eq0 hEnil
      refine ⟨1 + ([] : List Instr).length, _, hE2, by simp, ?_,
        fun h ↦ False.elim (h rfl), fun addr h1 _ ↦ ?_⟩
      · simpa [execList_nil] using hs1_best
      · simpa [execList_nil] using hs1_other addr h1 h1
    · have h9ne0 : ({ s1 with pc := 0 } : State).imem 9 ≠ 0 := by rw [hs1_9val]; omega
      have hErc := exitsAt_of_isStraightLine hSL2
        (s := { s1 with pc := 0, steps := s1.steps + 1 }) rfl hE1.2.2.2
      have hE2 := ifZero_exitsAt_else (pThen := []) (pElse := [.rConst 1 0])
        (s := { s1 with pc := 0 }) rfl hE1.2.2.2 h9ne0 hErc
      refine ⟨1 + ([.rConst 1 0] : List Instr).length + 1, _, hE2, by simp,
        ?_, fun _ ↦ ?_, fun addr h1 hba ↦ ?_⟩
      · simpa [execList_cons, execList_nil, hb1] using hs1_best
      · simp [execList_cons, execList_nil]
      · simpa [execList_cons, execList_nil, h1] using hs1_other addr h1 hba
  obtain ⟨t2, s2, hE2, ht2_le, hs2_best, hs2_r1, hs2_other⟩ := hIf
  have hSL3 : IsStraightLine [.iConst 0 1] := trivial
  have hE3 := exitsAt_of_isStraightLine hSL3 (s := { s2 with pc := 0 }) rfl hE2.2.2.2
  have hE23 := seq_exitsAt rfl hE2 hE3
  have hEAll := seq_exitsAt hs hE1 hE23
  refine ⟨4 + (t2 + 1), _, hEAll, by omega, ?_, fun addr hba ↦ ⟨fun _ hne1 ↦ ?_, fun h1 ↦ ?_⟩, ?_⟩
  · simpa [execList_cons, execList_nil] using hs2_best
  · simpa [execList_cons, execList_nil] using hs2_r1 hne1
  · simpa [execList_cons, execList_nil] using hs2_other addr h1 hba
  · simp [execList_cons, execList_nil]

/-! ### 3. Composite Loop and Single-Constraint Phase Lemmas -/

private lemma natAbs_sub_succ_lt {k n : ℕ} (h : k < n) :
    ((n : ℤ) - ((k : ℤ) + 1)).natAbs < ((n : ℤ) - (k : ℤ)).natAbs := by omega

private lemma add16_ne {a c : ℕ} (hc : c < 16) : 16 + a ≠ c := by omega

private lemma gt9_add16 (a : ℕ) : 9 < 16 + a := by omega

private lemma ite_coe_add_one {k n : ℕ} :
    (if (k : ℤ) + 1 < (n : ℤ) then (1 : ℤ) else 0) = if k + 1 < n then 1 else 0 := by
  split_ifs <;> first | rfl | omega

private lemma ite_coe_zero {n : ℕ} :
    (if (0 : ℤ) < (n : ℤ) then (1 : ℤ) else 0) = if 0 < n then 1 else 0 := by
  split_ifs <;> first | rfl | omega

private lemma sixteen_lt_base (L : SparseCoveringLP) (k : ℕ) :
    16 < 16 + L.m + L.n + L.entries.length + k := by
  have := L.hm; have := L.hn; omega

private def accumPrefixSum (L : SparseCoveringLP) (k : ℕ) (j : Fin L.n) : ℝ :=
  ∑ r : Fin L.entries.length,
    if r.1 < k ∧ L.entries[r].row = 0 ∧ L.entries[r].col = j.1 then L.entries[r].val else 0

private lemma accumPrefixSum_zero (L : SparseCoveringLP) (j : Fin L.n) :
    accumPrefixSum L 0 j = 0 := by
  refine Finset.sum_eq_zero fun r _ ↦ ?_; simp

private lemma accumPrefixSum_succ_eq (L : SparseCoveringLP) {k : ℕ} (hk : k < L.entries.length)
    (hrow : L.entries[k].row = 0) {j : Fin L.n} (hj : j.1 = L.entries[k].col) :
    accumPrefixSum L (k + 1) j = accumPrefixSum L k j + L.entries[k].val := by
  have hsub : accumPrefixSum L (k + 1) j - accumPrefixSum L k j = L.entries[k].val := by
    dsimp [accumPrefixSum]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨k, hk⟩]
    · simp [hrow, hj]
    · intro r _ hne
      have hrk : r.1 ≠ k := fun h ↦ hne (Fin.ext h)
      have : (r.1 < k + 1 ↔ r.1 < k) := by omega
      simp [this]
    · intro h; exact False.elim (h (Finset.mem_univ (⟨k, hk⟩ : Fin L.entries.length)))
  linarith

private lemma accumPrefixSum_succ_ne (L : SparseCoveringLP) {k : ℕ} (hk : k < L.entries.length)
    {j : Fin L.n} (hj : j.1 ≠ L.entries[k].col) :
    accumPrefixSum L (k + 1) j = accumPrefixSum L k j := by
  dsimp [accumPrefixSum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrk : r.1 = k
  · have hre : r = ⟨k, hk⟩ := Fin.ext hrk; subst hre; simp [Ne.symm hj]
  · simp [show (r.1 < k ↔ r.1 < k + 1) by omega]

/-- Shared loop lemma for zeroing `rmem[0 .. n - 1]`. -/
theorem zeroLoop_exitsAt (n : ℕ) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false)
    (hi1 : s.imem 1 = n) (hi3 : s.imem 3 = 0)
    (hi5 : s.imem 5 = if 0 < n then 1 else 0) (hi10 : s.imem 10 = 1) (hr2 : s.rmem 2 = 0) :
    ∃ t s', ExitsAt (whileNZ 5 zeroBody) s t s' ∧ t ≤ 5 * n + 1 ∧
      (∀ j < n, s'.rmem j = 0) ∧ (∀ addr ≥ n, s'.rmem addr = s.rmem addr) ∧
      s'.imem 1 = n ∧ s'.imem 6 = s.imem 6 ∧ s'.imem 8 = s.imem 8 ∧ s'.imem 10 = 1 := by
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    im 1 = n ∧ im 6 = s.imem 6 ∧ im 8 = s.imem 8 ∧ im 10 = 1 ∧ rm 2 = 0 ∧
    (∀ addr ≥ n, rm addr = s.rmem addr) ∧
    (∃ k ≤ n, im 3 = k ∧ im 5 = (if k < n then 1 else 0) ∧ ∀ j < k, rm j = 0)
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ n - im 3 |>.natAbs
  have hInv0 : Inv s.rmem s.imem :=
    ⟨hi1, rfl, rfl, hi10, hr2, fun _ _ ↦ rfl, 0, Nat.zero_le n, hi3, hi5, fun _ hj ↦ by omega⟩
  have hLoop : ∃ t s', ExitsAt (whileNZ 5 zeroBody) s t s' ∧
      t ≤ variant s.rmem s.imem * (3 + 2) + 1 ∧ Inv s'.rmem s'.imem ∧ s'.imem 5 = 0 ∧
      s'.writtenR ⊆ s.writtenR ∪ Finset.range n ∧ s'.writtenI ⊆ s.writtenI ∪ {3, 5} := by
    refine whileNZ_exitsAt_of_variant 5 zeroBody Inv variant 3 (Finset.range n) {3, 5} ?_
      hs hh hInv0
    intro sc _ hsch hInvS hcond
    rcases hInvS with ⟨hci1, hci6, hci8, hci10, hcr2, hcrge, k, _hkn, hci3, hci5, hczero⟩
    have hkn_lt : k < n := by
      by_contra hge
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at hci5
      exact hcond hci5
    have hdst : (({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 3).natAbs = k := by
      change (sc.imem 3).natAbs = k; rw [hci3]; exact Int.natAbs_natCast k
    obtain ⟨s', hBody, hs'_dst, hs'_other, hs'_i1, hs'_i3, hs'_i5,
      hs'_i6, hs'_i8, hs'_i10, hs'_wR, hs'_wI⟩ :=
      zeroBody_exitsAt (s := { sc with pc := 0, steps := sc.steps + 1 }) rfl hsch k hdst
    refine ⟨3, s', hBody, le_rfl, ⟨hs'_i1.trans hci1, hs'_i6.trans hci6, hs'_i8.trans hci8,
      hs'_i10.trans hci10, ?_, ?_, k + 1, hkn_lt, by rw [hs'_i3, hci3, hci10]; norm_cast, ?_, ?_⟩,
      ?_, ?_, hs'_wI⟩
    · by_cases h2k : 2 = k
      · rw [h2k, hs'_dst, hcr2]
      · rw [hs'_other 2 h2k, hcr2]
    · intro addr ha; rw [hs'_other addr (by omega), hcrge addr ha]
    · rw [hs'_i5, hci3, hci10, hci1, ite_coe_add_one]
    · intro j hj
      by_cases hjk : j = k
      · rw [hjk, hs'_dst, hcr2]
      · rw [hs'_other j hjk]; exact hczero j (by omega)
    · dsimp [variant]; rw [hs'_i3, hci3, hci10]; omega
    · exact hs'_wR.trans (Finset.union_subset_union_right (by simpa using hkn_lt))
  obtain ⟨t, s', hE, ht_le, hInv', _, _, _⟩ := hLoop
  rcases hInv' with ⟨hs'_i1, hs'_i6, hs'_i8, hs'_i10, _, hs'_rge, k2, hk2n, _, hk2_i5, hs'_zero⟩
  have hk2_eq : k2 = n := by
    by_contra hne
    have hlt : k2 < n := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hk2_i5; omega
  rw [hk2_eq] at hs'_zero
  have hvar : variant s.rmem s.imem = n := by dsimp [variant]; rw [hi3]; simp
  rw [hvar] at ht_le
  exact ⟨t, s', hE, by omega, hs'_zero, hs'_rge, hs'_i1, hs'_i6, hs'_i8, hs'_i10⟩

private lemma setupAndZeroAccProg_exitsAt (L : SparseCoveringLP) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false)
    (hi0 : s.imem 0 = L.m) (hi1 : s.imem 1 = L.n) (hi2 : s.imem 2 = L.entries.length)
    (hi10 : s.imem 10 = 1) (hi11 : s.imem 11 = 2) (hi12 : s.imem 12 = 16)
    (hr2 : s.rmem 2 = 0) :
    let base := 16 + L.m + L.n + L.entries.length
    ∃ t s', ExitsAt setupAndZeroAccProg s t s' ∧ t ≤ 6 * L.n + 6 ∧
      (∀ j < L.n, s'.rmem (base + j) = 0) ∧ (∀ addr < base, s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = L.m ∧ s'.imem 1 = L.n ∧ s'.imem 2 = L.entries.length ∧
      s'.imem 6 = base ∧ s'.imem 10 = 1 ∧ s'.imem 11 = 2 ∧ s'.imem 12 = 16 ∧
      s'.imem 14 = 16 + L.m + L.n ∧ s'.imem 15 = 16 + L.m ∧ (∀ a ≥ 16, s'.imem a = s.imem a) := by
  obtain ⟨s1, hE1, hs1_r, hs1_i0, hs1_i1, hs1_i2, hs1_i3, hs1_i5, hs1_i6,
    hs1_i10, hs1_i11, hs1_i12, hs1_i14, hs1_i15, hs1_ige⟩ := setupBase_exitsAt hs hh
  let base := 16 + L.m + L.n + L.entries.length
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    im 0 = L.m ∧ im 1 = L.n ∧ im 2 = L.entries.length ∧ im 6 = base ∧
    im 10 = 1 ∧ im 11 = 2 ∧ im 12 = 16 ∧ im 14 = 16 + L.m + L.n ∧ im 15 = 16 + L.m ∧
    rm 2 = 0 ∧ (∀ addr < base, rm addr = s.rmem addr) ∧ (∀ a ≥ 16, im a = s.imem a) ∧
    (∃ k ≤ L.n, im 3 = k ∧ im 5 = (if k < L.n then 1 else 0) ∧ ∀ j < k, rm (base + j) = 0)
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ L.n - im 3 |>.natAbs
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨hs1_i0.trans hi0, hs1_i1.trans hi1, hs1_i2.trans hi2,
      by rw [hs1_i6, hi12, hi0, hi1, hi2]; omega, hs1_i10.trans hi10, hs1_i11.trans hi11,
      hs1_i12.trans hi12, by rw [hs1_i14, hi12, hi0, hi1],
      by rw [hs1_i15, hi12, hi0], by rw [hs1_r]; exact hr2,
      fun addr _ ↦ by rw [hs1_r], hs1_ige, 0, Nat.zero_le _, hs1_i3, ?_, fun _ hj ↦ by omega⟩
    rw [hs1_i5, hi1, ite_coe_zero]
  have hLoop : ∃ t2 s2, ExitsAt (whileNZ 5 zeroAccBody) { s1 with pc := 0 } t2 s2 ∧
      t2 ≤ variant s1.rmem s1.imem * (4 + 2) + 1 ∧ Inv s2.rmem s2.imem ∧ s2.imem 5 = 0 ∧
      s2.writtenR ⊆ s1.writtenR ∪ Finset.Ico base (base + L.n) ∧
      s2.writtenI ⊆ s1.writtenI ∪ {3, 4, 5} := by
    refine whileNZ_exitsAt_of_variant 5 zeroAccBody Inv variant 4
      (Finset.Ico base (base + L.n)) {3, 4, 5} ?_ rfl hE1.2.2.2 hInv1
    intro sc _ hsch hInvS hcond
    rcases hInvS with ⟨hci0, hci1, hci2, hci6, hci10, hci11, hci12, hci14, hci15,
      hcr2, hcrlt, hcige, k, _hkn, hci3, hci5, hczero⟩
    have hkn_lt : k < L.n := by
      by_contra hge
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at hci5; exact hcond hci5
    have hdst : (({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 6 +
        ({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 3).natAbs = base + k := by
      change (sc.imem 6 + sc.imem 3).natAbs = base + k
      rw [hci6, hci3]; exact Int.natAbs_natCast (base + k)
    obtain ⟨s', hBody, hs'_dst, hs'_other, hs'_i0, hs'_i1, hs'_i2, hs'_i3, hs'_i5,
      hs'_i6, hs'_i10, hs'_i11, hs'_i12, hs'_i14, hs'_i15, hs'_ige, hs'_wR, hs'_wI⟩ :=
      zeroAccBody_exitsAt (s := { sc with pc := 0, steps := sc.steps + 1 }) rfl hsch
        (base + k) hdst
    have hsi5 : s'.imem 5 = (if k + 1 < L.n then 1 else 0) := by
      rw [hs'_i5, hci3, hci10, hci1, ite_coe_add_one]
    have hszero : ∀ j < k + 1, s'.rmem (base + j) = 0 := by
      intro j hj
      by_cases hjk : j = k
      · rw [hjk, hs'_dst, hcr2]
      · rw [hs'_other (base + j) (by omega)]; exact hczero j (by omega)
    have hInv' : Inv s'.rmem s'.imem :=
      ⟨hs'_i0.trans hci0, hs'_i1.trans hci1, hs'_i2.trans hci2,
        hs'_i6.trans hci6, hs'_i10.trans hci10, hs'_i11.trans hci11, hs'_i12.trans hci12,
        hs'_i14.trans hci14, hs'_i15.trans hci15,
        by
          have h2b : 2 ≠ base + k := by
            dsimp [base]
            rw [Nat.add_assoc 16, Nat.add_assoc 16, Nat.add_assoc 16]
            exact Ne.symm (add16_ne (by decide))
          rw [hs'_other 2 h2b, hcr2],
        fun addr ha ↦ by
          rw [hs'_other addr (Nat.ne_of_lt (lt_of_lt_of_le ha (Nat.le_add_right _ _))),
            hcrlt addr ha],
        fun a ha ↦ (hs'_ige a ha).trans (hcige a ha), k + 1, hkn_lt,
        by rw [hs'_i3, hci3, hci10]; norm_cast, hsi5, hszero⟩
    have hVar' : variant s'.rmem s'.imem < variant sc.rmem sc.imem := by
      dsimp [variant]; rw [hs'_i3, hci3, hci10]; exact natAbs_sub_succ_lt hkn_lt
    have hwR' : s'.writtenR ⊆ sc.writtenR ∪ Finset.Ico base (base + L.n) :=
      hs'_wR.trans (Finset.union_subset_union_right
        (Finset.singleton_subset_iff.mpr (Finset.mem_Ico.mpr
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hkn_lt _⟩)))
    exact ⟨4, s', hBody, le_rfl, hInv', hVar', hwR', hs'_wI⟩
  obtain ⟨t2, s2, hE2, ht2_le, hInv2, hs2_i5, _, _⟩ := hLoop
  rcases hInv2 with ⟨hs2_i0, hs2_i1, hs2_i2, hs2_i6, hs2_i10, hs2_i11, hs2_i12, hs2_i14,
    hs2_i15, _, hs2_rlt, hs2_ige, k2, hk2n, _, hk2_i5, hs2_zero⟩
  have hk2_eq : k2 = L.n := by
    by_contra hne
    have hlt : k2 < L.n := Nat.lt_of_le_of_ne hk2n hne
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hk2_i5
    rw [hs2_i5] at hk2_i5; exact absurd hk2_i5 (by decide)
  rw [hk2_eq] at hs2_zero
  have hvar : variant s1.rmem s1.imem = L.n := by dsimp [variant]; rw [hs1_i3]; simp
  rw [hvar] at ht2_le
  have ht_tot : 5 + t2 ≤ 6 * L.n + 6 := calc
    5 + t2 ≤ 5 + (L.n * (4 + 2) + 1) := Nat.add_le_add_left ht2_le 5
    _ = 6 * L.n + 6 := by ring
  exact ⟨5 + t2, _, seq_exitsAt hs hE1 hE2, ht_tot, hs2_zero, hs2_rlt, hs2_i0, hs2_i1,
    hs2_i2, hs2_i6, hs2_i10, hs2_i11, hs2_i12, hs2_i14, hs2_i15, hs2_ige⟩

private lemma accumEntriesProg_exitsAt (L : SparseCoveringLP) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false) (hm1 : L.m = 1)
    (hi0 : s.imem 0 = L.m) (hi1 : s.imem 1 = L.n) (hi2 : s.imem 2 = L.entries.length)
    (hi6 : s.imem 6 = 16 + L.m + L.n + L.entries.length)
    (hi10 : s.imem 10 = 1) (hi11 : s.imem 11 = 2) (hi12 : s.imem 12 = 16)
    (hi14 : s.imem 14 = 16 + L.m + L.n) (hi15 : s.imem 15 = 16 + L.m)
    (hi_col : ∀ k : ℕ, (hk : k < L.entries.length) →
      s.imem (16 + 2 * k + 1) = (L.entries[k].col : ℤ))
    (hr_val : ∀ k : ℕ, (hk : k < L.entries.length) →
      s.rmem (16 + L.m + L.n + k) = L.entries[k].val)
    (hr_acc0 : ∀ j : Fin L.n, s.rmem (16 + L.m + L.n + L.entries.length + j.1) = 0)
    (hr_b0 : s.rmem 16 = L.b ⟨0, L.m_pos⟩)
    (hr_c : ∀ j : Fin L.n, s.rmem (16 + L.m + j.1) = L.c j) (hr_2 : s.rmem 2 = 0) :
    let base := 16 + L.m + L.n + L.entries.length
    ∃ t s', ExitsAt accumEntriesProg s t s' ∧ t ≤ 14 * L.entries.length + 3 ∧
      (∀ j : Fin L.n, s'.rmem (base + j.1) = L.assembledMatrix ⟨0, L.m_pos⟩ j) ∧
      s'.rmem 2 = 0 ∧ s'.rmem 16 = L.b ⟨0, L.m_pos⟩ ∧
      (∀ j : Fin L.n, s'.rmem (16 + L.m + j.1) = L.c j) ∧
      s'.imem 0 = L.m ∧ s'.imem 1 = L.n ∧ s'.imem 2 = L.entries.length ∧
      s'.imem 6 = base ∧ s'.imem 10 = 1 ∧ s'.imem 12 = 16 ∧ s'.imem 15 = 16 + L.m := by
  let base := 16 + L.m + L.n + L.entries.length
  let N := L.entries.length
  obtain ⟨s1, hE1, hs1_r, hs1_i0, hs1_i1, hs1_i2, hs1_i3, hs1_i5, hs1_i6,
    hs1_i10, hs1_i11, hs1_i12, hs1_i14, hs1_i15, hs1_ige⟩ := accumInit_exitsAt hs hh
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    im 0 = L.m ∧ im 1 = L.n ∧ im 2 = N ∧ im 6 = base ∧
    im 10 = 1 ∧ im 11 = 2 ∧ im 12 = 16 ∧ im 14 = 16 + L.m + L.n ∧ im 15 = 16 + L.m ∧
    rm 2 = 0 ∧ rm 16 = L.b ⟨0, L.m_pos⟩ ∧
    (∀ j : Fin L.n, rm (16 + L.m + j.1) = L.c j) ∧
    (∀ r < N, rm (16 + L.m + L.n + r) = L.entries[r]!.val) ∧
    (∀ a ≥ 16, im a = s.imem a) ∧
    (∃ k ≤ N, im 3 = k ∧ im 5 = (if k < N then 1 else 0) ∧
      ∀ j : Fin L.n, rm (base + j.1) = accumPrefixSum L k j)
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ N - im 3 |>.natAbs
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨hs1_i0.trans hi0, hs1_i1.trans hi1, hs1_i2.trans hi2, hs1_i6.trans hi6,
      hs1_i10.trans hi10, hs1_i11.trans hi11, hs1_i12.trans hi12, hs1_i14.trans hi14,
      hs1_i15.trans hi15, by rw [hs1_r]; exact hr_2, by rw [hs1_r]; exact hr_b0,
      fun j ↦ by rw [hs1_r]; exact hr_c j,
      fun r hr ↦ by rw [hs1_r, hr_val r hr, getElem!_pos L.entries r hr],
      hs1_ige, 0, Nat.zero_le N, hs1_i3, ?_, fun j ↦ ?_⟩
    · rw [hs1_i5, hi2, ite_coe_zero]
    · rw [hs1_r, hr_acc0 j, accumPrefixSum_zero]
  have hLoop : ∃ t2 s2, ExitsAt (whileNZ 5 accumBody) { s1 with pc := 0 } t2 s2 ∧
      t2 ≤ variant s1.rmem s1.imem * (12 + 2) + 1 ∧ Inv s2.rmem s2.imem ∧ s2.imem 5 = 0 ∧
      s2.writtenR ⊆ s1.writtenR ∪ ({1, 3} ∪ Finset.Ico base (base + L.n)) ∧
      s2.writtenI ⊆ s1.writtenI ∪ {3, 4, 5, 9} := by
    refine whileNZ_exitsAt_of_variant 5 accumBody Inv variant 12
      ({1, 3} ∪ Finset.Ico base (base + L.n)) {3, 4, 5, 9} ?_ rfl hE1.2.2.2 hInv1
    intro sc _ hsch hInvS hcond
    rcases hInvS with ⟨hci0, hci1, hci2, hci6, hci10, hci11, hci12, hci14, hci15,
      hcr2, hcr16, hcrc, hcrval, hcige, k, _hkN, hci3, hci5, hcacc⟩
    have hk_lt : k < N := by
      by_contra hge
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at hci5; exact hcond hci5
    have hjk_lt : L.entries[k].col < L.n :=
      (L.entries_valid L.entries[k] (List.getElem_mem hk_lt)).2.1
    have hrow_eq : L.entries[k].row = 0 := by
      have hr := (L.entries_valid L.entries[k] (List.getElem_mem hk_lt)).1
      rw [hm1] at hr; exact Nat.lt_one_iff.mp hr
    have hcolA : (({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 11 *
        ({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 3 +
        ({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 12 +
        ({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 10).natAbs =
        16 + 2 * k + 1 := by
      change (sc.imem 11 * sc.imem 3 + sc.imem 12 + sc.imem 10).natAbs = 16 + 2 * k + 1
      rw [hci11, hci3, hci12, hci10]
      have : (2 : ℤ) * ↑k + 16 + 1 = ↑(16 + 2 * k + 1) := by push_cast; ring
      rw [this]; exact Int.natAbs_natCast (16 + 2 * k + 1)
    have hvalA : (({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 14 +
        ({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 3).natAbs =
        16 + L.m + L.n + k := by
      change (sc.imem 14 + sc.imem 3).natAbs = 16 + L.m + L.n + k
      rw [hci14, hci3]
      have : (16 + (L.m : ℤ) + L.n) + ↑k = ↑(16 + L.m + L.n + k) := by push_cast; ring
      rw [this]; exact Int.natAbs_natCast (16 + L.m + L.n + k)
    have haccA : (({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 6 +
        ({ sc with pc := 0, steps := sc.steps + 1 } : State).imem (16 + 2 * k + 1)).natAbs =
        base + L.entries[k].col := by
      change (sc.imem 6 + sc.imem (16 + 2 * k + 1)).natAbs = base + L.entries[k].col
      rw [hci6, hcige (16 + 2 * k + 1) (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)),
        hi_col k hk_lt]
      exact Int.natAbs_natCast (base + L.entries[k].col)
    have hcol_gt9 : 9 < 16 + 2 * k + 1 := gt9_add16 (2 * k + 1)
    have hacc_gt9 : 9 < base + L.entries[k].col := by
      dsimp [base]; rw [Nat.add_assoc 16, Nat.add_assoc 16, Nat.add_assoc 16]; exact gt9_add16 _
    have hval_gt9 : 9 < 16 + L.m + L.n + k := by
      rw [Nat.add_assoc 16, Nat.add_assoc 16]; exact gt9_add16 _
    obtain ⟨s', hBody, hs'_acc, hs'_other, hs'_i0, hs'_i1, hs'_i2, hs'_i3, hs'_i5,
      hs'_i6, hs'_i10, hs'_i11, hs'_i12, hs'_i14, hs'_i15, hs'_ige, hs'_wR, hs'_wI⟩ :=
      accumBody_exitsAt (s := { sc with pc := 0, steps := sc.steps + 1 }) rfl hsch
        (16 + 2 * k + 1) (16 + L.m + L.n + k) (base + L.entries[k].col)
        hcolA hvalA haccA hcol_gt9 hacc_gt9 hval_gt9
    have hsi5 : s'.imem 5 = (if k + 1 < N then 1 else 0) := by
      rw [hs'_i5, hci3, hci10, hci2, ite_coe_add_one]
    have hsr_other : ∀ r < N, s'.rmem (16 + L.m + L.n + r) = L.entries[r]!.val := by
      intro r hr
      have hne1 : 16 + L.m + L.n + r ≠ 1 := by
        rw [Nat.add_assoc 16, Nat.add_assoc 16]; exact add16_ne (by decide)
      have hne3 : 16 + L.m + L.n + r ≠ 3 := by
        rw [Nat.add_assoc 16, Nat.add_assoc 16]; exact add16_ne (by decide)
      have hneA : 16 + L.m + L.n + r ≠ base + L.entries[k].col :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) (Nat.le_add_right base _))
      rw [hs'_other (16 + L.m + L.n + r) hne1 hne3 hneA, hcrval r hr]
    have hs_acc' : ∀ j : Fin L.n, s'.rmem (base + j.1) = accumPrefixSum L (k + 1) j := by
      intro j
      by_cases hjjk : j.1 = L.entries[k].col
      · have hjeq : j = ⟨L.entries[k].col, hjk_lt⟩ := Fin.ext hjjk; subst hjeq
        have hval_k : sc.rmem (16 + L.m + L.n + k) = L.entries[k].val := by
          simpa [getElem!_pos L.entries k hk_lt] using hcrval k hk_lt
        rw [hs'_acc, hcacc ⟨L.entries[k].col, hjk_lt⟩, hval_k,
          accumPrefixSum_succ_eq L hk_lt hrow_eq rfl]
      · have hne1 : base + j.1 ≠ 1 := by
          dsimp [base]; rw [Nat.add_assoc 16, Nat.add_assoc 16, Nat.add_assoc 16]
          exact add16_ne (by decide)
        have hne3 : base + j.1 ≠ 3 := by
          dsimp [base]; rw [Nat.add_assoc 16, Nat.add_assoc 16, Nat.add_assoc 16]
          exact add16_ne (by decide)
        have hne_acc : base + j.1 ≠ base + L.entries[k].col :=
          fun h ↦ hjjk (Nat.add_left_cancel h)
        rw [hs'_other (base + j.1) hne1 hne3 hne_acc, hcacc j,
          accumPrefixSum_succ_ne L hk_lt hjjk]
    have hInv' : Inv s'.rmem s'.imem :=
      ⟨hs'_i0.trans hci0, hs'_i1.trans hci1, hs'_i2.trans hci2,
        hs'_i6.trans hci6, hs'_i10.trans hci10, hs'_i11.trans hci11, hs'_i12.trans hci12,
        hs'_i14.trans hci14, hs'_i15.trans hci15,
        by
          have h2A : 2 ≠ base + L.entries[k].col := by
            dsimp [base]; rw [Nat.add_assoc 16, Nat.add_assoc 16, Nat.add_assoc 16]
            exact Ne.symm (add16_ne (by decide))
          rw [hs'_other 2 (by decide) (by decide) h2A, hcr2],
        by
          have h16A : 16 ≠ base + L.entries[k].col :=
            Nat.ne_of_lt (sixteen_lt_base L (L.entries[k].col))
          rw [hs'_other 16 (by decide) (by decide) h16A, hcr16],
        fun j ↦ by
          have hc1 : 16 + L.m + j.1 ≠ 1 := by
            rw [Nat.add_assoc 16]; exact add16_ne (by decide)
          have hc3 : 16 + L.m + j.1 ≠ 3 := by
            rw [Nat.add_assoc 16]; exact add16_ne (by decide)
          have hcA : 16 + L.m + j.1 ≠ base + L.entries[k].col :=
            Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right base _)))
          rw [hs'_other (16 + L.m + j.1) hc1 hc3 hcA, hcrc j],
        hsr_other, fun a ha ↦ (hs'_ige a ha).trans (hcige a ha), k + 1, hk_lt,
        by rw [hs'_i3, hci3, hci10]; norm_cast, hsi5, hs_acc'⟩
    have hVar' : variant s'.rmem s'.imem < variant sc.rmem sc.imem := by
      dsimp [variant]; rw [hs'_i3, hci3, hci10]; exact natAbs_sub_succ_lt hk_lt
    have hwR' : s'.writtenR ⊆ sc.writtenR ∪ ({1, 3} ∪ Finset.Ico base (base + L.n)) := by
      refine hs'_wR.trans (Finset.union_subset_union_right ?_)
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_right _
          (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hjk_lt _⟩)
    exact ⟨12, s', hBody, le_rfl, hInv', hVar', hwR', hs'_wI⟩
  obtain ⟨t2, s2, hE2, ht2_le, hInv2, hs2_i5, _, _⟩ := hLoop
  rcases hInv2 with ⟨hs2_i0, hs2_i1, hs2_i2, hs2_i6, hs2_i10, _, hs2_i12, _, hs2_i15,
    hs2_r2, hs2_r16, hs2_rc, _, _, k2, hk2N, _, hk2_i5, hs2_acc⟩
  have hk2_eq : k2 = N := by
    by_contra hne
    have hlt : k2 < N := Nat.lt_of_le_of_ne hk2N hne
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hk2_i5
    rw [hs2_i5] at hk2_i5; exact absurd hk2_i5 (by decide)
  rw [hk2_eq] at hs2_acc
  have hvar : variant s1.rmem s1.imem = N := by dsimp [variant]; rw [hs1_i3]; simp
  rw [hvar] at ht2_le
  have ht_tot : 2 + t2 ≤ 14 * N + 3 := calc
    2 + t2 ≤ 2 + (N * (12 + 2) + 1) := Nat.add_le_add_left ht2_le 2
    _ = 14 * N + 3 := by ring
  refine ⟨2 + t2, _, seq_exitsAt hs hE1 hE2, ht_tot, fun j ↦ ?_, hs2_r2, hs2_r16, hs2_rc,
    hs2_i0, hs2_i1, hs2_i2, hs2_i6, hs2_i10, hs2_i12, hs2_i15⟩
  rw [hs2_acc j, SparseCoveringLP.assembledMatrix_def]
  dsimp [accumPrefixSum, N]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [r.isLt]

private lemma selectBest_exitsAt (L : SparseCoveringLP) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false)
    (hi0 : s.imem 0 = L.m) (hi1 : s.imem 1 = L.n)
    (hi6 : s.imem 6 = 16 + L.m + L.n + L.entries.length)
    (hi10 : s.imem 10 = 1) (hi12 : s.imem 12 = 16) (hi15 : s.imem 15 = 16 + L.m)
    (hr2 : s.rmem 2 = 0) (j : Fin L.n) (hij : s.imem 3 = j.1)
    (hApos : 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j)
    (hr4 : s.rmem 4 = L.c j / L.assembledMatrix ⟨0, L.m_pos⟩ j)
    (hfound_bool : s.imem 7 = 0 ∨ s.imem 7 = 1)
    (hfound_inv : s.imem 7 = 0 → ∀ j' : Fin L.n, j'.1 < j.1 →
      L.assembledMatrix ⟨0, L.m_pos⟩ j' = 0)
    (hbest_inv : s.imem 7 = 1 →
      ∃ bJ : Fin L.n, bJ.1 < j.1 ∧ s.imem 8 = bJ.1 ∧
        0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        s.rmem 5 = L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        ∀ j' : Fin L.n, j'.1 < j.1 → 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
          s.rmem 5 ≤ L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j') :
    ∃ t s', ExitsAt (ifZero 7 updateBestBody checkBetterBody) s t s' ∧ t ≤ 10 ∧
      s'.imem 0 = L.m ∧ s'.imem 1 = L.n ∧ s'.imem 3 = j.1 ∧
      s'.imem 6 = 16 + L.m + L.n + L.entries.length ∧ s'.imem 7 = 1 ∧
      s'.imem 10 = 1 ∧ s'.imem 12 = 16 ∧ s'.imem 15 = 16 + L.m ∧ s'.rmem 2 = 0 ∧
      (∀ addr ≥ 16, s'.rmem addr = s.rmem addr) ∧
      (∃ bJ : Fin L.n, bJ.1 < j.1 + 1 ∧ s'.imem 8 = bJ.1 ∧
        0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        s'.rmem 5 = L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        ∀ j' : Fin L.n, j'.1 < j.1 + 1 → 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
          s'.rmem 5 ≤ L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j') ∧
      s'.writtenR ⊆ s.writtenR ∪ {5} ∧ s'.writtenI ⊆ s.writtenI ∪ {7, 8, 9} := by
  rcases hfound_bool with hf0 | hf1
  · obtain ⟨sU, hEU, hsU_r5, hsU_ro, hsU_i0, hsU_i1, _, hsU_i3, _,
      hsU_i6, hsU_i7, hsU_i8, hsU_i10, hsU_i12, hsU_i15, hsU_wR, hsU_wI⟩ :=
      updateBestBody_exitsAt (s := { s with steps := s.steps + 1 }) hs hh
    have hEIf := ifZero_exitsAt_then (pThen := updateBestBody) (pElse := checkBetterBody)
      hs hh hf0 hEU
    refine ⟨1 + 3, _, hEIf, by decide,
      by simpa using hsU_i0.trans hi0, by simpa using hsU_i1.trans hi1,
      by simpa using hsU_i3.trans hij, by simpa using hsU_i6.trans hi6,
      by simpa using hsU_i7, by simpa using hsU_i10.trans hi10,
      by simpa using hsU_i12.trans hi12, by simpa using hsU_i15.trans hi15,
      by simpa using (hsU_ro 2 (by decide)).trans hr2,
      fun addr ha ↦ by simpa using hsU_ro addr (by omega),
      ⟨j, Nat.lt_succ_self _, by simpa using hsU_i8.trans hij, hApos,
        by simpa using hsU_r5.trans hr4, fun j' hj' hj'pos ↦ ?_⟩,
      by simpa using hsU_wR, ?_⟩
    · rcases (by omega : j'.1 < j.1 ∨ j'.1 = j.1) with hlt | heq
      · exfalso; linarith [hfound_inv hf0 j' hlt]
      · have hjeq : j' = j := Fin.ext heq; subst hjeq
        simpa using le_of_eq (hsU_r5.trans hr4)
    · intro x hx
      have hx' := hsU_wI hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      tauto
  · have h7ne0 : s.imem 7 ≠ 0 := by rw [hf1]; decide
    obtain ⟨bJ, hbJ_lt, hbJ_i8, hbJ_pos, hbJ_r5, hbJ_min⟩ := hbest_inv hf1
    have hSL_rlt : IsStraightLine [.rLt 9 4 5] := trivial
    have hE_rlt := exitsAt_of_isStraightLine hSL_rlt
      (s := { s with pc := 0, steps := s.steps + 1 }) rfl hh
    let sCmp := execList [.rLt 9 4 5] { s with pc := 0, steps := s.steps + 1 }
    have hsCmp_i9 : sCmp.imem 9 = if s.rmem 4 < s.rmem 5 then 1 else 0 := by simp [sCmp]
    have hsCmp_r : sCmp.rmem = s.rmem := by simp [sCmp]
    have hsCmp_wR : sCmp.writtenR ⊆ s.writtenR := by simp [sCmp]
    have hsCmp_wI : sCmp.writtenI ⊆ s.writtenI ∪ {9} := by
      intro x hx; simp [sCmp] at hx ⊢; tauto
    have hCB : ∃ tCB sCB,
        ExitsAt checkBetterBody { s with pc := 0, steps := s.steps + 1 } tCB sCB ∧ tCB ≤ 6 ∧
        sCB.imem 0 = L.m ∧ sCB.imem 1 = L.n ∧ sCB.imem 3 = j.1 ∧
        sCB.imem 6 = 16 + L.m + L.n + L.entries.length ∧
        sCB.imem 7 = 1 ∧ sCB.imem 10 = 1 ∧ sCB.imem 12 = 16 ∧ sCB.imem 15 = 16 + L.m ∧
        sCB.rmem 2 = 0 ∧ (∀ addr ≥ 16, sCB.rmem addr = s.rmem addr) ∧
        (∃ bJ' : Fin L.n, bJ'.1 < j.1 + 1 ∧ sCB.imem 8 = bJ'.1 ∧
          0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ' ∧
          sCB.rmem 5 = L.c bJ' / L.assembledMatrix ⟨0, L.m_pos⟩ bJ' ∧
          ∀ j' : Fin L.n, j'.1 < j.1 + 1 → 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
            sCB.rmem 5 ≤ L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j') ∧
        sCB.writtenR ⊆ s.writtenR ∪ {5} ∧ sCB.writtenI ⊆ s.writtenI ∪ {7, 8, 9} := by
      by_cases hBetter : s.rmem 4 < s.rmem 5
      · have h9ne0 : ({ sCmp with pc := 0 } : State).imem 9 ≠ 0 := by
          rw [hsCmp_i9, ite_eq_left_iff.mpr fun h ↦ absurd hBetter h]; decide
        obtain ⟨sU, hEU, hsU_r5, hsU_ro, hsU_i0, hsU_i1, _, hsU_i3, _,
          hsU_i6, hsU_i7, hsU_i8, hsU_i10, hsU_i12, hsU_i15, hsU_wR, hsU_wI⟩ :=
          updateBestBody_exitsAt (s := { sCmp with pc := 0, steps := sCmp.steps + 1 }) rfl
            hE_rlt.2.2.2
        have hE9 := ifZero_exitsAt_else (pThen := []) (pElse := updateBestBody)
          (s := { sCmp with pc := 0 }) rfl hE_rlt.2.2.2 h9ne0 hEU
        refine ⟨1 + (1 + 3 + 1), _, seq_exitsAt rfl hE_rlt hE9, by decide,
          by simpa [sCmp] using hsU_i0.trans hi0, by simpa [sCmp] using hsU_i1.trans hi1,
          by simpa [sCmp] using hsU_i3.trans hij, by simpa [sCmp] using hsU_i6.trans hi6,
          by simpa using hsU_i7, by simpa [sCmp] using hsU_i10.trans hi10,
          by simpa [sCmp] using hsU_i12.trans hi12, by simpa [sCmp] using hsU_i15.trans hi15,
          by simpa [hsCmp_r] using (hsU_ro 2 (by decide)).trans hr2,
          fun addr ha ↦ by simpa [hsCmp_r] using hsU_ro addr (by omega),
          ⟨j, Nat.lt_succ_self _, by simpa [sCmp] using hsU_i8.trans hij, hApos,
            by simpa [hsCmp_r] using hsU_r5.trans hr4, fun j' hj' hj'pos ↦ ?_⟩,
          ?_, ?_⟩
        · have h5eq : sU.rmem 5 = L.c j / L.assembledMatrix ⟨0, L.m_pos⟩ j := by
            simpa [hsCmp_r] using hsU_r5.trans hr4
          dsimp only; rw [h5eq]
          rcases (by omega : j'.1 < j.1 ∨ j'.1 = j.1) with hlt | heq
          · have hle1 : s.rmem 4 ≤ s.rmem 5 := le_of_lt hBetter
            rw [hr4] at hle1
            exact le_trans hle1 (hbJ_min j' hlt hj'pos)
          · have hjeq : j' = j := Fin.ext heq; subst hjeq; exact le_rfl
        · exact hsU_wR.trans (Finset.union_subset_union_left (by simpa using hsCmp_wR))
        · intro x hx
          have hx' := hsU_wI hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with hxc | rfl | rfl
          · have := hsCmp_wI hxc
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this ⊢
            tauto
          · simp
          · simp
      · have h9eq0 : ({ sCmp with pc := 0 } : State).imem 9 = 0 := by
          rw [hsCmp_i9, ite_eq_right_iff.mpr fun h ↦ absurd h hBetter]
        have hSLnil : IsStraightLine ([] : List Instr) := trivial
        have hEnil := exitsAt_of_isStraightLine hSLnil
          (s := { sCmp with pc := 0, steps := sCmp.steps + 1 }) rfl hE_rlt.2.2.2
        have hE9 := ifZero_exitsAt_then (pThen := []) (pElse := updateBestBody)
          (s := { sCmp with pc := 0 }) rfl hE_rlt.2.2.2 h9eq0 hEnil
        refine ⟨1 + (1 + ([] : List Instr).length), _, seq_exitsAt rfl hE_rlt hE9, by simp,
          by simpa [sCmp] using hi0, by simpa [sCmp] using hi1,
          by simpa [sCmp] using hij, by simpa [sCmp] using hi6,
          by simpa [sCmp] using hf1, by simpa [sCmp] using hi10,
          by simpa [sCmp] using hi12, by simpa [sCmp] using hi15,
          by simpa [hsCmp_r] using hr2, fun addr _ ↦ by simp [hsCmp_r],
          ⟨bJ, by omega, by simpa [sCmp] using hbJ_i8, hbJ_pos,
            by simpa [hsCmp_r] using hbJ_r5, fun j' hj' hj'pos ↦ ?_⟩,
          ?_, ?_⟩
        · rw [execList_nil]; dsimp only; rw [hsCmp_r]
          rcases (by omega : j'.1 < j.1 ∨ j'.1 = j.1) with hlt | heq
          · exact hbJ_min j' hlt hj'pos
          · have hjeq : j' = j := Fin.ext heq; subst hjeq
            have hle : s.rmem 5 ≤ s.rmem 4 := not_lt.mp hBetter
            rw [hr4] at hle; exact hle
        · let sCmp' : State := { sCmp with pc := 0, steps := sCmp.steps + 1 }
          have hw : (execList [] sCmp').writtenR ⊆ s.writtenR := by
            simpa [sCmp', execList_nil] using hsCmp_wR
          exact hw.trans Finset.subset_union_left
        · intro x hx
          have hx' : x ∈ sCmp.writtenI := by simpa [execList_nil] using hx
          have := hsCmp_wI hx'
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          tauto
    obtain ⟨tCB, sCB, hECB, htCB_le, h0, h1, h3, h6, h7, h10, h12, h15, hr2',
      hrge', hbest', hwR', hwI'⟩ := hCB
    have hEIf := ifZero_exitsAt_else (pThen := updateBestBody) (pElse := checkBetterBody)
      hs hh h7ne0 hECB
    exact ⟨1 + tCB + 1, _, hEIf, by omega, h0, h1, h3, h6, h7, h10, h12, h15, hr2',
      hrge', hbest', hwR', hwI'⟩

private lemma posABody_exitsAt (L : SparseCoveringLP) {s s0 : State}
    (hs : s.pc = 0) (hh : s.halted = false)
    (hi0 : s.imem 0 = L.m) (hi1 : s.imem 1 = L.n)
    (hi6 : s.imem 6 = 16 + L.m + L.n + L.entries.length)
    (hi10 : s.imem 10 = 1) (hi12 : s.imem 12 = 16) (hi15 : s.imem 15 = 16 + L.m)
    (hr2 : s.rmem 2 = 0)
    (hr5 : s.rmem 5 = s0.rmem 5)
    (hrge16 : ∀ addr ≥ 16, s.rmem addr = s0.rmem addr)
    (hrc : ∀ j' : Fin L.n, s.rmem (16 + L.m + j'.1) = L.c j')
    (j : Fin L.n) (hij : s.imem 3 = j.1)
    (hApos : 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j)
    (hs_A : s.rmem 3 = L.assembledMatrix ⟨0, L.m_pos⟩ j)
    (hfound_bool : s.imem 7 = 0 ∨ s.imem 7 = 1)
    (hfound_inv : s.imem 7 = 0 → ∀ j' : Fin L.n, j'.1 < j.1 →
      L.assembledMatrix ⟨0, L.m_pos⟩ j' = 0)
    (hbest_inv : s.imem 7 = 1 →
      ∃ bJ : Fin L.n, bJ.1 < j.1 ∧ s.imem 8 = bJ.1 ∧
        0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        s0.rmem 5 = L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        ∀ j' : Fin L.n, j'.1 < j.1 → 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
          s0.rmem 5 ≤ L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j')
    (hwR_s : s.writtenR ⊆ s0.writtenR ∪ {3})
    (hwI_s : s.writtenI ⊆ s0.writtenI ∪ {4}) :
    ∃ t2 s2,
      ExitsAt posABody s t2 s2 ∧ t2 ≤ 13 ∧
      s2.imem 0 = L.m ∧ s2.imem 1 = L.n ∧ s2.imem 3 = j.1 ∧
      s2.imem 6 = 16 + L.m + L.n + L.entries.length ∧
      (s2.imem 7 = 0 ∨ s2.imem 7 = 1) ∧ s2.imem 10 = 1 ∧ s2.imem 12 = 16 ∧
      s2.imem 15 = 16 + L.m ∧ s2.rmem 2 = 0 ∧ (∀ addr ≥ 16, s2.rmem addr = s0.rmem addr) ∧
      (s2.imem 7 = 0 → ∀ j' : Fin L.n, j'.1 < j.1 + 1 →
        L.assembledMatrix ⟨0, L.m_pos⟩ j' = 0) ∧
      (s2.imem 7 = 1 →
        ∃ bJ : Fin L.n, bJ.1 < j.1 + 1 ∧ s2.imem 8 = bJ.1 ∧
          0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
          s2.rmem 5 = L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
          ∀ j' : Fin L.n, j'.1 < j.1 + 1 → 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
            s2.rmem 5 ≤ L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j') ∧
      s2.writtenR ⊆ s0.writtenR ∪ {1, 3, 4, 5} ∧
      s2.writtenI ⊆ s0.writtenI ∪ {4, 7, 8, 9} := by
  have hcAddr : (s.imem 15 + s.imem 3).natAbs = 16 + L.m + j.1 := by
    rw [hi15, hij]; exact Int.natAbs_natCast (16 + L.m + j.1)
  obtain ⟨sCR, hECR, hsCR_r4, hsCR_ro, hsCR_i0, hsCR_i1, _, hsCR_i3, _,
    hsCR_i6, hsCR_i7, hsCR_i8, hsCR_i10, hsCR_i12, hsCR_i15, hsCR_wR, hsCR_wI⟩ :=
    computeRatio_exitsAt hs hh (16 + L.m + j.1) hcAddr
  have hsCR_ratio : sCR.rmem 4 = L.c j / L.assembledMatrix ⟨0, L.m_pos⟩ j := by
    rw [hsCR_r4, hrc j, hs_A]
  have hsCR_r2 : sCR.rmem 2 = 0 := by rw [hsCR_ro 2 (by decide) (by decide), hr2]
  have hsCR_r5 : sCR.rmem 5 = s0.rmem 5 := by rw [hsCR_ro 5 (by decide) (by decide), hr5]
  have hsCR_rge16 : ∀ addr ≥ 16, sCR.rmem addr = s0.rmem addr :=
    fun addr ha ↦ (hsCR_ro addr (by omega) (by omega)).trans (hrge16 addr ha)
  obtain ⟨tIn, sIn, hEIn, htIn_le, hi0', hi1', hi3', hi6', hi7', hi10', hi12', hi15',
    hr2', hrge', hbest', hwR', hwI'⟩ :=
    selectBest_exitsAt L (s := { sCR with pc := 0 }) rfl hECR.2.2.2
      (hsCR_i0.trans hi0) (hsCR_i1.trans hi1) (hsCR_i6.trans hi6) (hsCR_i10.trans hi10)
      (hsCR_i12.trans hi12) (hsCR_i15.trans hi15)
      hsCR_r2 j (hsCR_i3.trans hij) hApos hsCR_ratio
      (by rw [hsCR_i7]; exact hfound_bool)
      (fun h0 j' hj' ↦ hfound_inv (by rwa [hsCR_i7] at h0) j' hj')
      (fun h1 ↦ by
        obtain ⟨bJ, hbJ_lt, hbJ_i8, hbJ_pos, hbJ_r5, hbJ_min⟩ :=
          hbest_inv (by rwa [hsCR_i7] at h1)
        exact ⟨bJ, hbJ_lt, by simpa using hsCR_i8.trans hbJ_i8, hbJ_pos,
          by simpa [hsCR_r5] using hbJ_r5,
          fun j' hj' hj'pos ↦ by simpa [hsCR_r5] using hbJ_min j' hj' hj'pos⟩)
  refine ⟨3 + tIn, _, seq_exitsAt hs hECR hEIn, by omega, hi0', hi1', hi3', hi6',
    Or.inr hi7', hi10', hi12', hi15', hr2',
    fun addr ha ↦ (hrge' addr ha).trans (hsCR_rge16 addr ha),
    fun h0 ↦ by simp at h0; omega, fun _ ↦ hbest', ?_, ?_⟩
  · intro x hx
    have h1 := hwR' (by simpa using hx)
    simp only [Finset.mem_union, Finset.mem_singleton] at h1
    rcases h1 with hxCR | rfl
    · have h2 := hsCR_wR hxCR
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with hxs | rfl | rfl
      · have h3 := hwR_s hxs
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3 ⊢; tauto
      · simp
      · simp
    · simp
  · intro x hx
    have h1 := hwI' (by simpa using hx)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with hxCR | rfl | rfl | rfl
    · have h2 := hsCR_wI hxCR
      simp only [Finset.mem_union, Finset.mem_singleton] at h2
      rcases h2 with hxs | rfl
      · have h3 := hwI_s hxs
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3 ⊢; tauto
      · simp
    · simp
    · simp
    · simp

private lemma findBestBody_exitsAt (L : SparseCoveringLP) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false) (hm1 : L.m = 1)
    (hi0 : s.imem 0 = L.m) (hi1 : s.imem 1 = L.n)
    (hi6 : s.imem 6 = 16 + L.m + L.n + L.entries.length)
    (hi10 : s.imem 10 = 1) (hi12 : s.imem 12 = 16) (hi15 : s.imem 15 = 16 + L.m)
    (hr2 : s.rmem 2 = 0)
    (hrc : ∀ j' : Fin L.n, s.rmem (16 + L.m + j'.1) = L.c j')
    (hrA : ∀ j' : Fin L.n,
      s.rmem (16 + L.m + L.n + L.entries.length + j'.1) = L.assembledMatrix ⟨0, L.m_pos⟩ j')
    (j : Fin L.n) (hij : s.imem 3 = j.1) (hfound_bool : s.imem 7 = 0 ∨ s.imem 7 = 1)
    (hfound_inv : s.imem 7 = 0 → ∀ j' : Fin L.n, j'.1 < j.1 →
      L.assembledMatrix ⟨0, L.m_pos⟩ j' = 0)
    (hbest_inv : s.imem 7 = 1 →
      ∃ bJ : Fin L.n, bJ.1 < j.1 ∧ s.imem 8 = bJ.1 ∧
        0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        s.rmem 5 = L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        ∀ j' : Fin L.n, j'.1 < j.1 → 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
          s.rmem 5 ≤ L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j') :
    let base := 16 + L.m + L.n + L.entries.length
    ∃ t s', ExitsAt findBestBody s t s' ∧ t ≤ 20 ∧
      s'.imem 0 = L.m ∧ s'.imem 1 = L.n ∧ s'.imem 3 = (j.1 : ℤ) + 1 ∧
      s'.imem 5 = (if j.1 + 1 < L.n then 1 else 0) ∧ s'.imem 6 = base ∧
      (s'.imem 7 = 0 ∨ s'.imem 7 = 1) ∧ s'.imem 10 = 1 ∧ s'.imem 12 = 16 ∧
      s'.imem 15 = 16 + L.m ∧ s'.rmem 2 = 0 ∧
      (∀ j' : Fin L.n, s'.rmem (16 + L.m + j'.1) = L.c j') ∧
      (∀ j' : Fin L.n, s'.rmem (base + j'.1) = L.assembledMatrix ⟨0, L.m_pos⟩ j') ∧
      (∀ addr ≥ 16, s'.rmem addr = s.rmem addr) ∧
      (s'.imem 7 = 0 → ∀ j' : Fin L.n, j'.1 < j.1 + 1 →
        L.assembledMatrix ⟨0, L.m_pos⟩ j' = 0) ∧
      (s'.imem 7 = 1 →
        ∃ bJ : Fin L.n, bJ.1 < j.1 + 1 ∧ s'.imem 8 = bJ.1 ∧
          0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
          s'.rmem 5 = L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
          ∀ j' : Fin L.n, j'.1 < j.1 + 1 → 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
            s'.rmem 5 ≤ L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j') ∧
      s'.writtenR ⊆ s.writtenR ∪ {1, 3, 4, 5} ∧
      s'.writtenI ⊆ s.writtenI ∪ {3, 4, 5, 7, 8, 9} := by
  let _ := hm1
  have haAddr : (s.imem 6 + s.imem 3).natAbs =
      16 + L.m + L.n + L.entries.length + j.1 := by
    rw [hi6, hij]; exact Int.natAbs_natCast (16 + L.m + L.n + L.entries.length + j.1)
  obtain ⟨s1, hE1, hs1_r3, hs1_rother, hs1_i0, hs1_i1, _, hs1_i3, hs1_i4, hs1_i5,
    hs1_i6, hs1_i7, hs1_i8, hs1_i10, hs1_i12, hs1_i15, hs1_wR, hs1_wI⟩ :=
    loadAandTest_exitsAt hs hh (16 + L.m + L.n + L.entries.length + j.1) haAddr
  have hs1_A : s1.rmem 3 = L.assembledMatrix ⟨0, L.m_pos⟩ j := by rw [hs1_r3, hrA j]
  have hs1_cond4 : s1.imem 4 =
      (if (0 : ℝ) < L.assembledMatrix ⟨0, L.m_pos⟩ j then 1 else 0) := by
    rw [hs1_i4, hr2, hrA j]
  have hs1_rge16 : ∀ addr ≥ 16, s1.rmem addr = s.rmem addr :=
    fun addr ha ↦ hs1_rother addr (by omega)
  have hs1_r2 : s1.rmem 2 = 0 := by rw [hs1_rother 2 (by decide), hr2]
  have hs1_r5 : s1.rmem 5 = s.rmem 5 := hs1_rother 5 (by decide)
  have hs1_rc : ∀ j' : Fin L.n, s1.rmem (16 + L.m + j'.1) = L.c j' :=
    fun j' ↦ by rw [hs1_rge16 _ (by omega), hrc j']
  have hIf4 : ∃ t2 s2,
      ExitsAt (ifZero 4 [] posABody) { s1 with pc := 0 } t2 s2 ∧ t2 ≤ 15 ∧
      s2.imem 0 = L.m ∧ s2.imem 1 = L.n ∧ s2.imem 3 = j.1 ∧
      s2.imem 6 = 16 + L.m + L.n + L.entries.length ∧
      (s2.imem 7 = 0 ∨ s2.imem 7 = 1) ∧ s2.imem 10 = 1 ∧ s2.imem 12 = 16 ∧
      s2.imem 15 = 16 + L.m ∧ s2.rmem 2 = 0 ∧ (∀ addr ≥ 16, s2.rmem addr = s.rmem addr) ∧
      (s2.imem 7 = 0 → ∀ j' : Fin L.n, j'.1 < j.1 + 1 →
        L.assembledMatrix ⟨0, L.m_pos⟩ j' = 0) ∧
      (s2.imem 7 = 1 →
        ∃ bJ : Fin L.n, bJ.1 < j.1 + 1 ∧ s2.imem 8 = bJ.1 ∧
          0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
          s2.rmem 5 = L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
          ∀ j' : Fin L.n, j'.1 < j.1 + 1 → 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
            s2.rmem 5 ≤ L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j') ∧
      s2.writtenR ⊆ s.writtenR ∪ {1, 3, 4, 5} ∧
      s2.writtenI ⊆ s.writtenI ∪ {4, 7, 8, 9} := by
    by_cases hApos : 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j
    · have h4ne0 : ({ s1 with pc := 0 } : State).imem 4 ≠ 0 := by
        rw [hs1_cond4, ite_eq_left_iff.mpr fun h ↦ absurd hApos h]; decide
      obtain ⟨tP, sP, hEP, htP_le, hi0', hi1', hi3', hi6', hi7', hi10', hi12', hi15',
        hr2', hrge', hnf', hf', hwR', hwI'⟩ :=
        posABody_exitsAt L (s := { s1 with pc := 0, steps := s1.steps + 1 }) (s0 := s)
          rfl hE1.2.2.2 (hs1_i0.trans hi0) (hs1_i1.trans hi1) (hs1_i6.trans hi6)
          (hs1_i10.trans hi10) (hs1_i12.trans hi12) (hs1_i15.trans hi15)
          hs1_r2 hs1_r5 hs1_rge16 hs1_rc j (hs1_i3.trans hij) hApos hs1_A
          (by rw [hs1_i7]; exact hfound_bool)
          (fun h0 j' hj' ↦ hfound_inv (by rwa [hs1_i7] at h0) j' hj')
          (fun h1 ↦ by
            obtain ⟨bJ, hbJ_lt, hbJ_i8, hbJ_pos, hbJ_r5, hbJ_min⟩ :=
              hbest_inv (by rwa [hs1_i7] at h1)
            exact ⟨bJ, hbJ_lt, by simpa using hs1_i8.trans hbJ_i8, hbJ_pos, hbJ_r5, hbJ_min⟩)
          hs1_wR hs1_wI
      have hEIf4 := ifZero_exitsAt_else (pThen := []) (pElse := posABody)
        (s := { s1 with pc := 0 }) rfl hE1.2.2.2 h4ne0 hEP
      exact ⟨1 + tP + 1, _, hEIf4, by omega, hi0', hi1', hi3', hi6', hi7', hi10', hi12', hi15',
        hr2', hrge', hnf', hf', hwR', hwI'⟩
    · have hA0 : L.assembledMatrix ⟨0, L.m_pos⟩ j = 0 :=
        le_antisymm (not_lt.mp hApos) (L.assembledMatrix_nonneg _ _)
      have h4eq0 : ({ s1 with pc := 0 } : State).imem 4 = 0 := by
        rw [hs1_cond4, ite_eq_right_iff.mpr fun h ↦ absurd h hApos]
      have hSLnil : IsStraightLine ([] : List Instr) := trivial
      have hEnil := exitsAt_of_isStraightLine hSLnil
        (s := { s1 with pc := 0, steps := s1.steps + 1 }) rfl hE1.2.2.2
      have hEIf4 := ifZero_exitsAt_then (pThen := []) (pElse := posABody)
        (s := { s1 with pc := 0 }) rfl hE1.2.2.2 h4eq0 hEnil
      refine ⟨1 + ([] : List Instr).length, _, hEIf4, by simp,
        by simpa using hs1_i0.trans hi0, by simpa using hs1_i1.trans hi1,
        by simpa using hs1_i3.trans hij, by simpa using hs1_i6.trans hi6,
        by simpa [hs1_i7] using hfound_bool, by simpa using hs1_i10.trans hi10,
        by simpa using hs1_i12.trans hi12, by simpa using hs1_i15.trans hi15,
        by simpa using hs1_r2, fun addr ha ↦ by simpa using hs1_rge16 addr ha,
        fun hf0 j' hj' ↦ ?_, fun hf1 ↦ ?_, ?_, ?_⟩
      · have hf0' : s.imem 7 = 0 := by simpa [hs1_i7] using hf0
        rcases (by omega : j'.1 < j.1 ∨ j'.1 = j.1) with hlt | heq
        · exact hfound_inv hf0' j' hlt
        · have hjeq : j' = j := Fin.ext heq; subst hjeq; exact hA0
      · have hf1' : s.imem 7 = 1 := by simpa [hs1_i7] using hf1
        obtain ⟨bJ, hbJ_lt, hbJ_i8, hbJ_pos, hbJ_r5, hbJ_min⟩ := hbest_inv hf1'
        refine ⟨bJ, by omega, by simpa using hs1_i8.trans hbJ_i8, hbJ_pos,
          by simpa [hs1_r5] using hbJ_r5, fun j' hj' hj'pos ↦ ?_⟩
        rcases (by omega : j'.1 < j.1 ∨ j'.1 = j.1) with hlt | heq
        · simpa [hs1_r5] using hbJ_min j' hlt hj'pos
        · exfalso; have hjeq : j' = j := Fin.ext heq; subst hjeq; linarith
      · intro x hx
        have h3 := hs1_wR (by simpa [execList_nil] using hx)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3 ⊢; tauto
      · intro x hx
        have h3 := hs1_wI (by simpa [execList_nil] using hx)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3 ⊢; tauto
  obtain ⟨t2, s2, hE2, ht2_le, hs2_i0, hs2_i1, hs2_i3, hs2_i6, hs2_i7, hs2_i10,
    hs2_i12, hs2_i15, hs2_r2, hs2_rge16, hs2_nf, hs2_f, hs2_wR, hs2_wI⟩ := hIf4
  obtain ⟨s3, hE3, hs3_r, hs3_i0, hs3_i1, _, hs3_i3, hs3_i5, hs3_i6, hs3_i7, hs3_i8,
    hs3_i10, hs3_i12, hs3_i15, hs3_wR, hs3_wI⟩ :=
    stepJ_exitsAt (s := { s2 with pc := 0 }) rfl hE2.2.2.2
  have hs3_i5' : s3.imem 5 = (if j.1 + 1 < L.n then 1 else 0) := by
    dsimp only at hs3_i5
    rw [hs3_i5, hs2_i3, hs2_i10, hs2_i1, ite_coe_add_one]
  have hs3_f' : s3.imem 7 = 1 →
      ∃ bJ : Fin L.n, bJ.1 < j.1 + 1 ∧ s3.imem 8 = bJ.1 ∧
        0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        s3.rmem 5 = L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        ∀ j' : Fin L.n, j'.1 < j.1 + 1 → 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
          s3.rmem 5 ≤ L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j' := by
    intro h1
    obtain ⟨bJ, hbJ_lt, hbJ_i8, hbJ_pos, hbJ_r5, hbJ_min⟩ := hs2_f (by rwa [hs3_i7] at h1)
    exact ⟨bJ, hbJ_lt, by simpa using hs3_i8.trans hbJ_i8, hbJ_pos,
      by simpa [hs3_r] using hbJ_r5, by simpa [hs3_r] using hbJ_min⟩
  have hs3_wI' : s3.writtenI ⊆ s.writtenI ∪ {3, 4, 5, 7, 8, 9} := by
    intro x hx
    have h1 := hs3_wI hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with hxs2 | rfl | rfl
    · have h2 := hs2_wI (by simpa using hxs2)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
      rcases h2 with hxs | rfl | rfl | rfl | rfl <;> simp [*]
    · simp
    · simp
  have ht_tot : 3 + (t2 + 2) ≤ 20 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right ht2_le 2) 3) (by decide)
  exact ⟨3 + (t2 + 2), _, seq_exitsAt hs hE1 (seq_exitsAt rfl hE2 hE3), ht_tot,
    hs3_i0.trans hs2_i0, hs3_i1.trans hs2_i1, by rw [hs3_i3, hs2_i3, hs2_i10], hs3_i5',
    hs3_i6.trans hs2_i6, by simpa [hs3_i7] using hs2_i7, hs3_i10.trans hs2_i10,
    hs3_i12.trans hs2_i12, hs3_i15.trans hs2_i15, by rw [hs3_r, hs2_r2],
    fun j' ↦ by
      rw [hs3_r]; dsimp only
      rw [hs2_rge16 _ ((Nat.le_add_right 16 L.m).trans (Nat.le_add_right _ _)), hrc j'],
    fun j' ↦ by
      have hge16 : 16 ≤ 16 + L.m + L.n + L.entries.length + j'.1 :=
        (((Nat.le_add_right 16 L.m).trans (Nat.le_add_right _ _)).trans
          (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
      rw [hs3_r]; dsimp only; rw [hs2_rge16 _ hge16, hrA j'],
    fun addr ha ↦ by rw [hs3_r, hs2_rge16 addr ha],
    fun h0 ↦ hs2_nf (by rwa [hs3_i7] at h0), hs3_f',
    hs3_wR.trans (by simpa using hs2_wR), hs3_wI'⟩

private lemma findBestJProg_exitsAt (L : SparseCoveringLP) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false) (hm1 : L.m = 1)
    (hi0 : s.imem 0 = L.m) (hi1 : s.imem 1 = L.n)
    (hi6 : s.imem 6 = 16 + L.m + L.n + L.entries.length)
    (hi10 : s.imem 10 = 1) (hi12 : s.imem 12 = 16) (hi15 : s.imem 15 = 16 + L.m)
    (hr2 : s.rmem 2 = 0) (hrc : ∀ j' : Fin L.n, s.rmem (16 + L.m + j'.1) = L.c j')
    (hrA : ∀ j' : Fin L.n,
      s.rmem (16 + L.m + L.n + L.entries.length + j'.1) = L.assembledMatrix ⟨0, L.m_pos⟩ j') :
    let base := 16 + L.m + L.n + L.entries.length
    ∃ t s', ExitsAt findBestJProg s t s' ∧ t ≤ 22 * L.n + 5 ∧
      s'.imem 0 = L.m ∧ s'.imem 1 = L.n ∧ s'.imem 6 = base ∧
      (s'.imem 7 = 0 ∨ s'.imem 7 = 1) ∧ s'.imem 10 = 1 ∧ s'.imem 12 = 16 ∧
      s'.rmem 2 = 0 ∧ (∀ addr ≥ 16, s'.rmem addr = s.rmem addr) ∧
      (∀ j' : Fin L.n, s'.rmem (base + j'.1) = L.assembledMatrix ⟨0, L.m_pos⟩ j') ∧
      (s'.imem 7 = 0 → ∀ j' : Fin L.n, L.assembledMatrix ⟨0, L.m_pos⟩ j' = 0) ∧
      (s'.imem 7 = 1 →
        ∃ bJ : Fin L.n, s'.imem 8 = bJ.1 ∧ 0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
          ∀ j' : Fin L.n, 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
            L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ≤
              L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j') := by
  let base := 16 + L.m + L.n + L.entries.length
  obtain ⟨s1, hE1, hs1_r, hs1_i0, hs1_i1, _, hs1_i3, hs1_i5, hs1_i6, hs1_i7, _,
    hs1_i10, hs1_i12, hs1_i15⟩ := findBestInit_exitsAt hs hh
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    im 0 = L.m ∧ im 1 = L.n ∧ im 6 = base ∧ im 10 = 1 ∧ im 12 = 16 ∧ im 15 = 16 + L.m ∧
    (im 7 = 0 ∨ im 7 = 1) ∧ rm 2 = 0 ∧ (∀ addr ≥ 16, rm addr = s.rmem addr) ∧
    (∀ j' : Fin L.n, rm (16 + L.m + j'.1) = L.c j') ∧
    (∀ j' : Fin L.n, rm (base + j'.1) = L.assembledMatrix ⟨0, L.m_pos⟩ j') ∧
    (∃ k ≤ L.n, im 3 = k ∧ im 5 = (if k < L.n then 1 else 0) ∧
      (im 7 = 0 → ∀ j' : Fin L.n, j'.1 < k → L.assembledMatrix ⟨0, L.m_pos⟩ j' = 0) ∧
      (im 7 = 1 → ∃ bJ : Fin L.n, bJ.1 < k ∧ im 8 = bJ.1 ∧
        0 < L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        rm 5 = L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ∧
        ∀ j' : Fin L.n, j'.1 < k → 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j' →
          rm 5 ≤ L.c j' / L.assembledMatrix ⟨0, L.m_pos⟩ j'))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ L.n - im 3 |>.natAbs
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨hs1_i0.trans hi0, hs1_i1.trans hi1, hs1_i6.trans hi6,
      hs1_i10.trans hi10, hs1_i12.trans hi12, hs1_i15.trans hi15,
      Or.inl hs1_i7, by rw [hs1_r]; exact hr2, fun addr _ ↦ by rw [hs1_r],
      fun j' ↦ by rw [hs1_r]; exact hrc j', fun j' ↦ by rw [hs1_r]; exact hrA j',
      0, Nat.zero_le _, hs1_i3, ?_, fun _ j' hj' ↦ by omega, fun h1 ↦ by omega⟩
    rw [hs1_i5, hi1, ite_coe_zero]
  have hLoop : ∃ t2 s2, ExitsAt (whileNZ 5 findBestBody) { s1 with pc := 0 } t2 s2 ∧
      t2 ≤ variant s1.rmem s1.imem * (20 + 2) + 1 ∧ Inv s2.rmem s2.imem ∧ s2.imem 5 = 0 ∧
      s2.writtenR ⊆ s1.writtenR ∪ {1, 3, 4, 5} ∧
      s2.writtenI ⊆ s1.writtenI ∪ {3, 4, 5, 7, 8, 9} := by
    refine whileNZ_exitsAt_of_variant 5 findBestBody Inv variant 20 {1, 3, 4, 5}
      {3, 4, 5, 7, 8, 9} ?_ rfl hE1.2.2.2 hInv1
    intro sc _ hsch hInvS hcond
    rcases hInvS with ⟨hci0, hci1, hci6, hci10, hci12, hci15, hci7b, hcr2, hcrge, hcrc, hcrA,
      k, _hkn, hci3, hci5, hcnf, hcf⟩
    have hk_lt : k < L.n := by
      by_contra hge
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at hci5; exact hcond hci5
    obtain ⟨tB, s', hEB, htB_le, hs'_i0, hs'_i1, hs'_i3, hs'_i5, hs'_i6, hs'_i7b,
      hs'_i10, hs'_i12, hs'_i15, hs'_r2, hs'_rc, hs'_rA, hs'_rge, hs'_nf, hs'_f,
      hs'_wR, hs'_wI⟩ :=
      findBestBody_exitsAt L (s := { sc with pc := 0, steps := sc.steps + 1 }) rfl hsch hm1
        hci0 hci1 hci6 hci10 hci12 hci15 hcr2 hcrc hcrA ⟨k, hk_lt⟩ hci3 hci7b hcnf hcf
    refine ⟨tB, s', hEB, htB_le, ⟨hs'_i0, hs'_i1, hs'_i6, hs'_i10, hs'_i12, hs'_i15,
      hs'_i7b, hs'_r2, fun addr ha ↦ (hs'_rge addr ha).trans (hcrge addr ha), hs'_rc, hs'_rA,
      k + 1, hk_lt, hs'_i3, hs'_i5, hs'_nf, hs'_f⟩, ?_, hs'_wR, hs'_wI⟩
    dsimp [variant]; rw [hs'_i3, hci3]; dsimp; omega
  obtain ⟨t2, s2, hE2, ht2_le, hInv2, _, _, _⟩ := hLoop
  rcases hInv2 with ⟨hs2_i0, hs2_i1, hs2_i6, hs2_i10, hs2_i12, _, hs2_i7b, hs2_r2,
    hs2_rge, _, hs2_rA, k2, hk2n, _, hk2_i5, hs2_nf, hs2_f⟩
  have hk2_eq : k2 = L.n := by
    by_contra hne
    have hlt : k2 < L.n := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hk2_i5; omega
  rw [hk2_eq] at hs2_nf hs2_f
  have hvar : variant s1.rmem s1.imem = L.n := by dsimp [variant]; rw [hs1_i3]; simp
  rw [hvar] at ht2_le
  refine ⟨4 + t2, _, seq_exitsAt hs hE1 hE2, by omega, hs2_i0, hs2_i1, hs2_i6, hs2_i7b,
    hs2_i10, hs2_i12, hs2_r2, hs2_rge, hs2_rA, fun h0 j' ↦ hs2_nf h0 j' j'.isLt, fun h1 ↦ ?_⟩
  obtain ⟨bJ, _, hbJ_i8, hbJ_pos, hbJ_r5, hbJ_min⟩ := hs2_f h1
  exact ⟨bJ, hbJ_i8, hbJ_pos, fun j' hj'pos ↦ by simpa [hbJ_r5] using hbJ_min j' j'.isLt hj'pos⟩

/-- Correctness and linear step bound `33 * n + 14 * N + 32` for the single-constraint solver
fragment `singleConstraintProg`. -/
theorem singleConstraintProg_exitsAt (L : SparseCoveringLP) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false) (hm1 : L.m = 1)
    (hi0 : s.imem 0 = L.m) (hi1 : s.imem 1 = L.n) (hi2 : s.imem 2 = L.entries.length)
    (hi10 : s.imem 10 = 1) (hi11 : s.imem 11 = 2) (hi12 : s.imem 12 = 16)
    (hi_col : ∀ k : ℕ, (hk : k < L.entries.length) →
      s.imem (16 + 2 * k + 1) = (L.entries[k].col : ℤ))
    (hr_2 : s.rmem 2 = 0) (hr_b0 : s.rmem 16 = L.b ⟨0, L.m_pos⟩)
    (hr_c : ∀ j : Fin L.n, s.rmem (16 + L.m + j.1) = L.c j)
    (hr_val : ∀ k : ℕ, (hk : k < L.entries.length) →
      s.rmem (16 + L.m + L.n + k) = L.entries[k].val)
    (hb0_pos : 0 < L.b ⟨0, L.m_pos⟩) :
    ∃ t s', ExitsAt singleConstraintProg s t s' ∧
      t ≤ 33 * L.n + 14 * L.entries.length + 32 ∧
      (L.HasRowSupport →
        feasibleFlag s' = 1 ∧ L.IsPrimalFeasible (decodePrimal L s') ∧
        L.objective (decodePrimal L s') = L.optVal) ∧
      (¬ L.HasRowSupport → feasibleFlag s' = 0) := by
  let base := 16 + L.m + L.n + L.entries.length
  obtain ⟨t1, s1, hE1, ht1_le, hs1_acc0, hs1_rlt, hs1_i0, hs1_i1, hs1_i2, hs1_i6,
    hs1_i10, hs1_i11, hs1_i12, hs1_i14, hs1_i15, hs1_ige⟩ :=
    setupAndZeroAccProg_exitsAt L hs hh hi0 hi1 hi2 hi10 hi11 hi12 hr_2
  obtain ⟨t2, s2, hE2, ht2_le, hs2_A, hs2_r2, hs2_b0, hs2_c, hs2_i0, hs2_i1, _, hs2_i6,
    hs2_i10, hs2_i12, hs2_i15⟩ :=
    accumEntriesProg_exitsAt L (s := { s1 with pc := 0 }) rfl hE1.2.2.2 hm1
      hs1_i0 hs1_i1 hs1_i2 hs1_i6 hs1_i10 hs1_i11 hs1_i12 hs1_i14 hs1_i15
      (fun k hk ↦ (hs1_ige _ (by omega)).trans (hi_col k hk))
      (fun k hk ↦ (hs1_rlt _ (by omega)).trans (hr_val k hk))
      (fun j ↦ hs1_acc0 j.1 j.isLt)
      ((hs1_rlt 16 (by omega)).trans hr_b0)
      (fun j ↦ (hs1_rlt _ (by omega)).trans (hr_c j))
      ((hs1_rlt 2 (by omega)).trans hr_2)
  obtain ⟨t3, s3, hE3, ht3_le, hs3_i0, hs3_i1, hs3_i6, hs3_i7b, hs3_i10, hs3_i12,
    hs3_r2, hs3_rge16, hs3_A, hs3_nf, hs3_f⟩ :=
    findBestJProg_exitsAt L (s := { s2 with pc := 0 }) rfl hE2.2.2.2 hm1
      hs2_i0 hs2_i1 hs2_i6 hs2_i10 hs2_i12 hs2_i15 hs2_r2 hs2_c hs2_A
  have hs3_b0 : s3.rmem 16 = L.b ⟨0, L.m_pos⟩ := (hs3_rge16 16 (by decide)).trans hs2_b0
  have hSupp_iff := L.singleRow_hasRowSupport_iff hm1 hb0_pos
  have hEmit : ∃ t4 s4, ExitsAt emitSingleResultProg { s3 with pc := 0 } t4 s4 ∧
      t4 ≤ 5 * L.n + 18 ∧
      (L.HasRowSupport →
        feasibleFlag s4 = 1 ∧ L.IsPrimalFeasible (decodePrimal L s4) ∧
        L.objective (decodePrimal L s4) = L.optVal) ∧
      (¬ L.HasRowSupport → feasibleFlag s4 = 0) := by
    rcases hs3_i7b with h70 | h71
    · have hNoSupp : ¬ L.HasRowSupport := by
        rw [hSupp_iff]; rintro ⟨j, hj⟩; linarith [hs3_nf h70 j]
      have hSLinf : IsStraightLine infeasibleProg := by unfold infeasibleProg; trivial
      have hEinf := exitsAt_of_isStraightLine hSLinf
        (s := { s3 with pc := 0, steps := s3.steps + 1 }) rfl hE3.2.2.2
      have hE4 := ifZero_exitsAt_then (pThen := infeasibleProg) (pElse := emitFeasProg)
        (s := { s3 with pc := 0 }) rfl hE3.2.2.2 h70 hEinf
      refine ⟨1 + infeasibleProg.length, _, hE4, by simp,
        fun hsupp ↦ False.elim (hNoSupp hsupp), fun _ ↦ ?_⟩
      rw [feasibleFlag_def, infeasibleProg_def]
      simp [execList_cons, execList_nil]
    · obtain ⟨bJ, hbJ_i8, hbJ_pos, hbJ_min⟩ := hs3_f h71
      have hHasSupp : L.HasRowSupport := hSupp_iff.mpr ⟨bJ, hbJ_pos⟩
      have h7ne0 : ({ s3 with pc := 0 } : State).imem 7 ≠ 0 := by rw [h71]; decide
      obtain ⟨sS, hES, hsS_dst, hsS_ro, _, hsS_i1, _, hsS_i3, hsS_i5, hsS_i6, hsS_i8, hsS_i10⟩ :=
        saveXStar_exitsAt (s := { s3 with pc := 0, steps := s3.steps + 1 }) rfl hE3.2.2.2
          (base + bJ.1) 16
          (by rw [hs3_i6, hbJ_i8]; exact Int.natAbs_natCast (base + bJ.1))
          (by rw [hs3_i12]; decide) rfl
      have hsS_val : sS.rmem (base + bJ.1) =
          L.b ⟨0, L.m_pos⟩ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ := by
        rw [hsS_dst, hs3_b0, hs3_A bJ]
      have hsS_i5' : sS.imem 5 = if 0 < L.n then 1 else 0 := by
        rw [hsS_i5, hs3_i1, ite_coe_zero]
      have hsS_r2 : sS.rmem 2 = 0 := by
        rw [hsS_ro 2 (by decide) (by decide) (by dsimp [base]; omega), hs3_r2]
      obtain ⟨tZ, sZ, hEZ, htZ_le, hsZ_zero, hsZ_rge, _, hsZ_i6, hsZ_i8, _⟩ :=
        zeroLoop_exitsAt L.n (s := { sS with pc := 0 }) rfl hES.2.2.2
          (hsS_i1.trans hs3_i1) hsS_i3 hsS_i5' (hsS_i10.trans hs3_i10) hsS_r2
      have hsrc_ge_n : L.n ≤ base + bJ.1 := by dsimp [base]; omega
      have hsZ_val : sZ.rmem (base + bJ.1) =
          L.b ⟨0, L.m_pos⟩ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ := by
        rw [hsZ_rge (base + bJ.1) hsrc_ge_n, hsS_val]
      have hsZ_i6' : sZ.imem 6 = base := hsZ_i6.trans (hsS_i6.trans hs3_i6)
      have hsZ_i8' : sZ.imem 8 = bJ.1 := hsZ_i8.trans (hsS_i8.trans hbJ_i8)
      obtain ⟨tW, sW, hEW, htW_le, hsW_best, hsW_other, hsW_i0⟩ :=
        writeBest_exitsAt (s := { sZ with pc := 0 }) rfl hEZ.2.2.2 (base + bJ.1) bJ.1
          (by rw [hsZ_i6', hsZ_i8']; exact Int.natAbs_natCast (base + bJ.1))
          hsZ_i8' (by omega) (by dsimp [base]; omega)
      have hEEmit := seq_exitsAt rfl hES (seq_exitsAt rfl hEZ hEW)
      have hE4 := ifZero_exitsAt_else (pThen := infeasibleProg) (pElse := emitFeasProg)
        (s := { s3 with pc := 0 }) rfl hE3.2.2.2 h7ne0 hEEmit
      let s4 : State :=
        { sW with pc := emitSingleResultProg.length, steps := sW.steps + 1 }
      have hxStar : decodePrimal L s4 =
          Pi.single bJ (L.b ⟨0, L.m_pos⟩ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ) := by
        ext j; rw [decodePrimal_apply]; dsimp [s4]
        by_cases hjb : j = bJ
        · subst hjb; simp only [Pi.single_eq_same]; simpa using hsW_best.trans hsZ_val
        · have hjne : j.1 ≠ bJ.1 := fun h ↦ hjb (Fin.ext h)
          rw [Pi.single_eq_of_ne hjb]
          have hW := hsW_other j.1 hjne
          by_cases hj1 : j.1 = 1
          · rw [hj1]; exact hW.1 hj1 (by omega)
          · rw [hW.2 hj1]; exact hsZ_zero j.1 j.isLt
      have hmin : ∀ j : Fin L.n, 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j →
          L.b ⟨0, L.m_pos⟩ * L.c bJ / L.assembledMatrix ⟨0, L.m_pos⟩ bJ ≤
            L.b ⟨0, L.m_pos⟩ * L.c j / L.assembledMatrix ⟨0, L.m_pos⟩ j := by
        intro j hjpos
        simpa [mul_div_assoc'] using mul_le_mul_of_nonneg_left (hbJ_min j hjpos) (le_of_lt hb0_pos)
      obtain ⟨hfeas, hobj, _⟩ := L.singleRow_attainment hm1 hb0_pos bJ hbJ_pos hmin
      refine ⟨1 + (7 + (tZ + tW)) + 1, s4, hE4, by omega, fun _ ↦ ⟨?_, ?_, ?_⟩,
        fun hno ↦ False.elim (hno hHasSupp)⟩
      · rw [feasibleFlag_def]; simpa [s4] using hsW_i0
      · rw [hxStar]; exact hfeas
      · rw [hxStar]; exact hobj
  obtain ⟨t4, s4, hE4, ht4_le, h4_pos, h4_neg⟩ := hEmit
  exact ⟨t1 + (t2 + (t3 + t4)), _,
    seq_exitsAt hs hE1 (seq_exitsAt rfl hE2 (seq_exitsAt rfl hE3 hE4)),
    by omega, h4_pos, h4_neg⟩

end PaperLib.Optimization.SparseCoveringSolver
