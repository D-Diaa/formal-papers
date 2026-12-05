/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Computability.Complexity.RealRAM.Basic
public import PaperLib.Optimization.LinearProgramming.SparseCoveringSolver.Basic
public import PaperLib.Optimization.LinearProgramming.SparseCoveringSolver.SingleConstraint

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Base-Case Sparse Covering Solver and Sharpness Obstructions

This module constructs an explicit fixed zero-parameter Real-RAM program `baseSolverProg` solving
all zero-right-hand-side, zero-entry, and single-constraint sparse covering linear programs
unconditionally in linear time $O(m + n + N)$, and establishes sharpness obstructions for all core
hypotheses, proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Base-case Real-RAM program**: `baseSolverProg` decomposed via the relocatable combinators
   `seq`, `ifZero`, and `whileNZ` of `PaperLib.Computability.RealRAM`, scanning `b` for positive
   entries, handling `b = 0`, rejecting `N = 0` when some `b_i > 0`, and delegating `m = 1` to
   `singleConstraintProg`.
2. **Correctness and linear step bound**: `baseSolverProg_correct` and
   `exists_baseSolverProg_correct`, proving `HaltsIn` within `60 * (m + n + N)` steps (and hence
   also within the logarithmic target bound for `0 < eps ≤ 1`).
3. **Hypothesis sharpness**: `infeasible_instance_not_rowSupport`, `not_eps_zero_step_bound`,
   `unbounded_below_of_neg_cost`, and `infeasible_of_neg_entry`.
-/

public section

namespace PaperLib.Optimization.SparseCoveringSolver

open PaperLib.Computability.RealRAM

/-! ### 1. Program Fragments for Scanning `b` and Base Dispatch -/

/-- Phase 0 initialization: sets constants `imem[10]=1`, `imem[11]=2`, `imem[12]=16`, `rmem[2]=0`,
loop counter `imem[3]=0`, `hasPosB = imem[13]=0`, and `cond = imem[5] = (0 < m)`. -/
@[expose] def scanBInit : List Instr :=
  [.iConst 10 1, .iConst 11 2, .iConst 12 16, .rConst 2 0,
   .iConst 3 0, .iConst 13 0, .iLt 5 3 0]

/-- Phase 0 loop body: loads `b_i = rmem[16 + i]`, accumulates `0 < b_i` into `imem[13]`,
increments `i`, and updates loop condition `imem[5]`. -/
@[expose] def scanBBody : List Instr :=
  [.iAdd 4 12 3, .rLoad 1 4, .rLt 4 2 1, .iAdd 13 13 4, .iAdd 3 3 10, .iLt 5 3 0]

/-- Normalizes `imem[13]` to `1` if `0 < imem[13]` else `0`. -/
@[expose] def scanBNorm : List Instr :=
  [.iConst 4 0, .iLt 13 4 13]

/-- Phase 0 program scanning `b[0 .. m - 1]` for positive entries. -/
@[expose] def scanBProg : List Instr :=
  seq scanBInit (seq (whileNZ 5 scanBBody) scanBNorm)

/-- Zero-RHS branch program: writes `rmem[0 .. n - 1] := 0` and `imem[0] := 1`. -/
@[expose] def zeroRhsProg : List Instr :=
  seq zeroInit (seq (whileNZ 5 zeroBody) [.iConst 0 1])

/-- Fixed zero-parameter two-bank Real-RAM program solving all zero-RHS, zero-entry, and
single-constraint sparse covering linear programs in linear time. -/
@[expose] def baseSolverProg : List Instr :=
  seq
    (seq scanBProg
      (ifZero 13 zeroRhsProg (ifZero 2 infeasibleProg singleConstraintProg)))
    [.halt]

/-- Explicit linear step-count multiplier for `baseSolverProg`. -/
@[expose] def baseSolverStepFactor : ℕ := 60

/-- Definitional simplification of `baseSolverStepFactor`. -/
@[simp] lemma baseSolverStepFactor_eq : baseSolverStepFactor = 60 := rfl

/-! ### 2. Phase 0 and Zero-RHS Verification -/

private lemma scanBInit_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s', ExitsAt scanBInit s 7 s' ∧
      s'.rmem 2 = 0 ∧ (∀ addr ≥ 16, s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧ s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = 0 ∧ s'.imem 5 = (if (0 : ℤ) < s.imem 0 then 1 else 0) ∧
      s'.imem 10 = 1 ∧ s'.imem 11 = 2 ∧ s'.imem 12 = 16 ∧ s'.imem 13 = 0 ∧
      (∀ a ≥ 16, s'.imem a = s.imem a) := by
  have hSL : IsStraightLine scanBInit := by unfold scanBInit; trivial
  refine ⟨execList scanBInit s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [scanBInit], fun addr haddr ↦ ?_,
    by simp [scanBInit], by simp [scanBInit], by simp [scanBInit], by simp [scanBInit],
    by simp [scanBInit], by simp [scanBInit], by simp [scanBInit], by simp [scanBInit],
    by simp [scanBInit], fun a ha ↦ ?_⟩
  · have hne : addr ≠ 2 := by omega
    simp [scanBInit, hne]
  · have h10 : a ≠ 10 := by omega
    have h11 : a ≠ 11 := by omega
    have h12 : a ≠ 12 := by omega
    have h3 : a ≠ 3 := by omega
    have h13 : a ≠ 13 := by omega
    have h5 : a ≠ 5 := by omega
    simp [scanBInit, h10, h11, h12, h3, h13, h5]

private lemma scanBBody_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s', ExitsAt scanBBody s 6 s' ∧
      s'.rmem 2 = s.rmem 2 ∧ (∀ addr ≥ 16, s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧ s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = s.imem 3 + s.imem 10 ∧
      s'.imem 5 = (if s.imem 3 + s.imem 10 < s.imem 0 then 1 else 0) ∧
      s'.imem 10 = s.imem 10 ∧ s'.imem 11 = s.imem 11 ∧ s'.imem 12 = s.imem 12 ∧
      s'.imem 13 = s.imem 13 +
        (if s.rmem 2 < s.rmem (s.imem 12 + s.imem 3).natAbs then (1 : ℤ) else 0) ∧
      (∀ a ≥ 16, s'.imem a = s.imem a) ∧
      s'.writtenR ⊆ s.writtenR ∪ {1} ∧ s'.writtenI ⊆ s.writtenI ∪ {3, 4, 5, 13} := by
  have hSL : IsStraightLine scanBBody := by unfold scanBBody; trivial
  refine ⟨execList scanBBody s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [scanBBody], fun addr haddr ↦ ?_,
    by simp [scanBBody], by simp [scanBBody], by simp [scanBBody], by simp [scanBBody],
    by simp [scanBBody], by simp [scanBBody], by simp [scanBBody], by simp [scanBBody],
    by simp [scanBBody], fun a ha ↦ ?_, ?_, ?_⟩
  · have hne : addr ≠ 1 := by omega
    simp [scanBBody, hne]
  · have h4 : a ≠ 4 := by omega
    have h13 : a ≠ 13 := by omega
    have h3 : a ≠ 3 := by omega
    have h5 : a ≠ 5 := by omega
    simp [scanBBody, h4, h13, h3, h5]
  · intro x hx
    simp only [scanBBody, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rLt, execInstr_iLt, State.writeI_writtenR, State.writeR_writtenR,
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  · intro x hx
    simp only [scanBBody, execList_cons, execList_nil, execInstr_iAdd, execInstr_rLoad,
      execInstr_rLt, execInstr_iLt, State.writeI_writtenI, State.writeR_writtenI,
      Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto

private lemma scanBNorm_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s', ExitsAt scanBNorm s 2 s' ∧
      s'.rmem = s.rmem ∧ s'.imem 0 = s.imem 0 ∧ s'.imem 1 = s.imem 1 ∧
      s'.imem 2 = s.imem 2 ∧ s'.imem 10 = s.imem 10 ∧ s'.imem 11 = s.imem 11 ∧
      s'.imem 12 = s.imem 12 ∧ s'.imem 13 = (if (0 : ℤ) < s.imem 13 then 1 else 0) ∧
      (∀ a ≥ 16, s'.imem a = s.imem a) := by
  have hSL : IsStraightLine scanBNorm := by unfold scanBNorm; trivial
  refine ⟨execList scanBNorm s, exitsAt_of_isStraightLine hSL hs hh,
    by simp [scanBNorm], by simp [scanBNorm], by simp [scanBNorm], by simp [scanBNorm],
    by simp [scanBNorm], by simp [scanBNorm], by simp [scanBNorm], by simp [scanBNorm],
    fun a ha ↦ ?_⟩
  have h4 : a ≠ 4 := by omega
  have h13 : a ≠ 13 := by omega
  simp [scanBNorm, h4, h13]

private lemma scanBProg_exitsAt (L : SparseCoveringLP) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false)
    (hi0 : s.imem 0 = L.m) (hi1 : s.imem 1 = L.n) (hi2 : s.imem 2 = L.entries.length)
    (hrm_b : ∀ i : Fin L.m, s.rmem (16 + i.1) = L.b i) :
    ∃ t s', ExitsAt scanBProg s t s' ∧ t ≤ 8 * L.m + 10 ∧
      s'.rmem 2 = 0 ∧ (∀ addr ≥ 16, s'.rmem addr = s.rmem addr) ∧
      s'.imem 0 = L.m ∧ s'.imem 1 = L.n ∧ s'.imem 2 = L.entries.length ∧
      s'.imem 10 = 1 ∧ s'.imem 11 = 2 ∧ s'.imem 12 = 16 ∧
      (s'.imem 13 = 0 ↔ ∀ i : Fin L.m, L.b i = 0) ∧
      (s'.imem 13 ≠ 0 ↔ ∃ i : Fin L.m, 0 < L.b i) ∧
      (∀ a ≥ 16, s'.imem a = s.imem a) := by
  obtain ⟨s1, hE1, hs1_r2, hs1_rge, hs1_i0, hs1_i1, hs1_i2, hs1_i3, hs1_i5,
    hs1_i10, hs1_i11, hs1_i12, hs1_i13, hs1_ige⟩ := scanBInit_exitsAt hs hh
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    im 0 = L.m ∧ im 1 = L.n ∧ im 2 = L.entries.length ∧
    im 10 = 1 ∧ im 11 = 2 ∧ im 12 = 16 ∧ rm 2 = 0 ∧
    (∀ addr ≥ 16, rm addr = s.rmem addr) ∧ (∀ a ≥ 16, im a = s.imem a) ∧
    (∃ k ≤ L.m, im 3 = k ∧ im 5 = (if k < L.m then 1 else 0) ∧ 0 ≤ im 13 ∧
      (im 13 = 0 ↔ ∀ i : Fin L.m, i.1 < k → L.b i = 0))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ L.m - im 3 |>.natAbs
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨hs1_i0.trans hi0, hs1_i1.trans hi1, hs1_i2.trans hi2,
      hs1_i10, hs1_i11, hs1_i12, hs1_r2, hs1_rge, hs1_ige,
      0, Nat.zero_le _, hs1_i3, ?_, ?_, ?_⟩
    · rw [hs1_i5, hi0]
      split_ifs with h1 h2 h2 <;> try rfl
      · exfalso; exact h2 (Int.ofNat_lt.mp h1)
      · exfalso; exact h1 (Int.ofNat_lt.mpr h2)
    · rw [hs1_i13]
    · rw [hs1_i13]; exact ⟨fun _ i hi0' ↦ by omega, fun _ ↦ rfl⟩
  have hLoop : ∃ t2 s2, ExitsAt (whileNZ 5 scanBBody) { s1 with pc := 0 } t2 s2 ∧
      t2 ≤ variant s1.rmem s1.imem * (6 + 2) + 1 ∧ Inv s2.rmem s2.imem ∧ s2.imem 5 = 0 ∧
      s2.writtenR ⊆ s1.writtenR ∪ {1} ∧ s2.writtenI ⊆ s1.writtenI ∪ {3, 4, 5, 13} := by
    refine whileNZ_exitsAt_of_variant 5 scanBBody Inv variant 6 {1} {3, 4, 5, 13} ?_
      rfl hE1.2.2.2 hInv1
    intro sc _ hsch hInvS hcond
    rcases hInvS with ⟨hci0, hci1, hci2, hci10, hci11, hci12, hcr2, hcrge, hcige,
      k, _hkm, hci3, hci5, hci13_nn, hci13_iff⟩
    have hk_lt : k < L.m := by
      by_contra hge
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge] at hci5
      exact hcond hci5
    obtain ⟨s', hBody, hs'_r2, hs'_rge, hs'_i0, hs'_i1, hs'_i2, hs'_i3, hs'_i5,
      hs'_i10, hs'_i11, hs'_i12, hs'_i13, hs'_ige, hs'_wR, hs'_wI⟩ :=
      scanBBody_exitsAt (s := { sc with pc := 0, steps := sc.steps + 1 }) rfl hsch
    have haddr : (({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 12 +
        ({ sc with pc := 0, steps := sc.steps + 1 } : State).imem 3).natAbs = 16 + k := by
      change (sc.imem 12 + sc.imem 3).natAbs = 16 + k
      rw [hci12, hci3]; exact Int.natAbs_natCast (16 + k)
    have hrm_k : sc.rmem (16 + k) = L.b ⟨k, hk_lt⟩ := by
      rw [hcrge (16 + k) (by omega), hrm_b ⟨k, hk_lt⟩]
    have hs'_13 : s'.imem 13 =
        sc.imem 13 + (if (0 : ℝ) < L.b ⟨k, hk_lt⟩ then (1 : ℤ) else 0) := by
      dsimp only at hs'_i13 haddr
      rw [hs'_i13, haddr, hrm_k, hcr2]
    refine ⟨6, s', hBody, le_rfl, ⟨hs'_i0.trans hci0, hs'_i1.trans hci1, hs'_i2.trans hci2,
      hs'_i10.trans hci10, hs'_i11.trans hci11, hs'_i12.trans hci12, hs'_r2.trans hcr2,
      fun addr ha ↦ (hs'_rge addr ha).trans (hcrge addr ha),
      fun a ha ↦ (hs'_ige a ha).trans (hcige a ha), k + 1, hk_lt,
      by rw [hs'_i3, hci3, hci10]; norm_cast, ?_, ?_, ?_⟩, ?_, hs'_wR, hs'_wI⟩
    · rw [hs'_i5, hci3, hci10, hci0]
      split_ifs with h1 h2 h2 <;> try rfl
      · exfalso; exact h2 (by omega)
      · exfalso; exact h1 (by omega)
    · rw [hs'_13]; split_ifs <;> omega
    · rw [hs'_13]
      constructor
      · intro hsum0 i hi_lt
        have hi13 : sc.imem 13 = 0 := by split_ifs at hsum0 <;> omega
        have hinc0 : (if (0 : ℝ) < L.b ⟨k, hk_lt⟩ then (1 : ℤ) else 0) = 0 := by omega
        by_cases hik : i.1 = k
        · have heq : i = ⟨k, hk_lt⟩ := Fin.ext hik; subst heq
          by_contra hne0
          have hpos : 0 < L.b ⟨k, hk_lt⟩ :=
            lt_of_le_of_ne (L.b_nonneg ⟨k, hk_lt⟩) (Ne.symm hne0)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h] at hinc0; omega
        · exact (hci13_iff.mp hi13) i (by omega)
      · intro hall
        have hk0 : L.b ⟨k, hk_lt⟩ = 0 := hall ⟨k, hk_lt⟩ (Nat.lt_succ_self k)
        have hprev : sc.imem 13 = 0 := hci13_iff.mpr fun i hi_lt ↦ hall i (by omega)
        simp [hk0, hprev]
    · dsimp [variant]; rw [hs'_i3, hci3, hci10]; omega
  obtain ⟨t2, s2, hE2, ht2_le, hInv2, _, _, _⟩ := hLoop
  rcases hInv2 with ⟨hs2_i0, hs2_i1, hs2_i2, hs2_i10, hs2_i11, hs2_i12, hs2_r2, hs2_rge,
    hs2_ige, k2, hk2m, _, hk2_i5, hs2_i13_nn, hs2_i13_iff⟩
  have hk2_eq : k2 = L.m := by
    by_contra hne
    have hlt : k2 < L.m := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hk2_i5; omega
  rw [hk2_eq] at hs2_i13_iff
  obtain ⟨s3, hE3, hs3_r, hs3_i0, hs3_i1, hs3_i2, hs3_i10, hs3_i11, hs3_i12, hs3_i13, hs3_ige⟩ :=
    scanBNorm_exitsAt (s := { s2 with pc := 0 }) rfl hE2.2.2.2
  have hExit23 := seq_exitsAt rfl hE2 hE3
  have hExitAll := seq_exitsAt hs hE1 hExit23
  have hvar1 : variant s1.rmem s1.imem = L.m := by dsimp [variant]; rw [hs1_i3]; simp
  rw [hvar1] at ht2_le
  refine ⟨7 + (t2 + 2), _, hExitAll, by omega, by simpa [hs3_r] using hs2_r2,
    fun addr ha ↦ by simpa [hs3_r] using hs2_rge addr ha,
    by simpa using hs3_i0.trans hs2_i0, by simpa using hs3_i1.trans hs2_i1,
    by simpa using hs3_i2.trans hs2_i2, by simpa using hs3_i10.trans hs2_i10,
    by simpa using hs3_i11.trans hs2_i11, by simpa using hs3_i12.trans hs2_i12, ?_, ?_,
    fun a ha ↦ (hs3_ige a ha).trans (hs2_ige a ha)⟩
  · rw [hs3_i13]
    constructor
    · intro hnorm
      have hs2_13 : s2.imem 13 = 0 := by
        by_contra hne0
        have hpos : (0 : ℤ) < s2.imem 13 := lt_of_le_of_ne hs2_i13_nn (Ne.symm hne0)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h] at hnorm; omega
      exact fun i ↦ hs2_i13_iff.mp hs2_13 i i.isLt
    · intro hall; simp [hs2_i13_iff.mpr fun i _ ↦ hall i]
  · rw [hs3_i13]
    constructor
    · intro hne
      by_contra hno
      push Not at hno
      have hall : ∀ i : Fin L.m, L.b i = 0 := fun i ↦ le_antisymm (hno i) (L.b_nonneg i)
      simp [hs2_i13_iff.mpr fun i _ ↦ hall i] at hne
    · rintro ⟨i, hbi⟩
      have hne0 : s2.imem 13 ≠ 0 := fun hz ↦ by linarith [hs2_i13_iff.mp hz i i.isLt]
      have hpos : (0 : ℤ) < s2.imem 13 := lt_of_le_of_ne hs2_i13_nn (Ne.symm hne0)
      simp [hpos]

private lemma zeroRhsProg_exitsAt (L : SparseCoveringLP) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false)
    (hi1 : s.imem 1 = L.n) (hi10 : s.imem 10 = 1) (hr2 : s.rmem 2 = 0) :
    ∃ t s', ExitsAt zeroRhsProg s t s' ∧ t ≤ 5 * L.n + 4 ∧
      s'.imem 0 = 1 ∧ (∀ j < L.n, s'.rmem j = 0) := by
  obtain ⟨s1, hE1, hs1_r, _, hs1_i1, _, hs1_i3, hs1_i5, hs1_i10, _, _⟩ := zeroInit_exitsAt hs hh
  have hi5' : s1.imem 5 = if 0 < L.n then 1 else 0 := by
    rw [hs1_i5, hi1]
    split_ifs with h1 h2 h2 <;> try rfl
    · exfalso; exact h2 (Int.ofNat_lt.mp h1)
    · exfalso; exact h1 (Int.ofNat_lt.mpr h2)
  obtain ⟨t2, s2, hE2, ht2_le, hs2_zero, _, _, _, _, _⟩ :=
    zeroLoop_exitsAt L.n (s := { s1 with pc := 0 }) rfl hE1.2.2.2 (hs1_i1.trans hi1) hs1_i3
      hi5' (hs1_i10.trans hi10) (by rw [hs1_r]; exact hr2)
  have hSL3 : IsStraightLine [.iConst 0 1] := by trivial
  have hE3 := exitsAt_of_isStraightLine hSL3 (s := { s2 with pc := 0 }) rfl hE2.2.2.2
  have hEAll := seq_exitsAt hs hE1 (seq_exitsAt rfl hE2 hE3)
  exact ⟨2 + (t2 + 1), _, hEAll, by omega, by simp,
    fun j hj ↦ by simpa using hs2_zero j hj⟩

/-! ### 3. Main Base-Case Solver Theorem -/

/-- **Base and single-constraint Real-RAM solver**: `baseSolverProg` solves every sparse covering
linear program `L` satisfying `L.m = 1 ∨ L.entries.length = 0 ∨ ∀ i, L.b i = 0` and every accuracy
`0 < eps ≤ 1` within `60 * (L.m + L.n + L.entries.length)` steps (and within the target
logarithmic step bound), outputting `feasibleFlag = 1` and an optimal primal feasible vector when
`L.HasRowSupport` holds, and `feasibleFlag = 0` otherwise. -/
theorem baseSolverProg_correct (L : SparseCoveringLP) (eps : ℝ)
    (hbase : L.m = 1 ∨ L.entries.length = 0 ∨ ∀ i : Fin L.m, L.b i = 0)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    let s0 := State.init (encR L eps) (encI L)
    ∃ t : ℕ,
      t ≤ baseSolverStepFactor * (L.m + L.n + L.entries.length) ∧
      (t : ℝ) ≤ (baseSolverStepFactor : ℝ) *
        (L.m + L.n + L.entries.length : ℝ) * eps⁻¹ *
        (Real.logb 2 (L.m + L.n + L.entries.length : ℝ) + Real.logb 2 (1 / eps) + 1) ∧
      HaltsIn baseSolverProg s0 t ∧
      let st := run baseSolverProg t s0
      (L.HasRowSupport →
        feasibleFlag st = 1 ∧
        L.IsPrimalFeasible (decodePrimal L st) ∧
        L.objective (decodePrimal L st) = L.optVal ∧
        L.objective (decodePrimal L st) ≤ (1 + eps) * L.optVal) ∧
      (¬ L.HasRowSupport → feasibleFlag st = 0) := by
  let s0 := State.init (encR L eps) (encI L)
  have hmnN : 2 ≤ L.m + L.n + L.entries.length := by have := L.hm; have := L.hn; omega
  obtain ⟨t0, s1, hE0, ht0_le, hs1_r2, hs1_rge, hs1_i0, hs1_i1, hs1_i2, hs1_i10,
    hs1_i11, hs1_i12, hs1_13_0, hs1_13_pos, hs1_ige⟩ :=
    scanBProg_exitsAt L (s := s0) rfl rfl (encI_zero L) (encI_one L) (encI_two L)
      (fun i ↦ encR_b L eps i)
  have hBranch : ∃ tB sB,
      ExitsAt (ifZero 13 zeroRhsProg (ifZero 2 infeasibleProg singleConstraintProg))
        { s1 with pc := 0 } tB sB ∧
      tB ≤ 33 * L.n + 14 * L.entries.length + 36 ∧
      (L.HasRowSupport →
        feasibleFlag sB = 1 ∧ L.IsPrimalFeasible (decodePrimal L sB) ∧
        L.objective (decodePrimal L sB) = L.optVal) ∧
      (¬ L.HasRowSupport → feasibleFlag sB = 0) := by
    by_cases hall0 : ∀ i : Fin L.m, L.b i = 0
    · have h13eq0 : ({ s1 with pc := 0 } : State).imem 13 = 0 := hs1_13_0.mpr hall0
      obtain ⟨tZ, sZ, hEZ, htZ_le, hsZ_i0, hsZ_zero⟩ :=
        zeroRhsProg_exitsAt L (s := { s1 with pc := 0, steps := s1.steps + 1 }) rfl hE0.2.2.2
          hs1_i1 hs1_i10 hs1_r2
      have hEB := ifZero_exitsAt_then (pThen := zeroRhsProg)
        (pElse := ifZero 2 infeasibleProg singleConstraintProg)
        (s := { s1 with pc := 0 }) rfl hE0.2.2.2 h13eq0 hEZ
      have hSupp : L.HasRowSupport := L.hasRowSupport_of_b_eq_zero hall0
      have hDec0 : decodePrimal L
          { sZ with pc := (ifZero 13 zeroRhsProg
            (ifZero 2 infeasibleProg singleConstraintProg)).length } = 0 := by
        ext j; exact hsZ_zero j.1 j.isLt
      refine ⟨1 + tZ, _, hEB, by omega, fun _ ↦ ⟨?_, ?_, ?_⟩, fun hno ↦ False.elim (hno hSupp)⟩
      · simpa [feasibleFlag_def] using hsZ_i0
      · rw [hDec0]; exact L.isPrimalFeasible_zero_of_b_eq_zero hall0
      · rw [hDec0, L.optVal_eq_zero_of_b_eq_zero hall0]; simp
    · have h13ne0 : ({ s1 with pc := 0 } : State).imem 13 ≠ 0 := fun hz ↦ hall0 (hs1_13_0.mp hz)
      obtain ⟨iPos, hiPos⟩ := hs1_13_pos.mp h13ne0
      by_cases hN0 : L.entries.length = 0
      · have h2eq0 : ({ s1 with pc := 0, steps := s1.steps + 1 } : State).imem 2 = 0 := by
          change s1.imem 2 = 0; rw [hs1_i2, hN0]; rfl
        have hSLinf : IsStraightLine infeasibleProg := by rw [infeasibleProg_def]; trivial
        have hEinf := exitsAt_of_isStraightLine hSLinf
          (s := { s1 with pc := 0, steps := s1.steps + 2 }) rfl hE0.2.2.2
        have hE2 := ifZero_exitsAt_then (pThen := infeasibleProg)
          (pElse := singleConstraintProg) (s := { s1 with pc := 0, steps := s1.steps + 1 })
          rfl hE0.2.2.2 h2eq0 hEinf
        have hEB := ifZero_exitsAt_else (pThen := zeroRhsProg)
          (pElse := ifZero 2 infeasibleProg singleConstraintProg)
          (s := { s1 with pc := 0 }) rfl hE0.2.2.2 h13ne0 hE2
        have hNoSupp : ¬ L.HasRowSupport := by
          intro hsupp
          obtain ⟨e, he, _⟩ := hsupp iPos hiPos
          rw [List.eq_nil_of_length_eq_zero hN0] at he; simp at he
        refine ⟨1 + (1 + infeasibleProg.length) + 1, _, hEB, by simp,
          fun hsupp ↦ False.elim (hNoSupp hsupp), fun _ ↦ ?_⟩
        simp [feasibleFlag_def, infeasibleProg_def]
      · have hm1 : L.m = 1 := by
          rcases hbase with hm1 | hN | hall
          · exact hm1
          · exact False.elim (hN0 hN)
          · exact False.elim (hall0 hall)
        have h2ne0 : ({ s1 with pc := 0, steps := s1.steps + 1 } : State).imem 2 ≠ 0 := by
          change s1.imem 2 ≠ 0; rw [hs1_i2]; omega
        have hiPos0 : iPos = ⟨0, L.m_pos⟩ := Fin.ext (by omega)
        have hb0_pos : 0 < L.b ⟨0, L.m_pos⟩ := hiPos0 ▸ hiPos
        obtain ⟨tSC, sSC, hESC, htSC_le, hSC_pos, hSC_neg⟩ :=
          singleConstraintProg_exitsAt L (s := { s1 with pc := 0, steps := s1.steps + 2 })
            rfl hE0.2.2.2 hm1 hs1_i0 hs1_i1 hs1_i2 hs1_i10 hs1_i11 hs1_i12
            (fun k hk ↦ (hs1_ige _ (by omega)).trans (encI_entry_col L hk))
            hs1_r2 ((hs1_rge 16 (by decide)).trans (encR_b L eps ⟨0, L.m_pos⟩))
            (fun j ↦ (hs1_rge _ (by omega)).trans (encR_c L eps j))
            (fun k hk ↦ (hs1_rge _ (by omega)).trans (encR_val L eps hk)) hb0_pos
        have hE2 := ifZero_exitsAt_else (pThen := infeasibleProg)
          (pElse := singleConstraintProg) (s := { s1 with pc := 0, steps := s1.steps + 1 })
          rfl hE0.2.2.2 h2ne0 hESC
        have hEB := ifZero_exitsAt_else (pThen := zeroRhsProg)
          (pElse := ifZero 2 infeasibleProg singleConstraintProg)
          (s := { s1 with pc := 0 }) rfl hE0.2.2.2 h13ne0 hE2
        refine ⟨1 + (1 + tSC + 1) + 1, _, hEB, by omega, fun hsupp ↦ ?_, fun hno ↦ ?_⟩
        · exact hSC_pos hsupp
        · exact hSC_neg hno
  obtain ⟨tB, sB, hEB, htB_le, hB_pos, hB_neg⟩ := hBranch
  let core := seq scanBProg (ifZero 13 zeroRhsProg (ifZero 2 infeasibleProg singleConstraintProg))
  let sc : State := { sB with pc := core.length }
  have hExitCore : ExitsAt core s0 (t0 + tB) sc := seq_exitsAt rfl hE0 hEB
  have hEmbCore : EmbedsAt baseSolverProg 0 core := by
    dsimp [baseSolverProg, core]; rw [seq_def]; exact embedsAt_progConcat_left core [.halt]
  have hEmbHalt : EmbedsAt baseSolverProg core.length [.halt] := by
    dsimp [baseSolverProg, core]; rw [seq_def]; exact embedsAt_progConcat_right core [.halt]
  have hrun_core : run baseSolverProg (t0 + tB) s0 = sc := by
    have hs0_pc : ({ s0 with pc := 0 + s0.pc } : State) = s0 := by ext <;> simp [s0]
    have hr := run_embedsAt_of_exitsAt hEmbCore hExitCore
    rw [hs0_pc] at hr; exact hr
  have hget_halt : baseSolverProg[core.length]? = some .halt := by
    have hg := hEmbHalt 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.map_some] at hg
    rwa [Instr.shiftTarget_def] at hg
  let tExact := (t0 + tB) + 1
  have hrun_halt : run baseSolverProg tExact s0 =
      { sc with steps := sc.steps + 1, halted := true } := by
    rw [run_add, hrun_core, run_succ, run_zero]
    rw [step_of_getElem?_some (by simp [sc, hEB.2.2.2]) (by simpa [sc] using hget_halt)]
    simp [sc]
  have ht_lin : tExact ≤ baseSolverStepFactor * (L.m + L.n + L.entries.length) := by
    dsimp [tExact, baseSolverStepFactor]; omega
  have ht_log : (tExact : ℝ) ≤ (baseSolverStepFactor : ℝ) *
      (L.m + L.n + L.entries.length : ℝ) * eps⁻¹ *
      (Real.logb 2 (L.m + L.n + L.entries.length : ℝ) + Real.logb 2 (1 / eps) + 1) := by
    have hlinR : (tExact : ℝ) ≤ (baseSolverStepFactor : ℝ) * (L.m + L.n + L.entries.length : ℝ) :=
      by exact_mod_cast ht_lin
    have hbase2 : (2 : ℝ) ≤ (L.m + L.n + L.entries.length : ℝ) := by exact_mod_cast hmnN
    have hlog1 : 1 ≤ Real.logb 2 (L.m + L.n + L.entries.length : ℝ) := by
      calc
        (1 : ℝ) = Real.logb 2 2 := by rw [Real.logb_self_eq_one (by norm_num)]
        _ ≤ Real.logb 2 (L.m + L.n + L.entries.length : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hbase2
    have hinv_ge : 1 ≤ eps⁻¹ := (one_le_inv₀ heps0).mpr heps1
    have hlog_eps : 0 ≤ Real.logb 2 (1 / eps) :=
      Real.logb_nonneg (by norm_num) (by rwa [one_div])
    have hfac : 1 ≤ eps⁻¹ *
        (Real.logb 2 (L.m + L.n + L.entries.length : ℝ) + Real.logb 2 (1 / eps) + 1) := by
      nlinarith
    have hnonneg : 0 ≤ (baseSolverStepFactor : ℝ) * (L.m + L.n + L.entries.length : ℝ) := by
      positivity
    calc
      (tExact : ℝ) ≤ (baseSolverStepFactor : ℝ) * (L.m + L.n + L.entries.length : ℝ) := hlinR
      _ = (baseSolverStepFactor : ℝ) * (L.m + L.n + L.entries.length : ℝ) * 1 := by ring
      _ ≤ (baseSolverStepFactor : ℝ) * (L.m + L.n + L.entries.length : ℝ) *
          (eps⁻¹ * (Real.logb 2 (L.m + L.n + L.entries.length : ℝ) +
            Real.logb 2 (1 / eps) + 1)) := mul_le_mul_of_nonneg_left hfac hnonneg
      _ = (baseSolverStepFactor : ℝ) * (L.m + L.n + L.entries.length : ℝ) * eps⁻¹ *
          (Real.logb 2 (L.m + L.n + L.entries.length : ℝ) + Real.logb 2 (1 / eps) + 1) := by ring
  refine ⟨tExact, ht_lin, ht_log, by rw [haltsIn_def, hrun_halt], ?_, ?_⟩
  · intro hsupp
    obtain ⟨hf, hfeas, hobj⟩ := hB_pos hsupp
    have hdec : decodePrimal L (run baseSolverProg tExact s0) = decodePrimal L sB := by
      ext j; rw [decodePrimal_apply, decodePrimal_apply, hrun_halt]
    refine ⟨by rw [hrun_halt]; simpa [feasibleFlag_def, sc] using hf, by rwa [hdec],
      by rwa [hdec], ?_⟩
    rw [hdec, hobj]
    have hopt_nn : 0 ≤ L.optVal := L.optVal_nonneg
    nlinarith
  · intro hno; rw [hrun_halt]; simpa [feasibleFlag_def, sc] using hB_neg hno

/-- Existential packaging of `baseSolverProg_correct` matching the existential signature of the
base-case solver theorem. -/
theorem exists_baseSolverProg_correct :
    ∃ P₀ : List Instr, ∃ C₀ : ℕ, 0 < C₀ ∧
      ∀ (L : SparseCoveringLP) (eps : ℝ),
        (L.m = 1 ∨ L.entries.length = 0 ∨ ∀ i : Fin L.m, L.b i = 0) →
        0 < eps → eps ≤ 1 →
        let s0 := State.init (encR L eps) (encI L)
        ∃ t : ℕ,
          t ≤ C₀ * (L.m + L.n + L.entries.length) ∧
          (t : ℝ) ≤ (C₀ : ℝ) * (L.m + L.n + L.entries.length : ℝ) * eps⁻¹ *
            (Real.logb 2 (L.m + L.n + L.entries.length : ℝ) + Real.logb 2 (1 / eps) + 1) ∧
          HaltsIn P₀ s0 t ∧
          let st := run P₀ t s0
          (L.HasRowSupport →
            feasibleFlag st = 1 ∧
            L.IsPrimalFeasible (decodePrimal L st) ∧
            L.objective (decodePrimal L st) = L.optVal ∧
            L.objective (decodePrimal L st) ≤ (1 + eps) * L.optVal) ∧
          (¬ L.HasRowSupport → feasibleFlag st = 0) :=
  ⟨baseSolverProg, baseSolverStepFactor, by decide,
    fun L eps hbase h0 h1 ↦ baseSolverProg_correct L eps hbase h0 h1⟩

/-! ### 4. Hypothesis Sharpness Obstructions -/

/-- Canonical infeasible $1 \times 1$ sparse covering LP with `entries = []` and `b = (1)`. -/
@[expose] def infeasibleLP : SparseCoveringLP where
  m := 1
  n := 1
  entries := []
  b := fun _ ↦ 1
  c := fun _ ↦ 1
  hm := le_rfl
  hn := le_rfl
  entries_valid := fun _ h ↦ by simp at h
  b_nonneg := fun _ ↦ zero_le_one
  c_pos := fun _ ↦ zero_lt_one

/-- **Infeasibility sharpness**: `infeasibleLP` violates the row-support condition and admits no
primal feasible vector. -/
theorem infeasible_instance_not_rowSupport :
    ¬ infeasibleLP.HasRowSupport ∧
      ¬ ∃ x : Fin infeasibleLP.n → ℝ, infeasibleLP.IsPrimalFeasible x := by
  have hno : ¬ infeasibleLP.HasRowSupport := by
    intro hsupp
    obtain ⟨e, he, _⟩ := hsupp ⟨0, infeasibleLP.m_pos⟩ (by simp [infeasibleLP])
    simp [infeasibleLP] at he
  exact ⟨hno, fun h ↦ hno (infeasibleLP.exists_isPrimalFeasible_iff.mp h)⟩

/-- **Positive-accuracy sharpness (`0 < eps`)**: when `eps = 0`, the step-count expression
`C * (m + n + N) * 0⁻¹ * (...) ^ k` equals `0`, whereas no halting computation from an unhalted
initial state can halt in `0` steps. -/
theorem not_eps_zero_step_bound (C : ℝ) (k m n N : ℕ) (P : List Instr)
    (r0 : ℕ → ℝ) (i0 : ℕ → ℤ) (t : ℕ) (ht_halt : HaltsIn P (State.init r0 i0) t) :
    C * (m + n + N : ℝ) * (0 : ℝ)⁻¹ *
      (Real.logb 2 (m + n + N : ℝ) + Real.logb 2 (1 / (0 : ℝ)) + 1) ^ k = 0 ∧
      1 ≤ t := by
  refine ⟨by simp, ?_⟩
  by_contra h0
  have htz : t = 0 := by omega
  subst htz; simp at ht_halt

/-- **Positive-cost sharpness (`c > 0`)**: dropping cost positivity on the single-constraint
covering system `x₀ + x₁ ≥ 1` with `c = (1, -1)` yields a primal feasible family
`x^{(t)} = (0, 1 + t)` whose objective `-1 - t` is unbounded below. -/
theorem unbounded_below_of_neg_cost :
    let c : Fin 2 → ℝ := ![1, -1]
    ∀ M : ℝ, ∃ x : Fin 2 → ℝ,
      (∀ j, 0 ≤ x j) ∧ 1 ≤ 1 * x 0 + 1 * x 1 ∧ (∑ j : Fin 2, c j * x j) < M := by
  intro c M
  let t : ℝ := max 0 (-M)
  refine ⟨![0, 1 + t], fun j ↦ ?_, ?_, ?_⟩
  · fin_cases j
    · simp
    · have : 0 ≤ t := le_max_left 0 (-M); dsimp; linarith
  · have : 0 ≤ t := le_max_left 0 (-M); simp; linarith
  · have ht : -M ≤ t := le_max_right 0 (-M)
    simp only [Fin.sum_univ_two, c, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- **Positive-entry sharpness (`a_{ij} > 0`)**: allowing a negative entry in `A = [[1], [-1]]`
and `b = [1, 0]` satisfies row support at every row with `b_i > 0`, yet admits no `x ≥ 0` with
`A x ≥ b`. -/
theorem infeasible_of_neg_entry :
    let A : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ -1]
    let b : Fin 2 → ℝ := ![1, 0]
    (∀ i : Fin 2, 0 < b i → ∃ j : Fin 1, 0 < A i j) ∧
      ¬ ∃ x : Fin 1 → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i : Fin 2, b i ≤ ∑ j : Fin 1, A i j * x j := by
  intro A b
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · fin_cases i
    · exact ⟨0, by norm_num [A]⟩
    · simp [b] at hi
  · rintro ⟨x, _, hx⟩
    have h0 := hx 0; have h1 := hx 1
    simp [A, b] at h0 h1; linarith

end PaperLib.Optimization.SparseCoveringSolver
