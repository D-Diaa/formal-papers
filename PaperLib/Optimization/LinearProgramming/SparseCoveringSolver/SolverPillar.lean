/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Computability.Complexity.RealRAM.Basic
public import PaperLib.Optimization.LinearProgramming.SparseCoveringSolver.Basic

import Mathlib.Tactic.Linarith

/-!
# Width-Independent Sparse Covering Linear Program Solver

This module declares the canonical peer-reviewed megatheorem for width-independent
$(1 + \varepsilon)$-approximate sparse covering linear programming on a two-bank Real-RAM,
together with its immediate corollaries derived under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) modulo that single pillar:

1. **Main solver pillar**: `widthIndependentSparseCoveringSolver` (Allen-Zhu & Orecchia,
   *Math. Program.* 2019; Wang, Rao, & Mahoney, ICALP 2016), asserting a fixed Real-RAM program
   `P` and universal constants `C > 0`, `k ≥ 1` solving arbitrary sparse covering LPs to
   relative accuracy `1 + eps` (or certifying infeasibility via `imem[0] = 0`) in
   `C * (m + n + N) * eps⁻¹ * (log₂(m + n + N) + log₂(1 / eps) + 1)^k` steps.
2. **Corollaries**: `widthIndependentSparseCoveringSolver_corollaries`, extracting the executed step
   counter bound `st.steps ≤ ...`, the relative cost comparison against every primal feasible
   vector `x'`, and the distinct-entry sparse matrix specialization.

## References

* Z. Allen-Zhu and L. Orecchia, *Nearly linear-time packing and covering LP solvers: Achieving
  width-independence and $\varepsilon$-convergence*, *Mathematical Programming*, Vol. 175,
  pp. 307–353, 2019, `doi:10.1007/s10107-018-1244-x`.
* D. Wang, S. Rao, and M. W. Mahoney, *Unified Acceleration Method for Packing and Covering
  Problems via Diameter Reduction*, 43rd International Colloquium on Automata, Languages, and
  Programming (ICALP 2016), LIPIcs, Vol. 55, pp. 50:1–50:13, Schloss Dagstuhl–Leibniz-Zentrum
  für Informatik, 2016, `doi:10.4230/LIPIcs.ICALP.2016.50`.
* G. B. Dantzig, *Linear Programming and Extensions*, Princeton University Press, 1963,
  `doi:10.7249/r366`.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Algorithms and
  Combinatorics, Vol. 24, Springer-Verlag, Berlin, 2003.
* F. P. Preparata and M. I. Shamos, *Computational Geometry: An Introduction*, Springer-Verlag,
  New York, 1985, `doi:10.1007/978-1-4612-1098-6`.
-/

public section

namespace PaperLib.Optimization.SparseCoveringSolver

open PaperLib.Computability.RealRAM

/-- **Width-Independent Sparse Covering Linear Program Solver on a Two-Bank Real-RAM**
(Z. Allen-Zhu and L. Orecchia, *Nearly linear-time packing and covering LP solvers: Achieving
width-independence and $\varepsilon$-convergence*, *Math. Program.*, Vol. 175, pp. 307–353,
2019, `doi:10.1007/s10107-018-1244-x`; D. Wang, S. Rao, and M. W. Mahoney, *Unified Acceleration
Method for Packing and Covering Problems via Diameter Reduction*, ICALP 2016, LIPIcs Vol. 55,
pp. 50:1–50:13, `doi:10.4230/LIPIcs.ICALP.2016.50`): there exist a fixed finite Real-RAM program
`P`, a real constant `C > 0`, and an integer exponent `k ≥ 1` such that for every sparse covering
linear program `L` (`m ≥ 1`, `n ≥ 1`, `N = L.entries.length`, `b ≥ 0`, `c > 0`, `a_{ij} > 0`) and
every `0 < eps ≤ 1`, starting from `s0 := State.init (encR L eps) (encI L)`, the machine halts in
`t` steps bounded by `C * (m + n + N) * eps⁻¹ * (log₂(m + n + N) + log₂(1 / eps) + 1) ^ k`,
outputting a primal feasible `(1 + eps)`-approximate solution with `imem[0] = 1` when
`L.HasRowSupport` holds, and reporting infeasibility via `imem[0] = 0` otherwise. -/
megatheorem widthIndependentSparseCoveringSolver :
    ∃ (P : List Instr) (C : ℝ) (k : ℕ), 0 < C ∧ 1 ≤ k ∧
      ∀ (L : SparseCoveringLP) (eps : ℝ), 0 < eps → eps ≤ 1 →
        let s0 := State.init (encR L eps) (encI L)
        ∃ t : ℕ,
          (t : ℝ) ≤ C * (L.m + L.n + L.entries.length : ℝ) * eps⁻¹ *
            (Real.logb 2 (L.m + L.n + L.entries.length : ℝ) + Real.logb 2 (1 / eps) + 1) ^ k ∧
          HaltsIn P s0 t ∧
          let st := run P t s0
          (L.HasRowSupport →
            feasibleFlag st = 1 ∧
            L.IsPrimalFeasible (decodePrimal L st) ∧
            L.objective (decodePrimal L st) ≤ (1 + eps) * L.optVal) ∧
          (¬ L.HasRowSupport → feasibleFlag st = 0)

/-- Immediate corollaries of `widthIndependentSparseCoveringSolver`:
1. The executed instruction counter `st.steps` obeys the same width-independent step bound.
2. When `L.HasRowSupport` holds, the decoded output beats `(1 + eps) * L.objective x'` for every
   primal feasible vector `x'`.
3. When the sparse index pairs `(e.row, e.col)` are pairwise distinct, `L.assembledMatrix` agrees
   entrywise with the listed entries (`0` elsewhere) and row support equates to each constraint
   `i` with `b i > 0` having a positive matrix entry. -/
@[megatheorem_corollary]
theorem widthIndependentSparseCoveringSolver_corollaries :
    ∃ (P : List Instr) (C : ℝ) (k : ℕ), 0 < C ∧ 1 ≤ k ∧
      ∀ (L : SparseCoveringLP) (eps : ℝ), 0 < eps → eps ≤ 1 →
        let s0 := State.init (encR L eps) (encI L)
        ∃ t : ℕ,
          (t : ℝ) ≤ C * (L.m + L.n + L.entries.length : ℝ) * eps⁻¹ *
            (Real.logb 2 (L.m + L.n + L.entries.length : ℝ) + Real.logb 2 (1 / eps) + 1) ^ k ∧
          HaltsIn P s0 t ∧
          let st := run P t s0
          (st.steps : ℝ) ≤ C * (L.m + L.n + L.entries.length : ℝ) * eps⁻¹ *
            (Real.logb 2 (L.m + L.n + L.entries.length : ℝ) + Real.logb 2 (1 / eps) + 1) ^ k ∧
          (L.HasRowSupport →
            feasibleFlag st = 1 ∧
            L.IsPrimalFeasible (decodePrimal L st) ∧
            L.objective (decodePrimal L st) ≤ (1 + eps) * L.optVal ∧
            ∀ x' : Fin L.n → ℝ, L.IsPrimalFeasible x' →
              L.objective (decodePrimal L st) ≤ (1 + eps) * L.objective x') ∧
          (¬ L.HasRowSupport → feasibleFlag st = 0) ∧
          ((∀ k₁ k₂ : Fin L.entries.length,
              (L.entries[k₁].row, L.entries[k₁].col) =
                (L.entries[k₂].row, L.entries[k₂].col) → k₁ = k₂) →
            (∀ (k₀ : Fin L.entries.length) (i : Fin L.m) (j : Fin L.n),
              L.entries[k₀].row = i.1 ∧ L.entries[k₀].col = j.1 →
              L.assembledMatrix i j = L.entries[k₀].val) ∧
            (∀ (i : Fin L.m) (j : Fin L.n),
              (∀ k₀ : Fin L.entries.length,
                ¬ (L.entries[k₀].row = i.1 ∧ L.entries[k₀].col = j.1)) →
              L.assembledMatrix i j = 0) ∧
            (L.HasRowSupport ↔
              ∀ i : Fin L.m, 0 < L.b i → ∃ j : Fin L.n, 0 < L.assembledMatrix i j)) := by
  obtain ⟨P, C, k, hC, hk, hSolver⟩ := widthIndependentSparseCoveringSolver
  refine ⟨P, C, k, hC, hk, fun L eps heps0 heps1 ↦ ?_⟩
  obtain ⟨t, ht_bound, hHalt, hPos, hNeg⟩ := hSolver L eps heps0 heps1
  refine ⟨t, ht_bound, hHalt, ?_, fun hsupp ↦ ?_, hNeg, fun hdist ↦ ?_⟩
  · have hsteps : (run P t (State.init (encR L eps) (encI L))).steps ≤ t := by
      simpa using steps_run_le P t (State.init (encR L eps) (encI L))
    have hstepsR : ((run P t (State.init (encR L eps) (encI L))).steps : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast hsteps
    exact hstepsR.trans ht_bound
  · obtain ⟨hflag, hfeas, hobj⟩ := hPos hsupp
    refine ⟨hflag, hfeas, hobj, fun x' hx' ↦ ?_⟩
    have hopt : L.optVal ≤ L.objective x' := L.optVal_le_objective hx'
    have hmul : (1 + eps) * L.optVal ≤ (1 + eps) * L.objective x' :=
      mul_le_mul_of_nonneg_left hopt (by linarith)
    exact hobj.trans hmul
  · refine ⟨fun k₀ i j hmatch ↦ L.assembledMatrix_eq_of_distinct hdist k₀ i j hmatch,
      fun i j hne ↦ L.assembledMatrix_eq_zero_of_forall_ne i j hne, ?_⟩
    exact ⟨fun hsupp i hi ↦ (L.exists_assembledMatrix_pos_iff i).mpr (hsupp i hi),
      fun hmat i hi ↦ (L.exists_assembledMatrix_pos_iff i).mp (hmat i hi)⟩

end PaperLib.Optimization.SparseCoveringSolver
