/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discretized Shape Optimization Problems, Lagrangians, and Smoothing Operators

This module formalizes the foundational finite-dimensional problem classes, Lagrangians, reduced
objectives and constraint maps, first-order Karush–Kuhn–Tucker predicates, and discrete Sobolev /
hybrid Laplace–Beltrami smoothing operators for parameterized shape optimization under standard
Lean axioms.

## Main definitions

* `PaperLib.ShapeOptimization.ShapeOptProblem`,
  `PaperLib.ShapeOptimization.ConstrainedShapeOptProblem`,
  `PaperLib.ShapeOptimization.MixedShapeOptProblem`: unconstrained, equality-constrained, and mixed
  equality- and inequality-constrained parameterized shape optimization problems with `IsFeasible`
  and `IsOptimal` predicates.
* `PaperLib.ShapeOptimization.IsFixedPointForm`: fixed-point residual equivalence predicate.
* `PaperLib.ShapeOptimization.lagrangian`, `PaperLib.ShapeOptimization.extendedLagrangian`,
  `PaperLib.ShapeOptimization.shiftedLagrangian`: fixed-point, extended, and shifted Lagrangians.
* `PaperLib.ShapeOptimization.reducedObj`, `PaperLib.ShapeOptimization.meshReducedObj`,
  `PaperLib.ShapeOptimization.reducedVecMap`: parameter- and mesh-level reduced objectives and
  constraint maps.
* `PaperLib.ShapeOptimization.IsUnconstrainedKKT`, `PaperLib.ShapeOptimization.IsExtendedKKT`,
  `PaperLib.ShapeOptimization.ConstrainedPiggybackState`: first-order coordinate KKT predicates and
  coupled constrained piggyback iterate states.
* `PaperLib.ShapeOptimization.discreteSmoothingOp`,
  `PaperLib.ShapeOptimization.paramSmoothingMatrix`,
  `PaperLib.ShapeOptimization.hybridLaplaceBeltrami`: discrete Sobolev smoothing and hybrid
  Laplace–Beltrami system matrices.

## Main results

* `PaperLib.ShapeOptimization.isFixedPointForm_sub`,
  `PaperLib.ShapeOptimization.ShapeOptProblem.isFeasible_iff_fixedPoint`,
  `PaperLib.ShapeOptimization.ConstrainedShapeOptProblem.isFeasible_iff_fixedPoint`,
  `PaperLib.ShapeOptimization.MixedShapeOptProblem.isFeasible_iff_fixedPoint`: canonical residual
  fixed-point equivalence and fixed-point feasibility characterizations.
* `PaperLib.ShapeOptimization.lagrangian_eq_reducedLagrangian`,
  `PaperLib.ShapeOptimization.lagrangian_of_fixedPoint`,
  `PaperLib.ShapeOptimization.extendedLagrangian_eq_lagrangian_add`,
  `PaperLib.ShapeOptimization.extendedLagrangian_of_feasible`,
  `PaperLib.ShapeOptimization.shiftedLagrangian_eq_lagrangian_add_dotProduct`: Lagrangian bridges,
  decompositions, and feasible-point evaluations.
* `PaperLib.ShapeOptimization.reducedObj_eq_meshReducedObj_comp`: composition factorization of the
  reduced objective through the mesh parameterization.
* `PaperLib.ShapeOptimization.discreteSmoothingOp_transpose`,
  `PaperLib.ShapeOptimization.paramSmoothingMatrix_transpose`,
  `PaperLib.ShapeOptimization.hybridLaplaceBeltrami_transpose`,
  `PaperLib.ShapeOptimization.discreteSmoothingOp_isSymm`,
  `PaperLib.ShapeOptimization.paramSmoothingMatrix_isSymm`,
  `PaperLib.ShapeOptimization.hybridLaplaceBeltrami_isSymm`: transpose and symmetry preservation
  laws (with zero-parameter reductions) for Sobolev and hybrid Laplace–Beltrami smoothing operators.

## References

* M. C. Delfour and J.-P. Zolésio, *Shapes and Geometries*, Society for Industrial and Applied
  Mathematics, 2011, doi:10.1137/1.9780898719826.
* D. Bucur and G. Buttazzo, *Variational Methods in Shape Optimization Problems*, Birkhäuser
  Boston, 2005, doi:10.1007/b137163.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer New York, 2006,
  doi:10.1007/978-0-387-40065-5.
* J. C. De los Reyes, *Numerical PDE-Constrained Optimization*, Springer International Publishing,
  2015, doi:10.1007/978-3-319-13395-9.
* G. Allaire, F. Jouve, and A.-M. Toader, *Structural optimization using sensitivity analysis and a
  level-set method*, Journal of Computational Physics 194(1) (2003), 363–393,
  doi:10.1016/j.jcp.2003.09.032.

## Tags

shape optimization, adjoint sensitivity, Lagrangian, KKT conditions, Sobolev smoothing,
Laplace-Beltrami
-/

public section

namespace PaperLib.ShapeOptimization

open scoped Matrix

/-! ### 1. Unconstrained, Equality-Constrained, and Mixed Shape Optimization Problems -/

section ProblemDefinitions

/-- Discretized parameterized shape optimization problem: minimize `obj u m` over design
parameters `p ∈ feasibleParams` subject to `m = meshParam p` and `flowResidual u m = 0`. -/
@[ext] structure ShapeOptProblem (PIdx UIdx MIdx : Type*) where
  /-- Set of feasible design parameters. -/
  feasibleParams : Set (PIdx → ℝ)
  /-- Discretized objective functional `F(u, m)`. -/
  obj : (UIdx → ℝ) → (MIdx → ℝ) → ℝ
  /-- Mesh parameterization map `M(p)`. -/
  meshParam : (PIdx → ℝ) → (MIdx → ℝ)
  /-- Discretized flow equation residual `H(u, m)`. -/
  flowResidual : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)

namespace ShapeOptProblem

variable {PIdx UIdx MIdx : Type*}

/-- Feasibility of `(p, u, m)` for `prob`: `p ∈ feasibleParams`, `m = meshParam p`, and
`flowResidual u m = 0`. -/
def IsFeasible (prob : ShapeOptProblem PIdx UIdx MIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : Prop :=
  p ∈ prob.feasibleParams ∧ m = prob.meshParam p ∧ prob.flowResidual u m = 0

/-- Definitional equality for `ShapeOptProblem.IsFeasible`. -/
lemma isFeasible_def (prob : ShapeOptProblem PIdx UIdx MIdx) (p : PIdx → ℝ) (u : UIdx → ℝ)
    (m : MIdx → ℝ) : prob.IsFeasible p u m =
      (p ∈ prob.feasibleParams ∧ m = prob.meshParam p ∧ prob.flowResidual u m = 0) := by rfl

/-- Characterization of `ShapeOptProblem.IsFeasible`. -/
@[grind =] lemma isFeasible_iff (prob : ShapeOptProblem PIdx UIdx MIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : prob.IsFeasible p u m ↔
      p ∈ prob.feasibleParams ∧ m = prob.meshParam p ∧ prob.flowResidual u m = 0 := by rfl

/-- A feasible triple has its design parameter in `prob.feasibleParams`. -/
theorem IsFeasible.mem_feasibleParams {prob : ShapeOptProblem PIdx UIdx MIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (h : prob.IsFeasible p u m) : p ∈ prob.feasibleParams :=
  h.1

/-- A feasible triple satisfies the mesh parameterization equation `m = prob.meshParam p`. -/
theorem IsFeasible.mesh_eq {prob : ShapeOptProblem PIdx UIdx MIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (h : prob.IsFeasible p u m) : m = prob.meshParam p :=
  h.2.1

/-- A feasible triple satisfies the flow residual equation `prob.flowResidual u m = 0`. -/
theorem IsFeasible.flowResidual_eq_zero {prob : ShapeOptProblem PIdx UIdx MIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (h : prob.IsFeasible p u m) : prob.flowResidual u m = 0 :=
  h.2.2

/-- Global optimality of `(p, u, m)` for `prob`. -/
def IsOptimal (prob : ShapeOptProblem PIdx UIdx MIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : Prop :=
  prob.IsFeasible p u m ∧
    ∀ p' u' m', prob.IsFeasible p' u' m' → prob.obj u m ≤ prob.obj u' m'

/-- Definitional equality for `ShapeOptProblem.IsOptimal`. -/
lemma isOptimal_def (prob : ShapeOptProblem PIdx UIdx MIdx) (p : PIdx → ℝ) (u : UIdx → ℝ)
    (m : MIdx → ℝ) : prob.IsOptimal p u m = (prob.IsFeasible p u m ∧
      ∀ p' u' m', prob.IsFeasible p' u' m' → prob.obj u m ≤ prob.obj u' m') := by rfl

/-- Characterization of `ShapeOptProblem.IsOptimal`. -/
@[grind =] lemma isOptimal_iff (prob : ShapeOptProblem PIdx UIdx MIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : prob.IsOptimal p u m ↔ prob.IsFeasible p u m ∧
      ∀ p' u' m', prob.IsFeasible p' u' m' → prob.obj u m ≤ prob.obj u' m' := by rfl

/-- Any optimal triple `(p, u, m)` for `ShapeOptProblem` is feasible. -/
theorem IsOptimal.isFeasible {prob : ShapeOptProblem PIdx UIdx MIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (hopt : prob.IsOptimal p u m) : prob.IsFeasible p u m :=
  hopt.1

/-- An optimal triple attains an objective value no larger than any feasible triple. -/
theorem IsOptimal.obj_le {prob : ShapeOptProblem PIdx UIdx MIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (hopt : prob.IsOptimal p u m) {p' : PIdx → ℝ} {u' : UIdx → ℝ} {m' : MIdx → ℝ}
    (hfeas : prob.IsFeasible p' u' m') : prob.obj u m ≤ prob.obj u' m' :=
  hopt.2 p' u' m' hfeas

end ShapeOptProblem

/-- Equality-constrained discretized shape optimization problem: extends `ShapeOptProblem` with
additional state-and-mesh equality constraints `eqCon u m = 0`. -/
@[ext] structure ConstrainedShapeOptProblem (PIdx UIdx MIdx EIdx : Type*)
    extends ShapeOptProblem PIdx UIdx MIdx where
  /-- Additional equality constraint map `E(u, m)`. -/
  eqCon : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ)

namespace ConstrainedShapeOptProblem

variable {PIdx UIdx MIdx EIdx : Type*}

/-- Feasibility of `(p, u, m)` for `prob`: unconstrained feasibility plus `eqCon u m = 0`. -/
def IsFeasible (prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : Prop :=
  prob.toShapeOptProblem.IsFeasible p u m ∧ prob.eqCon u m = 0

/-- Definitional equality for `ConstrainedShapeOptProblem.IsFeasible`. -/
lemma isFeasible_def (prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) :
    prob.IsFeasible p u m = (prob.toShapeOptProblem.IsFeasible p u m ∧ prob.eqCon u m = 0) := by
  rfl

/-- Characterization of `ConstrainedShapeOptProblem.IsFeasible`. -/
@[grind =] lemma isFeasible_iff (prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) :
    prob.IsFeasible p u m ↔ prob.toShapeOptProblem.IsFeasible p u m ∧ prob.eqCon u m = 0 := by
  rfl

/-- Any feasible triple for `ConstrainedShapeOptProblem` is feasible for its underlying
`ShapeOptProblem`. -/
theorem IsFeasible.toShapeOptProblem {prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (h : prob.IsFeasible p u m) : prob.toShapeOptProblem.IsFeasible p u m :=
  h.1

/-- A feasible triple for `ConstrainedShapeOptProblem` satisfies `prob.eqCon u m = 0`. -/
theorem IsFeasible.eqCon_eq_zero {prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (h : prob.IsFeasible p u m) : prob.eqCon u m = 0 :=
  h.2

/-- Global optimality of `(p, u, m)` for `ConstrainedShapeOptProblem`. -/
def IsOptimal (prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : Prop :=
  prob.IsFeasible p u m ∧
    ∀ p' u' m', prob.IsFeasible p' u' m' → prob.obj u m ≤ prob.obj u' m'

/-- Definitional equality for `ConstrainedShapeOptProblem.IsOptimal`. -/
lemma isOptimal_def (prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : prob.IsOptimal p u m =
      (prob.IsFeasible p u m ∧
        ∀ p' u' m', prob.IsFeasible p' u' m' → prob.obj u m ≤ prob.obj u' m') := by rfl

/-- Characterization of `ConstrainedShapeOptProblem.IsOptimal`. -/
@[grind =] lemma isOptimal_iff (prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : prob.IsOptimal p u m ↔
      prob.IsFeasible p u m ∧
        ∀ p' u' m', prob.IsFeasible p' u' m' → prob.obj u m ≤ prob.obj u' m' := by rfl

/-- Any optimal triple `(p, u, m)` for `ConstrainedShapeOptProblem` is feasible. -/
theorem IsOptimal.isFeasible {prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (hopt : prob.IsOptimal p u m) : prob.IsFeasible p u m :=
  hopt.1

/-- An optimal triple for `ConstrainedShapeOptProblem` attains an objective value no larger than
any feasible triple. -/
theorem IsOptimal.obj_le {prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (hopt : prob.IsOptimal p u m) {p' : PIdx → ℝ} {u' : UIdx → ℝ} {m' : MIdx → ℝ}
    (hfeas : prob.IsFeasible p' u' m') : prob.obj u m ≤ prob.obj u' m' :=
  hopt.2 p' u' m' hfeas

end ConstrainedShapeOptProblem

/-- Mixed equality- and inequality-constrained shape optimization problem: extends
`ConstrainedShapeOptProblem` with inequality constraints `0 ≤ ineqCon u m l`. -/
@[ext] structure MixedShapeOptProblem (PIdx UIdx MIdx EIdx CIdx : Type*)
    extends ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx where
  /-- Inequality constraint map `C(u, m)` required to satisfy `0 ≤ C(u, m)` componentwise. -/
  ineqCon : (UIdx → ℝ) → (MIdx → ℝ) → (CIdx → ℝ)

namespace MixedShapeOptProblem

variable {PIdx UIdx MIdx EIdx CIdx : Type*}

/-- Feasibility of `(p, u, m)` for `MixedShapeOptProblem`: equality-constrained feasibility plus
componentwise `0 ≤ prob.ineqCon u m l`. -/
def IsFeasible (prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : Prop :=
  prob.toConstrainedShapeOptProblem.IsFeasible p u m ∧ ∀ l : CIdx, 0 ≤ prob.ineqCon u m l

/-- Definitional equality for `MixedShapeOptProblem.IsFeasible`. -/
lemma isFeasible_def (prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : prob.IsFeasible p u m =
      (prob.toConstrainedShapeOptProblem.IsFeasible p u m ∧ ∀ l : CIdx, 0 ≤ prob.ineqCon u m l) :=
  by rfl

/-- Characterization of `MixedShapeOptProblem.IsFeasible`. -/
@[grind =] lemma isFeasible_iff (prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : prob.IsFeasible p u m ↔
      prob.toConstrainedShapeOptProblem.IsFeasible p u m ∧ ∀ l : CIdx, 0 ≤ prob.ineqCon u m l :=
  by rfl

/-- Any feasible triple for `MixedShapeOptProblem` is feasible for its underlying
`ConstrainedShapeOptProblem`. -/
theorem IsFeasible.toConstrainedShapeOptProblem
    {prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (h : prob.IsFeasible p u m) : prob.toConstrainedShapeOptProblem.IsFeasible p u m :=
  h.1

/-- A feasible triple for `MixedShapeOptProblem` satisfies `0 ≤ prob.ineqCon u m l` for all `l`. -/
theorem IsFeasible.ineqCon_nonneg {prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (h : prob.IsFeasible p u m) (l : CIdx) : 0 ≤ prob.ineqCon u m l :=
  h.2 l

/-- Global optimality of `(p, u, m)` for `MixedShapeOptProblem`. -/
def IsOptimal (prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : Prop :=
  prob.IsFeasible p u m ∧
    ∀ p' u' m', prob.IsFeasible p' u' m' → prob.obj u m ≤ prob.obj u' m'

/-- Definitional equality for `MixedShapeOptProblem.IsOptimal`. -/
lemma isOptimal_def (prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : prob.IsOptimal p u m =
      (prob.IsFeasible p u m ∧
        ∀ p' u' m', prob.IsFeasible p' u' m' → prob.obj u m ≤ prob.obj u' m') := by rfl

/-- Characterization of `MixedShapeOptProblem.IsOptimal`. -/
@[grind =] lemma isOptimal_iff (prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx)
    (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) : prob.IsOptimal p u m ↔
      prob.IsFeasible p u m ∧
        ∀ p' u' m', prob.IsFeasible p' u' m' → prob.obj u m ≤ prob.obj u' m' := by rfl

/-- Any optimal triple `(p, u, m)` for `MixedShapeOptProblem` is feasible. -/
theorem IsOptimal.isFeasible {prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (hopt : prob.IsOptimal p u m) : prob.IsFeasible p u m :=
  hopt.1

/-- An optimal triple for `MixedShapeOptProblem` attains an objective value no larger than any
feasible triple. -/
theorem IsOptimal.obj_le {prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx}
    {p : PIdx → ℝ} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (hopt : prob.IsOptimal p u m) {p' : PIdx → ℝ} {u' : UIdx → ℝ} {m' : MIdx → ℝ}
    (hfeas : prob.IsFeasible p' u' m') : prob.obj u m ≤ prob.obj u' m' :=
  hopt.2 p' u' m' hfeas

end MixedShapeOptProblem

variable {PIdx UIdx MIdx EIdx CIdx : Type*}

/-- Fixed-point equivalence `H u m = 0 ↔ u = G u m` for all `(u, m)`. -/
def IsFixedPointForm (H G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)) : Prop :=
  ∀ u m, H u m = 0 ↔ u = G u m

/-- Definitional equality for `IsFixedPointForm`. -/
lemma isFixedPointForm_def (H G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)) :
    IsFixedPointForm H G = (∀ u m, H u m = 0 ↔ u = G u m) := by rfl

/-- Characterization of `IsFixedPointForm`. -/
@[grind =] lemma isFixedPointForm_iff (H G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)) :
    IsFixedPointForm H G ↔ ∀ u m, H u m = 0 ↔ u = G u m := by rfl

/-- Canonical residual `H(u, m) = G(u, m) - u` satisfies `IsFixedPointForm H G`. -/
theorem isFixedPointForm_sub (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)) :
    IsFixedPointForm (fun u m ↦ G u m - u) G := by
  intro u m; rw [sub_eq_zero, eq_comm]

/-- Under `IsFixedPointForm prob.flowResidual G`, feasibility of `(p, u, m)` for
`ShapeOptProblem` is equivalent to `p ∈ prob.feasibleParams`, `m = prob.meshParam p`, and
`u = G u m`. -/
theorem ShapeOptProblem.isFeasible_iff_fixedPoint
    {prob : ShapeOptProblem PIdx UIdx MIdx} {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    (hFP : IsFixedPointForm prob.flowResidual G) (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) :
    prob.IsFeasible p u m ↔ p ∈ prob.feasibleParams ∧ m = prob.meshParam p ∧ u = G u m := by
  rw [ShapeOptProblem.isFeasible_iff, (isFixedPointForm_iff _ _).mp hFP u m]

/-- Under `IsFixedPointForm prob.flowResidual G`, feasibility of `(p, u, m)` for
`ConstrainedShapeOptProblem` is equivalent to `p ∈ prob.feasibleParams`, `m = prob.meshParam p`,
`u = G u m`, and `prob.eqCon u m = 0`. -/
theorem ConstrainedShapeOptProblem.isFeasible_iff_fixedPoint
    {prob : ConstrainedShapeOptProblem PIdx UIdx MIdx EIdx}
    {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    (hFP : IsFixedPointForm prob.flowResidual G) (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) :
    prob.IsFeasible p u m ↔
      p ∈ prob.feasibleParams ∧ m = prob.meshParam p ∧ u = G u m ∧ prob.eqCon u m = 0 := by
  rw [ConstrainedShapeOptProblem.isFeasible_iff,
    ShapeOptProblem.isFeasible_iff_fixedPoint hFP, and_assoc, and_assoc]

/-- Under `IsFixedPointForm prob.flowResidual G`, feasibility of `(p, u, m)` for
`MixedShapeOptProblem` is equivalent to `p ∈ prob.feasibleParams`, `m = prob.meshParam p`,
`u = G u m`, `prob.eqCon u m = 0`, and `∀ l, 0 ≤ prob.ineqCon u m l`. -/
theorem MixedShapeOptProblem.isFeasible_iff_fixedPoint
    {prob : MixedShapeOptProblem PIdx UIdx MIdx EIdx CIdx}
    {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    (hFP : IsFixedPointForm prob.flowResidual G) (p : PIdx → ℝ) (u : UIdx → ℝ) (m : MIdx → ℝ) :
    prob.IsFeasible p u m ↔
      p ∈ prob.feasibleParams ∧ m = prob.meshParam p ∧ u = G u m ∧ prob.eqCon u m = 0 ∧
        ∀ l : CIdx, 0 ≤ prob.ineqCon u m l := by
  rw [MixedShapeOptProblem.isFeasible_iff,
    ConstrainedShapeOptProblem.isFeasible_iff_fixedPoint hFP, and_assoc, and_assoc, and_assoc]

end ProblemDefinitions

/-! ### 2. Fixed-Point, Extended, and Shifted Lagrangians -/

section Lagrangians

variable {UIdx MIdx EIdx : Type*}

/-- Lagrangian `L(u, λ, m) = F(u, m) + λᵀ (G(u, m) - u)` for the fixed-point flow equation. -/
def lagrangian [Fintype UIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (u lam : UIdx → ℝ) (m : MIdx → ℝ) : ℝ :=
  F u m + lam ⬝ᵥ (G u m - u)

/-- Definitional equality for `lagrangian`. -/
lemma lagrangian_def [Fintype UIdx] (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ)
    (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)) :
    lagrangian F G = fun u lam m ↦ F u m + lam ⬝ᵥ (G u m - u) := by rfl

/-- Evaluation of `lagrangian` at `(u, lam, m)`. -/
@[grind =] lemma lagrangian_apply [Fintype UIdx] (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ)
    (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)) (u lam : UIdx → ℝ) (m : MIdx → ℝ) :
    lagrangian F G u lam m = F u m + lam ⬝ᵥ (G u m - u) := by rfl

/-- `lagrangian F G u lam m` equals `AdjointSensitivity.reducedLagrangian` for `G u m - u`. -/
theorem lagrangian_eq_reducedLagrangian [Fintype UIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (u lam : UIdx → ℝ) (m : MIdx → ℝ) : lagrangian F G u lam m =
      AdjointSensitivity.reducedLagrangian F (fun u' m' ↦ G u' m' - u') u m lam := by
  rw [lagrangian_apply, AdjointSensitivity.reducedLagrangian_def, dotProduct_comm]

/-- At any fixed point `G u m = u`, `lagrangian F G u lam m` equals `F u m`. -/
theorem lagrangian_of_fixedPoint [Fintype UIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    {u : UIdx → ℝ} {m : MIdx → ℝ} (hfix : G u m = u) (lam : UIdx → ℝ) :
    lagrangian F G u lam m = F u m := by
  simp [lagrangian_apply, hfix]

/-- At zero adjoint multiplier `λ = 0`, `lagrangian F G u 0 m` reduces to `F u m`. -/
@[simp] theorem lagrangian_zero_lam [Fintype UIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (u : UIdx → ℝ) (m : MIdx → ℝ) :
    lagrangian F G u 0 m = F u m := by
  simp [lagrangian_apply]

/-- Extended Lagrangian `L^{Ext}(u, λ, ν, m) = F(u, m) + νᵀ E(u, m) + λᵀ (G(u, m) - u)`. -/
def extendedLagrangian [Fintype UIdx] [Fintype EIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ))
    (u lam : UIdx → ℝ) (nu : EIdx → ℝ) (m : MIdx → ℝ) : ℝ :=
  F u m + nu ⬝ᵥ E u m + lam ⬝ᵥ (G u m - u)

/-- Definitional equality for `extendedLagrangian`. -/
lemma extendedLagrangian_def [Fintype UIdx] [Fintype EIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ)) :
    extendedLagrangian F G E = fun u lam nu m ↦ F u m + nu ⬝ᵥ E u m + lam ⬝ᵥ (G u m - u) := by
  rfl

/-- Evaluation of `extendedLagrangian` at `(u, lam, nu, m)`. -/
@[grind =] lemma extendedLagrangian_apply [Fintype UIdx] [Fintype EIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ))
    (u lam : UIdx → ℝ) (nu : EIdx → ℝ) (m : MIdx → ℝ) :
    extendedLagrangian F G E u lam nu m = F u m + nu ⬝ᵥ E u m + lam ⬝ᵥ (G u m - u) := by rfl

/-- Decomposition `L^{Ext}(u, λ, ν, m) = L(u, λ, m) + νᵀ E(u, m)`. -/
theorem extendedLagrangian_eq_lagrangian_add [Fintype UIdx] [Fintype EIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ))
    (u lam : UIdx → ℝ) (nu : EIdx → ℝ) (m : MIdx → ℝ) :
    extendedLagrangian F G E u lam nu m = lagrangian F G u lam m + nu ⬝ᵥ E u m := by
  rw [extendedLagrangian_apply, lagrangian_apply]; ring

/-- At a feasible state `G u m = u` and `E u m = 0`, `extendedLagrangian` equals `F u m`. -/
theorem extendedLagrangian_of_feasible [Fintype UIdx] [Fintype EIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    {E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ)} {u : UIdx → ℝ} {m : MIdx → ℝ}
    (hfix : G u m = u) (hE : E u m = 0) (lam : UIdx → ℝ) (nu : EIdx → ℝ) :
    extendedLagrangian F G E u lam nu m = F u m := by
  simp [extendedLagrangian_apply, hfix, hE]

/-- At zero constraint multiplier `ν = 0`, `extendedLagrangian` reduces to `lagrangian`. -/
@[simp] theorem extendedLagrangian_zero_nu [Fintype UIdx] [Fintype EIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ))
    (u lam : UIdx → ℝ) (m : MIdx → ℝ) :
    extendedLagrangian F G E u lam 0 m = lagrangian F G u lam m := by
  simp [extendedLagrangian_eq_lagrangian_add]

/-- Shifted Lagrangian `N(u, λ, m) = F(u, m) + λᵀ G(u, m)` for one-shot iterations. -/
def shiftedLagrangian [Fintype UIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (u lam : UIdx → ℝ) (m : MIdx → ℝ) : ℝ :=
  F u m + lam ⬝ᵥ G u m

/-- Definitional equality for `shiftedLagrangian`. -/
lemma shiftedLagrangian_def [Fintype UIdx] (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ)
    (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)) :
    shiftedLagrangian F G = fun u lam m ↦ F u m + lam ⬝ᵥ G u m := by rfl

/-- Evaluation of `shiftedLagrangian` at `(u, lam, m)`. -/
@[grind =] lemma shiftedLagrangian_apply [Fintype UIdx] (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ)
    (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)) (u lam : UIdx → ℝ) (m : MIdx → ℝ) :
    shiftedLagrangian F G u lam m = F u m + lam ⬝ᵥ G u m := by rfl

/-- Shifted Lagrangian identity `N(u, λ, m) = L(u, λ, m) + λᵀ u`. -/
theorem shiftedLagrangian_eq_lagrangian_add_dotProduct [Fintype UIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (u lam : UIdx → ℝ) (m : MIdx → ℝ) :
    shiftedLagrangian F G u lam m = lagrangian F G u lam m + lam ⬝ᵥ u := by
  rw [shiftedLagrangian_apply, lagrangian_apply, dotProduct_sub]; ring

/-- At zero adjoint multiplier `λ = 0`, `shiftedLagrangian F G u 0 m` reduces to `F u m`. -/
@[simp] theorem shiftedLagrangian_zero_lam [Fintype UIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (u : UIdx → ℝ) (m : MIdx → ℝ) :
    shiftedLagrangian F G u 0 m = F u m := by
  simp [shiftedLagrangian_apply]

end Lagrangians

/-! ### 3. Reduced Objectives, Reduced Constraint Maps, and First-Order KKT Predicates -/

section ReducedAndKKT

variable {PIdx UIdx MIdx EIdx : Type*}

/-- Parameter-level reduced objective `F̃(p) = F(u(M(p)), M(p))`. -/
def reducedObj (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (uMap : (MIdx → ℝ) → (UIdx → ℝ))
    (M : (PIdx → ℝ) → (MIdx → ℝ)) (p : PIdx → ℝ) : ℝ :=
  F (uMap (M p)) (M p)

/-- Definitional equality for `reducedObj`. -/
lemma reducedObj_def (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (uMap : (MIdx → ℝ) → (UIdx → ℝ))
    (M : (PIdx → ℝ) → (MIdx → ℝ)) :
    reducedObj F uMap M = fun p ↦ F (uMap (M p)) (M p) := by rfl

/-- Evaluation of `reducedObj` at `p`. -/
@[grind =] lemma reducedObj_apply (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ)
    (uMap : (MIdx → ℝ) → (UIdx → ℝ)) (M : (PIdx → ℝ) → (MIdx → ℝ)) (p : PIdx → ℝ) :
    reducedObj F uMap M p = F (uMap (M p)) (M p) := by rfl

/-- Mesh-level reduced objective `m ↦ F(u(m), m)` before composing with `M`. -/
def meshReducedObj (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (uMap : (MIdx → ℝ) → (UIdx → ℝ))
    (m : MIdx → ℝ) : ℝ :=
  F (uMap m) m

/-- Definitional equality for `meshReducedObj`. -/
lemma meshReducedObj_def (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (uMap : (MIdx → ℝ) → (UIdx → ℝ)) :
    meshReducedObj F uMap = fun m ↦ F (uMap m) m := by rfl

/-- Evaluation of `meshReducedObj` at `m`. -/
@[grind =] lemma meshReducedObj_apply (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ)
    (uMap : (MIdx → ℝ) → (UIdx → ℝ)) (m : MIdx → ℝ) :
    meshReducedObj F uMap m = F (uMap m) m := by rfl

/-- Factorization `reducedObj F uMap M = meshReducedObj F uMap ∘ M`. -/
theorem reducedObj_eq_meshReducedObj_comp (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ)
    (uMap : (MIdx → ℝ) → (UIdx → ℝ)) (M : (PIdx → ℝ) → (MIdx → ℝ)) :
    reducedObj F uMap M = meshReducedObj F uMap ∘ M := by
  ext p; rw [Function.comp_apply, reducedObj_apply, meshReducedObj_apply]

/-- Parameter-level reduced vector-valued map `Ẽ(p) = E(u(M(p)), M(p))`. -/
def reducedVecMap (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ))
    (uMap : (MIdx → ℝ) → (UIdx → ℝ)) (M : (PIdx → ℝ) → (MIdx → ℝ))
    (p : PIdx → ℝ) : EIdx → ℝ :=
  E (uMap (M p)) (M p)

/-- Definitional equality for `reducedVecMap`. -/
lemma reducedVecMap_def (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ))
    (uMap : (MIdx → ℝ) → (UIdx → ℝ)) (M : (PIdx → ℝ) → (MIdx → ℝ)) :
    reducedVecMap E uMap M = fun p ↦ E (uMap (M p)) (M p) := by rfl

/-- Componentwise evaluation of `reducedVecMap` at `(p, k)`. -/
@[grind =] lemma reducedVecMap_apply (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ))
    (uMap : (MIdx → ℝ) → (UIdx → ℝ)) (M : (PIdx → ℝ) → (MIdx → ℝ))
    (p : PIdx → ℝ) (k : EIdx) :
    reducedVecMap E uMap M p k = E (uMap (M p)) (M p) k := by rfl

/-- Unconstrained first-order KKT conditions for fixed-point shape optimization at `(p, u, λ)`:
state equation, adjoint equation, and design equation. -/
def IsUnconstrainedKKT [Fintype UIdx] [Fintype MIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (M : (PIdx → ℝ) → (MIdx → ℝ)) (p : PIdx → ℝ) (u lam : UIdx → ℝ) : Prop :=
  u = G u (M p) ∧
    lam = (AdjointSensitivity.partialJacX G u (M p))ᵀ *ᵥ lam +
      AdjointSensitivity.partialGradX F u (M p) ∧
    (AdjointSensitivity.coordJacobian M p)ᵀ *ᵥ
      ((AdjointSensitivity.partialJacU G u (M p))ᵀ *ᵥ lam +
        AdjointSensitivity.partialGradU F u (M p)) = 0

/-- Definitional equality for `IsUnconstrainedKKT`. -/
lemma isUnconstrainedKKT_def [Fintype UIdx] [Fintype MIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (M : (PIdx → ℝ) → (MIdx → ℝ)) (p : PIdx → ℝ) (u lam : UIdx → ℝ) :
    IsUnconstrainedKKT F G M p u lam = (u = G u (M p) ∧
      lam = (AdjointSensitivity.partialJacX G u (M p))ᵀ *ᵥ lam +
        AdjointSensitivity.partialGradX F u (M p) ∧
      (AdjointSensitivity.coordJacobian M p)ᵀ *ᵥ
        ((AdjointSensitivity.partialJacU G u (M p))ᵀ *ᵥ lam +
          AdjointSensitivity.partialGradU F u (M p)) = 0) := by rfl

/-- Characterization of `IsUnconstrainedKKT`. -/
@[grind =] lemma isUnconstrainedKKT_iff [Fintype UIdx] [Fintype MIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (M : (PIdx → ℝ) → (MIdx → ℝ)) (p : PIdx → ℝ) (u lam : UIdx → ℝ) :
    IsUnconstrainedKKT F G M p u lam ↔ u = G u (M p) ∧
      lam = (AdjointSensitivity.partialJacX G u (M p))ᵀ *ᵥ lam +
        AdjointSensitivity.partialGradX F u (M p) ∧
      (AdjointSensitivity.coordJacobian M p)ᵀ *ᵥ
        ((AdjointSensitivity.partialJacU G u (M p))ᵀ *ᵥ lam +
          AdjointSensitivity.partialGradU F u (M p)) = 0 := by rfl

/-- The state fixed-point equation from `IsUnconstrainedKKT`. -/
theorem IsUnconstrainedKKT.state_eq [Fintype UIdx] [Fintype MIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    {F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ} {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    {M : (PIdx → ℝ) → (MIdx → ℝ)} {p : PIdx → ℝ} {u lam : UIdx → ℝ}
    (h : IsUnconstrainedKKT F G M p u lam) : u = G u (M p) :=
  h.1

/-- The adjoint equation from `IsUnconstrainedKKT`. -/
theorem IsUnconstrainedKKT.adjoint_eq [Fintype UIdx] [Fintype MIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    {F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ} {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    {M : (PIdx → ℝ) → (MIdx → ℝ)} {p : PIdx → ℝ} {u lam : UIdx → ℝ}
    (h : IsUnconstrainedKKT F G M p u lam) :
    lam = (AdjointSensitivity.partialJacX G u (M p))ᵀ *ᵥ lam +
      AdjointSensitivity.partialGradX F u (M p) :=
  h.2.1

/-- The design stationarity equation from `IsUnconstrainedKKT`. -/
theorem IsUnconstrainedKKT.design_eq_zero [Fintype UIdx] [Fintype MIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    {F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ} {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    {M : (PIdx → ℝ) → (MIdx → ℝ)} {p : PIdx → ℝ} {u lam : UIdx → ℝ}
    (h : IsUnconstrainedKKT F G M p u lam) :
    (AdjointSensitivity.coordJacobian M p)ᵀ *ᵥ
      ((AdjointSensitivity.partialJacU G u (M p))ᵀ *ᵥ lam +
        AdjointSensitivity.partialGradU F u (M p)) = 0 :=
  h.2.2

/-- Extended first-order KKT conditions for equality-constrained shape optimization at
`(p, u, λ, ν)`: state equation, extended adjoint equation, equality constraint equation, and
extended design equation. -/
def IsExtendedKKT [Fintype UIdx] [Fintype MIdx] [Fintype EIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ)) (M : (PIdx → ℝ) → (MIdx → ℝ))
    (p : PIdx → ℝ) (u lam : UIdx → ℝ) (nu : EIdx → ℝ) : Prop :=
  u = G u (M p) ∧
    lam = (AdjointSensitivity.partialJacX G u (M p))ᵀ *ᵥ lam +
      AdjointSensitivity.partialGradX F u (M p) +
      (AdjointSensitivity.partialJacX E u (M p))ᵀ *ᵥ nu ∧
    E u (M p) = 0 ∧
    (AdjointSensitivity.coordJacobian M p)ᵀ *ᵥ
      ((AdjointSensitivity.partialJacU G u (M p))ᵀ *ᵥ lam +
        AdjointSensitivity.partialGradU F u (M p) +
        (AdjointSensitivity.partialJacU E u (M p))ᵀ *ᵥ nu) = 0

/-- Definitional equality for `IsExtendedKKT`. -/
lemma isExtendedKKT_def [Fintype UIdx] [Fintype MIdx] [Fintype EIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ)) (M : (PIdx → ℝ) → (MIdx → ℝ))
    (p : PIdx → ℝ) (u lam : UIdx → ℝ) (nu : EIdx → ℝ) :
    IsExtendedKKT F G E M p u lam nu = (u = G u (M p) ∧
      lam = (AdjointSensitivity.partialJacX G u (M p))ᵀ *ᵥ lam +
        AdjointSensitivity.partialGradX F u (M p) +
        (AdjointSensitivity.partialJacX E u (M p))ᵀ *ᵥ nu ∧
      E u (M p) = 0 ∧
      (AdjointSensitivity.coordJacobian M p)ᵀ *ᵥ
        ((AdjointSensitivity.partialJacU G u (M p))ᵀ *ᵥ lam +
          AdjointSensitivity.partialGradU F u (M p) +
          (AdjointSensitivity.partialJacU E u (M p))ᵀ *ᵥ nu) = 0) := by rfl

/-- Characterization of `IsExtendedKKT`. -/
@[grind =] lemma isExtendedKKT_iff [Fintype UIdx] [Fintype MIdx] [Fintype EIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    (F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ) (G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ))
    (E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ)) (M : (PIdx → ℝ) → (MIdx → ℝ))
    (p : PIdx → ℝ) (u lam : UIdx → ℝ) (nu : EIdx → ℝ) :
    IsExtendedKKT F G E M p u lam nu ↔ u = G u (M p) ∧
      lam = (AdjointSensitivity.partialJacX G u (M p))ᵀ *ᵥ lam +
        AdjointSensitivity.partialGradX F u (M p) +
        (AdjointSensitivity.partialJacX E u (M p))ᵀ *ᵥ nu ∧
      E u (M p) = 0 ∧
      (AdjointSensitivity.coordJacobian M p)ᵀ *ᵥ
        ((AdjointSensitivity.partialJacU G u (M p))ᵀ *ᵥ lam +
          AdjointSensitivity.partialGradU F u (M p) +
          (AdjointSensitivity.partialJacU E u (M p))ᵀ *ᵥ nu) = 0 := by rfl

/-- The state fixed-point equation from `IsExtendedKKT`. -/
theorem IsExtendedKKT.state_eq [Fintype UIdx] [Fintype MIdx] [Fintype EIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    {F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ} {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    {E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ)} {M : (PIdx → ℝ) → (MIdx → ℝ)}
    {p : PIdx → ℝ} {u lam : UIdx → ℝ} {nu : EIdx → ℝ}
    (h : IsExtendedKKT F G E M p u lam nu) : u = G u (M p) :=
  h.1

/-- The extended adjoint equation from `IsExtendedKKT`. -/
theorem IsExtendedKKT.adjoint_eq [Fintype UIdx] [Fintype MIdx] [Fintype EIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    {F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ} {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    {E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ)} {M : (PIdx → ℝ) → (MIdx → ℝ)}
    {p : PIdx → ℝ} {u lam : UIdx → ℝ} {nu : EIdx → ℝ}
    (h : IsExtendedKKT F G E M p u lam nu) :
    lam = (AdjointSensitivity.partialJacX G u (M p))ᵀ *ᵥ lam +
      AdjointSensitivity.partialGradX F u (M p) +
      (AdjointSensitivity.partialJacX E u (M p))ᵀ *ᵥ nu :=
  h.2.1

/-- The equality constraint equation from `IsExtendedKKT`. -/
theorem IsExtendedKKT.eqCon_eq_zero [Fintype UIdx] [Fintype MIdx] [Fintype EIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    {F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ} {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    {E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ)} {M : (PIdx → ℝ) → (MIdx → ℝ)}
    {p : PIdx → ℝ} {u lam : UIdx → ℝ} {nu : EIdx → ℝ}
    (h : IsExtendedKKT F G E M p u lam nu) : E u (M p) = 0 :=
  h.2.2.1

/-- The extended design stationarity equation from `IsExtendedKKT`. -/
theorem IsExtendedKKT.design_eq_zero [Fintype UIdx] [Fintype MIdx] [Fintype EIdx]
    [DecidableEq PIdx] [DecidableEq UIdx] [DecidableEq MIdx]
    {F : (UIdx → ℝ) → (MIdx → ℝ) → ℝ} {G : (UIdx → ℝ) → (MIdx → ℝ) → (UIdx → ℝ)}
    {E : (UIdx → ℝ) → (MIdx → ℝ) → (EIdx → ℝ)} {M : (PIdx → ℝ) → (MIdx → ℝ)}
    {p : PIdx → ℝ} {u lam : UIdx → ℝ} {nu : EIdx → ℝ}
    (h : IsExtendedKKT F G E M p u lam nu) :
    (AdjointSensitivity.coordJacobian M p)ᵀ *ᵥ
      ((AdjointSensitivity.partialJacU G u (M p))ᵀ *ᵥ lam +
        AdjointSensitivity.partialGradU F u (M p) +
        (AdjointSensitivity.partialJacU E u (M p))ᵀ *ᵥ nu) = 0 :=
  h.2.2.2

/-- Coupled flow state and multi-constraint adjoint iterate `(u, λ, λ^E, λ^C)` for constrained
multistep one-shot iterations. -/
@[ext] structure ConstrainedPiggybackState (UIdx EIdx CIdx : Type*) where
  /-- Flow state iterate. -/
  u : UIdx → ℝ
  /-- Objective adjoint iterate. -/
  lamF : UIdx → ℝ
  /-- Equality-constraint adjoint iterates. -/
  lamE : EIdx → UIdx → ℝ
  /-- Inequality-constraint adjoint iterates. -/
  lamC : CIdx → UIdx → ℝ

end ReducedAndKKT

/-! ### 4. Discrete Sobolev Smoothing and Hybrid Laplace–Beltrami System Matrices -/

section SmoothingMatrices

variable {PIdx ΓIdx : Type*}

/-- Weighted discrete Sobolev / Laplace–Beltrami smoothing operator `ε₁ I - ε₂ Δ_Γ` on mesh or
surface coordinates. -/
def discreteSmoothingOp [DecidableEq ΓIdx]
    (ε₁ ε₂ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ) : Matrix ΓIdx ΓIdx ℝ :=
  ε₁ • 1 - ε₂ • lapBeltrami

/-- Definitional equality for `discreteSmoothingOp`. -/
lemma discreteSmoothingOp_def [DecidableEq ΓIdx]
    (ε₁ ε₂ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ) :
    discreteSmoothingOp ε₁ ε₂ lapBeltrami = ε₁ • 1 - ε₂ • lapBeltrami := by rfl

/-- Entrywise evaluation of `discreteSmoothingOp`. -/
@[grind =] lemma discreteSmoothingOp_apply [DecidableEq ΓIdx]
    (ε₁ ε₂ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ) (i j : ΓIdx) :
    discreteSmoothingOp ε₁ ε₂ lapBeltrami i j =
      ε₁ * (if i = j then 1 else 0) - ε₂ * lapBeltrami i j := by
  simp [discreteSmoothingOp_def, Matrix.one_apply]

/-- At `ε₂ = 0`, `discreteSmoothingOp ε₁ 0 Δ_Γ` reduces to `ε₁ • 1`. -/
@[simp] theorem discreteSmoothingOp_zero_right [DecidableEq ΓIdx]
    (ε₁ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ) :
    discreteSmoothingOp ε₁ 0 lapBeltrami = ε₁ • 1 := by
  simp [discreteSmoothingOp_def]

/-- At `ε₁ = 0`, `discreteSmoothingOp 0 ε₂ Δ_Γ` reduces to `-(ε₂ • Δ_Γ)`. -/
@[simp] theorem discreteSmoothingOp_zero_left [DecidableEq ΓIdx]
    (ε₂ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ) :
    discreteSmoothingOp 0 ε₂ lapBeltrami = -(ε₂ • lapBeltrami) := by
  simp [discreteSmoothingOp_def]

/-- Transpose of `discreteSmoothingOp`: transposing `ε₁ I - ε₂ Δ_Γ` transposes `Δ_Γ`. -/
theorem discreteSmoothingOp_transpose [DecidableEq ΓIdx]
    (ε₁ ε₂ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ) :
    (discreteSmoothingOp ε₁ ε₂ lapBeltrami)ᵀ = discreteSmoothingOp ε₁ ε₂ lapBeltramiᵀ := by
  rw [discreteSmoothingOp_def, discreteSmoothingOp_def, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one]

/-- Symmetry preservation for `discreteSmoothingOp`: symmetric `Δ_Γ` yields a symmetric operator. -/
theorem discreteSmoothingOp_isSymm [DecidableEq ΓIdx]
    (ε₁ ε₂ : ℝ) {lapBeltrami : Matrix ΓIdx ΓIdx ℝ} (hL : lapBeltrami.IsSymm) :
    (discreteSmoothingOp ε₁ ε₂ lapBeltrami).IsSymm := by
  rw [Matrix.IsSymm, discreteSmoothingOp_transpose, hL.eq]

/-- Parameterized Sobolev smoothing system matrix
`B := (D_p M(p))ᵀ (ε₁ I - ε₂ Δ_Γ) (D_p M(p))`. -/
noncomputable def paramSmoothingMatrix [Fintype ΓIdx] [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ)
    (p : PIdx → ℝ) : Matrix PIdx PIdx ℝ :=
  (AdjointSensitivity.coordJacobian M p)ᵀ *
    discreteSmoothingOp ε₁ ε₂ lapBeltrami * AdjointSensitivity.coordJacobian M p

/-- Definitional equality for `paramSmoothingMatrix`. -/
lemma paramSmoothingMatrix_def [Fintype ΓIdx] [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ)
    (p : PIdx → ℝ) :
    paramSmoothingMatrix M ε₁ ε₂ lapBeltrami p =
      (AdjointSensitivity.coordJacobian M p)ᵀ *
        discreteSmoothingOp ε₁ ε₂ lapBeltrami * AdjointSensitivity.coordJacobian M p := by rfl

/-- Entrywise evaluation of `paramSmoothingMatrix`. -/
@[grind =] lemma paramSmoothingMatrix_apply [Fintype ΓIdx]
    [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ)
    (p : PIdx → ℝ) (i j : PIdx) :
    paramSmoothingMatrix M ε₁ ε₂ lapBeltrami p i j =
      ((AdjointSensitivity.coordJacobian M p)ᵀ *
        discreteSmoothingOp ε₁ ε₂ lapBeltrami * AdjointSensitivity.coordJacobian M p) i j := by rfl

/-- Transpose of `paramSmoothingMatrix`: congruence preserves transpose of `Δ_Γ`. -/
theorem paramSmoothingMatrix_transpose [Fintype ΓIdx] [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ)
    (p : PIdx → ℝ) :
    (paramSmoothingMatrix M ε₁ ε₂ lapBeltrami p)ᵀ =
      paramSmoothingMatrix M ε₁ ε₂ lapBeltramiᵀ p := by
  rw [paramSmoothingMatrix_def, paramSmoothingMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, discreteSmoothingOp_transpose,
    Matrix.mul_assoc]

/-- Symmetry preservation for `paramSmoothingMatrix`: symmetric `Δ_Γ` yields a symmetric
parameterized Sobolev smoothing matrix. -/
theorem paramSmoothingMatrix_isSymm [Fintype ΓIdx] [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ : ℝ) {lapBeltrami : Matrix ΓIdx ΓIdx ℝ}
    (hL : lapBeltrami.IsSymm) (p : PIdx → ℝ) :
    (paramSmoothingMatrix M ε₁ ε₂ lapBeltrami p).IsSymm := by
  rw [Matrix.IsSymm, paramSmoothingMatrix_transpose, hL.eq]

/-- Hybrid Laplace–Beltrami system matrix
`B := (D_p M(p))ᵀ (ε₁ I_Γ - ε₂ Δ_Γ) (D_p M(p)) + ε₃ I_p`. -/
noncomputable def hybridLaplaceBeltrami [Fintype ΓIdx] [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ ε₃ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ)
    (p : PIdx → ℝ) : Matrix PIdx PIdx ℝ :=
  paramSmoothingMatrix M ε₁ ε₂ lapBeltrami p + ε₃ • 1

/-- Definitional equality for `hybridLaplaceBeltrami`. -/
lemma hybridLaplaceBeltrami_def [Fintype ΓIdx] [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ ε₃ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ)
    (p : PIdx → ℝ) :
    hybridLaplaceBeltrami M ε₁ ε₂ ε₃ lapBeltrami p =
      paramSmoothingMatrix M ε₁ ε₂ lapBeltrami p + ε₃ • 1 := by rfl

/-- Entrywise evaluation of `hybridLaplaceBeltrami`. -/
@[grind =] lemma hybridLaplaceBeltrami_apply [Fintype ΓIdx]
    [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ ε₃ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ)
    (p : PIdx → ℝ) (i j : PIdx) :
    hybridLaplaceBeltrami M ε₁ ε₂ ε₃ lapBeltrami p i j =
      ((AdjointSensitivity.coordJacobian M p)ᵀ *
        discreteSmoothingOp ε₁ ε₂ lapBeltrami * AdjointSensitivity.coordJacobian M p) i j +
        ε₃ * (if i = j then 1 else 0) := by
  simp [hybridLaplaceBeltrami_def, paramSmoothingMatrix_def, Matrix.one_apply]

/-- At `ε₃ = 0`, `hybridLaplaceBeltrami` reduces to `paramSmoothingMatrix`. -/
@[simp] theorem hybridLaplaceBeltrami_zero_right [Fintype ΓIdx]
    [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ)
    (p : PIdx → ℝ) :
    hybridLaplaceBeltrami M ε₁ ε₂ 0 lapBeltrami p =
      paramSmoothingMatrix M ε₁ ε₂ lapBeltrami p := by
  simp [hybridLaplaceBeltrami_def]

/-- Transpose of `hybridLaplaceBeltrami`: transposing the system matrix transposes `Δ_Γ`. -/
theorem hybridLaplaceBeltrami_transpose [Fintype ΓIdx] [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ ε₃ : ℝ) (lapBeltrami : Matrix ΓIdx ΓIdx ℝ)
    (p : PIdx → ℝ) :
    (hybridLaplaceBeltrami M ε₁ ε₂ ε₃ lapBeltrami p)ᵀ =
      hybridLaplaceBeltrami M ε₁ ε₂ ε₃ lapBeltramiᵀ p := by
  rw [hybridLaplaceBeltrami_def, hybridLaplaceBeltrami_def, Matrix.transpose_add,
    paramSmoothingMatrix_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- Symmetry preservation for `hybridLaplaceBeltrami`: symmetric `Δ_Γ` yields a symmetric hybrid
Laplace–Beltrami system matrix. -/
theorem hybridLaplaceBeltrami_isSymm [Fintype ΓIdx] [DecidableEq PIdx] [DecidableEq ΓIdx]
    (M : (PIdx → ℝ) → (ΓIdx → ℝ)) (ε₁ ε₂ ε₃ : ℝ) {lapBeltrami : Matrix ΓIdx ΓIdx ℝ}
    (hL : lapBeltrami.IsSymm) (p : PIdx → ℝ) :
    (hybridLaplaceBeltrami M ε₁ ε₂ ε₃ lapBeltrami p).IsSymm := by
  rw [Matrix.IsSymm, hybridLaplaceBeltrami_transpose, hL.eq]

end SmoothingMatrices

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses on `Fin 2` and `Fin 1` -/

section Witnesses

private noncomputable def witnessObjFin2 (u m : Fin 2 → ℝ) : ℝ := u 0 - 2 * m 0

private noncomputable def witnessStateMapFin2 (u m : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 / 2 : ℝ) • u + m

private noncomputable def witnessMeshFin2 (p : Fin 2 → ℝ) : Fin 2 → ℝ := (2 : ℝ) • p

private noncomputable def witnessEqFin2 (u m : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ u 0 - 2 * m 0

private lemma partialGradX_witnessObjFin2 (u m : Fin 2 → ℝ) :
    AdjointSensitivity.partialGradX witnessObjFin2 u m = Pi.single 0 1 := by
  have hf : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ witnessObjFin2 u' m)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt.sub_const
      (2 * m 0)
  ext i
  rw [AdjointSensitivity.partialGradX_apply, hf.fderiv]
  simp [Pi.single_apply, eq_comm]

private lemma partialGradU_witnessObjFin2 (u m : Fin 2 → ℝ) :
    AdjointSensitivity.partialGradU witnessObjFin2 u m = Pi.single 0 (-2) := by
  have hf : HasFDerivAt (fun m' : Fin 2 → ℝ ↦ witnessObjFin2 u m')
      (-((2 : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))) m := by
    have h : HasFDerivAt (fun m' : Fin 2 → ℝ ↦ witnessObjFin2 u m')
        ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) -
          (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) m :=
      (hasFDerivAt_const (u 0) m).sub
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
          (0 : Fin 2)).hasFDerivAt.const_smul (2 : ℝ))
    simpa only [zero_sub] using h
  ext i
  rw [AdjointSensitivity.partialGradU_apply, hf.fderiv]
  simp only [neg_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
    eq_comm]
  split_ifs <;> norm_num

private lemma partialJacX_witnessStateMapFin2 (u m : Fin 2 → ℝ) :
    AdjointSensitivity.partialJacX witnessStateMapFin2 u m = (1 / 2 : ℝ) • 1 := by
  have hf : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ witnessStateMapFin2 u' m)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) u :=
    ((hasFDerivAt_id u).const_smul (1 / 2 : ℝ)).add_const m
  ext i j
  rw [AdjointSensitivity.partialJacX_def,
    AdjointSensitivity.coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

private lemma partialJacU_witnessStateMapFin2 (u m : Fin 2 → ℝ) :
    AdjointSensitivity.partialJacU witnessStateMapFin2 u m = 1 := by
  have hf : HasFDerivAt (fun m' : Fin 2 → ℝ ↦ witnessStateMapFin2 u m')
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) m :=
    (hasFDerivAt_id m).const_add ((1 / 2 : ℝ) • u)
  ext i j
  rw [AdjointSensitivity.partialJacU_def,
    AdjointSensitivity.coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

private lemma coordJacobian_witnessMeshFin2 (p : Fin 2 → ℝ) :
    AdjointSensitivity.coordJacobian witnessMeshFin2 p = (2 : ℝ) • 1 := by
  have hf : HasFDerivAt witnessMeshFin2
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) p :=
    (hasFDerivAt_id p).const_smul (2 : ℝ)
  ext i j
  rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

private lemma partialJacX_witnessEqFin2 (u m : Fin 2 → ℝ) :
    AdjointSensitivity.partialJacX witnessEqFin2 u m =
      Matrix.of (fun (_ : Fin 1) j ↦ (Pi.single 0 1 : Fin 2 → ℝ) j) := by
  ext i j
  rw [AdjointSensitivity.partialJacX_apply]
  have hrow : (fun u' ↦ witnessEqFin2 u' m i) = fun u' ↦ witnessObjFin2 u' m := rfl
  rw [hrow, ← AdjointSensitivity.partialGradX_apply, partialGradX_witnessObjFin2]
  rfl

private lemma partialJacU_witnessEqFin2 (u m : Fin 2 → ℝ) :
    AdjointSensitivity.partialJacU witnessEqFin2 u m =
      Matrix.of (fun (_ : Fin 1) j ↦ (Pi.single 0 (-2) : Fin 2 → ℝ) j) := by
  ext i j
  rw [AdjointSensitivity.partialJacU_apply]
  have hrow : (fun m' ↦ witnessEqFin2 u m' i) = fun m' ↦ witnessObjFin2 u m' := rfl
  rw [hrow, ← AdjointSensitivity.partialGradU_apply, partialGradU_witnessObjFin2]
  rfl

/-- Non-vacuity and non-tautology witness on `Fin 2` and `Fin 1`: there exists a nontrivial
`MixedShapeOptProblem` with `feasibleParams ≠ Set.univ`, nontrivial `meshParam`, a fixed-point
flow map satisfying `IsFixedPointForm`, an optimal triple `(pStar, uStar, mStar)`, a feasible
non-optimal triple `(pFeas, uFeas, mFeas)`, and an infeasible triple `(pInf, uInf, mInf)`. -/
theorem exists_mixedShapeOptProblem_witness_fin2 :
    ∃ (prob : MixedShapeOptProblem (Fin 2) (Fin 2) (Fin 2) (Fin 1) (Fin 1))
      (G : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (pStar uStar mStar pFeas uFeas mFeas pInf uInf mInf : Fin 2 → ℝ),
      prob.feasibleParams ≠ Set.univ ∧
      (∃ p₁ p₂, prob.meshParam p₁ ≠ prob.meshParam p₂) ∧
      prob.meshParam pStar ≠ pStar ∧
      IsFixedPointForm prob.flowResidual G ∧
      prob.IsOptimal pStar uStar mStar ∧
      prob.IsFeasible pStar uStar mStar ∧
      prob.IsFeasible pFeas uFeas mFeas ∧
      ¬ prob.IsOptimal pFeas uFeas mFeas ∧
      ¬ prob.IsFeasible pInf uInf mInf := by
  let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u m i ↦ (u i + m i) / 2
  let prob : MixedShapeOptProblem (Fin 2) (Fin 2) (Fin 2) (Fin 1) (Fin 1) :=
    { feasibleParams := {p : Fin 2 → ℝ | 1 ≤ p 0}
      obj := fun u m ↦ u 0 + m 0
      meshParam := witnessMeshFin2
      flowResidual := fun u m ↦ G u m - u
      eqCon := fun u _ _ ↦ u 1 - 2
      ineqCon := fun u _ _ ↦ u 0 - 4 }
  let pStar : Fin 2 → ℝ := ![2, 1]
  let uStar : Fin 2 → ℝ := ![4, 2]
  let mStar : Fin 2 → ℝ := ![4, 2]
  let pFeas : Fin 2 → ℝ := ![3, 1]
  let uFeas : Fin 2 → ℝ := ![6, 2]
  let mFeas : Fin 2 → ℝ := ![6, 2]
  have hFP : IsFixedPointForm prob.flowResidual G := isFixedPointForm_sub G
  have hFeasStar : prob.IsFeasible pStar uStar mStar := by
    rw [MixedShapeOptProblem.isFeasible_iff_fixedPoint hFP]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [prob, Set.mem_ofPred_eq]; norm_num [pStar]
    · ext i; fin_cases i <;> norm_num [prob, mStar, pStar, witnessMeshFin2]
    · ext i; fin_cases i <;> norm_num [uStar, mStar, G]
    · ext i; fin_cases i; norm_num [prob, uStar]
    · intro l; fin_cases l; norm_num [prob, uStar]
  have hOptStar : prob.IsOptimal pStar uStar mStar := by
    refine ⟨hFeasStar, fun p' u' m' h' ↦ ?_⟩
    rw [MixedShapeOptProblem.isFeasible_iff_fixedPoint hFP] at h'
    rcases h' with ⟨_, _, hu', _, hC'⟩
    have hu0 : u' 0 = (u' 0 + m' 0) / 2 := congr_fun hu' 0
    have hC0 : 0 ≤ u' 0 - 4 := hC' 0
    dsimp only [prob]
    have hval : uStar 0 + mStar 0 = 8 := by norm_num [uStar, mStar]
    linarith
  have hFeasSub : prob.IsFeasible pFeas uFeas mFeas := by
    rw [MixedShapeOptProblem.isFeasible_iff_fixedPoint hFP]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [prob, Set.mem_ofPred_eq]; norm_num [pFeas]
    · ext i; fin_cases i <;> norm_num [prob, mFeas, pFeas, witnessMeshFin2]
    · ext i; fin_cases i <;> norm_num [uFeas, mFeas, G]
    · ext i; fin_cases i; norm_num [prob, uFeas]
    · intro l; fin_cases l; norm_num [prob, uFeas]
  refine ⟨prob, G, pStar, uStar, mStar, pFeas, uFeas, mFeas, 0, 0, 0, ?_, ?_, ?_, hFP,
    hOptStar, hFeasStar, hFeasSub, ?_, ?_⟩
  · intro hUniv
    have hmem : (0 : Fin 2 → ℝ) ∈ prob.feasibleParams := hUniv ▸ Set.mem_univ 0
    have h0 : (1 : ℝ) ≤ (0 : Fin 2 → ℝ) 0 := hmem
    norm_num at h0
  · refine ⟨0, pStar, fun h ↦ ?_⟩
    have h0 := congr_fun h 0
    norm_num [prob, witnessMeshFin2, pStar] at h0
  · intro h
    have h0 := congr_fun h 0
    norm_num [prob, witnessMeshFin2, pStar] at h0
  · intro hOpt
    have hle := hOpt.obj_le hFeasStar
    have hlt : prob.obj uStar mStar < prob.obj uFeas mFeas := by
      norm_num [prob, uStar, mStar, uFeas, mFeas]
    linarith
  · intro hInf
    rw [MixedShapeOptProblem.isFeasible_iff_fixedPoint hFP] at hInf
    have h0 : (1 : ℝ) ≤ (0 : Fin 2 → ℝ) 0 := hInf.1
    norm_num at h0

/-- Positive and negative non-tautology witnesses for `IsUnconstrainedKKT` on `Fin 2 → ℝ`
with nonzero adjoint vectors `lamPos`, `lamNeg` and nontrivial mesh parameterization `M`. -/
theorem exists_isUnconstrainedKKT_witness_fin2 :
    ∃ (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (G : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (M : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (p u lamPos lamNeg : Fin 2 → ℝ),
      M p ≠ p ∧
      AdjointSensitivity.coordJacobian M p ≠ 0 ∧
      lamPos ≠ 0 ∧
      lamNeg ≠ 0 ∧
      IsUnconstrainedKKT F G M p u lamPos ∧
      ¬ IsUnconstrainedKKT F G M p u lamNeg := by
  let p : Fin 2 → ℝ := Pi.single 0 1
  let u : Fin 2 → ℝ := Pi.single 0 4
  let lamPos : Fin 2 → ℝ := Pi.single 0 2
  let lamNeg : Fin 2 → ℝ := Pi.single 0 1
  refine ⟨witnessObjFin2, witnessStateMapFin2, witnessMeshFin2, p, u, lamPos, lamNeg,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    norm_num [witnessMeshFin2, p] at h0
  · rw [coordJacobian_witnessMeshFin2]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num at h00
  · intro h
    have h0 := congr_fun h 0
    norm_num [lamPos] at h0
  · intro h
    have h0 := congr_fun h 0
    norm_num [lamNeg] at h0
  · rw [isUnconstrainedKKT_iff, partialJacX_witnessStateMapFin2, partialJacU_witnessStateMapFin2,
      partialGradX_witnessObjFin2, partialGradU_witnessObjFin2, coordJacobian_witnessMeshFin2]
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num [witnessStateMapFin2, witnessMeshFin2, p, u]
    · ext i; fin_cases i <;>
        norm_num [lamPos, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.single_apply]
    · ext i; fin_cases i <;>
        norm_num [lamPos, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.single_apply]
  · rw [isUnconstrainedKKT_iff, partialJacX_witnessStateMapFin2, partialGradX_witnessObjFin2]
    intro h
    have h0 := congr_fun h.2.1 0
    norm_num [lamNeg, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.single_apply] at h0

/-- Positive and negative non-tautology witnesses for `IsExtendedKKT` on `Fin 2` and `Fin 1`
with nonzero multipliers `lamPos`, `lamNeg`, `nuPos`, `nuNeg` and nontrivial `M`, `E`. -/
theorem exists_isExtendedKKT_witness_fin2 :
    ∃ (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (G : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (E : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 1 → ℝ))
      (M : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (p u lamPos lamNeg : Fin 2 → ℝ)
      (nuPos nuNeg : Fin 1 → ℝ),
      M p ≠ p ∧
      AdjointSensitivity.coordJacobian M p ≠ 0 ∧
      (∃ u' m', E u' m' ≠ 0) ∧
      lamPos ≠ 0 ∧
      lamNeg ≠ 0 ∧
      nuPos ≠ 0 ∧
      nuNeg ≠ 0 ∧
      IsExtendedKKT F G E M p u lamPos nuPos ∧
      ¬ IsExtendedKKT F G E M p u lamNeg nuNeg := by
  let p : Fin 2 → ℝ := Pi.single 0 1
  let u : Fin 2 → ℝ := Pi.single 0 4
  let lamPos : Fin 2 → ℝ := Pi.single 0 4
  let lamNeg : Fin 2 → ℝ := Pi.single 0 2
  let nu : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨witnessObjFin2, witnessStateMapFin2, witnessEqFin2, witnessMeshFin2, p, u,
    lamPos, lamNeg, nu, nu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    norm_num [witnessMeshFin2, p] at h0
  · rw [coordJacobian_witnessMeshFin2]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num at h00
  · refine ⟨Pi.single 0 1, 0, fun h ↦ ?_⟩
    have h0 := congr_fun h 0
    norm_num [witnessEqFin2] at h0
  · intro h
    have h0 := congr_fun h 0
    norm_num [lamPos] at h0
  · intro h
    have h0 := congr_fun h 0
    norm_num [lamNeg] at h0
  · intro h
    have h0 := congr_fun h 0
    norm_num [nu] at h0
  · intro h
    have h0 := congr_fun h 0
    norm_num [nu] at h0
  · rw [isExtendedKKT_iff, partialJacX_witnessStateMapFin2, partialJacU_witnessStateMapFin2,
      partialGradX_witnessObjFin2, partialGradU_witnessObjFin2, coordJacobian_witnessMeshFin2,
      partialJacX_witnessEqFin2, partialJacU_witnessEqFin2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num [witnessStateMapFin2, witnessMeshFin2, p, u]
    · ext i
      fin_cases i <;>
        norm_num [lamPos, nu, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply]
    · ext i; fin_cases i; norm_num [witnessEqFin2, witnessMeshFin2, p, u]
    · ext i
      fin_cases i <;>
        norm_num [lamPos, nu, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply]
  · rw [isExtendedKKT_iff, partialJacX_witnessStateMapFin2, partialGradX_witnessObjFin2,
      partialJacX_witnessEqFin2]
    intro h
    have h0 := congr_fun h.2.1 0
    norm_num [lamNeg, nu, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply] at h0

/-- Non-vacuity witness for `ConstrainedPiggybackState`, `discreteSmoothingOp`,
`paramSmoothingMatrix`, and `hybridLaplaceBeltrami` on `Fin 2` and `Fin 1` with nontrivial
state components and nonzero diagonal and off-diagonal matrix entries. -/
theorem exists_hybridLaplaceBeltrami_witness_fin2 :
    ∃ (s : ConstrainedPiggybackState (Fin 2) (Fin 1) (Fin 1))
      (M : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (ε₁ ε₂ ε₃ : ℝ)
      (lapBeltrami : Matrix (Fin 2) (Fin 2) ℝ)
      (p : Fin 2 → ℝ),
      s.u ≠ 0 ∧ s.lamF ≠ 0 ∧ s.lamE ≠ 0 ∧ s.lamC ≠ 0 ∧
      discreteSmoothingOp ε₁ ε₂ lapBeltrami 0 0 ≠ 0 ∧
      discreteSmoothingOp ε₁ ε₂ lapBeltrami 0 1 ≠ 0 ∧
      paramSmoothingMatrix M ε₁ ε₂ lapBeltrami p 0 0 ≠ 0 ∧
      paramSmoothingMatrix M ε₁ ε₂ lapBeltrami p 0 1 ≠ 0 ∧
      hybridLaplaceBeltrami M ε₁ ε₂ ε₃ lapBeltrami p 0 0 ≠ 0 ∧
      hybridLaplaceBeltrami M ε₁ ε₂ ε₃ lapBeltrami p 0 1 ≠ 0 := by
  let s : ConstrainedPiggybackState (Fin 2) (Fin 1) (Fin 1) :=
    { u := ![1, 2]
      lamF := ![3, 4]
      lamE := fun _ ↦ ![5, 6]
      lamC := fun _ ↦ ![7, 8] }
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
  refine ⟨s, witnessMeshFin2, 3, 1, 5, L, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congr_fun h 0; norm_num [s] at h0
  · intro h; have h0 := congr_fun h 0; norm_num [s] at h0
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; norm_num [s] at h0
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; norm_num [s] at h0
  · norm_num [discreteSmoothingOp_apply, L]
  · norm_num [discreteSmoothingOp_apply, L]
  · rw [paramSmoothingMatrix_apply, coordJacobian_witnessMeshFin2]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply,
      discreteSmoothingOp_apply, L]
  · rw [paramSmoothingMatrix_apply, coordJacobian_witnessMeshFin2]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply,
      discreteSmoothingOp_apply, L]
  · rw [hybridLaplaceBeltrami_apply, coordJacobian_witnessMeshFin2]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply,
      discreteSmoothingOp_apply, L]
  · rw [hybridLaplaceBeltrami_apply, coordJacobian_witnessMeshFin2]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply,
      discreteSmoothingOp_apply, L]

end Witnesses

end PaperLib.ShapeOptimization
