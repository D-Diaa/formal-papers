/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.LagrangeNewton.KKTEnvelope
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Linear-Equality Constrained Convex Optimization, Linearity CQ, and Sensitivity

First-order Karush–Kuhn–Tucker (KKT) theory, unconditional multiplier existence under Linearity
Constraint Qualification (LCQ), subgradient envelope sensitivity, symmetric-interval constraint
monotonicity, scalar shadow-price derivatives, and `EuclideanSpace ℝ (Fin 3)` examples for
linear-equality constrained convex programs on real inner product spaces.

All proofs use only standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.linearEqFeasibleSet`: linear-equality feasible set
  `{x : V | ∀ k : κ, inner ℝ (c k) x = b k}`.
* `PaperLib.Optimization.linearEqOptimalValue`: parametric optimal value
  `sInf (f '' linearEqFeasibleSet c b)`.
* `PaperLib.Optimization.linearEqLagrangian`: Lagrangian functional
  `f x + ∑ k : κ, ζ k * (inner ℝ (c k) x - b k)` for finitely many linear equality constraints.
* `PaperLib.Optimization.IsLinearEqKKTPoint`: first-order KKT optimality predicate
  `x ∈ linearEqFeasibleSet c b ∧ g x + ∑ k : κ, ζ k • c k = 0`.
* `PaperLib.Optimization.linearEqConstraintMap`: continuous linear constraint operator
  `V →L[ℝ] EuclideanSpace ℝ κ` sending `x` to `(inner ℝ (c k) x)_k`.

## Main results

* `PaperLib.Optimization.linearEqFeasibleSet_def`,
  `PaperLib.Optimization.mem_linearEqFeasibleSet_iff`,
  `PaperLib.Optimization.linearEqFeasibleSet_of_isEmpty`,
  `PaperLib.Optimization.convex_linearEqFeasibleSet`,
  `PaperLib.Optimization.isClosed_linearEqFeasibleSet`:
  basic characterization, convexity, and closedness of `linearEqFeasibleSet`.
* `PaperLib.Optimization.linearEqOptimalValue_def`,
  `PaperLib.Optimization.linearEqOptimalValue_le_of_mem`,
  `PaperLib.Optimization.linearEqOptimalValue_eq_of_isMinOn`:
  basic optimal-value bounds and attainment identities.
* `PaperLib.Optimization.linearEqLagrangian_def`,
  `PaperLib.Optimization.linearEqLagrangian_apply`,
  `PaperLib.Optimization.linearEqLagrangian_zero_dual`,
  `PaperLib.Optimization.isLinearEqKKTPoint_def`,
  `PaperLib.Optimization.isLinearEqKKTPoint_iff`,
  `PaperLib.Optimization.IsLinearEqKKTPoint.mem_linearEqFeasibleSet`,
  `PaperLib.Optimization.IsLinearEqKKTPoint.feasible`,
  `PaperLib.Optimization.IsLinearEqKKTPoint.stationarity`,
  `PaperLib.Optimization.linearEqLagrangian_eq_of_isLinearEqKKTPoint`:
  basic Lagrangian and KKT API lemmas.
* `PaperLib.Optimization.linearEqConstraintMap_def`,
  `PaperLib.Optimization.linearEqConstraintMap_apply`,
  `PaperLib.Optimization.eqFeasibleSet_linearEqConstraintMap`,
  `PaperLib.Optimization.eqLagrangian_linearEqConstraintMap`,
  `PaperLib.Optimization.eqOptimalValue_linearEqConstraintMap`,
  `PaperLib.Optimization.isLinearEqKKTPoint_iff_isEqKKTPoint`,
  `PaperLib.Optimization.isMinOn_linearEqFeasibleSet_of_isLinearEqKKTPoint`,
  `PaperLib.Optimization.linearEqOptimalValue_eq_of_isLinearEqKKTPoint`:
  continuous linear operator bridge to
  `PaperLib.Optimization.NonlinearProgramming.LagrangeNewton.KKTEnvelope` and KKT sufficiency.
* `PaperLib.Optimization.exists_sum_smul_eq_of_forall_inner_eq_zero`,
  `PaperLib.Optimization.isMinOn_linearEqFeasibleSet_iff_exists_isLinearEqKKTPoint`,
  `PaperLib.Optimization.isMinOn_scalarLinearEq_iff_exists_multiplier`,
  `PaperLib.Optimization.IsLinearEqKKTPoint.unique_of_linearIndependent`,
  `PaperLib.Optimization.scalarLinearEq_multiplier_eq`:
  unconditional KKT multiplier existence under Linearity Constraint Qualification (without linear
  independence), scalar (`κ = Unit`) specialization, multiplier uniqueness under linear
  independence, and closed-form scalar multiplier formula.
* `PaperLib.Optimization.linearEqOptimalValue_subgradient_bound`,
  `PaperLib.Optimization.symmBox_subset_of_le`,
  `PaperLib.Optimization.symmBoxOptimalValue_antitone`,
  `PaperLib.Optimization.hasDerivAt_scalarLinearEqOptimalValue`:
  supporting-hyperplane subgradient inequality, symmetric linear-functional interval
  constraint-tightening monotonicity, and scalar shadow-price envelope derivative.

This module also includes unnamed `EuclideanSpace ℝ (Fin 3)` examples illustrating a full-rank
two-constraint witness with exact shadow-price derivatives and a rank-deficient
collinear-constraint witness with non-unique KKT multipliers.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Linear-equality constrained programs, KKT system, and `KKTEnvelope` bridge -/

section FeasibleAndOptimalValue

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Type*}

/-- Feasible set `{x : V | ∀ k : κ, inner ℝ (c k) x = b k}` of a linear-equality constrained
program with constraint vectors `c : κ → V` and right-hand sides `b : κ → ℝ`. -/
@[expose]
def linearEqFeasibleSet (c : κ → V) (b : κ → ℝ) : Set V :=
  {x : V | ∀ k : κ, inner ℝ (c k) x = b k}

/-- Definitional formula for `PaperLib.Optimization.linearEqFeasibleSet`. -/
theorem linearEqFeasibleSet_def (c : κ → V) (b : κ → ℝ) :
    linearEqFeasibleSet c b = {x : V | ∀ k : κ, inner ℝ (c k) x = b k} := rfl

/-- Membership characterization for `PaperLib.Optimization.linearEqFeasibleSet`. -/
@[grind =]
theorem mem_linearEqFeasibleSet_iff {c : κ → V} {b : κ → ℝ} {x : V} :
    x ∈ linearEqFeasibleSet c b ↔ ∀ k : κ, inner ℝ (c k) x = b k := Iff.rfl

/-- When the constraint index type `κ` is empty, `linearEqFeasibleSet c b` is `Set.univ`. -/
@[simp, grind =]
theorem linearEqFeasibleSet_of_isEmpty [IsEmpty κ] (c : κ → V) (b : κ → ℝ) :
    linearEqFeasibleSet c b = Set.univ := by
  ext x
  simp [mem_linearEqFeasibleSet_iff]

/-- The feasible set `linearEqFeasibleSet c b` is convex. -/
theorem convex_linearEqFeasibleSet (c : κ → V) (b : κ → ℝ) :
    Convex ℝ (linearEqFeasibleSet c b) := by
  intro x hx y hy u v _ _ huv
  rw [mem_linearEqFeasibleSet_iff] at hx hy ⊢
  intro k
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx k, hy k]
  linear_combination b k * huv

/-- The feasible set `linearEqFeasibleSet c b` is closed in `V`. -/
theorem isClosed_linearEqFeasibleSet (c : κ → V) (b : κ → ℝ) :
    IsClosed (linearEqFeasibleSet c b) := by
  rw [linearEqFeasibleSet_def, Set.ofPred_forall]
  exact isClosed_iInter fun k ↦ isClosed_eq (innerSL ℝ (c k)).continuous continuous_const

/-- Parametric optimal value `sInf (f '' linearEqFeasibleSet c b)` of minimizing `f` subject to
`∀ k : κ, inner ℝ (c k) x = b k`. -/
@[expose]
def linearEqOptimalValue (f : V → ℝ) (c : κ → V) (b : κ → ℝ) : ℝ :=
  sInf (f '' linearEqFeasibleSet c b)

/-- Definitional formula for `PaperLib.Optimization.linearEqOptimalValue`. -/
theorem linearEqOptimalValue_def (f : V → ℝ) (c : κ → V) (b : κ → ℝ) :
    linearEqOptimalValue f c b = sInf (f '' linearEqFeasibleSet c b) := rfl

/-- Upper bound `linearEqOptimalValue f c b ≤ f x` for any feasible `x` when the feasible
objective image is bounded below. -/
theorem linearEqOptimalValue_le_of_mem {f : V → ℝ} {c : κ → V} {b : κ → ℝ}
    (hbdd : BddBelow (f '' linearEqFeasibleSet c b)) {x : V}
    (hx : x ∈ linearEqFeasibleSet c b) :
    linearEqOptimalValue f c b ≤ f x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- At any constrained minimizer `x ∈ linearEqFeasibleSet c b`,
`linearEqOptimalValue f c b = f x`. -/
theorem linearEqOptimalValue_eq_of_isMinOn {f : V → ℝ} {c : κ → V} {b : κ → ℝ} {x : V}
    (hx : x ∈ linearEqFeasibleSet c b) (hmin : IsMinOn f (linearEqFeasibleSet c b) x) :
    linearEqOptimalValue f c b = f x := by
  refine IsLeast.csInf_eq ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

end FeasibleAndOptimalValue

section LagrangianAndBridge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Type*} [Fintype κ]

/-- Lagrangian functional `f x + ∑ k : κ, ζ k * (inner ℝ (c k) x - b k)` for a linear-equality
constrained minimization problem. -/
@[expose]
def linearEqLagrangian (f : V → ℝ) (c : κ → V) (b : κ → ℝ) (x : V) (ζ : κ → ℝ) : ℝ :=
  f x + ∑ k : κ, ζ k * (inner ℝ (c k) x - b k)

/-- Definitional formula for `PaperLib.Optimization.linearEqLagrangian`. -/
theorem linearEqLagrangian_def (f : V → ℝ) (c : κ → V) (b : κ → ℝ) :
    linearEqLagrangian f c b =
      fun x ζ ↦ f x + ∑ k : κ, ζ k * (inner ℝ (c k) x - b k) := rfl

/-- Evaluation formula for `PaperLib.Optimization.linearEqLagrangian`. -/
@[grind =]
theorem linearEqLagrangian_apply (f : V → ℝ) (c : κ → V) (b : κ → ℝ)
    (x : V) (ζ : κ → ℝ) :
    linearEqLagrangian f c b x ζ = f x + ∑ k : κ, ζ k * (inner ℝ (c k) x - b k) := rfl

/-- At zero multiplier `ζ = 0`, `linearEqLagrangian` reduces to `f x`. -/
theorem linearEqLagrangian_zero_dual (f : V → ℝ) (c : κ → V) (b : κ → ℝ) (x : V) :
    linearEqLagrangian f c b x 0 = f x := by
  simp [linearEqLagrangian_apply]

/-- First-order Karush–Kuhn–Tucker optimality system for
`min {f x | ∀ k, inner ℝ (c k) x = b k}` with gradient field `g`: primal feasibility
`x ∈ linearEqFeasibleSet c b` and stationarity `g x + ∑ k : κ, ζ k • c k = 0`. -/
@[expose]
def IsLinearEqKKTPoint (g : V → V) (c : κ → V) (b : κ → ℝ) (x : V) (ζ : κ → ℝ) : Prop :=
  x ∈ linearEqFeasibleSet c b ∧ g x + ∑ k : κ, ζ k • c k = 0

/-- Definitional formula for `PaperLib.Optimization.IsLinearEqKKTPoint`. -/
theorem isLinearEqKKTPoint_def (g : V → V) (c : κ → V) (b : κ → ℝ)
    (x : V) (ζ : κ → ℝ) :
    IsLinearEqKKTPoint g c b x ζ =
      (x ∈ linearEqFeasibleSet c b ∧ g x + ∑ k : κ, ζ k • c k = 0) := rfl

/-- Characterization of `PaperLib.Optimization.IsLinearEqKKTPoint`. -/
@[grind =]
theorem isLinearEqKKTPoint_iff {g : V → V} {c : κ → V} {b : κ → ℝ}
    {x : V} {ζ : κ → ℝ} :
    IsLinearEqKKTPoint g c b x ζ ↔
      x ∈ linearEqFeasibleSet c b ∧ g x + ∑ k : κ, ζ k • c k = 0 := Iff.rfl

/-- Primal feasibility `x ∈ linearEqFeasibleSet c b` at a linear-equality KKT point. -/
theorem IsLinearEqKKTPoint.mem_linearEqFeasibleSet {g : V → V} {c : κ → V} {b : κ → ℝ}
    {x : V} {ζ : κ → ℝ} (h : IsLinearEqKKTPoint g c b x ζ) :
    x ∈ linearEqFeasibleSet c b := h.1

/-- Constraint satisfaction `inner ℝ (c k) x = b k` at a linear-equality KKT point. -/
theorem IsLinearEqKKTPoint.feasible {g : V → V} {c : κ → V} {b : κ → ℝ}
    {x : V} {ζ : κ → ℝ} (h : IsLinearEqKKTPoint g c b x ζ) (k : κ) :
    inner ℝ (c k) x = b k := h.1 k

/-- Gradient stationarity `g x + ∑ k : κ, ζ k • c k = 0` at a linear-equality KKT point. -/
theorem IsLinearEqKKTPoint.stationarity {g : V → V} {c : κ → V} {b : κ → ℝ}
    {x : V} {ζ : κ → ℝ} (h : IsLinearEqKKTPoint g c b x ζ) :
    g x + ∑ k : κ, ζ k • c k = 0 := h.2

/-- At any KKT pair `(x, ζ)`, `linearEqLagrangian f c b x ζ = f x`. -/
theorem linearEqLagrangian_eq_of_isLinearEqKKTPoint {f : V → ℝ} {g : V → V} {c : κ → V}
    {b : κ → ℝ} {x : V} {ζ : κ → ℝ} (h : IsLinearEqKKTPoint g c b x ζ) :
    linearEqLagrangian f c b x ζ = f x := by
  simp [linearEqLagrangian_apply, h.feasible]

/-- Continuous linear constraint operator `x ↦ (inner ℝ (c k) x)_k` from `V` into
`EuclideanSpace ℝ κ`. -/
@[expose]
def linearEqConstraintMap (c : κ → V) : V →L[ℝ] EuclideanSpace ℝ κ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k ↦ innerSL ℝ (c k))

omit [Fintype κ] in
/-- Definitional formula for `PaperLib.Optimization.linearEqConstraintMap`. -/
theorem linearEqConstraintMap_def (c : κ → V) :
    linearEqConstraintMap c =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ innerSL ℝ (c k)) := rfl

omit [Fintype κ] in
/-- Coordinate evaluation of `PaperLib.Optimization.linearEqConstraintMap`. -/
@[simp, grind =]
theorem linearEqConstraintMap_apply (c : κ → V) (x : V) (k : κ) :
    linearEqConstraintMap c x k = inner ℝ (c k) x := rfl

/-- Identification of `Optimization.eqFeasibleSet (linearEqConstraintMap c) (WithLp.toLp 2 b)`
with `PaperLib.Optimization.linearEqFeasibleSet c b`. -/
theorem eqFeasibleSet_linearEqConstraintMap (c : κ → V) (b : κ → ℝ) :
    eqFeasibleSet (linearEqConstraintMap c) (WithLp.toLp 2 b) =
      linearEqFeasibleSet c b := by
  ext x
  rw [mem_eqFeasibleSet_iff, mem_linearEqFeasibleSet_iff, PiLp.ext_iff]
  rfl

/-- Identification of `Optimization.eqLagrangian` along `linearEqConstraintMap c` with
`PaperLib.Optimization.linearEqLagrangian` under `lam = WithLp.toLp 2 (-ζ)`. -/
theorem eqLagrangian_linearEqConstraintMap (f : V → ℝ) (c : κ → V) (b : κ → ℝ)
    (x : V) (ζ : κ → ℝ) :
    eqLagrangian f (linearEqConstraintMap c) (WithLp.toLp 2 b) x (WithLp.toLp 2 (-ζ)) =
      linearEqLagrangian f c b x ζ := by
  rw [eqLagrangian_def, linearEqLagrangian_apply, PiLp.inner_apply]
  have hsum : ∑ k : κ, inner ℝ ((WithLp.toLp 2 (-ζ)) k)
      ((linearEqConstraintMap c x - WithLp.toLp 2 b) k) =
      -∑ k : κ, ζ k * (inner ℝ (c k) x - b k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  linarith

/-- Identification of `Optimization.eqOptimalValue (linearEqConstraintMap c) (WithLp.toLp 2 b)`
with `PaperLib.Optimization.linearEqOptimalValue f c b`. -/
theorem eqOptimalValue_linearEqConstraintMap (f : V → ℝ) (c : κ → V) (b : κ → ℝ) :
    eqOptimalValue f (linearEqConstraintMap c) (WithLp.toLp 2 b) =
      linearEqOptimalValue f c b := by
  rw [eqOptimalValue_def, linearEqOptimalValue_def, eqFeasibleSet_linearEqConstraintMap]

/-- Bridge equivalence linking `PaperLib.Optimization.IsLinearEqKKTPoint` to
`Optimization.IsEqKKTPoint` from `KKTEnvelope`: `(x, ζ)` is a linear-equality KKT pair for
`(g, c, b)` if and only if `(x, WithLp.toLp 2 (-ζ))` is an equality KKT pair for
`(g, linearEqConstraintMap c, WithLp.toLp 2 b)`. -/
theorem isLinearEqKKTPoint_iff_isEqKKTPoint (g : V → V) (c : κ → V) (b : κ → ℝ)
    (x : V) (ζ : κ → ℝ) :
    IsLinearEqKKTPoint g c b x ζ ↔
      IsEqKKTPoint g (linearEqConstraintMap c) (WithLp.toLp 2 b) x (WithLp.toLp 2 (-ζ)) := by
  rw [isLinearEqKKTPoint_iff, isEqKKTPoint_iff, ← eqFeasibleSet_linearEqConstraintMap,
    mem_eqFeasibleSet_iff, and_comm]
  refine and_congr_left fun _ ↦ ?_
  have hinner : ∀ v : V,
      inner ℝ (g x) v - inner ℝ (WithLp.toLp 2 (-ζ)) (linearEqConstraintMap c v) =
        inner ℝ (g x + ∑ k : κ, ζ k • c k) v := fun v ↦ by
    rw [inner_add_left, sum_inner, PiLp.inner_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [real_inner_smul_left, mul_comm]
  simp_rw [hinner]
  refine ⟨fun h v ↦ by rw [h, inner_zero_left],
    fun h ↦ ext_inner_right ℝ fun v ↦ by rw [h v, inner_zero_left]⟩

/-- Sufficiency of the linear-equality KKT conditions for convex Fréchet-differentiable
minimization, obtained via `Optimization.isMinOn_eqFeasibleSet_of_isEqKKTPoint`. -/
theorem isMinOn_linearEqFeasibleSet_of_isLinearEqKKTPoint {f : V → ℝ} {g : V → V}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    {c : κ → V} {b : κ → ℝ} {x : V} {ζ : κ → ℝ}
    (hkkt : IsLinearEqKKTPoint g c b x ζ) :
    x ∈ linearEqFeasibleSet c b ∧ IsMinOn f (linearEqFeasibleSet c b) x := by
  have h := isMinOn_eqFeasibleSet_of_isEqKKTPoint hf hg
    ((isLinearEqKKTPoint_iff_isEqKKTPoint g c b x ζ).1 hkkt)
  rwa [eqFeasibleSet_linearEqConstraintMap] at h

/-- At any KKT pair `(x, ζ)` of a convex Fréchet-differentiable objective,
`linearEqOptimalValue f c b = f x`. -/
theorem linearEqOptimalValue_eq_of_isLinearEqKKTPoint {f : V → ℝ} {g : V → V}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    {c : κ → V} {b : κ → ℝ} {x : V} {ζ : κ → ℝ}
    (hkkt : IsLinearEqKKTPoint g c b x ζ) :
    linearEqOptimalValue f c b = f x := by
  rw [← eqOptimalValue_linearEqConstraintMap]
  exact eqOptimalValue_eq_of_isEqKKTPoint hf hg
    ((isLinearEqKKTPoint_iff_isEqKKTPoint g c b x ζ).1 hkkt)

end LagrangianAndBridge

/-! ### 2. Unconditional KKT multiplier existence under Linearity Constraint Qualification -/

section ExistenceAndUniqueness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Type*} [Fintype κ]

/-- **Linearity Constraint Qualification (algebraic form)**: in a finite-dimensional real inner
product space `V`, for any finite family `c : κ → V` (not assumed linearly independent), if `u`
is orthogonal to `{v | ∀ k : κ, inner ℝ (c k) v = 0}`, then
`∃ ζ : κ → ℝ, u + ∑ k : κ, ζ k • c k = 0`. -/
theorem exists_sum_smul_eq_of_forall_inner_eq_zero [FiniteDimensional ℝ V]
    (c : κ → V) (u : V)
    (hu : ∀ v : V, (∀ k : κ, inner ℝ (c k) v = 0) → inner ℝ u v = 0) :
    ∃ ζ : κ → ℝ, u + ∑ k : κ, ζ k • c k = 0 := by
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range c)
  let v : V := u - W.starProjection u
  have hv_orth : ∀ w ∈ W, inner ℝ v w = 0 := fun w hw ↦ W.starProjection_inner_eq_zero u w hw
  have hv_ker : ∀ k : κ, inner ℝ (c k) v = 0 := fun k ↦ by
    rw [real_inner_comm]
    exact hv_orth (c k) (Submodule.subset_span ⟨k, rfl⟩)
  have huv : inner ℝ u v = 0 := hu v hv_ker
  have hpv : inner ℝ (W.starProjection u) v = 0 := by
    rw [real_inner_comm]
    exact hv_orth (W.starProjection u) (W.starProjection_apply_mem u)
  have hvv : inner ℝ v v = 0 := by
    dsimp only [v]
    rw [inner_sub_left, huv, hpv, sub_zero]
  have hv0 : v = 0 := inner_self_eq_zero.1 hvv
  have hu_eq : u = W.starProjection u := sub_eq_zero.1 hv0
  have huW : u ∈ W := hu_eq ▸ W.starProjection_apply_mem u
  obtain ⟨ζ, hζ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (W.neg_mem huW)
  exact ⟨ζ, by rw [hζ, add_neg_cancel]⟩

/-- **Unconditional KKT theorem under Linearity Constraint Qualification**: in a
finite-dimensional real inner product space `V`, for any convex Fréchet-differentiable objective
`f` with gradient `g` and any finite family of linear equality constraints `inner ℝ (c k) x = b k`
(without any linear independence assumption on `c`), `x` is a constrained minimizer if and only
if there exist multipliers `ζ : κ → ℝ` satisfying `IsLinearEqKKTPoint g c b x ζ`. -/
theorem isMinOn_linearEqFeasibleSet_iff_exists_isLinearEqKKTPoint [FiniteDimensional ℝ V]
    {f : V → ℝ} {g : V → V}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    (c : κ → V) (b : κ → ℝ) (x : V) :
    (x ∈ linearEqFeasibleSet c b ∧ IsMinOn f (linearEqFeasibleSet c b) x) ↔
      ∃ ζ : κ → ℝ, IsLinearEqKKTPoint g c b x ζ := by
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_,
    fun ⟨_, hkkt⟩ ↦ isMinOn_linearEqFeasibleSet_of_isLinearEqKKTPoint hf hg hkkt⟩
  have horth : ∀ v : V, (∀ k : κ, inner ℝ (c k) v = 0) → inner ℝ (g x) v = 0 := by
    intro v hv
    have hloc : IsLocalMin (fun t : ℝ ↦ f (x + t • v)) 0 :=
      Eventually.of_forall fun t ↦ by
        have ht : x + t • v ∈ linearEqFeasibleSet c b := by
          rw [mem_linearEqFeasibleSet_iff]
          intro k
          rw [inner_add_right, real_inner_smul_right, mem_linearEqFeasibleSet_iff.1 hx k, hv k,
            mul_zero, add_zero]
        simpa using hmin ht
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfx : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hg x
    have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (inner ℝ (g x) v) 0 := by
      simpa only [Function.comp_def, innerSL_apply_apply] using hfx.comp_hasDerivAt 0 hpath
    exact hloc.hasDerivAt_eq_zero hderiv
  obtain ⟨ζ, hζ⟩ := exists_sum_smul_eq_of_forall_inner_eq_zero c (g x) horth
  exact ⟨ζ, hx, hζ⟩

/-- **Scalar linear-equality KKT specialization (`κ = Unit`)**: for a single linear equality
constraint `inner ℝ c x = b` in a finite-dimensional real inner product space, `x` minimizes a
convex Fréchet-differentiable objective `f` (with gradient `g`) over `{y | inner ℝ c y = b}` if
and only if `inner ℝ c x = b` and there exists a scalar multiplier `ζ : ℝ` with
`g x + ζ • c = 0`. -/
theorem isMinOn_scalarLinearEq_iff_exists_multiplier [FiniteDimensional ℝ V]
    {f : V → ℝ} {g : V → V}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    (c : V) (b : ℝ) (x : V) :
    (inner ℝ c x = b ∧ IsMinOn f {y | inner ℝ c y = b} x) ↔
      inner ℝ c x = b ∧ ∃ ζ : ℝ, g x + ζ • c = 0 := by
  have hset : {y : V | inner ℝ c y = b} =
      linearEqFeasibleSet (fun _ : Unit ↦ c) (fun _ : Unit ↦ b) := by
    ext y
    simp [mem_linearEqFeasibleSet_iff]
  rw [hset]
  have hfeas : inner ℝ c x = b ↔
      x ∈ linearEqFeasibleSet (fun _ : Unit ↦ c) (fun _ : Unit ↦ b) := by
    simp [mem_linearEqFeasibleSet_iff]
  rw [hfeas, isMinOn_linearEqFeasibleSet_iff_exists_isLinearEqKKTPoint hf hg]
  refine ⟨fun ⟨ζ, hx, hstat⟩ ↦ ⟨hx, ζ (), by simpa using hstat⟩,
    fun ⟨hx, ζ, hstat⟩ ↦ ⟨fun _ ↦ ζ, hx, by simpa using hstat⟩⟩

/-- **Multiplier uniqueness under linear independence**: if `LinearIndependent ℝ c`, then the
Lagrange multiplier vector `ζ : κ → ℝ` at any KKT point `x` is uniquely determined. -/
theorem IsLinearEqKKTPoint.unique_of_linearIndependent {g : V → V} {c : κ → V}
    (hc : LinearIndependent ℝ c) {b : κ → ℝ} {x : V} {ζ₁ ζ₂ : κ → ℝ}
    (h₁ : IsLinearEqKKTPoint g c b x ζ₁) (h₂ : IsLinearEqKKTPoint g c b x ζ₂) :
    ζ₁ = ζ₂ := by
  have hsum : ∑ k : κ, (ζ₁ k - ζ₂ k) • c k = 0 := by
    have hdiff := congr_arg₂ (· - ·) h₁.stationarity h₂.stationarity
    simp only [sub_smul, Finset.sum_sub_distrib, sub_self] at hdiff ⊢
    abel_nf at hdiff ⊢
    exact hdiff
  ext k
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hc (fun j ↦ ζ₁ j - ζ₂ j) hsum k)

/-- **Closed-form scalar multiplier formula**: for a single nonzero constraint vector `c ≠ 0`,
the stationarity equation `g x + ζ • c = 0` uniquely determines
`ζ = -inner ℝ (g x) c / ‖c‖ ^ 2`. -/
theorem scalarLinearEq_multiplier_eq {g : V → V} {c : V} (hc : c ≠ 0) {x : V} {ζ : ℝ}
    (h : g x + ζ • c = 0) :
    ζ = -inner ℝ (g x) c / ‖c‖ ^ 2 := by
  have hinner : inner ℝ (g x + ζ • c) c = 0 := by
    rw [h, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  have hnorm_sq : ‖c‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 hc)).ne'
  exact eq_div_of_mul_eq hnorm_sq (by linarith)

end ExistenceAndUniqueness

/-! ### 3. Sensitivity analysis, subgradient envelope, and constraint-tightening monotonicity -/

section Sensitivity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Supporting-hyperplane subgradient bound for `linearEqOptimalValue`**: for any convex
Fréchet-differentiable objective `f` (with gradient `g`) and any two KKT pairs `(x₁, ζ₁)` at
right-hand side `b₁` and `(x₂, ζ₂)` at `b₂`,
`linearEqOptimalValue f c b₂ - linearEqOptimalValue f c b₁ ≥ -∑ k : κ, ζ₁ k * (b₂ k - b₁ k)`. -/
theorem linearEqOptimalValue_subgradient_bound {κ : Type*} [Fintype κ]
    {f : V → ℝ} {g : V → V}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x : V, HasFDerivAt f (innerSL ℝ (g x)) x)
    {c : κ → V} {b₁ b₂ : κ → ℝ} {x₁ x₂ : V} {ζ₁ ζ₂ : κ → ℝ}
    (hkkt₁ : IsLinearEqKKTPoint g c b₁ x₁ ζ₁)
    (hkkt₂ : IsLinearEqKKTPoint g c b₂ x₂ ζ₂) :
    linearEqOptimalValue f c b₂ - linearEqOptimalValue f c b₁ ≥
      -∑ k : κ, ζ₁ k * (b₂ k - b₁ k) := by
  have hnonneg := eqOptimalValue_sub_sub_inner_nonneg hf hg
    ((isLinearEqKKTPoint_iff_isEqKKTPoint g c b₁ x₁ ζ₁).1 hkkt₁)
    ((isLinearEqKKTPoint_iff_isEqKKTPoint g c b₂ x₂ ζ₂).1 hkkt₂)
  rw [eqOptimalValue_linearEqConstraintMap, eqOptimalValue_linearEqConstraintMap,
    PiLp.inner_apply] at hnonneg
  have hsum : ∑ k : κ, inner ℝ ((WithLp.toLp 2 (-ζ₁)) k)
      ((WithLp.toLp 2 b₂ - WithLp.toLp 2 b₁) k) =
      -∑ k : κ, ζ₁ k * (b₂ k - b₁ k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  linarith

/-- Nestedness of symmetric linear-functional constraint sets: if `r₁ ≤ r₂`, then
`{x : V | |inner ℝ c x| ≤ r₁} ⊆ {x : V | |inner ℝ c x| ≤ r₂}`. -/
theorem symmBox_subset_of_le (c : V) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    {x : V | |inner ℝ c x| ≤ r₁} ⊆ {x : V | |inner ℝ c x| ≤ r₂} :=
  fun _ hx ↦ le_trans hx hr

/-- **Constraint-tightening monotonicity for symmetric linear-functional intervals**: if `0 ≤ r₁`
and `r₁ ≤ r₂`, and the relaxed objective image `f '' {x : V | |inner ℝ c x| ≤ r₂}` is bounded
below, then
`sInf (f '' {x : V | |inner ℝ c x| ≤ r₂}) ≤ sInf (f '' {x : V | |inner ℝ c x| ≤ r₁})`. -/
theorem symmBoxOptimalValue_antitone (f : V → ℝ) (c : V) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hbdd : BddBelow (f '' {x : V | |inner ℝ c x| ≤ r₂})) :
    sInf (f '' {x : V | |inner ℝ c x| ≤ r₂}) ≤
      sInf (f '' {x : V | |inner ℝ c x| ≤ r₁}) := by
  have hsub : {x : V | |inner ℝ c x| ≤ r₁} ⊆ {x : V | |inner ℝ c x| ≤ r₂} :=
    symmBox_subset_of_le c hr
  have hne : (f '' {x : V | |inner ℝ c x| ≤ r₁}).Nonempty :=
    ⟨f 0, ⟨0, by simp [hr₁], rfl⟩⟩
  exact csInf_le_csInf hbdd hne (Set.image_mono hsub)

/-- **Envelope shadow-price derivative for scalar linear-equality constraints**: when `f` is
`m`-strongly convex (`0 < m`), `M`-smooth (`TauCeti.HasLipschitzGrad M f g`), `c ≠ 0`, and
`IsLinearEqKKTPoint g (fun _ : Unit ↦ c) (fun _ ↦ b) x (fun _ ↦ ζ)`, the parametric optimal
value `b' ↦ linearEqOptimalValue f (fun _ : Unit ↦ c) (fun _ ↦ b')` is differentiable at `b`
with derivative `-ζ`. -/
theorem hasDerivAt_scalarLinearEqOptimalValue [CompleteSpace V]
    {m M : ℝ} {f : V → ℝ} {g : V → V}
    (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad M f g)
    {c : V} (hc : c ≠ 0) {b : ℝ} {x : V} {ζ : ℝ}
    (hkkt : IsLinearEqKKTPoint g (fun _ : Unit ↦ c) (fun _ ↦ b) x (fun _ ↦ ζ)) :
    HasDerivAt (fun b' : ℝ ↦ linearEqOptimalValue f (fun _ : Unit ↦ c) (fun _ ↦ b')) (-ζ) b := by
  let cUnit : Unit → V := fun _ ↦ c
  let L : V →L[ℝ] EuclideanSpace ℝ Unit := linearEqConstraintMap cUnit
  have hsurj : Function.Surjective L := fun y ↦ by
    refine ⟨(y () / ‖c‖ ^ 2) • c, ?_⟩
    ext u
    cases u
    have hnorm : ‖c‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 hc)).ne'
    simp [L, cUnit, div_mul_cancel₀ _ hnorm]
  have hfderiv := hasFDerivAt_eqOptimalValue hm hconv hsmooth hsurj
    ((isLinearEqKKTPoint_iff_isEqKKTPoint g cUnit (fun _ ↦ b) x (fun _ ↦ ζ)).1 hkkt)
  let φ : ℝ →L[ℝ] EuclideanSpace ℝ Unit :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Unit ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ)
  have hcomp : (fun b' : ℝ ↦ linearEqOptimalValue f cUnit (fun _ ↦ b')) =
      eqOptimalValue f L ∘ φ := by
    ext b'
    simpa [L, φ] using (eqOptimalValue_linearEqConstraintMap f cUnit (fun _ ↦ b')).symm
  rw [hcomp]
  have hchain := hfderiv.comp_hasDerivAt b φ.hasFDerivAt.hasDerivAt
  have hval : (innerSL ℝ (WithLp.toLp 2 (-(fun _ : Unit ↦ ζ)))) (φ 1) = -ζ := by
    rw [innerSL_apply_apply, PiLp.inner_apply]
    simp [φ]
  rwa [hval] at hchain

end Sensitivity

/-! ### 4. Nontrivial examples on `EuclideanSpace ℝ (Fin 3)` -/

section Examples

private lemma strongConvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    StrongConvexOn Set.univ 1 (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex]
  have hzero : (fun x : E ↦ ‖x‖ ^ 2 / 2 - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    ring
  rw [hzero]
  exact convexOn_const 0 convex_univ

/- Positive witness on `EuclideanSpace ℝ (Fin 3)` with `Fin 2` linearly independent
constraints: for `f x = ‖x‖ ^ 2 / 2`, coordinate constraints `x 0 = 2` and `x 1 = -3`, optimal
point `x* = (2, -3, 0)`, and multipliers `ζ* = (-2, 3)`, `c` is linearly independent, `(x*, ζ*)`
is the unique KKT pair, `x*` attains the global constrained minimum `13 / 2`, and the optimal
value has exact Fréchet shadow-price gradient `-ζ*` and coordinate shadow-price derivative
`-ζ* 0 = 2`. -/
example :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let c : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
    let b : Fin 2 → ℝ := ![2, -3]
    let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -3, 0]
    let ζStar : Fin 2 → ℝ := ![-2, 3]
    LinearIndependent ℝ c ∧
      IsLinearEqKKTPoint id c b xStar ζStar ∧
      (∃! ζ : Fin 2 → ℝ, IsLinearEqKKTPoint id c b xStar ζ) ∧
      (xStar ∈ linearEqFeasibleSet c b ∧ IsMinOn f (linearEqFeasibleSet c b) xStar) ∧
      linearEqOptimalValue f c b = 13 / 2 ∧
      HasFDerivAt
        (fun B : EuclideanSpace ℝ (Fin 2) ↦ linearEqOptimalValue f c (WithLp.ofLp B))
        (innerSL ℝ (WithLp.toLp 2 (-ζStar))) (WithLp.toLp 2 b) ∧
      HasDerivAt (fun t : ℝ ↦ linearEqOptimalValue f c ![t, -3]) (-ζStar 0) 2 := by
  intro f c b xStar ζStar
  have hsmooth : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hconv : StrongConvexOn Set.univ 1 f := strongConvexOn_half_norm_sq
  have hf : ConvexOn ℝ Set.univ f := UniformConvexOn.convexOn hconv (fun _ ↦ by positivity)
  have hinner0 : ∀ x : EuclideanSpace ℝ (Fin 3), inner ℝ (c 0) x = x 0 := fun x ↦ by
    simp [c, PiLp.inner_apply, Fin.sum_univ_three]
  have hinner1 : ∀ x : EuclideanSpace ℝ (Fin 3), inner ℝ (c 1) x = x 1 := fun x ↦ by
    simp [c, PiLp.inner_apply, Fin.sum_univ_three]
  have hlin : LinearIndependent ℝ c := by
    rw [Fintype.linearIndependent_iff]
    intro a ha k
    have h0 : a 0 = 0 := by
      have hv := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ha
      simpa [Fin.sum_univ_two, c] using hv
    have h1 : a 1 = 0 := by
      have hv := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ha
      simpa [Fin.sum_univ_two, c] using hv
    fin_cases k <;> assumption
  have hkkt : IsLinearEqKKTPoint id c b xStar ζStar := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · simp [hinner0, xStar, b]
      · simp [hinner1, xStar, b]
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_two, xStar, ζStar, c]
  have huniq : ∃! ζ : Fin 2 → ℝ, IsLinearEqKKTPoint id c b xStar ζ :=
    ⟨ζStar, hkkt, fun _ h ↦ h.unique_of_linearIndependent hlin hkkt⟩
  have hmin : xStar ∈ linearEqFeasibleSet c b ∧ IsMinOn f (linearEqFeasibleSet c b) xStar :=
    isMinOn_linearEqFeasibleSet_of_isLinearEqKKTPoint hf hsmooth.hasFDerivAt hkkt
  have hval : linearEqOptimalValue f c b = 13 / 2 := by
    rw [linearEqOptimalValue_eq_of_isLinearEqKKTPoint hf hsmooth.hasFDerivAt hkkt]
    simp only [f, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [xStar]
  have hsurj : Function.Surjective (linearEqConstraintMap c) := fun y ↦ by
    refine ⟨WithLp.toLp 2 ![y 0, y 1, 0], ?_⟩
    ext k
    fin_cases k
    · simp [hinner0]
    · simp [hinner1]
  have hfderiv_eq := hasFDerivAt_eqOptimalValue zero_lt_one hconv hsmooth hsurj
    ((isLinearEqKKTPoint_iff_isEqKKTPoint id c b xStar ζStar).1 hkkt)
  have hfn_eq : (fun B : EuclideanSpace ℝ (Fin 2) ↦ linearEqOptimalValue f c (WithLp.ofLp B)) =
      eqOptimalValue f (linearEqConstraintMap c) := by
    ext B
    exact (eqOptimalValue_linearEqConstraintMap f c (WithLp.ofLp B)).symm
  have hfderiv : HasFDerivAt
      (fun B : EuclideanSpace ℝ (Fin 2) ↦ linearEqOptimalValue f c (WithLp.ofLp B))
      (innerSL ℝ (WithLp.toLp 2 (-ζStar))) (WithLp.toLp 2 b) := by
    rwa [hfn_eq]
  let ψ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ, 0])
  let path : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, -3] + ψ t
  have hpath_eq : path = fun t : ℝ ↦ WithLp.toLp 2 (V := Fin 2 → ℝ) ![t, -3] := by
    ext t k
    fin_cases k <;> simp [path, ψ]
  have hpath_deriv :
      HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (V := Fin 2 → ℝ) ![t, -3]) (ψ 1) 2 := by
    rw [← hpath_eq]
    exact (ψ.hasFDerivAt (x := 2)).hasDerivAt.const_add (WithLp.toLp 2 ![0, -3])
  have hcomp_deriv := hfderiv.comp_hasDerivAt 2 hpath_deriv
  have hinner_val : (innerSL ℝ (WithLp.toLp 2 (-ζStar))) (ψ 1) = -ζStar 0 := by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [ψ, ζStar]
  have hderiv : HasDerivAt (fun t : ℝ ↦ linearEqOptimalValue f c ![t, -3]) (-ζStar 0) 2 := by
    have hcomp_eq : (fun t : ℝ ↦ linearEqOptimalValue f c ![t, -3]) =
        (fun B : EuclideanSpace ℝ (Fin 2) ↦ linearEqOptimalValue f c (WithLp.ofLp B)) ∘
          (fun t : ℝ ↦ WithLp.toLp 2 (V := Fin 2 → ℝ) ![t, -3]) := rfl
    rw [hcomp_eq]
    rwa [hinner_val] at hcomp_deriv
  exact ⟨hlin, hkkt, huniq, hmin, hval, hfderiv, hderiv⟩

/- Rank-deficient witness on `EuclideanSpace ℝ (Fin 3)` with `Fin 2` collinear constraints:
for `f x = ‖x‖ ^ 2 / 2` and collinear constraints `c 0 = (1, 1, 0)`, `c 1 = 2 • c 0 = (2, 2, 0)`
with right-hand side `b = (2, 4)`, `LinearIndependent ℝ c` fails, yet KKT multipliers exist at
the constrained minimizer `x* = (1, 1, 0)` and are non-unique (`ζ₁ = (-1, 0)` and `ζ₂ = (-3, 1)`
both satisfy `IsLinearEqKKTPoint`). -/
example :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let c₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![c₀, (2 : ℝ) • c₀]
    let b : Fin 2 → ℝ := ![2, 4]
    let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let ζ₁ : Fin 2 → ℝ := ![-1, 0]
    let ζ₂ : Fin 2 → ℝ := ![-3, 1]
    c 1 = (2 : ℝ) • c 0 ∧
      ¬ LinearIndependent ℝ c ∧
      (xStar ∈ linearEqFeasibleSet c b ∧ IsMinOn f (linearEqFeasibleSet c b) xStar) ∧
      IsLinearEqKKTPoint id c b xStar ζ₁ ∧
      IsLinearEqKKTPoint id c b xStar ζ₂ ∧
      ζ₁ ≠ ζ₂ := by
  intro f c₀ c b xStar ζ₁ ζ₂
  have hsmooth : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hconv : StrongConvexOn Set.univ 1 f := strongConvexOn_half_norm_sq
  have hf : ConvexOn ℝ Set.univ f := UniformConvexOn.convexOn hconv (fun _ ↦ by positivity)
  have hcol : c 1 = (2 : ℝ) • c 0 := rfl
  have hnotlin : ¬ LinearIndependent ℝ c := by
    intro hlin
    have hsum : ∑ k : Fin 2, (![2, -1] : Fin 2 → ℝ) k • c k = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcol]
      module
    have h0 := Fintype.linearIndependent_iff.1 hlin ![2, -1] hsum 0
    norm_num at h0
  have hfeas : xStar ∈ linearEqFeasibleSet c b := by
    intro k
    fin_cases k
    · simp only [c, Matrix.cons_val_zero, c₀, xStar, b, PiLp.inner_apply, Fin.sum_univ_three,
        Fin.isValue]
      norm_num
    · simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, c₀, xStar, b, PiLp.inner_apply,
        Fin.sum_univ_three, Fin.isValue]
      norm_num
  have hkkt₁ : IsLinearEqKKTPoint id c b xStar ζ₁ := by
    refine ⟨hfeas, ?_⟩
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, xStar, ζ₁, c, c₀]
  have hkkt₂ : IsLinearEqKKTPoint id c b xStar ζ₂ := by
    refine ⟨hfeas, ?_⟩
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, xStar, ζ₂, c, c₀]
    · norm_num
    · norm_num
  have hmin : xStar ∈ linearEqFeasibleSet c b ∧ IsMinOn f (linearEqFeasibleSet c b) xStar :=
    isMinOn_linearEqFeasibleSet_of_isLinearEqKKTPoint hf hsmooth.hasFDerivAt hkkt₁
  have hne : ζ₁ ≠ ζ₂ := by
    intro heq
    have h0 : ζ₁ 0 = ζ₂ 0 := congr_fun heq 0
    norm_num [ζ₁, ζ₂] at h0
  exact ⟨hcol, hnotlin, hmin, hkkt₁, hkkt₂, hne⟩

end Examples

end PaperLib.Optimization

end
