/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Abel

/-!
# Discrete-Time Flow Balance Trajectories and Conservation Laws

Domain-agnostic algebraic and order-theoretic foundations for discrete-time flow balance systems on
indexed vertices and flow activities, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Nodal outflow and inflow operators (`PaperLib.Optimization.nodeOutflow`,
   `PaperLib.Optimization.nodeInflow`)**: aggregation of outgoing and incoming incidence-weighted
   flows across a finite activity index set `E`, together with pointwise evaluation, nonnegativity,
   zero-flow vanishing, and additivity.
2. **Discrete-time flow balance trajectories (`PaperLib.Optimization.IsFlowBalanceTrajectory`,
   `PaperLib.Optimization.flowBalanceTrajectory`)**: one-step difference recursion
   `w v (t + 1) = w v t - nodeOutflow outInc x v t + nodeInflow inInc x v t` from an initial time
   `τ`, closed-form cumulative representation over `Finset.Ico τ t`, forward uniqueness for `τ ≤ t`,
   and pointwise nonnegativity under outflow dominance.
3. **Global mass balance and conservation laws**: global nodal balance identity across finite vertex
   sets `V`, conservation under balanced nodal outflow/inflow totals, and conservation over any ring
   under column-sum incidence balance `∀ e, ∑ v, outInc v e = ∑ v, inInc v e`.

## Main definitions

* `PaperLib.Optimization.nodeOutflow`, `PaperLib.Optimization.nodeInflow`: incidence-weighted nodal
  outflow and inflow operators.
* `PaperLib.Optimization.IsFlowBalanceTrajectory`: predicate characterizing discrete-time flow
  balance trajectories initialized at time `τ`.
* `PaperLib.Optimization.flowBalanceTrajectory`: canonical closed-form flow balance trajectory over
  `Finset.Ico τ t`.

## Main results

* `PaperLib.Optimization.nodeOutflow_apply`, `PaperLib.Optimization.nodeInflow_apply`,
  `PaperLib.Optimization.nodeOutflow_nonneg`, `PaperLib.Optimization.nodeInflow_nonneg`,
  `PaperLib.Optimization.nodeOutflow_zero`, `PaperLib.Optimization.nodeInflow_zero`,
  `PaperLib.Optimization.nodeOutflow_add`, `PaperLib.Optimization.nodeInflow_add`: algebraic and
  order properties of nodal flow operators.
* `PaperLib.Optimization.isFlowBalanceTrajectory_iff`,
  `PaperLib.Optimization.isFlowBalanceTrajectory_flowBalanceTrajectory`: characterization of
  flow balance trajectories and admissibility of the canonical construction.
* `PaperLib.Optimization.IsFlowBalanceTrajectory.eq_add_sum_Ico`,
  `PaperLib.Optimization.IsFlowBalanceTrajectory.eq_of_ge`,
  `PaperLib.Optimization.IsFlowBalanceTrajectory.eq_flowBalanceTrajectory`: cumulative
  representation and forward uniqueness for `τ ≤ t`.
* `PaperLib.Optimization.IsFlowBalanceTrajectory.nonneg`,
  `PaperLib.Optimization.IsFlowBalanceTrajectory.nonneg_of_mul_nonneg`: nonnegativity under
  outflow dominance and nonnegative incoming terms.
* `PaperLib.Optimization.IsFlowBalanceTrajectory.sum_eq_sum_init_add_sum_Ico`,
  `PaperLib.Optimization.IsFlowBalanceTrajectory.sum_eq_sum_init_of_sum_eq`,
  `PaperLib.Optimization.sum_nodeOutflow_eq_sum_nodeInflow`,
  `PaperLib.Optimization.IsFlowBalanceTrajectory.sum_eq_sum_init`: global balance identities and
  mass conservation laws.

## References

* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Algorithms and
  Combinatorics **21**, Springer, Berlin, 2012, `doi:10.1007/3-540-29297-7`.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Algorithms and
  Combinatorics **24**, Springer-Verlag, Berlin, 2003.

## Tags

discrete-time flow, flow balance, conservation law, network incidence, trajectory
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Nodal Outflow and Inflow Operators -/

section NodalOperators

variable {V E R : Type*} [Fintype E]

section Monoid

variable [AddCommMonoid R] [Mul R]

/-- Outgoing flow aggregated at vertex `v` and time `t` with incidence weights `outInc` and
activity vector `x`. -/
@[expose]
def nodeOutflow (outInc : V → E → R) (x : E → ℕ → R) (v : V) (t : ℕ) : R :=
  ∑ e, outInc v e * x e t

/-- Pointwise evaluation of `PaperLib.Optimization.nodeOutflow`. -/
@[simp, grind =]
theorem nodeOutflow_apply (outInc : V → E → R) (x : E → ℕ → R) (v : V) (t : ℕ) :
    nodeOutflow outInc x v t = ∑ e, outInc v e * x e t :=
  rfl

/-- Incoming flow aggregated at vertex `v` and time `t` with incidence weights `inInc` and
activity vector `x`. -/
@[expose]
def nodeInflow (inInc : V → E → R) (x : E → ℕ → R) (v : V) (t : ℕ) : R :=
  ∑ e, inInc v e * x e t

/-- Pointwise evaluation of `PaperLib.Optimization.nodeInflow`. -/
@[simp, grind =]
theorem nodeInflow_apply (inInc : V → E → R) (x : E → ℕ → R) (v : V) (t : ℕ) :
    nodeInflow inInc x v t = ∑ e, inInc v e * x e t :=
  rfl

/-- Nonnegativity of `nodeOutflow` from pointwise nonnegativity of its summands. -/
theorem nodeOutflow_nonneg [Preorder R] [IsOrderedAddMonoid R]
    {outInc : V → E → R} {x : E → ℕ → R} {v : V} {t : ℕ}
    (h : ∀ e, 0 ≤ outInc v e * x e t) :
    0 ≤ nodeOutflow outInc x v t :=
  Finset.sum_nonneg fun e _ ↦ h e

/-- Nonnegativity of `nodeInflow` from pointwise nonnegativity of its summands. -/
theorem nodeInflow_nonneg [Preorder R] [IsOrderedAddMonoid R]
    {inInc : V → E → R} {x : E → ℕ → R} {v : V} {t : ℕ}
    (h : ∀ e, 0 ≤ inInc v e * x e t) :
    0 ≤ nodeInflow inInc x v t :=
  Finset.sum_nonneg fun e _ ↦ h e

end Monoid

section NonUnitalNonAssocSemiring

variable [NonUnitalNonAssocSemiring R]

/-- Zero activity vector induces zero nodal outflow. -/
theorem nodeOutflow_zero (outInc : V → E → R) (v : V) (t : ℕ) :
    nodeOutflow outInc (0 : E → ℕ → R) v t = 0 := by
  simp only [nodeOutflow_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Zero activity vector induces zero nodal inflow. -/
theorem nodeInflow_zero (inInc : V → E → R) (v : V) (t : ℕ) :
    nodeInflow inInc (0 : E → ℕ → R) v t = 0 := by
  simp only [nodeInflow_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Additivity of `nodeOutflow` in the flow profile `x`. -/
theorem nodeOutflow_add (outInc : V → E → R) (x y : E → ℕ → R) (v : V) (t : ℕ) :
    nodeOutflow outInc (x + y) v t = nodeOutflow outInc x v t + nodeOutflow outInc y v t := by
  simp only [nodeOutflow_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Additivity of `nodeInflow` in the flow profile `x`. -/
theorem nodeInflow_add (inInc : V → E → R) (x y : E → ℕ → R) (v : V) (t : ℕ) :
    nodeInflow inInc (x + y) v t = nodeInflow inInc x v t + nodeInflow inInc y v t := by
  simp only [nodeInflow_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

end NonUnitalNonAssocSemiring

end NodalOperators

/-! ### 2. Discrete-Time Flow Balance Trajectories -/

section FlowBalanceTrajectories

variable {V E R : Type*} [Fintype E] [AddCommGroup R] [Mul R]

/-- Predicate expressing that `w` satisfies the discrete-time flow balance recursion from initial
state `init` at start time `τ`. -/
@[expose]
def IsFlowBalanceTrajectory (outInc inInc : V → E → R) (x : E → ℕ → R) (init : V → R)
    (w : V → ℕ → R) (τ : ℕ) : Prop :=
  (∀ v, w v τ = init v) ∧
    ∀ v t, τ ≤ t → w v (t + 1) = w v t - nodeOutflow outInc x v t + nodeInflow inInc x v t

/-- Equivalence unfolding `PaperLib.Optimization.IsFlowBalanceTrajectory` into its initial and
step conditions. -/
theorem isFlowBalanceTrajectory_iff (outInc inInc : V → E → R) (x : E → ℕ → R)
    (init : V → R) (w : V → ℕ → R) (τ : ℕ) :
    IsFlowBalanceTrajectory outInc inInc x init w τ ↔
      (∀ v, w v τ = init v) ∧
        ∀ v t, τ ≤ t →
          w v (t + 1) = w v t - nodeOutflow outInc x v t + nodeInflow inInc x v t :=
  Iff.rfl

/-- Initial-value projection of a discrete-time flow balance trajectory at `t = τ`. -/
theorem IsFlowBalanceTrajectory.init {outInc inInc : V → E → R} {x : E → ℕ → R}
    {init : V → R} {w : V → ℕ → R} {τ : ℕ}
    (hw : IsFlowBalanceTrajectory outInc inInc x init w τ) (v : V) :
    w v τ = init v :=
  hw.1 v

/-- One-step recursion projection of a discrete-time flow balance trajectory for `τ ≤ t`. -/
theorem IsFlowBalanceTrajectory.step {outInc inInc : V → E → R} {x : E → ℕ → R}
    {init : V → R} {w : V → ℕ → R} {τ : ℕ}
    (hw : IsFlowBalanceTrajectory outInc inInc x init w τ) (v : V) {t : ℕ} (ht : τ ≤ t) :
    w v (t + 1) = w v t - nodeOutflow outInc x v t + nodeInflow inInc x v t :=
  hw.2 v t ht

/-- Canonical discrete-time flow balance trajectory initialized with `init` at time `τ`, obtained
by accumulating net nodal inflows over `Finset.Ico τ t`. -/
@[expose]
def flowBalanceTrajectory (outInc inInc : V → E → R) (x : E → ℕ → R) (init : V → R) (τ : ℕ)
    (v : V) (t : ℕ) : R :=
  init v + ∑ s ∈ Finset.Ico τ t, (nodeInflow inInc x v s - nodeOutflow outInc x v s)

/-- On times `t ≤ τ`, the canonical flow balance trajectory equals the initial value `init v`. -/
theorem flowBalanceTrajectory_of_le (outInc inInc : V → E → R) (x : E → ℕ → R)
    (init : V → R) {τ t : ℕ} (ht : t ≤ τ) (v : V) :
    flowBalanceTrajectory outInc inInc x init τ v t = init v := by
  simp only [flowBalanceTrajectory, Finset.Ico_eq_empty_of_le ht, Finset.sum_empty, add_zero]

/-- At the start time `τ`, the canonical flow balance trajectory equals `init v`. -/
@[simp]
theorem flowBalanceTrajectory_self (outInc inInc : V → E → R) (x : E → ℕ → R)
    (init : V → R) (τ : ℕ) (v : V) :
    flowBalanceTrajectory outInc inInc x init τ v τ = init v :=
  flowBalanceTrajectory_of_le outInc inInc x init le_rfl v

/-- One-step evolution identity for `flowBalanceTrajectory` at any time `t ≥ τ`. -/
theorem flowBalanceTrajectory_succ (outInc inInc : V → E → R) (x : E → ℕ → R)
    (init : V → R) {τ t : ℕ} (ht : τ ≤ t) (v : V) :
    flowBalanceTrajectory outInc inInc x init τ v (t + 1) =
      flowBalanceTrajectory outInc inInc x init τ v t -
        nodeOutflow outInc x v t + nodeInflow inInc x v t := by
  simp only [flowBalanceTrajectory, Finset.sum_Ico_succ_top ht]
  abel

/-- The canonical construction `flowBalanceTrajectory` is a valid discrete-time flow balance
trajectory starting at time `τ`. -/
theorem isFlowBalanceTrajectory_flowBalanceTrajectory (outInc inInc : V → E → R)
    (x : E → ℕ → R) (init : V → R) (τ : ℕ) :
    IsFlowBalanceTrajectory outInc inInc x init
      (flowBalanceTrajectory outInc inInc x init τ) τ :=
  ⟨fun v ↦ flowBalanceTrajectory_self outInc inInc x init τ v,
   fun v _ ht ↦ flowBalanceTrajectory_succ outInc inInc x init ht v⟩

/-- Every flow balance trajectory agrees with `flowBalanceTrajectory` for all `t ≥ τ`. -/
theorem IsFlowBalanceTrajectory.eq_flowBalanceTrajectory {outInc inInc : V → E → R}
    {x : E → ℕ → R} {init : V → R} {w : V → ℕ → R} {τ : ℕ}
    (hw : IsFlowBalanceTrajectory outInc inInc x init w τ) (v : V) {t : ℕ} (ht : τ ≤ t) :
    w v t = flowBalanceTrajectory outInc inInc x init τ v t := by
  induction t, ht using Nat.le_induction with
  | base => exact (hw.init v).trans (flowBalanceTrajectory_self outInc inInc x init τ v).symm
  | succ k hk ih =>
    rw [hw.step v hk, ih, flowBalanceTrajectory_succ outInc inInc x init hk v]

/-- Explicit cumulative sum representation of any flow balance trajectory for `τ ≤ t`. -/
theorem IsFlowBalanceTrajectory.eq_add_sum_Ico {outInc inInc : V → E → R}
    {x : E → ℕ → R} {init : V → R} {w : V → ℕ → R} {τ : ℕ}
    (hw : IsFlowBalanceTrajectory outInc inInc x init w τ) (v : V) {t : ℕ} (ht : τ ≤ t) :
    w v t = init v + ∑ s ∈ Finset.Ico τ t, (nodeInflow inInc x v s - nodeOutflow outInc x v s) :=
  hw.eq_flowBalanceTrajectory v ht

/-- Forward uniqueness for `τ ≤ t`: any two discrete-time flow balance trajectories sharing the
same incidence, flow profile, initial state, and start time coincide for all `t ≥ τ`. -/
theorem IsFlowBalanceTrajectory.eq_of_ge {outInc inInc : V → E → R}
    {x : E → ℕ → R} {init : V → R} {w₁ w₂ : V → ℕ → R} {τ : ℕ}
    (hw₁ : IsFlowBalanceTrajectory outInc inInc x init w₁ τ)
    (hw₂ : IsFlowBalanceTrajectory outInc inInc x init w₂ τ)
    (v : V) {t : ℕ} (ht : τ ≤ t) :
    w₁ v t = w₂ v t := by
  rw [hw₁.eq_add_sum_Ico v ht, hw₂.eq_add_sum_Ico v ht]

/-- Pointwise nonnegativity of a flow balance trajectory at vertex `v` for all `t ≥ τ`, given
nonnegative initial state, outflow dominance `nodeOutflow outInc x v s ≤ w v s`, and nonnegative
nodal inflows for `s ≥ τ`. -/
theorem IsFlowBalanceTrajectory.nonneg [PartialOrder R] [IsOrderedAddMonoid R]
    {outInc inInc : V → E → R} {x : E → ℕ → R} {init : V → R} {w : V → ℕ → R} {τ : ℕ}
    (hw : IsFlowBalanceTrajectory outInc inInc x init w τ) {v : V}
    (hinit : 0 ≤ init v)
    (hout : ∀ s, τ ≤ s → nodeOutflow outInc x v s ≤ w v s)
    (hin : ∀ s, τ ≤ s → 0 ≤ nodeInflow inInc x v s)
    {t : ℕ} (ht : τ ≤ t) :
    0 ≤ w v t := by
  induction t, ht using Nat.le_induction with
  | base => rwa [hw.init v]
  | succ k hk _ =>
    rw [hw.step v hk]
    exact add_nonneg (sub_nonneg.mpr (hout k hk)) (hin k hk)

/-- Pointwise nonnegativity of a flow balance trajectory from nonnegative incoming terms
`0 ≤ inInc v e * x e s` via `PaperLib.Optimization.nodeInflow_nonneg`. -/
theorem IsFlowBalanceTrajectory.nonneg_of_mul_nonneg [PartialOrder R] [IsOrderedAddMonoid R]
    {outInc inInc : V → E → R} {x : E → ℕ → R} {init : V → R} {w : V → ℕ → R} {τ : ℕ}
    (hw : IsFlowBalanceTrajectory outInc inInc x init w τ) {v : V}
    (hinit : 0 ≤ init v)
    (hout : ∀ s, τ ≤ s → nodeOutflow outInc x v s ≤ w v s)
    (hmul : ∀ e s, τ ≤ s → 0 ≤ inInc v e * x e s)
    {t : ℕ} (ht : τ ≤ t) :
    0 ≤ w v t :=
  hw.nonneg hinit hout (fun s hs ↦ nodeInflow_nonneg fun e ↦ hmul e s hs) ht

end FlowBalanceTrajectories

/-! ### 3. Global Mass Balance and Conservation Laws -/

section GroupBalance

variable {V E R : Type*} [Fintype V] [Fintype E] [AddCommGroup R] [Mul R]

/-- Global discrete-time balance identity over a finite vertex index set `V`: the total vertex
state at time `t ≥ τ` equals the initial total plus the cumulative difference between total nodal
inflow and total nodal outflow over `[τ, t)`. -/
theorem IsFlowBalanceTrajectory.sum_eq_sum_init_add_sum_Ico
    {outInc inInc : V → E → R} {x : E → ℕ → R} {init : V → R} {w : V → ℕ → R} {τ : ℕ}
    (hw : IsFlowBalanceTrajectory outInc inInc x init w τ) {t : ℕ} (ht : τ ≤ t) :
    ∑ v : V, w v t =
      (∑ v : V, init v) +
        ∑ s ∈ Finset.Ico τ t,
          ((∑ v : V, nodeInflow inInc x v s) - ∑ v : V, nodeOutflow outInc x v s) := by
  calc
    ∑ v : V, w v t
        = ∑ v : V, (init v +
            ∑ s ∈ Finset.Ico τ t, (nodeInflow inInc x v s - nodeOutflow outInc x v s)) :=
          Finset.sum_congr rfl fun v _ ↦ hw.eq_add_sum_Ico v ht
    _ = (∑ v : V, init v) +
          ∑ v : V, ∑ s ∈ Finset.Ico τ t, (nodeInflow inInc x v s - nodeOutflow outInc x v s) :=
          Finset.sum_add_distrib
    _ = (∑ v : V, init v) +
          ∑ s ∈ Finset.Ico τ t, ∑ v : V, (nodeInflow inInc x v s - nodeOutflow outInc x v s) := by
          rw [Finset.sum_comm]
    _ = (∑ v : V, init v) +
          ∑ s ∈ Finset.Ico τ t,
            ((∑ v : V, nodeInflow inInc x v s) - ∑ v : V, nodeOutflow outInc x v s) := by
          congr 1
          exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_sub_distrib _ _

/-- Global mass conservation from balanced total nodal outflows and inflows at every time
`s ≥ τ`. -/
theorem IsFlowBalanceTrajectory.sum_eq_sum_init_of_sum_eq
    {outInc inInc : V → E → R} {x : E → ℕ → R} {init : V → R} {w : V → ℕ → R} {τ : ℕ}
    (hw : IsFlowBalanceTrajectory outInc inInc x init w τ)
    (hbal : ∀ s, τ ≤ s → ∑ v : V, nodeOutflow outInc x v s = ∑ v : V, nodeInflow inInc x v s)
    {t : ℕ} (ht : τ ≤ t) :
    ∑ v : V, w v t = ∑ v : V, init v := by
  rw [hw.sum_eq_sum_init_add_sum_Ico ht]
  have hzero :
      ∑ s ∈ Finset.Ico τ t,
        ((∑ v : V, nodeInflow inInc x v s) - ∑ v : V, nodeOutflow outInc x v s) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [hbal s (Finset.mem_Ico.mp hs).1, sub_self]
  rw [hzero, add_zero]

end GroupBalance

section IncidenceConservation

/-- Over any semiring, column-sum incidence balance `∀ e, ∑ v, outInc v e = ∑ v, inInc v e`
implies equality of global nodal outflow and global nodal inflow at every time `t`. -/
theorem sum_nodeOutflow_eq_sum_nodeInflow {V E R : Type*} [Fintype V] [Fintype E] [Semiring R]
    {outInc inInc : V → E → R} (x : E → ℕ → R)
    (hbal : ∀ e, ∑ v : V, outInc v e = ∑ v : V, inInc v e) (t : ℕ) :
    ∑ v : V, nodeOutflow outInc x v t = ∑ v : V, nodeInflow inInc x v t := by
  simp only [nodeOutflow_apply, nodeInflow_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hbal e]

/-- Global mass conservation over any ring: column-sum incidence balance guarantees conservation of
the total vertex state `∑ v, w v t = ∑ v, init v` for every discrete-time flow balance trajectory
and all `t ≥ τ`. -/
theorem IsFlowBalanceTrajectory.sum_eq_sum_init {V E R : Type*} [Fintype V] [Fintype E] [Ring R]
    {outInc inInc : V → E → R} {x : E → ℕ → R} {init : V → R} {w : V → ℕ → R} {τ : ℕ}
    (hw : IsFlowBalanceTrajectory outInc inInc x init w τ)
    (hbal : ∀ e, ∑ v : V, outInc v e = ∑ v : V, inInc v e) {t : ℕ} (ht : τ ≤ t) :
    ∑ v : V, w v t = ∑ v : V, init v :=
  hw.sum_eq_sum_init_of_sum_eq (fun s _ ↦ sum_nodeOutflow_eq_sum_nodeInflow x hbal s) ht

end IncidenceConservation

/-! ### Non-vacuity and sharpness checks -/

section Examples

-- Non-degenerate `Fin 3` directed cycle trajectory over `ℤ` starting at `τ = 1` with nontrivial
-- state redistribution (`(5, 3, 1) ↦ (4, 4, 1)`), nonnegativity, and mass conservation `9`.
example :
    let outInc : Fin 3 → Fin 3 → ℤ := fun v e ↦ if v = e then 1 else 0
    let inInc : Fin 3 → Fin 3 → ℤ :=
      fun v e ↦ if v = ⟨(e.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ then 1 else 0
    let x : Fin 3 → ℕ → ℤ :=
      fun e s ↦ if s = 1 then (if e = 0 then 2 else 1) else if s = 2 then 1 else 0
    let init : Fin 3 → ℤ := fun v ↦ match v with | 0 => 5 | 1 => 3 | 2 => 1
    let w := flowBalanceTrajectory outInc inInc x init 1
    IsFlowBalanceTrajectory outInc inInc x init w 1 ∧
      w 0 2 = 4 ∧ w 1 2 = 4 ∧ w 2 2 = 1 ∧
      (∀ v t, 1 ≤ t → 0 ≤ w v t) ∧
      (∀ t, 1 ≤ t → ∑ v : Fin 3, w v t = 9) := by
  intro outInc inInc x init w
  have hw : IsFlowBalanceTrajectory outInc inInc x init w 1 :=
    isFlowBalanceTrajectory_flowBalanceTrajectory outInc inInc x init 1
  have hbal : ∀ e : Fin 3, ∑ v : Fin 3, outInc v e = ∑ v : Fin 3, inInc v e := by
    decide
  have hx_ge3 : ∀ (e : Fin 3) (s : ℕ), x e (s + 3) = 0 := fun _ _ ↦ rfl
  have hmul : ∀ (v e : Fin 3) (s : ℕ), 1 ≤ s → 0 ≤ inInc v e * x e s := by
    intro v e s _
    rcases s with _ | _ | _ | s
    · revert v e; decide
    · revert v e; decide
    · revert v e; decide
    · rw [hx_ge3 e s, mul_zero]
  have hw2 : w 0 2 = 4 ∧ w 1 2 = 4 ∧ w 2 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [hw.eq_add_sum_Ico _ (by decide)]
      decide
  have hw2_ge : ∀ v : Fin 3, nodeOutflow outInc x v 2 ≤ w v 2 := by
    intro v
    rw [hw.eq_add_sum_Ico v (by decide)]
    revert v; decide
  have hw2_nonneg : ∀ v : Fin 3, 0 ≤ w v 2 := by
    intro v
    rw [hw.eq_add_sum_Ico v (by decide)]
    revert v; decide
  have hdiff_ge2 : ∀ (v : Fin 3) (s : ℕ), 2 ≤ s →
      nodeInflow inInc x v s - nodeOutflow outInc x v s = 0 := by
    intro v s hs
    rcases s with _ | _ | _ | s
    · omega
    · omega
    · revert v; decide
    · simp only [nodeInflow_apply, nodeOutflow_apply, hx_ge3, mul_zero,
        Finset.sum_const_zero, sub_self]
  have hout : ∀ (v : Fin 3) (s : ℕ), 1 ≤ s → nodeOutflow outInc x v s ≤ w v s := by
    intro v s hs
    rcases eq_or_lt_of_le hs with rfl | hgt
    · rw [hw.init v]
      revert v; decide
    · have hw_ge2 : w v s = w v 2 := by
        rw [hw.eq_add_sum_Ico v (by omega : 1 ≤ s), hw.eq_add_sum_Ico v (by omega : 1 ≤ 2)]
        have hsplit : Finset.Ico 1 s = Finset.Ico 1 2 ∪ Finset.Ico 2 s :=
          (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
        rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 2 s)]
        have hzero :
            ∑ r ∈ Finset.Ico 2 s, (nodeInflow inInc x v r - nodeOutflow outInc x v r) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ hdiff_ge2 v r (Finset.mem_Ico.mp hr).1
        rw [hzero, add_zero]
      rw [hw_ge2]
      rcases s with _ | _ | _ | s
      · omega
      · omega
      · exact hw2_ge v
      · have hout0 : nodeOutflow outInc x v (s + 3) = 0 := by
          simp only [nodeOutflow_apply, hx_ge3, mul_zero, Finset.sum_const_zero]
        rw [hout0]
        exact hw2_nonneg v
  refine ⟨hw, hw2.1, hw2.2.1, hw2.2.2, ?_, ?_⟩
  · intro v t ht
    exact hw.nonneg_of_mul_nonneg (by revert v; decide) (hout v) (hmul v) ht
  · intro t ht
    rw [hw.sum_eq_sum_init hbal ht]
    decide

-- Sharpness check: dropping outflow dominance `nodeOutflow ≤ w` can violate nonnegativity.
example :
    let outInc : Fin 3 → Fin 3 → ℤ := fun v e ↦ if v = e then 1 else 0
    let inInc : Fin 3 → Fin 3 → ℤ :=
      fun v e ↦ if v = ⟨(e.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ then 1 else 0
    let x : Fin 3 → ℕ → ℤ := fun e _ ↦ if e = 0 then 2 else 0
    let init : Fin 3 → ℤ := fun _ ↦ 1
    let w := flowBalanceTrajectory outInc inInc x init 0
    IsFlowBalanceTrajectory outInc inInc x init w 0 ∧
      0 ≤ init 0 ∧ (∀ e s, 0 ≤ s → 0 ≤ inInc 0 e * x e s) ∧ ¬ (0 ≤ w 0 1) := by
  intro outInc inInc x init w
  have hw : IsFlowBalanceTrajectory outInc inInc x init w 0 :=
    isFlowBalanceTrajectory_flowBalanceTrajectory outInc inInc x init 0
  refine ⟨hw, by decide, fun e s _ ↦ ?_, ?_⟩
  · revert e; decide
  · have hstep := hw.step 0 (le_refl 0)
    rw [hstep, hw.init 0]
    decide

end Examples

end PaperLib.Optimization
