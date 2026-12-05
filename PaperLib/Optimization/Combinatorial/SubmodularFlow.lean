/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Optimization.IntegerProgramming.ConsecutiveOnes
import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

/-!
# Submodular Flow Polyhedra and Edmonds–Giles Box-Integrality

This module develops the polyhedral theory of submodular flows on finite directed multigraphs
`D : DirectedMultigraph V A` (permitting parallel arcs and self-loops) and proves the
**Edmonds–Giles box-integrality theorem (1977)** unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Optimization.outCut`, `PaperLib.Optimization.inCut`, `PaperLib.Optimization.netCutFlow`,
  `PaperLib.Optimization.vertexNetOutflow`: outgoing/incoming cuts `δ⁺_D(U)`, `δ⁻_D(U)`, net cut
  flow `ρ_{D, y}(U)`, and vertex net outflow `∂_D(y)(v)`.
* `PaperLib.Optimization.submodularFlowPolyhedron`,
  `PaperLib.Optimization.boxSubmodularFlowPolyhedron`: `P(D, f)` and `P(D, f, ℓ, u)`.
* `PaperLib.Optimization.IsTightCut`, `PaperLib.Optimization.tightCuts`,
  `PaperLib.Optimization.activeLowerArcs`, `PaperLib.Optimization.activeUpperArcs`: active cut and
  box constraints.
* `PaperLib.Optimization.cutIncidenceMatrix`, `PaperLib.Optimization.boxCirculationPolytope`,
  `PaperLib.Optimization.basePolyhedronStarDigraph`, `PaperLib.Optimization.basePolyhedronCutFn`.

## Main results

* `PaperLib.Optimization.netCutFlow_eq_sum_vertexNetOutflow`,
  `PaperLib.Optimization.netCutFlow_union_add_inter`: vertex-sum, modularity, and linearity.
* `PaperLib.Optimization.isCompact_boxSubmodularFlowPolyhedron`,
  `PaperLib.Optimization.mem_extremePoints_boxSubmodularFlowPolyhedron_iff`,
  `PaperLib.Optimization.convexHull_extremePoints_boxSubmodularFlowPolyhedron`: compactness,
  extreme-point characterization, finiteness, Krein–Milman recovery, and LP attainment.
* `PaperLib.Optimization.IsTightCut.uncross`, `PaperLib.Optimization.isSublattice_tightCuts`,
  `PaperLib.Optimization.exists_maximal_chain_of_isSublattice`,
  `PaperLib.Optimization.sum_eq_zero_of_isSublattice_chain`: uncrossing and sublattice chains.
* `PaperLib.Optimization.isTotallyUnimodular_cutIncidenceMatrix_of_monotone`: total unimodularity
  of monotone-chain cut incidence matrices via consecutive-ones matrices.
* `PaperLib.Optimization.extremePoints_boxSubmodularFlowPolyhedron_subset_intPoints`,
  `PaperLib.Optimization.integerHull_boxSubmodularFlowPolyhedron_eq`,
  `PaperLib.Optimization.exists_mem_intPoints_isMaxOn_boxSubmodularFlowPolyhedron`,
  `PaperLib.Optimization.exists_mem_intPoints_isMinOn_boxSubmodularFlowPolyhedron`: Edmonds–Giles
  box-integrality, integer-hull exactness, and integral linear optimization.
* Circulations, base-polyhedron reduction, and parallel-arc/empty/non-submodular witnesses.

## References

* J. Edmonds and R. Giles, "A min-max relation for submodular functions on graphs",
  *Annals of Discrete Mathematics* **1** (1977), 185–204, `doi:10.1016/s0167-5060(08)70734-9`.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Algorithms and
  Combinatorics **24**, Springer-Verlag, Berlin, 2003.
* S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics
  **58**, Elsevier, Amsterdam, 2005, `doi:10.1016/s0167-5060(05)x8001-3`.
-/

public section

open scoped BigOperators _root_.Matrix

namespace PaperLib.Optimization

/-! ### 1. Directed multigraph cuts, net cut flow, and submodular flow polyhedra -/

section CutsAndFlow

variable {V A K : Type*}

/-- The outgoing cut `δ⁺_D(U) = {a ∈ A | D.src a ∈ U ∧ D.tgt a ∉ U}` of a vertex subset
`U : Finset V` in a directed multigraph `D`. -/
@[expose] def outCut [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A) (U : Finset V) :
    Finset A :=
  Finset.univ.filter fun a ↦ D.src a ∈ U ∧ D.tgt a ∉ U

/-- The incoming cut `δ⁻_D(U) = {a ∈ A | D.src a ∉ U ∧ D.tgt a ∈ U}` of a vertex subset
`U : Finset V` in a directed multigraph `D`. -/
@[expose] def inCut [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A) (U : Finset V) :
    Finset A :=
  Finset.univ.filter fun a ↦ D.src a ∉ U ∧ D.tgt a ∈ U

/-- Definitional expansion of `PaperLib.Optimization.outCut`. -/
theorem outCut_def [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A) (U : Finset V) :
    outCut D U = Finset.univ.filter fun a ↦ D.src a ∈ U ∧ D.tgt a ∉ U := rfl

/-- Definitional expansion of `PaperLib.Optimization.inCut`. -/
theorem inCut_def [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A) (U : Finset V) :
    inCut D U = Finset.univ.filter fun a ↦ D.src a ∉ U ∧ D.tgt a ∈ U := rfl

/-- Membership characterization for `PaperLib.Optimization.outCut`. -/
@[simp, grind =] theorem mem_outCut_iff [Fintype A] [DecidableEq V]
    {D : DirectedMultigraph V A} {U : Finset V} {a : A} :
    a ∈ outCut D U ↔ D.src a ∈ U ∧ D.tgt a ∉ U := by simp [outCut]

/-- Membership characterization for `PaperLib.Optimization.inCut`. -/
@[simp, grind =] theorem mem_inCut_iff [Fintype A] [DecidableEq V]
    {D : DirectedMultigraph V A} {U : Finset V} {a : A} :
    a ∈ inCut D U ↔ D.src a ∉ U ∧ D.tgt a ∈ U := by simp [inCut]

@[simp] theorem outCut_empty [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A) :
    outCut D ∅ = ∅ := by ext a; simp

@[simp] theorem inCut_empty [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A) :
    inCut D ∅ = ∅ := by ext a; simp

@[simp] theorem outCut_univ [Fintype V] [Fintype A] [DecidableEq V]
    (D : DirectedMultigraph V A) : outCut D Finset.univ = ∅ := by ext a; simp

@[simp] theorem inCut_univ [Fintype V] [Fintype A] [DecidableEq V]
    (D : DirectedMultigraph V A) : inCut D Finset.univ = ∅ := by ext a; simp

@[simp] theorem outCut_compl [Fintype V] [Fintype A] [DecidableEq V]
    (D : DirectedMultigraph V A) (U : Finset V) : outCut D Uᶜ = inCut D U := by ext a; simp

@[simp] theorem inCut_compl [Fintype V] [Fintype A] [DecidableEq V]
    (D : DirectedMultigraph V A) (U : Finset V) : inCut D Uᶜ = outCut D U := by ext a; simp

/-- The net cut flow `ρ_{D, y}(U) = ∑_{a ∈ δ⁺_D(U)} y a - ∑_{a ∈ δ⁻_D(U)} y a` across `U`. -/
@[expose] def netCutFlow [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y : A → K) (U : Finset V) : K :=
  (∑ a ∈ outCut D U, y a) - ∑ a ∈ inCut D U, y a

/-- Definitional expansion of `PaperLib.Optimization.netCutFlow`. -/
theorem netCutFlow_def [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y : A → K) (U : Finset V) :
    netCutFlow D y U = (∑ a ∈ outCut D U, y a) - ∑ a ∈ inCut D U, y a := rfl

/-- The vertex net outflow `∂_D(y)(v) = ∑_{src a = v} y a - ∑_{tgt a = v} y a` at vertex `v`. -/
@[expose] def vertexNetOutflow [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y : A → K) (v : V) : K :=
  (∑ a ∈ D.outEdges v, y a) - ∑ a ∈ D.inEdges v, y a

/-- Definitional expansion of `PaperLib.Optimization.vertexNetOutflow`. -/
theorem vertexNetOutflow_def [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y : A → K) (v : V) :
    vertexNetOutflow D y v = (∑ a ∈ D.outEdges v, y a) - ∑ a ∈ D.inEdges v, y a := rfl

/-- For every arc vector `y : A → K` and vertex subset `U : Finset V`, the net cut flow across `U`
equals the sum of vertex net outflows over `v ∈ U`. -/
theorem netCutFlow_eq_sum_vertexNetOutflow [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y : A → K) (U : Finset V) :
    netCutFlow D y U = ∑ v ∈ U, vertexNetOutflow D y v := by
  classical
  have h1 : (∑ v ∈ U, ∑ a ∈ D.outEdges v, y a) = ∑ a : A, if D.src a ∈ U then y a else 0 := by
    simp_rw [D.outEdges_def, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases hs : D.src a ∈ U <;> simp [hs, eq_comm]
  have h2 : (∑ v ∈ U, ∑ a ∈ D.inEdges v, y a) = ∑ a : A, if D.tgt a ∈ U then y a else 0 := by
    simp_rw [D.inEdges_def, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ht : D.tgt a ∈ U <;> simp [ht, eq_comm]
  have hcut : netCutFlow D y U =
      ∑ a : A, ((if D.src a ∈ U then y a else 0) - if D.tgt a ∈ U then y a else 0) := by
    rw [netCutFlow_def, outCut_def, inCut_def, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by
      by_cases hs : D.src a ∈ U <;> by_cases ht : D.tgt a ∈ U <;> simp [hs, ht]
  rw [hcut]; simp only [vertexNetOutflow_def, Finset.sum_sub_distrib, h1, h2]

@[simp] theorem netCutFlow_empty [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y : A → K) : netCutFlow D y ∅ = 0 := by simp [netCutFlow_def]

@[simp] theorem netCutFlow_univ [Fintype V] [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y : A → K) : netCutFlow D y Finset.univ = 0 := by
  simp [netCutFlow_def]

@[simp] theorem netCutFlow_compl [Fintype V] [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y : A → K) (U : Finset V) :
    netCutFlow D y Uᶜ = -netCutFlow D y U := by simp [netCutFlow_def]

/-- Net cut flow is modular on `Finset V`. -/
theorem netCutFlow_union_add_inter [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y : A → K) (S T : Finset V) :
    netCutFlow D y (S ∪ T) + netCutFlow D y (S ∩ T) = netCutFlow D y S + netCutFlow D y T := by
  simp only [netCutFlow_eq_sum_vertexNetOutflow, Finset.sum_union_inter]

@[simp] theorem netCutFlow_zero [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (U : Finset V) : netCutFlow D (0 : A → K) U = 0 := by
  simp [netCutFlow_def]

@[simp] theorem netCutFlow_add [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y z : A → K) (U : Finset V) :
    netCutFlow D (y + z) U = netCutFlow D y U + netCutFlow D z U := by
  simp only [netCutFlow_def, Pi.add_apply, Finset.sum_add_distrib]; abel

@[simp] theorem netCutFlow_neg [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y : A → K) (U : Finset V) :
    netCutFlow D (-y) U = -netCutFlow D y U := by
  simp only [netCutFlow_def, Pi.neg_apply, Finset.sum_neg_distrib]; abel

@[simp] theorem netCutFlow_sub [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (y z : A → K) (U : Finset V) :
    netCutFlow D (y - z) U = netCutFlow D y U - netCutFlow D z U := by
  rw [sub_eq_add_neg, netCutFlow_add, netCutFlow_neg, sub_eq_add_neg]

@[simp] theorem netCutFlow_smul {R : Type*} [Fintype A] [DecidableEq V] [Semiring R]
    [AddCommGroup K] [Module R K] (D : DirectedMultigraph V A) (r : R) (y : A → K)
    (U : Finset V) : netCutFlow D (r • y) U = r • netCutFlow D y U := by
  simp only [netCutFlow_def, Pi.smul_apply, ← Finset.smul_sum, smul_sub]

/-- Net cut flow `y ↦ netCutFlow D y U` as an additive group homomorphism `(A → K) →+ K`. -/
@[expose] def netCutFlowAddMonoidHom [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (U : Finset V) : (A → K) →+ K where
  toFun y := netCutFlow D y U
  map_zero' := netCutFlow_zero D U
  map_add' y z := netCutFlow_add D y z U

/-- Net cut flow `y ↦ netCutFlow D y U` as an `R`-linear map `(A → K) →ₗ[R] K`. -/
@[expose] def netCutFlowLinearMap (R : Type*) [Fintype A] [DecidableEq V] [Semiring R]
    [AddCommGroup K] [Module R K] (D : DirectedMultigraph V A) (U : Finset V) :
    (A → K) →ₗ[R] K where
  toFun y := netCutFlow D y U
  map_add' y z := netCutFlow_add D y z U
  map_smul' r y := netCutFlow_smul D r y U

@[simp] theorem netCutFlowLinearMap_apply (R : Type*) [Fintype A] [DecidableEq V] [Semiring R]
    [AddCommGroup K] [Module R K] (D : DirectedMultigraph V A) (U : Finset V) (y : A → K) :
    netCutFlowLinearMap R D U y = netCutFlow D y U := rfl

/-- For `K = ℝ`, `y ↦ netCutFlow D y U` is continuous in the product topology on `A → ℝ`. -/
theorem continuous_netCutFlow [Fintype A] [DecidableEq V]
    (D : DirectedMultigraph V A) (U : Finset V) :
    Continuous (fun y : A → ℝ ↦ netCutFlow D y U) := by unfold netCutFlow; fun_prop

end CutsAndFlow

section PolyhedraDefs

/-- The submodular flow polyhedron `P(D, f) = {y : A → K | ∀ U, netCutFlow D y U ≤ f U}`. -/
@[expose] def submodularFlowPolyhedron {V A K : Type*} [Fintype A] [DecidableEq V]
    [AddCommGroup K] [LE K] (D : DirectedMultigraph V A) (f : Finset V → K) : Set (A → K) :=
  {y | ∀ U : Finset V, netCutFlow D y U ≤ f U}

/-- Definitional expansion of `PaperLib.Optimization.submodularFlowPolyhedron`. -/
theorem submodularFlowPolyhedron_def {V A K : Type*} [Fintype A] [DecidableEq V]
    [AddCommGroup K] [LE K] (D : DirectedMultigraph V A) (f : Finset V → K) :
    submodularFlowPolyhedron D f = {y | ∀ U : Finset V, netCutFlow D y U ≤ f U} := rfl

/-- Membership characterization for `PaperLib.Optimization.submodularFlowPolyhedron`. -/
@[grind =] theorem mem_submodularFlowPolyhedron_iff {V A K : Type*} [Fintype A]
    [DecidableEq V] [AddCommGroup K] [LE K] {D : DirectedMultigraph V A}
    {f : Finset V → K} {y : A → K} :
    y ∈ submodularFlowPolyhedron D f ↔ ∀ U : Finset V, netCutFlow D y U ≤ f U := Iff.rfl

/-- The box-constrained submodular flow polyhedron
`P(D, f, ℓ, u) = P(D, f) ∩ {y | ∀ a, ℓ a ≤ y a ∧ y a ≤ u a}`. -/
@[expose] def boxSubmodularFlowPolyhedron {V A K : Type*} [Fintype A] [DecidableEq V]
    [AddCommGroup K] [LE K] (D : DirectedMultigraph V A) (f : Finset V → K)
    (ℓ u : A → K) : Set (A → K) :=
  submodularFlowPolyhedron D f ∩ {y | ∀ a : A, ℓ a ≤ y a ∧ y a ≤ u a}

/-- Definitional expansion of `PaperLib.Optimization.boxSubmodularFlowPolyhedron`. -/
theorem boxSubmodularFlowPolyhedron_def {V A K : Type*} [Fintype A] [DecidableEq V]
    [AddCommGroup K] [LE K] (D : DirectedMultigraph V A) (f : Finset V → K) (ℓ u : A → K) :
    boxSubmodularFlowPolyhedron D f ℓ u =
      submodularFlowPolyhedron D f ∩ {y | ∀ a : A, ℓ a ≤ y a ∧ y a ≤ u a} := rfl

/-- Membership characterization for `PaperLib.Optimization.boxSubmodularFlowPolyhedron`. -/
theorem mem_boxSubmodularFlowPolyhedron_iff {V A K : Type*} [Fintype A] [DecidableEq V]
    [AddCommGroup K] [LE K] {D : DirectedMultigraph V A} {f : Finset V → K} {ℓ u y : A → K} :
    y ∈ boxSubmodularFlowPolyhedron D f ℓ u ↔
      (∀ a : A, ℓ a ≤ y a ∧ y a ≤ u a) ∧ ∀ U : Finset V, netCutFlow D y U ≤ f U := by
  simp only [boxSubmodularFlowPolyhedron, Set.mem_inter_iff, mem_submodularFlowPolyhedron_iff,
    Set.mem_ofPred_eq]
  exact and_comm

/-- A vertex subset `U : Finset V` is `y`-tight with respect to `(D, f)` if
`netCutFlow D y U = f U`. -/
@[expose] def IsTightCut {V A K : Type*} [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (f : Finset V → K) (y : A → K) (U : Finset V) : Prop :=
  netCutFlow D y U = f U

/-- Definitional expansion of `PaperLib.Optimization.IsTightCut`. -/
theorem isTightCut_def {V A K : Type*} [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (f : Finset V → K) (y : A → K) (U : Finset V) :
    IsTightCut D f y U = (netCutFlow D y U = f U) := rfl

/-- Characterization of `PaperLib.Optimization.IsTightCut`. -/
@[simp, grind =] theorem isTightCut_iff {V A K : Type*} [Fintype A] [DecidableEq V]
    [AddCommGroup K] {D : DirectedMultigraph V A} {f : Finset V → K} {y : A → K}
    {U : Finset V} : IsTightCut D f y U ↔ netCutFlow D y U = f U := Iff.rfl

/-- The family of `y`-tight vertex subsets `T_{D, f}(y) = {U | netCutFlow D y U = f U}`. -/
@[expose] def tightCuts {V A K : Type*} [Fintype A] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V A) (f : Finset V → K) (y : A → K) : Set (Finset V) :=
  {U | IsTightCut D f y U}

@[simp, grind =] theorem mem_tightCuts_iff {V A K : Type*} [Fintype A] [DecidableEq V]
    [AddCommGroup K] {D : DirectedMultigraph V A} {f : Finset V → K} {y : A → K}
    {U : Finset V} : U ∈ tightCuts D f y ↔ IsTightCut D f y U := Iff.rfl

/-- The set `A_ℓ(y) = {a | y a = ℓ a}` of active lower-bound arcs. -/
@[expose] def activeLowerArcs {A K : Type*} (ℓ y : A → K) : Set A := {a | y a = ℓ a}

/-- The set `A_u(y) = {a | y a = u a}` of active upper-bound arcs. -/
@[expose] def activeUpperArcs {A K : Type*} (u y : A → K) : Set A := {a | y a = u a}

@[simp, grind =] theorem mem_activeLowerArcs_iff {A K : Type*} {ℓ y : A → K} {a : A} :
    a ∈ activeLowerArcs ℓ y ↔ y a = ℓ a := Iff.rfl

@[simp, grind =] theorem mem_activeUpperArcs_iff {A K : Type*} {u y : A → K} {a : A} :
    a ∈ activeUpperArcs u y ↔ y a = u a := Iff.rfl

end PolyhedraDefs

section PolyhedraTopology

variable {V A : Type*} [Fintype A] [DecidableEq V]

private lemma boxSubmodularFlowPolyhedron_eq_inter_Icc (D : DirectedMultigraph V A)
    (f : Finset V → ℝ) (ℓ u : A → ℝ) :
    boxSubmodularFlowPolyhedron D f ℓ u = submodularFlowPolyhedron D f ∩ Set.Icc ℓ u := by
  ext y; simp [boxSubmodularFlowPolyhedron, Set.mem_Icc, Pi.le_def, forall_and]

/-- `submodularFlowPolyhedron D f` is convex in `A → ℝ`. -/
theorem convex_submodularFlowPolyhedron (D : DirectedMultigraph V A) (f : Finset V → ℝ) :
    Convex ℝ (submodularFlowPolyhedron D f) := by
  intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hsum U
  rw [netCutFlow_add, netCutFlow_smul, netCutFlow_smul, smul_eq_mul, smul_eq_mul]
  calc
    c₁ * netCutFlow D y₁ U + c₂ * netCutFlow D y₂ U ≤ c₁ * f U + c₂ * f U :=
      add_le_add (mul_le_mul_of_nonneg_left (hy₁ U) hc₁) (mul_le_mul_of_nonneg_left (hy₂ U) hc₂)
    _ = f U := by rw [← add_mul, hsum, one_mul]

/-- `submodularFlowPolyhedron D f` is closed in `A → ℝ`. -/
theorem isClosed_submodularFlowPolyhedron (D : DirectedMultigraph V A) (f : Finset V → ℝ) :
    IsClosed (submodularFlowPolyhedron D f) := by
  rw [show submodularFlowPolyhedron D f = ⋂ U : Finset V, {y : A → ℝ | netCutFlow D y U ≤ f U}
    from by ext y; simp [mem_submodularFlowPolyhedron_iff]]
  exact isClosed_iInter fun U ↦
    isClosed_le (continuous_netCutFlow D U) (continuous_const : Continuous fun _ : A → ℝ ↦ f U)

/-- `boxSubmodularFlowPolyhedron D f ℓ u` is convex in `A → ℝ`. -/
theorem convex_boxSubmodularFlowPolyhedron (D : DirectedMultigraph V A) (f : Finset V → ℝ)
    (ℓ u : A → ℝ) : Convex ℝ (boxSubmodularFlowPolyhedron D f ℓ u) := by
  rw [boxSubmodularFlowPolyhedron_eq_inter_Icc]
  exact (convex_submodularFlowPolyhedron D f).inter (convex_Icc ℓ u)

/-- `boxSubmodularFlowPolyhedron D f ℓ u` is closed in `A → ℝ`. -/
theorem isClosed_boxSubmodularFlowPolyhedron (D : DirectedMultigraph V A) (f : Finset V → ℝ)
    (ℓ u : A → ℝ) : IsClosed (boxSubmodularFlowPolyhedron D f ℓ u) := by
  rw [boxSubmodularFlowPolyhedron_eq_inter_Icc]
  exact (isClosed_submodularFlowPolyhedron D f).inter isClosed_Icc

/-- `boxSubmodularFlowPolyhedron D f ℓ u` is compact in `A → ℝ`. -/
theorem isCompact_boxSubmodularFlowPolyhedron (D : DirectedMultigraph V A) (f : Finset V → ℝ)
    (ℓ u : A → ℝ) : IsCompact (boxSubmodularFlowPolyhedron D f ℓ u) := by
  rw [boxSubmodularFlowPolyhedron_eq_inter_Icc]
  have hpi : Set.Icc ℓ u = Set.pi Set.univ fun a ↦ Set.Icc (ℓ a) (u a) := by
    ext y; simp [Pi.le_def]
  exact (hpi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left
    (isClosed_submodularFlowPolyhedron D f)

/-- `boxSubmodularFlowPolyhedron D f ℓ u` is bounded in `A → ℝ`. -/
theorem isBounded_boxSubmodularFlowPolyhedron (D : DirectedMultigraph V A) (f : Finset V → ℝ)
    (ℓ u : A → ℝ) : Bornology.IsBounded (boxSubmodularFlowPolyhedron D f ℓ u) :=
  (isCompact_boxSubmodularFlowPolyhedron D f ℓ u).isBounded

private def boxSubmodularDual (D : DirectedMultigraph V A) :
    Finset V ⊕ (A ⊕ A) → Module.Dual ℝ (A → ℝ) :=
  Sum.elim (fun U ↦ -(netCutFlowLinearMap ℝ D U))
    (Sum.elim (fun a ↦ -(LinearMap.proj a : Module.Dual ℝ (A → ℝ)))
      (fun a ↦ (LinearMap.proj a : Module.Dual ℝ (A → ℝ))))

private lemma boxSubmodularDual_apply (D : DirectedMultigraph V A)
    (j : Finset V ⊕ (A ⊕ A)) (y : A → ℝ) :
    boxSubmodularDual D j y = match j with
      | Sum.inl U => -netCutFlow D y U
      | Sum.inr (Sum.inl a) => -y a
      | Sum.inr (Sum.inr a) => y a := by
  rcases j with U | (a | a) <;> simp [boxSubmodularDual]

private lemma boxSubmodularFlowPolyhedron_eq_tauCeti_polyhedron
    (D : DirectedMultigraph V A) (f : Finset V → ℝ) (ℓ u : A → ℝ) :
    boxSubmodularFlowPolyhedron D f ℓ u =
      TauCeti.polyhedron (boxSubmodularDual D) (Sum.elim (-f) (Sum.elim (-u) ℓ)) := by
  ext y
  rw [mem_boxSubmodularFlowPolyhedron_iff, TauCeti.mem_polyhedron]
  constructor
  · rintro ⟨hlu, hf⟩ (U | (a | a)) <;> simp [boxSubmodularDual_apply, hlu, hf]
  · intro hy
    refine ⟨fun a ↦ ⟨?_, ?_⟩, fun U ↦ ?_⟩
    · simpa [boxSubmodularDual_apply] using hy (Sum.inr (Sum.inr a))
    · simpa [boxSubmodularDual_apply] using hy (Sum.inr (Sum.inl a))
    · simpa [boxSubmodularDual_apply] using hy (Sum.inl U)

/-- Active-constraint extreme-point characterization for `boxSubmodularFlowPolyhedron`:
`y ∈ ext(P(D, f, ℓ, u))` if and only if `y ∈ P(D, f, ℓ, u)` and `0` is the only vector
`w : A → ℝ` vanishing on `activeLowerArcs ℓ y ∪ activeUpperArcs u y` and having zero net cut flow
across every `U ∈ tightCuts D f y`. -/
theorem mem_extremePoints_boxSubmodularFlowPolyhedron_iff [Finite V]
    (D : DirectedMultigraph V A) (f : Finset V → ℝ) (ℓ u y : A → ℝ) :
    y ∈ Set.extremePoints ℝ (boxSubmodularFlowPolyhedron D f ℓ u) ↔
      y ∈ boxSubmodularFlowPolyhedron D f ℓ u ∧
        ∀ w : A → ℝ,
          (∀ a ∈ activeLowerArcs ℓ y ∪ activeUpperArcs u y, w a = 0) →
          (∀ U ∈ tightCuts D f y, netCutFlow D w U = 0) → w = 0 := by
  have := Fintype.ofFinite V
  rw [boxSubmodularFlowPolyhedron_eq_tauCeti_polyhedron D f ℓ u,
    TauCeti.mem_extremePoints_polyhedron_iff,
    ← boxSubmodularFlowPolyhedron_eq_tauCeti_polyhedron D f ℓ u]
  refine and_congr_right fun _ ↦ ⟨fun h w ha hU ↦ h w ?_, fun h w hw ↦ h w ?_ ?_⟩
  · rintro (U | (a | a)) hact
    · rw [TauCeti.mem_activeSet, boxSubmodularDual_apply] at hact
      simp only [Sum.elim_inl, Pi.neg_apply, neg_inj] at hact
      simp [boxSubmodularDual_apply, hU U hact]
    · rw [TauCeti.mem_activeSet, boxSubmodularDual_apply] at hact
      simp only [Sum.elim_inr, Sum.elim_inl, Pi.neg_apply, neg_inj] at hact
      simp [boxSubmodularDual_apply, ha a (Or.inr hact)]
    · rw [TauCeti.mem_activeSet, boxSubmodularDual_apply] at hact
      simp only [Sum.elim_inr, Sum.elim_inr] at hact
      simp [boxSubmodularDual_apply, ha a (Or.inl hact)]
  · rintro a (ha | ha)
    · simpa [boxSubmodularDual_apply] using hw (Sum.inr (Sum.inr a))
        (by simpa [TauCeti.mem_activeSet, boxSubmodularDual_apply] using ha)
    · simpa [boxSubmodularDual_apply] using hw (Sum.inr (Sum.inl a))
        (by simpa [TauCeti.mem_activeSet, boxSubmodularDual_apply] using ha)
  · intro U hU; simpa [boxSubmodularDual_apply] using hw (Sum.inl U)
      (by simpa [TauCeti.mem_activeSet, boxSubmodularDual_apply] using hU)

/-- `boxSubmodularFlowPolyhedron D f ℓ u` has finitely many extreme points. -/
theorem finite_extremePoints_boxSubmodularFlowPolyhedron [Finite V]
    (D : DirectedMultigraph V A) (f : Finset V → ℝ) (ℓ u : A → ℝ) :
    (Set.extremePoints ℝ (boxSubmodularFlowPolyhedron D f ℓ u)).Finite := by
  have := Fintype.ofFinite V
  let sig : Set.extremePoints ℝ (boxSubmodularFlowPolyhedron D f ℓ u) →
      Set A × Set A × Set (Finset V) :=
    fun y ↦ (activeLowerArcs ℓ y.1, activeUpperArcs u y.1, tightCuts D f y.1)
  have hinj : Function.Injective sig := by
    intro y₁ y₂ hsig
    have hlo : activeLowerArcs ℓ y₁.1 = activeLowerArcs ℓ y₂.1 := congrArg Prod.fst hsig
    have hhi : activeUpperArcs u y₁.1 = activeUpperArcs u y₂.1 := congrArg (fun p ↦ p.2.1) hsig
    have hti : tightCuts D f y₁.1 = tightCuts D f y₂.1 := congrArg (fun p ↦ p.2.2) hsig
    obtain ⟨_, hker⟩ := (mem_extremePoints_boxSubmodularFlowPolyhedron_iff D f ℓ u y₁.1).mp y₁.2
    refine Subtype.ext (sub_eq_zero.mp (hker (y₁.1 - y₂.1) ?_ ?_))
    · rintro a (ha₁ | ha₁)
      · have ha₂ : a ∈ activeLowerArcs ℓ y₂.1 := hlo ▸ ha₁
        simp [mem_activeLowerArcs_iff.mp ha₁, mem_activeLowerArcs_iff.mp ha₂]
      · have ha₂ : a ∈ activeUpperArcs u y₂.1 := hhi ▸ ha₁
        simp [mem_activeUpperArcs_iff.mp ha₁, mem_activeUpperArcs_iff.mp ha₂]
    · intro U hU₁
      have hU₂ : U ∈ tightCuts D f y₂.1 := hti ▸ hU₁
      rw [netCutFlow_sub, isTightCut_iff.mp hU₁, isTightCut_iff.mp hU₂, sub_self]
  exact @Set.toFinite _ _ (Finite.of_injective sig hinj)

/-- Every box-constrained submodular flow polyhedron coincides with the convex hull of its
extreme points (including when the polyhedron is empty). -/
theorem convexHull_extremePoints_boxSubmodularFlowPolyhedron [Finite V]
    (D : DirectedMultigraph V A) (f : Finset V → ℝ) (ℓ u : A → ℝ) :
    convexHull ℝ (Set.extremePoints ℝ (boxSubmodularFlowPolyhedron D f ℓ u)) =
      boxSubmodularFlowPolyhedron D f ℓ u := by
  have hclosed : IsClosed
      (convexHull ℝ (Set.extremePoints ℝ (boxSubmodularFlowPolyhedron D f ℓ u))) :=
    ((finite_extremePoints_boxSubmodularFlowPolyhedron D f ℓ u).isCompact_convexHull ℝ).isClosed
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints
    (isCompact_boxSubmodularFlowPolyhedron D f ℓ u)
    (convex_boxSubmodularFlowPolyhedron D f ℓ u)

/-- Whenever `boxSubmodularFlowPolyhedron D f ℓ u` is nonempty, every linear functional
`y ↦ ∑ a, c a * y a` attains its maximum at an extreme point. -/
theorem exists_mem_extremePoints_isMaxOn_boxSubmodularFlowPolyhedron [Finite V]
    (D : DirectedMultigraph V A) {f : Finset V → ℝ} {ℓ u : A → ℝ}
    (hne : (boxSubmodularFlowPolyhedron D f ℓ u).Nonempty) (c : A → ℝ) :
    ∃ z ∈ Set.extremePoints ℝ (boxSubmodularFlowPolyhedron D f ℓ u),
      IsMaxOn (fun y ↦ ∑ a : A, c a * y a) (boxSubmodularFlowPolyhedron D f ℓ u) z := by
  classical
  have hfin := finite_extremePoints_boxSubmodularFlowPolyhedron D f ℓ u
  have hext_ne : (Set.extremePoints ℝ (boxSubmodularFlowPolyhedron D f ℓ u)).Nonempty :=
    (isCompact_boxSubmodularFlowPolyhedron D f ℓ u).extremePoints_nonempty hne
  obtain ⟨z, hz_mem, hz_max⟩ :=
    hfin.toFinset.exists_max_image (fun y ↦ ∑ a : A, c a * y a)
      (hfin.toFinset_nonempty.mpr hext_ne)
  refine ⟨z, hfin.mem_toFinset.mp hz_mem, ?_⟩
  have hhalf_conv : Convex ℝ {y : A → ℝ | ∑ a : A, c a * y a ≤ ∑ a : A, c a * z a} := by
    intro y₁ hy₁ y₂ hy₂ a₁ a₂ ha₁ ha₂ hsum
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
    calc
      ∑ a : A, c a * (a₁ * y₁ a + a₂ * y₂ a) =
          a₁ * (∑ a : A, c a * y₁ a) + a₂ * (∑ a : A, c a * y₂ a) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
      _ ≤ a₁ * (∑ a : A, c a * z a) + a₂ * (∑ a : A, c a * z a) :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁ ha₁) (mul_le_mul_of_nonneg_left hy₂ ha₂)
      _ = ∑ a : A, c a * z a := by rw [← add_mul, hsum, one_mul]
  have hsub : boxSubmodularFlowPolyhedron D f ℓ u ⊆
      {y : A → ℝ | ∑ a : A, c a * y a ≤ ∑ a : A, c a * z a} := by
    rw [← convexHull_extremePoints_boxSubmodularFlowPolyhedron D f ℓ u]
    exact convexHull_min (fun y hy ↦ hz_max y (hfin.mem_toFinset.mpr hy)) hhalf_conv
  exact fun y hy ↦ hsub hy

/-- Whenever `boxSubmodularFlowPolyhedron D f ℓ u` is nonempty, every linear functional
`y ↦ ∑ a, c a * y a` attains its minimum at an extreme point. -/
theorem exists_mem_extremePoints_isMinOn_boxSubmodularFlowPolyhedron [Finite V]
    (D : DirectedMultigraph V A) {f : Finset V → ℝ} {ℓ u : A → ℝ}
    (hne : (boxSubmodularFlowPolyhedron D f ℓ u).Nonempty) (c : A → ℝ) :
    ∃ z ∈ Set.extremePoints ℝ (boxSubmodularFlowPolyhedron D f ℓ u),
      IsMinOn (fun y ↦ ∑ a : A, c a * y a) (boxSubmodularFlowPolyhedron D f ℓ u) z := by
  obtain ⟨z, hz, hmax⟩ := exists_mem_extremePoints_isMaxOn_boxSubmodularFlowPolyhedron D hne (-c)
  refine ⟨z, hz, fun y hy ↦ ?_⟩
  have h := hmax hy
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

end PolyhedraTopology

/-! ### 2. Tight-set uncrossing and maximal-chain spanning of sublattices -/

section Uncrossing

variable {V A K : Type*} [Fintype A] [DecidableEq V] [AddCommGroup K]

private lemma mem_submodularFlowPolyhedron_iff_vertexNetOutflow [LE K]
    {D : DirectedMultigraph V A} {f : Finset V → K} {y : A → K} :
    y ∈ submodularFlowPolyhedron D f ↔ vertexNetOutflow D y ∈ extendedPolymatroid f := by
  simp [mem_submodularFlowPolyhedron_iff, mem_extendedPolymatroid_iff,
    netCutFlow_eq_sum_vertexNetOutflow]

private lemma isTightCut_iff_isTightSet_vertexNetOutflow
    {D : DirectedMultigraph V A} {f : Finset V → K} {y : A → K} {U : Finset V} :
    IsTightCut D f y U ↔ IsTightSet f (vertexNetOutflow D y) U := by
  simp [isTightCut_iff, isTightSet_iff, netCutFlow_eq_sum_vertexNetOutflow]

namespace IsTightCut

variable [PartialOrder K] [IsOrderedAddMonoid K]

/-- For submodular `f` and `y ∈ submodularFlowPolyhedron D f`, any two `y`-tight cuts `S` and `T`
satisfy `f (S ∪ T) + f (S ∩ T) = f S + f T`. -/
theorem map_union_add_map_inter {D : DirectedMultigraph V A} {f : Finset V → K}
    {y : A → K} {S T : Finset V} (hf : TauCeti.IsSubmodular f)
    (hy : y ∈ submodularFlowPolyhedron D f) (hS : IsTightCut D f y S)
    (hT : IsTightCut D f y T) : f (S ∪ T) + f (S ∩ T) = f S + f T :=
  IsTightSet.map_union_add_map_inter hf
    (mem_submodularFlowPolyhedron_iff_vertexNetOutflow.mp hy)
    (isTightCut_iff_isTightSet_vertexNetOutflow.mp hS)
    (isTightCut_iff_isTightSet_vertexNetOutflow.mp hT)

/-- **Tight-set uncrossing for submodular flows**: if `f` is submodular and
`y ∈ submodularFlowPolyhedron D f`, then `S ∪ T` and `S ∩ T` are both `y`-tight whenever `S` and `T`
are `y`-tight. -/
theorem uncross {D : DirectedMultigraph V A} {f : Finset V → K}
    {y : A → K} {S T : Finset V} (hf : TauCeti.IsSubmodular f)
    (hy : y ∈ submodularFlowPolyhedron D f) (hS : IsTightCut D f y S)
    (hT : IsTightCut D f y T) : IsTightCut D f y (S ∪ T) ∧ IsTightCut D f y (S ∩ T) := by
  simpa only [isTightCut_iff_isTightSet_vertexNetOutflow] using
    IsTightSet.uncross hf (mem_submodularFlowPolyhedron_iff_vertexNetOutflow.mp hy)
      (isTightCut_iff_isTightSet_vertexNetOutflow.mp hS)
      (isTightCut_iff_isTightSet_vertexNetOutflow.mp hT)

/-- Tight cuts are closed under binary union. -/
theorem union {D : DirectedMultigraph V A} {f : Finset V → K}
    {y : A → K} {S T : Finset V} (hf : TauCeti.IsSubmodular f)
    (hy : y ∈ submodularFlowPolyhedron D f) (hS : IsTightCut D f y S)
    (hT : IsTightCut D f y T) : IsTightCut D f y (S ∪ T) := (hS.uncross hf hy hT).1

/-- Tight cuts are closed under binary intersection. -/
theorem inter {D : DirectedMultigraph V A} {f : Finset V → K}
    {y : A → K} {S T : Finset V} (hf : TauCeti.IsSubmodular f)
    (hy : y ∈ submodularFlowPolyhedron D f) (hS : IsTightCut D f y S)
    (hT : IsTightCut D f y T) : IsTightCut D f y (S ∩ T) := (hS.uncross hf hy hT).2

end IsTightCut

/-- For submodular `f` and `y ∈ submodularFlowPolyhedron D f`, `tightCuts D f y` is a sublattice
of `Finset V`. -/
theorem isSublattice_tightCuts [PartialOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V A} {f : Finset V → K} {y : A → K}
    (hf : TauCeti.IsSubmodular f) (hy : y ∈ submodularFlowPolyhedron D f) :
    IsSublattice (tightCuts D f y) :=
  ⟨fun _ hS _ hT ↦ hS.union hf hy hT, fun _ hS _ hT ↦ hS.inter hf hy hT⟩

end Uncrossing

section SublatticeChain

variable {V : Type*} [DecidableEq V]

private lemma finset_inf'_mem_of_isSublattice {T : Set (Finset V)} (hT : IsSublattice T)
    (I : Finset (Finset V)) : (hI : I.Nonempty) → (∀ S ∈ I, S ∈ T) → I.inf' hI id ∈ T := by
  induction I using Finset.cons_induction with
  | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
  | cons a s ha ih =>
    intro hI hsub
    by_cases hs : s.Nonempty
    · rw [Finset.inf'_cons hs]
      exact hT.infClosed (hsub a (Finset.mem_cons_self a s))
        (ih hs fun b hb ↦ hsub b (Finset.mem_cons_of_mem hb))
    · have hs0 := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs0; simpa using hsub a (Finset.mem_cons_self a ∅)

private lemma finset_sup'_mem_of_isSublattice {T : Set (Finset V)} (hT : IsSublattice T)
    (I : Finset (Finset V)) : (hI : I.Nonempty) → (∀ S ∈ I, S ∈ T) → I.sup' hI id ∈ T := by
  induction I using Finset.cons_induction with
  | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
  | cons a s ha ih =>
    intro hI hsub
    by_cases hs : s.Nonempty
    · rw [Finset.sup'_cons hs]
      exact hT.supClosed (hsub a (Finset.mem_cons_self a s))
        (ih hs fun b hb ↦ hsub b (Finset.mem_cons_of_mem hb))
    · have hs0 := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs0; simpa using hsub a (Finset.mem_cons_self a ∅)

private lemma exists_maximal_chain_between {T : Set (Finset V)} :
    ∀ n : ℕ, ∀ A B : Finset V, (B \ A).card = n → A ∈ T → B ∈ T → A ⊆ B →
      ∃ (k : ℕ) (C : Fin (k + 1) → Finset V),
        StrictMono C ∧ (∀ j, C j ∈ T) ∧ C 0 = A ∧ C (Fin.last k) = B ∧
        (∀ j : Fin k, ¬ ∃ M ∈ T, C j.castSucc ⊂ M ∧ M ⊂ C j.succ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hn hA hB hAB
    by_cases heq : A = B
    · exact ⟨0, fun _ ↦ A, fun _ _ hij ↦ by omega, fun _ ↦ hA, rfl, heq, fun j ↦ Fin.elim0 j⟩
    · by_cases hmid : ∃ M ∈ T, A ⊂ M ∧ M ⊂ B
      · rcases hmid with ⟨M, hMT, hAM, hMB⟩
        have hMA_lt : (M \ A).card < n := hn ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff hMB.1 le_rfl, fun h ↦ by
            obtain ⟨x, hxB, hxM⟩ := Finset.exists_of_ssubset hMB
            exact hxM (Finset.mem_sdiff.mp (h ▸ Finset.mem_sdiff.mpr
              ⟨hxB, fun hxA ↦ hxM (hAM.1 hxA)⟩)).1⟩)
        have hBM_lt : (B \ M).card < n := hn ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff le_rfl hAM.1, fun h ↦ by
            obtain ⟨x, hxM, hxA⟩ := Finset.exists_of_ssubset hAM
            exact (Finset.mem_sdiff.mp (h ▸ Finset.mem_sdiff.mpr ⟨hMB.1 hxM, hxA⟩)).2 hxM⟩)
        obtain ⟨k₁, C₁, hsm₁, hmem₁, h0₁, hlast₁, hgap₁⟩ := ih _ hMA_lt A M rfl hA hMT hAM.1
        obtain ⟨k₂, C₂, hsm₂, hmem₂, h0₂, hlast₂, hgap₂⟩ := ih _ hBM_lt M B rfl hMT hB hMB.1
        let C : Fin (k₁ + k₂ + 1) → Finset V := fun i ↦
          if h : i.val ≤ k₁ then C₁ ⟨i.val, by omega⟩ else C₂ ⟨i.val - k₁, by omega⟩
        have hCle : ∀ (i : Fin (k₁ + k₂ + 1)) (hi : i.val ≤ k₁),
            C i = C₁ ⟨i.val, by omega⟩ := fun i hi ↦ by dsimp [C]; split_ifs; rfl
        have hCge : ∀ (i : Fin (k₁ + k₂ + 1)) (hi : k₁ ≤ i.val),
            C i = C₂ ⟨i.val - k₁, by omega⟩ := fun i hi ↦ by
          by_cases heq' : i.val = k₁
          · rw [hCle i (le_of_eq heq')]
            have h1 : (⟨i.val, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ := Fin.ext heq'
            have h2 : (⟨i.val - k₁, by omega⟩ : Fin (k₂ + 1)) = 0 := Fin.ext (by simp [heq'])
            rw [h1, h2, hlast₁, h0₂]
          · dsimp [C]; split_ifs
            · omega
            · rfl
        refine ⟨k₁ + k₂, C, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          by_cases hj : j.val ≤ k₁
          · rw [hCle i (by omega), hCle j hj]
            exact hsm₁ (Fin.lt_def.mpr hij)
          · by_cases hi : i.val ≤ k₁
            · rw [hCle i hi, hCge j (by omega)]
              exact lt_of_le_of_lt
                ((hsm₁.monotone (Fin.le_def.mpr hi)).trans_eq (hlast₁.trans h0₂.symm))
                (hsm₂ (Fin.lt_def.mpr (by dsimp; omega)))
            · rw [hCge i (by omega), hCge j (by omega)]
              exact hsm₂ (Fin.lt_def.mpr (Nat.sub_lt_sub_right (by omega) hij))
        · intro i
          by_cases hi : i.val ≤ k₁
          · rw [hCle i hi]; exact hmem₁ _
          · rw [hCge i (by omega)]; exact hmem₂ _
        · rw [hCle 0 (Nat.zero_le k₁)]; exact h0₁
        · rw [hCge (Fin.last (k₁ + k₂)) (by simp)]
          rw [show (⟨(Fin.last (k₁ + k₂)).val - k₁, by simp⟩ : Fin (k₂ + 1)) = Fin.last k₂ from
            Fin.ext (by simp)]
          exact hlast₂
        · intro j
          by_cases hj : j.val < k₁
          · rw [hCle j.castSucc (by simp; omega), hCle j.succ (by simp; omega)]
            exact hgap₁ ⟨j.val, hj⟩
          · rw [hCge j.castSucc (by simp; omega), hCge j.succ (by simp; omega)]
            have h := hgap₂ ⟨j.val - k₁, by omega⟩
            rwa [show (⟨j.val - k₁, by omega⟩ : Fin k₂).castSucc = ⟨j.castSucc.val - k₁, by omega⟩
              from Fin.ext rfl,
              show (⟨j.val - k₁, by omega⟩ : Fin k₂).succ = ⟨j.succ.val - k₁, by omega⟩ from
                Fin.ext (by simp; omega)] at h
      · refine ⟨1, ![A, B], ?_, ?_, rfl, rfl, ?_⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Finset.ssubset_iff_subset_ne]
        · intro i; fin_cases i <;> simp [hA, hB]
        · intro j; fin_cases j; exact hmid

/-- Successive difference sets `B_j = C_{j+1} \ C_j` along a chain `C : Fin (k + 1) → Finset V`. -/
@[expose] def chainDiff {k : ℕ} (C : Fin (k + 1) → Finset V) (j : Fin k) : Finset V :=
  C j.succ \ C j.castSucc

@[grind =] theorem chainDiff_def {k : ℕ} (C : Fin (k + 1) → Finset V) (j : Fin k) :
    chainDiff C j = C j.succ \ C j.castSucc := rfl

/-- **Maximal-chain existence for finite nonempty sublattices**: for any finite nonempty sublattice
`T : Set (Finset V)`, there exist `k : ℕ` and a strictly increasing gap-free chain
`C : Fin (k + 1) → Finset V` in `T` from `⋂ S ∈ T` to `⋃ S ∈ T`. -/
theorem exists_maximal_chain_of_isSublattice [Finite V] {T : Set (Finset V)}
    (hne : T.Nonempty) (hT : IsSublattice T) :
    ∃ (k : ℕ) (C : Fin (k + 1) → Finset V),
      StrictMono C ∧ (∀ j, C j ∈ T) ∧
      (∀ S ∈ T, C 0 ⊆ S ∧ S ⊆ C (Fin.last k)) ∧
      (∀ j : Fin k, ¬ ∃ M ∈ T, C j.castSucc ⊂ M ∧ M ⊂ C j.succ) := by
  classical
  have := Fintype.ofFinite V
  let TF : Finset (Finset V) := Finset.univ.filter (· ∈ T)
  have hTF_ne : TF.Nonempty := by
    obtain ⟨S, hST⟩ := hne; exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hST⟩⟩
  let S₀ : Finset V := TF.inf' hTF_ne id
  let S₁ : Finset V := TF.sup' hTF_ne id
  have hS₀ : S₀ ∈ T :=
    finset_inf'_mem_of_isSublattice hT TF hTF_ne fun S hS ↦ (Finset.mem_filter.mp hS).2
  have hS₁ : S₁ ∈ T :=
    finset_sup'_mem_of_isSublattice hT TF hTF_ne fun S hS ↦ (Finset.mem_filter.mp hS).2
  have hS₀₁ : S₀ ⊆ S₁ := by
    obtain ⟨S, hS⟩ := hTF_ne; exact (Finset.inf'_le id hS).trans (Finset.le_sup' id hS)
  obtain ⟨k, C, hsm, hmem, h0, hlast, hgap⟩ :=
    exists_maximal_chain_between (S₁ \ S₀).card S₀ S₁ rfl hS₀ hS₁ hS₀₁
  refine ⟨k, C, hsm, hmem, fun S hS ↦ ?_, hgap⟩
  have hSTF : S ∈ TF := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  exact ⟨h0 ▸ Finset.inf'_le id hSTF, hlast ▸ Finset.le_sup' id hSTF⟩

/-- For any monotone chain `C : Fin (k + 1) → Finset V`, `C 0` is disjoint from every
`chainDiff C j`. -/
theorem disjoint_chain_zero_chainDiff {k : ℕ} {C : Fin (k + 1) → Finset V} (hC : Monotone C)
    (j : Fin k) : Disjoint (C 0) (chainDiff C j) := by
  rw [Finset.disjoint_left]; intro v hv0 hvj
  exact (Finset.mem_sdiff.mp hvj).2 (hC (Fin.zero_le j.castSucc) hv0)

/-- For any monotone chain `C : Fin (k + 1) → Finset V`, distinct `chainDiff C i` and
`chainDiff C j` are disjoint. -/
theorem pairwise_disjoint_chainDiff {k : ℕ} {C : Fin (k + 1) → Finset V} (hC : Monotone C) :
    Pairwise fun i j : Fin k ↦ Disjoint (chainDiff C i) (chainDiff C j) := by
  intro i j hij
  wlog hlt : i < j with H
  · exact (H hC hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Finset.disjoint_left]; intro v hvi hvj
  exact (Finset.mem_sdiff.mp hvj).2 (hC (Nat.succ_le_of_lt hlt) (Finset.mem_sdiff.mp hvi).1)

/-- Along a monotone chain `C : Fin (k + 1) → Finset V`, the top set `C (Fin.last k)` equals
the disjoint union of `C 0` and all `chainDiff C j`. -/
theorem chain_last_eq_union_biUnion_chainDiff {k : ℕ} {C : Fin (k + 1) → Finset V}
    (hC : Monotone C) : C (Fin.last k) = C 0 ∪ Finset.univ.biUnion (chainDiff C) := by
  induction k with
  | zero => have h0 : Fin.last 0 = (0 : Fin 1) := rfl; simp [h0]
  | succ k ih =>
    have hprev := ih (C := fun i ↦ C i.castSucc) fun i j hij ↦ hC hij
    have hsub : C (Fin.last k).castSucc ⊆ C (Fin.last (k + 1)) := hC (by simp [Fin.le_def])
    rw [(Finset.union_sdiff_of_subset hsub).symm]
    change C (Fin.last k).castSucc ∪ chainDiff C (Fin.last k) =
      C 0 ∪ Finset.univ.biUnion (chainDiff C)
    rw [hprev, show C (Fin.castSucc 0) = C 0 from rfl]
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, chainDiff_def]
    refine ⟨?_, ?_⟩
    · rintro ((hv0 | ⟨j, hj⟩) | hlast)
      · exact Or.inl hv0
      · exact Or.inr ⟨j.castSucc, hj⟩
      · exact Or.inr ⟨Fin.last k, hlast⟩
    · rintro (hv0 | ⟨j, hj⟩)
      · exact Or.inl (Or.inl hv0)
      · exact Fin.lastCases (fun h ↦ Or.inr h) (fun j' h ↦ Or.inl (Or.inr ⟨j', h⟩)) j hj

/-- For any gap-free chain `C` in a sublattice `T`, every `S ∈ T` either contains `chainDiff C j`
or is disjoint from `chainDiff C j`. -/
theorem chainDiff_subset_or_disjoint {k : ℕ} {T : Set (Finset V)} (hT : IsSublattice T)
    {C : Fin (k + 1) → Finset V} (hC : Monotone C) (hCT : ∀ i, C i ∈ T)
    (hgap : ∀ j : Fin k, ¬ ∃ M ∈ T, C j.castSucc ⊂ M ∧ M ⊂ C j.succ)
    {S : Finset V} (hS : S ∈ T) (j : Fin k) :
    chainDiff C j ⊆ S ∨ Disjoint (chainDiff C j) S := by
  by_contra hcon; push Not at hcon
  obtain ⟨hnsub, hndisj⟩ := hcon
  obtain ⟨a, ha_diff, haS⟩ := Finset.not_disjoint_iff.mp hndisj
  obtain ⟨b, hb_diff, hbS⟩ := Finset.not_subset.mp hnsub
  let M : Finset V := (S ∩ C j.succ) ∪ C j.castSucc
  have hMT : M ∈ T := hT.supClosed (hT.infClosed hS (hCT j.succ)) (hCT j.castSucc)
  have h1 : C j.castSucc ⊆ M := Finset.subset_union_right
  have h2 : M ⊆ C j.succ :=
    Finset.union_subset Finset.inter_subset_right (hC (Fin.castSucc_le_succ j))
  have haM : a ∈ M \ C j.castSucc := Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨haS, (Finset.mem_sdiff.mp ha_diff).1⟩),
      (Finset.mem_sdiff.mp ha_diff).2⟩
  have hbM : b ∈ C j.succ \ M := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hb_diff).1, fun hb_mem ↦ by
      rcases Finset.mem_union.mp hb_mem with hb_inter | hb_cast
      · exact hbS (Finset.mem_inter.mp hb_inter).1
      · exact (Finset.mem_sdiff.mp hb_diff).2 hb_cast⟩
  exact hgap j ⟨M, hMT,
    Finset.ssubset_iff_subset_ne.mpr ⟨h1, fun heq ↦ by simp [heq] at haM⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨h2, fun heq ↦ by simp [heq] at hbM⟩⟩

/-- Every element `S ∈ T` of a finite nonempty sublattice decomposes as the disjoint union of
`C 0` and those `chainDiff C j` contained in `S`. -/
theorem mem_sublattice_eq_union_biUnion_chainDiff {k : ℕ} {T : Set (Finset V)} (hT : IsSublattice T)
    {C : Fin (k + 1) → Finset V} (hC : Monotone C) (hCT : ∀ i, C i ∈ T)
    (hbounds : ∀ S ∈ T, C 0 ⊆ S ∧ S ⊆ C (Fin.last k))
    (hgap : ∀ j : Fin k, ¬ ∃ M ∈ T, C j.castSucc ⊂ M ∧ M ⊂ C j.succ)
    {S : Finset V} (hS : S ∈ T) :
    S = C 0 ∪ (Finset.univ.filter fun j : Fin k ↦ chainDiff C j ⊆ S).biUnion (chainDiff C) := by
  ext v
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hvS ↦ ?_, fun h ↦ h.elim (fun h0 ↦ (hbounds S hS).1 h0) fun ⟨_, hj, hvj⟩ ↦ hj hvj⟩
  have hv_last : v ∈ C (Fin.last k) := (hbounds S hS).2 hvS
  rw [chain_last_eq_union_biUnion_chainDiff hC] at hv_last
  rcases Finset.mem_union.mp hv_last with hv0 | hv_bi
  · exact Or.inl hv0
  · obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv_bi
    rcases chainDiff_subset_or_disjoint hT hC hCT hgap hS j with hsub | hdisj
    · exact Or.inr ⟨j, hsub, hvj⟩
    · exact False.elim (Finset.disjoint_left.mp hdisj hvj hvS)

/-- **Maximal-chain spanning of finite sublattices**: if `x : V → K` satisfies
`∑ v ∈ C j, x v = 0` along a maximal chain `C` of a finite nonempty sublattice `T`, then
`∑ v ∈ S, x v = 0` for every `S ∈ T`. -/
theorem sum_eq_zero_of_isSublattice_chain {K : Type*} [AddCommGroup K] {k : ℕ}
    {T : Set (Finset V)} (hT : IsSublattice T)
    {C : Fin (k + 1) → Finset V} (hC : Monotone C) (hCT : ∀ i, C i ∈ T)
    (hbounds : ∀ S ∈ T, C 0 ⊆ S ∧ S ⊆ C (Fin.last k))
    (hgap : ∀ j : Fin k, ¬ ∃ M ∈ T, C j.castSucc ⊂ M ∧ M ⊂ C j.succ)
    {x : V → K} (hx : ∀ i : Fin (k + 1), ∑ v ∈ C i, x v = 0) :
    ∀ S ∈ T, ∑ v ∈ S, x v = 0 := by
  classical
  have hdiff : ∀ j : Fin k, ∑ v ∈ chainDiff C j, x v = 0 := fun j ↦ by
    have hsum := Finset.sum_sdiff (hC (Fin.castSucc_le_succ j)) (f := x)
    rwa [hx j.castSucc, hx j.succ, add_zero] at hsum
  intro S hS
  rw [mem_sublattice_eq_union_biUnion_chainDiff hT hC hCT hbounds hgap hS]
  have hdisj0 : Disjoint (C 0)
      ((Finset.univ.filter fun j : Fin k ↦ chainDiff C j ⊆ S).biUnion (chainDiff C)) := by
    rw [Finset.disjoint_biUnion_right]; exact fun j _ ↦ disjoint_chain_zero_chainDiff hC j
  rw [Finset.sum_union hdisj0, hx 0, zero_add, Finset.sum_biUnion]
  · exact Finset.sum_eq_zero fun j _ ↦ hdiff j
  · exact fun i _ j _ hij ↦ pairwise_disjoint_chainDiff hC hij

end SublatticeChain

/-! ### 3. Total unimodularity of chain cut incidence matrices -/

section ChainCutTU

/-- Cut incidence matrix `M_{D, C} : Matrix J A R` of an indexed family `C : J → Finset V`:
`1` on `δ⁺_D(C j)`, `-1` on `δ⁻_D(C j)`, and `0` otherwise. -/
@[expose] def cutIncidenceMatrix {V A J R : Type*} [DecidableEq V] [Zero R] [One R] [Neg R]
    (D : DirectedMultigraph V A) (C : J → Finset V) : Matrix J A R :=
  Matrix.of fun j a ↦
    if D.src a ∈ C j ∧ D.tgt a ∉ C j then 1
    else if D.src a ∉ C j ∧ D.tgt a ∈ C j then -1
    else 0

/-- Definitional expansion of `PaperLib.Optimization.cutIncidenceMatrix`. -/
theorem cutIncidenceMatrix_def {V A J R : Type*} [DecidableEq V] [Zero R] [One R] [Neg R]
    (D : DirectedMultigraph V A) (C : J → Finset V) :
    cutIncidenceMatrix (R := R) D C = Matrix.of fun j a ↦
      if D.src a ∈ C j ∧ D.tgt a ∉ C j then 1
      else if D.src a ∉ C j ∧ D.tgt a ∈ C j then -1
      else 0 := rfl

/-- Pointwise evaluation of `PaperLib.Optimization.cutIncidenceMatrix`. -/
@[simp, grind =] theorem cutIncidenceMatrix_apply {V A J R : Type*} [DecidableEq V]
    [Zero R] [One R] [Neg R] (D : DirectedMultigraph V A) (C : J → Finset V) (j : J) (a : A) :
    cutIncidenceMatrix (R := R) D C j a =
      if D.src a ∈ C j ∧ D.tgt a ∉ C j then 1
      else if D.src a ∉ C j ∧ D.tgt a ∈ C j then -1
      else 0 := rfl

/-- Matrix-vector multiplication by `cutIncidenceMatrix D C` computes the net cut flows
`netCutFlow D y (C j)`. -/
theorem cutIncidenceMatrix_mulVec {V A J R : Type*} [Fintype A] [DecidableEq V] [Ring R]
    (D : DirectedMultigraph V A) (C : J → Finset V) (y : A → R) (j : J) :
    (cutIncidenceMatrix (R := R) D C *ᵥ y) j = netCutFlow D y (C j) := by
  rw [_root_.Matrix.mulVec, dotProduct, netCutFlow_def, outCut_def, inCut_def,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hs : D.src a ∈ C j <;> by_cases ht : D.tgt a ∈ C j <;> simp [hs, ht]

/-- **Total unimodularity of chain cut incidence matrices**: for any directed multigraph `D`,
commutative ring `R`, and monotone chain `C : Fin d → Finset V`, `cutIncidenceMatrix D C` is
totally unimodular over `R`. -/
theorem isTotallyUnimodular_cutIncidenceMatrix_of_monotone {V A R : Type*} [DecidableEq V]
    [CommRing R] (D : DirectedMultigraph V A) {d : ℕ} {C : Fin d → Finset V} (hC : Monotone C) :
    (cutIncidenceMatrix (R := R) D C).IsTotallyUnimodular := by
  let M : Matrix (Fin d) A ℤ := cutIncidenceMatrix D C
  have h1 : ∀ a j, M j a = 1 → D.src a ∈ C j ∧ D.tgt a ∉ C j := fun a j h ↦ by
    by_contra hp; simp only [M, cutIncidenceMatrix_apply, hp, ↓reduceIte] at h
    split_ifs at h; omega
  have hn1 : ∀ a j, M j a = -1 → D.src a ∉ C j ∧ D.tgt a ∈ C j := fun a j h ↦ by
    by_contra hn; by_cases hp : D.src a ∈ C j ∧ D.tgt a ∉ C j
    · simp [M, hp] at h
    · simp [M, hp, hn] at h
  have hno_both : ∀ (a : A) (j₁ j₂ : Fin d), ¬ (M j₁ a = 1 ∧ M j₂ a = -1) := by
    intro a j₁ j₂ ⟨ha1, ha2⟩
    obtain ⟨hs1, ht1⟩ := h1 a j₁ ha1; obtain ⟨hs2, ht2⟩ := hn1 a j₂ ha2
    rcases le_total j₁ j₂ with hle | hle
    · exact hs2 (hC hle hs1)
    · exact ht1 (hC hle ht2)
  let s : A → SignType := fun a ↦ if ∃ j : Fin d, M j a = -1 then -1 else 1
  let B : Matrix A (Fin d) ℤ := Matrix.of fun a j ↦ (s a : ℤ) * M j a
  have hB_consec : ∀ a : A, PaperLib.Matrix.IsConsecutiveOnesRow (B a) := by
    intro a
    rw [PaperLib.Matrix.isConsecutiveOnesRow_iff_zero_or_one_and_ordConnected]
    refine ⟨fun j ↦ ?_, ⟨fun j₁ hj₁ j₂ hj₂ j hj ↦ ?_⟩⟩
    · simp only [B, Matrix.of_apply]
      by_cases hex : ∃ j' : Fin d, M j' a = -1
      · rw [(by simp [s, hex] : (s a : ℤ) = -1)]
        simp only [M, cutIncidenceMatrix_apply] at hex ⊢
        split_ifs with hp hn
        · obtain ⟨j', hj'⟩ := hex; exact False.elim (hno_both a j j' ⟨by simp [M, hp], hj'⟩)
        · right; norm_num
        · left; norm_num
      · rw [(by simp [s, hex] : (s a : ℤ) = 1), one_mul]
        have hne : M j a ≠ -1 := fun h ↦ hex ⟨j, h⟩
        simp only [M, cutIncidenceMatrix_apply] at hne ⊢
        split_ifs with hp hn
        · right; rfl
        · exact False.elim (hne (by simp [hn]))
        · left; rfl
    · simp only [Set.mem_ofPred_eq, B, Matrix.of_apply] at hj₁ hj₂ ⊢
      by_cases hex : ∃ j' : Fin d, M j' a = -1
      · have hs : (s a : ℤ) = -1 := by simp [s, hex]
        rw [hs] at hj₁ hj₂ ⊢
        obtain ⟨_, ht1⟩ := hn1 a j₁ (by omega); obtain ⟨hs2, _⟩ := hn1 a j₂ (by omega)
        have hsrc : D.src a ∉ C j := fun hsj ↦ hs2 (hC hj.2 hsj)
        have htgt : D.tgt a ∈ C j := hC hj.1 ht1
        have hMj : M j a = -1 := by
          simp only [M, cutIncidenceMatrix_apply]
          split_ifs with hp hn
          · exact False.elim (hsrc hp.1)
          · rfl
          · exact False.elim (hn ⟨hsrc, htgt⟩)
        rw [hMj]; norm_num
      · have hs : (s a : ℤ) = 1 := by simp [s, hex]
        rw [hs, one_mul] at hj₁ hj₂ ⊢
        obtain ⟨hs1, _⟩ := h1 a j₁ hj₁; obtain ⟨_, ht2⟩ := h1 a j₂ hj₂
        have hsrc : D.src a ∈ C j := hC hj.1 hs1
        have htgt : D.tgt a ∉ C j := fun htj ↦ ht2 (hC hj.2 htj)
        simp only [M, cutIncidenceMatrix_apply, hsrc, htgt, not_false_eq_true, and_self, ↓reduceIte]
  have hB_tu := PaperLib.Matrix.IsConsecutiveOnesRow.isTotallyUnimodular hB_consec
  have hMT_eq : Mᵀ = Matrix.of fun a j ↦ (s a : ℤ) * B a j := by
    ext a j; simp only [Matrix.transpose_apply, B, Matrix.of_apply]
    have hsq : (s a : ℤ) * (s a : ℤ) = 1 := by dsimp [s]; split_ifs <;> norm_num
    rw [← mul_assoc, hsq, one_mul]
  have hM_tu : M.IsTotallyUnimodular :=
    (Matrix.transpose_isTotallyUnimodular_iff M).mp (hMT_eq ▸ hB_tu.mul_row_sign s)
  have hmap : cutIncidenceMatrix (R := R) D C = M.map (Int.castRingHom R) := by
    ext j a; simp only [cutIncidenceMatrix_apply, Matrix.map_apply, eq_intCast, M]
    split_ifs <;> simp
  exact hmap ▸ hM_tu.map (Int.castRingHom R)

end ChainCutTU

/-! ### 4. Edmonds–Giles box-integrality, integer hulls, and integral linear optimization -/

section BoxIntegrality

private lemma isSubmodular_intCast {V : Type*} [DecidableEq V] {f : Finset V → ℤ}
    (hf : TauCeti.IsSubmodular f) : TauCeti.IsSubmodular (fun U : Finset V ↦ (f U : ℝ)) :=
  (TauCeti.isSubmodular_def _).mpr fun A B ↦ by exact_mod_cast hf.apply A B

/-- **Edmonds–Giles Submodular Flow Box-Integrality Theorem (1977)**: for any finite directed
multigraph `D = (V, A)`, integer-valued submodular `f : Finset V → ℤ`, and integer bounds
`ℓ, u : A → ℤ`, every extreme point of
`boxSubmodularFlowPolyhedron D (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ))`
belongs to `intPoints A`. -/
theorem extremePoints_boxSubmodularFlowPolyhedron_subset_intPoints {V A : Type*}
    [Finite V] [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A)
    {f : Finset V → ℤ} (hf : TauCeti.IsSubmodular f) (ℓ u : A → ℤ) :
    Set.extremePoints ℝ (boxSubmodularFlowPolyhedron D
      (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ))) ⊆ intPoints A := by
  classical
  intro y hy
  let fR : Finset V → ℝ := fun U ↦ (f U : ℝ)
  let ℓR : A → ℝ := fun a ↦ (ℓ a : ℝ)
  let uR : A → ℝ := fun a ↦ (u a : ℝ)
  have hy_mem : y ∈ boxSubmodularFlowPolyhedron D fR ℓR uR := hy.1
  have hsublat := isSublattice_tightCuts (isSubmodular_intCast hf) hy_mem.1
  have hchain : ∃ (d : ℕ) (C : Fin d → Finset V),
      Monotone C ∧ (∀ j, C j ∈ tightCuts D fR y) ∧
      ∀ w : A → ℝ, (∀ j, netCutFlow D w (C j) = 0) →
        ∀ U ∈ tightCuts D fR y, netCutFlow D w U = 0 := by
    by_cases hne : (tightCuts D fR y).Nonempty
    · obtain ⟨k, C, hsm, hmem, hbounds, hgap⟩ := exists_maximal_chain_of_isSublattice hne hsublat
      refine ⟨k + 1, C, hsm.monotone, hmem, fun w hw U hU ↦ ?_⟩
      rw [netCutFlow_eq_sum_vertexNetOutflow]
      refine sum_eq_zero_of_isSublattice_chain hsublat hsm.monotone hmem hbounds hgap
        (fun i ↦ by rw [← netCutFlow_eq_sum_vertexNetOutflow]; exact hw i) U hU
    · exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun _ _ U hU ↦ False.elim (hne ⟨U, hU⟩)⟩
  rcases hchain with ⟨d, C, hC_mono, hC_tight, hC_span⟩
  let M : Matrix (Fin d) A ℤ := cutIncidenceMatrix D C
  have hM_tu := isTotallyUnimodular_cutIncidenceMatrix_of_monotone (R := ℤ) D hC_mono
  let N : Matrix (Fin d ⊕ (A ⊕ A)) A ℤ :=
    Matrix.fromRows M (Matrix.fromRows (1 : Matrix A A ℤ) (-(1 : Matrix A A ℤ)))
  let Nbig : Matrix ((Fin d ⊕ Fin d) ⊕ (A ⊕ A)) A ℤ :=
    Matrix.fromRows (Matrix.fromRows M (-M))
      (Matrix.fromRows (1 : Matrix A A ℤ) (-(1 : Matrix A A ℤ)))
  have hN_sub : N = Nbig.submatrix (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) id := by
    ext k a; rcases k with j | (a' | a') <;> rfl
  have hN_tu : N.IsTotallyUnimodular := hN_sub ▸ hM_tu.fromRows_twoSided.submatrix _ _
  let b : Fin d ⊕ (A ⊕ A) → ℤ := Sum.elim (fun j ↦ f (C j)) (Sum.elim u (-ℓ))
  have hN_mulVec : ∀ (z : A → ℝ) (k : Fin d ⊕ (A ⊕ A)),
      ((N.map (Int.cast : ℤ → ℝ)) *ᵥ z) k = match k with
        | Sum.inl j => netCutFlow D z (C j)
        | Sum.inr (Sum.inl a) => z a
        | Sum.inr (Sum.inr a) => -z a := by
    intro z k
    have hMmap : M.map (Int.cast : ℤ → ℝ) = cutIncidenceMatrix (R := ℝ) D C := by ext j a; simp [M]
    have h1map : (1 : Matrix A A ℤ).map (Int.cast : ℤ → ℝ) = (1 : Matrix A A ℝ) := by
      ext a₁ a₂; by_cases h : a₁ = a₂ <;> simp [Matrix.one_apply, h]
    have hn1map : (-(1 : Matrix A A ℤ)).map (Int.cast : ℤ → ℝ) = -(1 : Matrix A A ℝ) := by
      rw [Matrix.map_neg _ Int.cast_neg, h1map]
    simp only [N, Matrix.fromRows_map, Matrix.fromRows_mulVec, hMmap, h1map, hn1map]
    rcases k with j | (a | a) <;> simp [cutIncidenceMatrix_mulVec, Matrix.neg_mulVec]
  let Q : Set (A → ℝ) := (N.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun k ↦ (b k : ℝ))
  have hQ_mem : ∀ z : A → ℝ, z ∈ Q ↔
      (∀ a : A, ℓR a ≤ z a ∧ z a ≤ uR a) ∧ ∀ j : Fin d, netCutFlow D z (C j) ≤ fR (C j) := by
    intro z; rw [Matrix.mem_halfspacePolyhedron_iff]
    refine ⟨fun hz ↦ ⟨fun a ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩, ?_⟩
    · simpa [hN_mulVec, b, ℓR] using hz (Sum.inr (Sum.inr a))
    · simpa [hN_mulVec, b, uR] using hz (Sum.inr (Sum.inl a))
    · simpa [hN_mulVec, b, fR] using hz (Sum.inl j)
    · rintro ⟨hlu, hC⟩ (j | (a | a)) <;> rw [hN_mulVec]
      · simpa [b, fR] using hC j
      · simpa [b, uR] using (hlu a).2
      · simpa [b, ℓR] using (hlu a).1
  have hy_Q : y ∈ Set.extremePoints ℝ Q := by
    rw [Matrix.mem_extremePoints_halfspacePolyhedron_iff]
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rw [hQ_mem]; exact ⟨(mem_boxSubmodularFlowPolyhedron_iff.mp hy_mem).1, fun j ↦ hy_mem.1 (C j)⟩
    · obtain ⟨_, hker⟩ := (mem_extremePoints_boxSubmodularFlowPolyhedron_iff D fR ℓR uR y).mp hy
      refine hker w (fun a ha ↦ ?_) (hC_span w fun j ↦ ?_)
      · rcases ha with ha | ha
        · have hact : ((N.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inr (Sum.inr a)) =
              ((b (Sum.inr (Sum.inr a)) : ℤ) : ℝ) := by
            rw [hN_mulVec]; simpa [b, ℓR] using congrArg Neg.neg ha
          simpa [hN_mulVec] using hw (Sum.inr (Sum.inr a)) hact
        · have hact : ((N.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inr (Sum.inl a)) =
              ((b (Sum.inr (Sum.inl a)) : ℤ) : ℝ) := by
            rw [hN_mulVec]; simpa [b, uR] using ha
          simpa [hN_mulVec] using hw (Sum.inr (Sum.inl a)) hact
      · have hact : ((N.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl j) =
            ((b (Sum.inl j) : ℤ) : ℝ) := by
          rw [hN_mulVec]; simpa [b, fR] using isTightCut_iff.mp (hC_tight j)
        simpa [hN_mulVec] using hw (Sum.inl j) hact
  exact hN_tu.extremePoints_halfspacePolyhedron_subset_intPoints b hy_Q

/-- **Integer-Hull Exactness for Box-Constrained Submodular Flow Polyhedra**: for any finite
directed multigraph `D = (V, A)`, integer-valued submodular `f : Finset V → ℤ`, and integer
bounds `ℓ, u : A → ℤ`, `integerHull (P(D, f_ℝ, ℓ_ℝ, u_ℝ)) = P(D, f_ℝ, ℓ_ℝ, u_ℝ)` (including when
the polyhedron is empty). -/
theorem integerHull_boxSubmodularFlowPolyhedron_eq {V A : Type*}
    [Finite V] [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A)
    {f : Finset V → ℤ} (hf : TauCeti.IsSubmodular f) (ℓ u : A → ℤ) :
    integerHull (boxSubmodularFlowPolyhedron D
      (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ))) =
    boxSubmodularFlowPolyhedron D
      (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ)) := by
  let P := boxSubmodularFlowPolyhedron D
    (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ))
  refine le_antisymm (integerHull_subset_of_convex (convex_boxSubmodularFlowPolyhedron D _ _ _)) ?_
  calc
    P = convexHull ℝ (Set.extremePoints ℝ P) :=
      (convexHull_extremePoints_boxSubmodularFlowPolyhedron D _ _ _).symm
    _ ⊆ convexHull ℝ (P ∩ intPoints A) :=
      convexHull_mono fun y hy ↦
        ⟨hy.1, extremePoints_boxSubmodularFlowPolyhedron_subset_intPoints D hf ℓ u hy⟩

/-- **Integral Linear Maximization over Submodular Flows**: whenever
`boxSubmodularFlowPolyhedron D f_ℝ ℓ_ℝ u_ℝ` is nonempty for submodular `f : Finset V → ℤ` and
`ℓ, u : A → ℤ`, every real linear objective `y ↦ ∑ a, c a * y a` attains its maximum at an
integral submodular flow. -/
theorem exists_mem_intPoints_isMaxOn_boxSubmodularFlowPolyhedron {V A : Type*}
    [Finite V] [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A)
    {f : Finset V → ℤ} (hf : TauCeti.IsSubmodular f) (ℓ u : A → ℤ)
    (hne : (boxSubmodularFlowPolyhedron D
      (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ))).Nonempty)
    (c : A → ℝ) :
    ∃ z ∈ boxSubmodularFlowPolyhedron D
      (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ)) ∩ intPoints A,
      IsMaxOn (fun y ↦ ∑ a : A, c a * y a)
        (boxSubmodularFlowPolyhedron D
          (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ))) z :=
  let ⟨z, hz, hm⟩ := exists_mem_extremePoints_isMaxOn_boxSubmodularFlowPolyhedron D hne c
  ⟨z, ⟨hz.1, extremePoints_boxSubmodularFlowPolyhedron_subset_intPoints D hf ℓ u hz⟩, hm⟩

/-- **Integral Linear Minimization over Submodular Flows**: whenever
`boxSubmodularFlowPolyhedron D f_ℝ ℓ_ℝ u_ℝ` is nonempty for submodular `f : Finset V → ℤ` and
`ℓ, u : A → ℤ`, every real linear objective `y ↦ ∑ a, c a * y a` attains its minimum at an
integral submodular flow. -/
theorem exists_mem_intPoints_isMinOn_boxSubmodularFlowPolyhedron {V A : Type*}
    [Finite V] [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A)
    {f : Finset V → ℤ} (hf : TauCeti.IsSubmodular f) (ℓ u : A → ℤ)
    (hne : (boxSubmodularFlowPolyhedron D
      (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ))).Nonempty)
    (c : A → ℝ) :
    ∃ z ∈ boxSubmodularFlowPolyhedron D
      (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ)) ∩ intPoints A,
      IsMinOn (fun y ↦ ∑ a : A, c a * y a)
        (boxSubmodularFlowPolyhedron D
          (fun U ↦ (f U : ℝ)) (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ))) z :=
  let ⟨z, hz, hm⟩ := exists_mem_extremePoints_isMinOn_boxSubmodularFlowPolyhedron D hne c
  ⟨z, ⟨hz.1, extremePoints_boxSubmodularFlowPolyhedron_subset_intPoints D hf ℓ u hz⟩, hm⟩

end BoxIntegrality

/-! ### 5. Specializations to box-constrained circulations and submodular base polyhedra -/

section Specializations

/-- The box-constrained circulation polytope
`{y : A → K | (∀ a, ℓ a ≤ y a ∧ y a ≤ u a) ∧ ∀ v, vertexNetOutflow D y v = 0}`. -/
@[expose] def boxCirculationPolytope {V A K : Type*} [Fintype A] [DecidableEq V] [AddCommGroup K]
    [LE K] (D : DirectedMultigraph V A) (ℓ u : A → K) : Set (A → K) :=
  {y | (∀ a : A, ℓ a ≤ y a ∧ y a ≤ u a) ∧ ∀ v : V, vertexNetOutflow D y v = 0}

/-- Membership characterization for `PaperLib.Optimization.boxCirculationPolytope`. -/
@[grind =] theorem mem_boxCirculationPolytope_iff {V A K : Type*} [Fintype A] [DecidableEq V]
    [AddCommGroup K] [LE K] {D : DirectedMultigraph V A} {ℓ u y : A → K} :
    y ∈ boxCirculationPolytope D ℓ u ↔
      (∀ a : A, ℓ a ≤ y a ∧ y a ≤ u a) ∧ ∀ v : V, vertexNetOutflow D y v = 0 := Iff.rfl

/-- Taking `f ≡ 0` identifies `boxSubmodularFlowPolyhedron D 0 ℓ u` with
`boxCirculationPolytope D ℓ u`. -/
theorem boxSubmodularFlowPolyhedron_zero_eq_boxCirculationPolytope {V A K : Type*}
    [Finite V] [Fintype A] [DecidableEq V] [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] (D : DirectedMultigraph V A) (ℓ u : A → K) :
    boxSubmodularFlowPolyhedron D (0 : Finset V → K) ℓ u = boxCirculationPolytope D ℓ u := by
  have := Fintype.ofFinite V
  ext y
  rw [mem_boxSubmodularFlowPolyhedron_iff, mem_boxCirculationPolytope_iff]
  refine and_congr_right fun _ ↦ ⟨fun hy v ↦ ?_, fun hy U ↦ ?_⟩
  · have hpos : vertexNetOutflow D y v ≤ 0 := by
      simpa [netCutFlow_eq_sum_vertexNetOutflow] using hy {v}
    have hneg : -vertexNetOutflow D y v ≤ 0 := by
      have h := hy ({v}ᶜ)
      rwa [netCutFlow_compl, netCutFlow_eq_sum_vertexNetOutflow, Finset.sum_singleton] at h
    exact le_antisymm hpos (neg_nonpos.mp hneg)
  · simp [netCutFlow_eq_sum_vertexNetOutflow, hy]

/-- Every extreme point of a box-constrained circulation polytope with integer bounds is
integral. -/
theorem extremePoints_boxCirculationPolytope_subset_intPoints {V A : Type*}
    [Finite V] [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A) (ℓ u : A → ℤ) :
    Set.extremePoints ℝ
      (boxCirculationPolytope D (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ))) ⊆ intPoints A := by
  have hzero : TauCeti.IsSubmodular (0 : Finset V → ℤ) :=
    (TauCeti.isSubmodular_def _).mpr fun _ _ ↦ by simp
  rw [← boxSubmodularFlowPolyhedron_zero_eq_boxCirculationPolytope D,
    show (0 : Finset V → ℝ) = fun _ : Finset V ↦ ((0 : ℤ) : ℝ) from by ext; simp]
  exact extremePoints_boxSubmodularFlowPolyhedron_subset_intPoints D hzero ℓ u

/-- The star directed multigraph `D_E` on vertex set `Option E` (`none` as root `r`, `some e` for
`e : E`) and arc set `E` with `src e = some e` and `tgt e = none`. -/
@[expose] def basePolyhedronStarDigraph (E : Type*) : DirectedMultigraph (Option E) E where
  src := Option.some
  tgt _ := none

private def optionSlice {E : Type*} [Fintype E] [DecidableEq E] (U : Finset (Option E)) :
    Finset E :=
  Finset.univ.filter fun e : E ↦ some e ∈ U

private lemma optionSlice_union {E : Type*} [Fintype E] [DecidableEq E]
    (S T : Finset (Option E)) :
    optionSlice (S ∪ T) = optionSlice S ∪ optionSlice T := by ext e; simp [optionSlice]

private lemma optionSlice_inter {E : Type*} [Fintype E] [DecidableEq E]
    (S T : Finset (Option E)) :
    optionSlice (S ∩ T) = optionSlice S ∩ optionSlice T := by ext e; simp [optionSlice]

/-- Cut function on `Finset (Option E)` induced by `g : Finset E → K`:
`g (U ∩ E)` if `none ∉ U`, and `g (U ∩ E) - g E` if `none ∈ U`. -/
@[expose] def basePolyhedronCutFn {E K : Type*} [Fintype E] [DecidableEq E] [Sub K]
    (g : Finset E → K) (U : Finset (Option E)) : K :=
  if none ∈ U then g (Finset.univ.filter fun e : E ↦ some e ∈ U) - g Finset.univ
  else g (Finset.univ.filter fun e : E ↦ some e ∈ U)

private lemma basePolyhedronCutFn_eq {E K : Type*} [Fintype E] [DecidableEq E] [Sub K]
    (g : Finset E → K) (U : Finset (Option E)) :
    basePolyhedronCutFn g U =
      if none ∈ U then g (optionSlice U) - g Finset.univ else g (optionSlice U) := rfl

/-- Submodularity of `g : Finset E → K` transfers to `basePolyhedronCutFn g`. -/
theorem isSubmodular_basePolyhedronCutFn {E K : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    {g : Finset E → K} (hg : TauCeti.IsSubmodular g) :
    TauCeti.IsSubmodular (basePolyhedronCutFn g) := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  let c : Finset (Option E) → K := fun U ↦ if none ∈ U then g Finset.univ else 0
  have hfn : ∀ U, basePolyhedronCutFn g U = g (optionSlice U) - c U := fun U ↦ by
    by_cases hU : none ∈ U <;> simp [basePolyhedronCutFn_eq, c, hU]
  have hmod : c (S ∪ T) + c (S ∩ T) = c S + c T := by
    by_cases hS : none ∈ S <;> by_cases hT : none ∈ T <;> simp [c, hS, hT, add_comm]
  have hgST := hg.apply (optionSlice S) (optionSlice T)
  rw [hfn, hfn, hfn, hfn, optionSlice_union, optionSlice_inter]
  calc
    (g (optionSlice S ∪ optionSlice T) - c (S ∪ T)) +
        (g (optionSlice S ∩ optionSlice T) - c (S ∩ T)) =
      (g (optionSlice S ∪ optionSlice T) + g (optionSlice S ∩ optionSlice T)) -
        (c (S ∪ T) + c (S ∩ T)) := by abel
    _ = (g (optionSlice S ∪ optionSlice T) + g (optionSlice S ∩ optionSlice T)) -
        (c S + c T) := by rw [hmod]
    _ ≤ (g (optionSlice S) + g (optionSlice T)) - (c S + c T) := sub_le_sub_right hgST _
    _ = (g (optionSlice S) - c S) + (g (optionSlice T) - c T) := by abel

/-- For any `g : Finset E → K` with `g ∅ = 0`, the submodular flow polyhedron of
`(basePolyhedronStarDigraph E, basePolyhedronCutFn g)` coincides with `basePolyhedron g`. -/
theorem submodularFlowPolyhedron_basePolyhedronStarDigraph_eq {E K : Type*}
    [Fintype E] [DecidableEq E] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    {g : Finset E → K} (hg0 : g ∅ = 0) :
    submodularFlowPolyhedron (basePolyhedronStarDigraph E) (basePolyhedronCutFn g) =
      basePolyhedron g := by
  classical
  have hrho_notMem : ∀ (y : E → K) {U : Finset (Option E)}, none ∉ U →
      netCutFlow (basePolyhedronStarDigraph E) y U = ∑ e ∈ optionSlice U, y e := by
    intro y U hU
    have hout : outCut (basePolyhedronStarDigraph E) U = optionSlice U := by
      ext e; simp [basePolyhedronStarDigraph, optionSlice, hU]
    have hin : inCut (basePolyhedronStarDigraph E) U = ∅ := by
      ext e; simp [basePolyhedronStarDigraph, hU]
    simp [netCutFlow_def, hout, hin]
  have hrho_mem : ∀ (y : E → K) {U : Finset (Option E)}, none ∈ U →
      netCutFlow (basePolyhedronStarDigraph E) y U = (∑ e ∈ optionSlice U, y e) - ∑ e : E, y e := by
    intro y U hU
    have hout : outCut (basePolyhedronStarDigraph E) U = ∅ := by
      ext e; simp [basePolyhedronStarDigraph, hU]
    have hin : inCut (basePolyhedronStarDigraph E) U =
        Finset.univ.filter (fun e : E ↦ some e ∉ U) := by
      ext e; simp [basePolyhedronStarDigraph, hU]
    rw [netCutFlow_def, hout, hin, Finset.sum_empty, zero_sub]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E)
      (fun e ↦ some e ∈ U) y
    rw [← eq_sub_iff_add_eq'] at hpart; rw [hpart, neg_sub]; rfl
  ext y
  rw [mem_submodularFlowPolyhedron_iff, mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
  refine ⟨fun hy ↦ ⟨fun S ↦ ?_, le_antisymm ?_ ?_⟩, ?_⟩
  · have hUn : none ∉ S.image Option.some := by simp
    have hUE : optionSlice (S.image Option.some) = S := by ext e; simp [optionSlice]
    simpa [hrho_notMem y hUn, basePolyhedronCutFn_eq, hUn, hUE] using hy (S.image Option.some)
  · have hUn : none ∉ (Finset.univ : Finset E).image Option.some := by simp
    have hUE : optionSlice ((Finset.univ : Finset E).image Option.some) = Finset.univ := by
      ext e; simp [optionSlice]
    simpa [hrho_notMem y hUn, basePolyhedronCutFn_eq, hUn, hUE] using
      hy ((Finset.univ : Finset E).image Option.some)
  · have hU : none ∈ ({none} : Finset (Option E)) := by simp
    have hUE : optionSlice ({none} : Finset (Option E)) = ∅ := by ext e; simp [optionSlice]
    simpa [hrho_mem y hU, basePolyhedronCutFn_eq, hU, hUE, hg0] using hy {none}
  · rintro ⟨hy_ext, hy_univ⟩ U
    by_cases hU : none ∈ U
    · simp only [hrho_mem y hU, basePolyhedronCutFn_eq, hU, ↓reduceIte, hy_univ]
      exact sub_le_sub_right (hy_ext _) (g Finset.univ)
    · simp only [hrho_notMem y hU, basePolyhedronCutFn_eq, hU, ↓reduceIte]; exact hy_ext _

end Specializations

/-! ### 6. Positive parallel-arc, empty-polytope, and non-submodular sharpness witnesses -/

section Witnesses

/-- Concrete `3`-vertex, `4`-arc directed multigraph with parallel arcs `0, 1 : 0 → 1`. -/
@[expose] def parallelArcWitnessDigraph : DirectedMultigraph (Fin 3) (Fin 4) where
  src := ![0, 0, 1, 2]
  tgt := ![1, 1, 2, 0]

/-- Submodular cap function `U ↦ min (U.card : ℤ) 2` on `Finset (Fin 3)`. -/
@[expose] def uniformCapTwoFinThree (U : Finset (Fin 3)) : ℤ := min (U.card : ℤ) 2

/-- `uniformCapTwoFinThree` is submodular on `Finset (Fin 3)`. -/
theorem isSubmodular_uniformCapTwoFinThree : TauCeti.IsSubmodular uniformCapTwoFinThree := by
  rw [TauCeti.isSubmodular_def]; intro S T
  have := Finset.card_union_add_card_inter S T
  have : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
  have : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
  simp only [uniformCapTwoFinThree]; omega

private lemma parallelArcWitness_outflow (v : Fin 3) :
    vertexNetOutflow parallelArcWitnessDigraph ![(1 : ℝ), 0, 2, 0] v =
      (![1, 1, -2] : Fin 3 → ℝ) v := by
  rw [vertexNetOutflow_def, DirectedMultigraph.outEdges_def, DirectedMultigraph.inEdges_def,
    Finset.sum_filter, Finset.sum_filter]
  fin_cases v <;> simp [parallelArcWitnessDigraph, Fin.sum_univ_four]
  norm_num

/-- Positive witness with parallel arcs: `y* = (1, 0, 2, 0)` is an interior-to-box integral
extreme point of `boxSubmodularFlowPolyhedron parallelArcWitnessDigraph uniformCapTwoFinThree l u`
with `l = (0, 0, 0, 0)` and `u = (2, 1, 3, 1)`, and the polytope equals its integer hull. -/
theorem parallelArcWitness_extreme_and_integerHull :
    let l : Fin 4 → ℤ := ![0, 0, 0, 0]
    let u : Fin 4 → ℤ := ![2, 1, 3, 1]
    let yStar : Fin 4 → ℝ := ![(1 : ℝ), 0, 2, 0]
    let P := boxSubmodularFlowPolyhedron parallelArcWitnessDigraph
      (fun U ↦ (uniformCapTwoFinThree U : ℝ)) (fun a ↦ (l a : ℝ)) (fun a ↦ (u a : ℝ))
    yStar ∈ Set.extremePoints ℝ P ∩ intPoints (Fin 4) ∧
      integerHull P = P ∧ (yStar 0 > (l 0 : ℝ) ∧ yStar 0 < (u 0 : ℝ)) := by
  intro l u yStar P
  have hy_mem : yStar ∈ P := by
    rw [mem_boxSubmodularFlowPolyhedron_iff]
    refine ⟨fun a ↦ by fin_cases a <;> norm_num [yStar, l, u], fun U ↦ ?_⟩
    rw [netCutFlow_eq_sum_vertexNetOutflow]
    dsimp only [yStar]; simp_rw [parallelArcWitness_outflow]
    have hle : ∀ v : Fin 3, (![1, 1, -2] : Fin 3 → ℝ) v ≤ 1 := fun v ↦ by fin_cases v <;> norm_num
    have hsum1 : ∑ v ∈ U, (![1, 1, -2] : Fin 3 → ℝ) v ≤ (U.card : ℝ) :=
      (Finset.sum_le_sum fun v _ ↦ hle v).trans_eq (by simp)
    have hsum2 : ∑ v ∈ U, (![1, 1, -2] : Fin 3 → ℝ) v ≤ 2 := by
      by_cases h2 : (2 : Fin 3) ∈ U
      · rw [← Finset.insert_erase h2, Finset.sum_insert (Finset.notMem_erase 2 U)]
        have hrest : ∑ v ∈ U.erase 2, (![1, 1, -2] : Fin 3 → ℝ) v ≤ ((U.erase 2).card : ℝ) :=
          (Finset.sum_le_sum fun v _ ↦ hle v).trans_eq (by simp)
        have hcr : ((U.erase 2).card : ℝ) ≤ 3 := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
        have h2v : (![1, 1, -2] : Fin 3 → ℝ) 2 = -2 := by norm_num
        linarith
      · have hsub : U ⊆ ({0, 1} : Finset (Fin 3)) := fun v hv ↦ by fin_cases v <;> simp_all
        have hc : (U.card : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_le_card hsub).trans (by decide)
        linarith
    simp only [uniformCapTwoFinThree]
    rcases le_or_gt U.card 2 with hc | hc
    · rw [min_eq_left (by omega)]; exact hsum1
    · rw [min_eq_right (by omega)]; exact hsum2
  have hy_ext : yStar ∈ Set.extremePoints ℝ P := by
    rw [mem_extremePoints_boxSubmodularFlowPolyhedron_iff]
    refine ⟨hy_mem, fun w ha hU ↦ ?_⟩
    have hw1 : w 1 = 0 := ha 1 (Or.inl (by simp [yStar, l]))
    have hw3 : w 3 = 0 := ha 3 (Or.inl (by simp [yStar, l]))
    have htight : ∀ v : Fin 3, (![1, 1, -2] : Fin 3 → ℝ) v = 1 →
        ({v} : Finset (Fin 3)) ∈ tightCuts parallelArcWitnessDigraph
          (fun U ↦ (uniformCapTwoFinThree U : ℝ)) yStar := fun v hv ↦ by
      rw [mem_tightCuts_iff, isTightCut_iff, netCutFlow_eq_sum_vertexNetOutflow,
        Finset.sum_singleton, parallelArcWitness_outflow, hv]
      norm_num [uniformCapTwoFinThree]
    have hU0 := hU {0} (htight 0 (by norm_num)); have hU1 := hU {1} (htight 1 (by norm_num))
    simp only [netCutFlow_def, outCut_def, inCut_def, parallelArcWitnessDigraph,
      Finset.sum_filter, Fin.sum_univ_four] at hU0 hU1
    norm_num at hU0 hU1
    ext i; simp only [Pi.zero_apply]; fin_cases i <;> (dsimp; linarith)
  exact ⟨⟨hy_ext, mem_intPoints_iff.mpr fun i ↦
      ⟨![1, 0, 2, 0] i, by fin_cases i <;> norm_num [yStar]⟩⟩,
    integerHull_boxSubmodularFlowPolyhedron_eq parallelArcWitnessDigraph
      isSubmodular_uniformCapTwoFinThree l u,
    by norm_num [yStar, l, u]⟩

/-- Empty-polytope boundary witness: for `f ≡ -1`, `0 ≤ -1` at `U = ∅` makes the submodular flow
polyhedron empty, and its integer hull coincides with itself. -/
theorem boxSubmodularFlowPolyhedron_const_negOne_eq_empty {V A : Type*}
    [Fintype A] [DecidableEq V] (D : DirectedMultigraph V A) (ℓ u : A → ℤ) :
    let P := boxSubmodularFlowPolyhedron D (fun _ ↦ ((-1 : ℤ) : ℝ))
      (fun a ↦ (ℓ a : ℝ)) (fun a ↦ (u a : ℝ))
    P = ∅ ∧ integerHull P = P := by
  intro P
  have hP : P = ∅ := by
    ext y; simp only [P, Set.mem_empty_iff_false, iff_false]
    intro hy; have h0 := (mem_boxSubmodularFlowPolyhedron_iff.mp hy).2 ∅
    simp only [netCutFlow_empty] at h0; norm_num at h0
  exact ⟨hP, hP ▸ integerHull_empty⟩

/-- Three-star directed multigraph on `Fin 4` with arc set `Fin 3` (`i ↦ 3`). -/
@[expose] def threeStarDigraph : DirectedMultigraph (Fin 4) (Fin 3) where
  src i := i.castSucc
  tgt _ := 3

/-- Non-submodular monotone set function on `Finset (Fin 4)` witnessing the sharpness of the
submodularity hypothesis in the Edmonds–Giles theorem. -/
@[expose] def nonSubmodularStarCap (U : Finset (Fin 4)) : ℤ :=
  let c := (U.filter fun v : Fin 4 ↦ v.val < 3).card
  if c = 0 then 0 else if c = 3 then 2 else 1

/-- `nonSubmodularStarCap` vanishes on `∅`, is monotone, and is not submodular. -/
theorem nonSubmodularStarCap_props :
    nonSubmodularStarCap ∅ = 0 ∧ Monotone nonSubmodularStarCap ∧
      ¬ TauCeti.IsSubmodular nonSubmodularStarCap := by
  refine ⟨by simp [nonSubmodularStarCap], fun S T hST ↦ ?_, fun hsub ↦ ?_⟩
  · have := Finset.card_le_card (Finset.filter_subset_filter (fun v : Fin 4 ↦ v.val < 3) hST)
    have hsub' : T.filter (fun v : Fin 4 ↦ v.val < 3) ⊆ ({0, 1, 2} : Finset (Fin 4)) :=
      fun v hv ↦ by fin_cases v <;> simp_all
    have := (Finset.card_le_card hsub').trans (by decide : ({0, 1, 2} : Finset (Fin 4)).card ≤ 3)
    simp only [nonSubmodularStarCap]; omega
  · have h := hsub.apply ({0, 1} : Finset (Fin 4)) ({0, 2} : Finset (Fin 4))
    have hev : nonSubmodularStarCap ({0, 1} ∪ {0, 2}) + nonSubmodularStarCap ({0, 1} ∩ {0, 2}) = 3 ∧
        nonSubmodularStarCap {0, 1} + nonSubmodularStarCap {0, 2} = 2 := by decide
    omega

private lemma netCutFlow_threeStarDigraph (y : Fin 3 → ℝ) (U : Finset (Fin 4)) :
    netCutFlow threeStarDigraph y U =
      if (3 : Fin 4) ∈ U then -(∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.castSucc ∉ U), y i)
      else ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.castSucc ∈ U), y i := by
  by_cases h3 : (3 : Fin 4) ∈ U <;>
    simp [netCutFlow_def,
      show outCut threeStarDigraph U =
        if (3 : Fin 4) ∈ U then ∅ else Finset.univ.filter (fun i : Fin 3 ↦ i.castSucc ∈ U) from
        by ext i; simp [threeStarDigraph, h3],
      show inCut threeStarDigraph U =
        if (3 : Fin 4) ∈ U then Finset.univ.filter (fun i : Fin 3 ↦ i.castSucc ∉ U) else ∅ from
        by ext i; simp [threeStarDigraph, h3],
      h3]

/-- Sharpness of submodularity on `V = Fin 4`: for `nonSubmodularStarCap` on `threeStarDigraph`
with `[0, 1]^3` bounds, `(1/2, 1/2, 1/2)` is a fractional extreme point and the integer hull
strictly fails to equal the polytope. -/
theorem nonSubmodularStar_fractional_extreme_and_integerHull_ne :
    let l : Fin 3 → ℤ := 0
    let u : Fin 3 → ℤ := 1
    let yHalf : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let P := boxSubmodularFlowPolyhedron threeStarDigraph
      (fun U ↦ (nonSubmodularStarCap U : ℝ)) (fun a ↦ (l a : ℝ)) (fun a ↦ (u a : ℝ))
    yHalf ∈ Set.extremePoints ℝ P \ intPoints (Fin 3) ∧ integerHull P ≠ P := by
  intro l u yHalf P
  have hy_mem : yHalf ∈ P := by
    rw [mem_boxSubmodularFlowPolyhedron_iff]
    refine ⟨fun _ ↦ by norm_num [yHalf, l, u], fun U ↦ ?_⟩
    rw [netCutFlow_threeStarDigraph]
    split_ifs with h3
    · have hneg : -(∑ _i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.castSucc ∉ U),
          (1 / 2 : ℝ)) ≤ 0 := neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ by norm_num)
      exact hneg.trans <| by
        exact_mod_cast (by simp only [nonSubmodularStarCap]; split_ifs <;> omega :
          (0 : ℤ) ≤ nonSubmodularStarCap U)
    · have hcard_eq : (Finset.univ.filter (fun i : Fin 3 ↦ i.castSucc ∈ U)).card =
          (U.filter fun v : Fin 4 ↦ v.val < 3).card :=
        Finset.card_bij (fun i _ ↦ i.castSucc)
          (fun i hi ↦ by rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.2, i.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective 3 h)
          (fun v hv ↦ by
            rw [Finset.mem_filter] at hv
            exact ⟨⟨v.val, hv.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩, rfl⟩)
      rw [show (∑ _i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.castSucc ∈ U), yHalf _i) =
          ((U.filter fun v : Fin 4 ↦ v.val < 3).card : ℝ) / 2 by
        simp [yHalf, hcard_eq, div_eq_mul_inv]]
      have hsub' : U.filter (fun v : Fin 4 ↦ v.val < 3) ⊆ ({0, 1, 2} : Finset (Fin 4)) :=
        fun v hv ↦ by fin_cases v <;> simp_all
      have hc :=
        (Finset.card_le_card hsub').trans (by decide : ({0, 1, 2} : Finset (Fin 4)).card ≤ 3)
      simp only [nonSubmodularStarCap]
      split_ifs with h0 h3c
      · simp [h0]
      · norm_num [h3c]
      · have : ((U.filter fun v : Fin 4 ↦ v.val < 3).card : ℝ) ≤ 2 := by exact_mod_cast (by omega)
        linarith
  have hy_ext : yHalf ∈ Set.extremePoints ℝ P := by
    rw [mem_extremePoints_boxSubmodularFlowPolyhedron_iff]
    refine ⟨hy_mem, fun w _ hU ↦ ?_⟩
    have htight : ∀ S : Finset (Fin 4), (3 : Fin 4) ∉ S →
        (Finset.univ.filter fun i : Fin 3 ↦ i.castSucc ∈ S).card = 2 →
        nonSubmodularStarCap S = 1 → S ∈ tightCuts threeStarDigraph
          (fun U ↦ (nonSubmodularStarCap U : ℝ)) yHalf := fun S h3 hcard hcap ↦ by
      rw [mem_tightCuts_iff, isTightCut_iff, netCutFlow_threeStarDigraph]
      simp only [h3, ↓reduceIte, yHalf, Finset.sum_const, hcard, nsmul_eq_mul, hcap]; norm_num
    have hw01 := hU {0, 1} (htight {0, 1} (by decide) (by decide) (by decide))
    have hw02 := hU {0, 2} (htight {0, 2} (by decide) (by decide) (by decide))
    have hw12 := hU {1, 2} (htight {1, 2} (by decide) (by decide) (by decide))
    simp only [netCutFlow_threeStarDigraph,
      (by decide : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))),
      (by decide : (3 : Fin 4) ∉ ({0, 2} : Finset (Fin 4))),
      (by decide : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      ↓reduceIte, Finset.sum_filter, Fin.sum_univ_three] at hw01 hw02 hw12
    norm_num at hw01 hw02 hw12
    ext i; simp only [Pi.zero_apply]; fin_cases i <;> (dsimp; linarith)
  have hy_not_int : yHalf ∉ intPoints (Fin 3) := by
    rw [mem_intPoints_iff]; intro h; obtain ⟨z0, hz0⟩ := h 0
    have h1 : (0 : ℤ) < z0 := Int.cast_pos.mp (by rw [hz0]; norm_num [yHalf])
    have h2 : z0 < 1 := by exact_mod_cast (by rw [hz0]; norm_num [yHalf] : (z0 : ℝ) < (1 : ℤ))
    omega
  refine ⟨⟨hy_ext, hy_not_int⟩, fun heq ↦ ?_⟩
  have hmem_hull : yHalf ∈ integerHull P := by rw [heq]; exact hy_mem
  have hsub : P ∩ intPoints (Fin 3) ⊆ {y : Fin 3 → ℝ | y 0 + y 1 + y 2 ≤ 1} := by
    rintro z ⟨hzP, zInt, rfl⟩
    have hz_box := (mem_boxSubmodularFlowPolyhedron_iff.mp hzP).1
    have hz_cut := (mem_boxSubmodularFlowPolyhedron_iff.mp hzP).2
    have hpair : ∀ S : Finset (Fin 4), (3 : Fin 4) ∉ S → nonSubmodularStarCap S = 1 →
        (∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.castSucc ∈ S), (zInt i : ℝ)) ≤ 1 := by
      intro S h3 hcap; have h := hz_cut S
      rw [netCutFlow_threeStarDigraph] at h; simpa [h3, hcap] using h
    have h01 : zInt 0 + zInt 1 ≤ 1 := by
      have h := hpair {0, 1} (by decide) (by decide)
      rw [Finset.sum_filter, Fin.sum_univ_three] at h
      exact_mod_cast (by simpa using h : ((zInt 0 + zInt 1 : ℤ) : ℝ) ≤ 1)
    have h02 : zInt 0 + zInt 2 ≤ 1 := by
      have h := hpair {0, 2} (by decide) (by decide)
      rw [Finset.sum_filter, Fin.sum_univ_three] at h
      exact_mod_cast (by simpa using h : ((zInt 0 + zInt 2 : ℤ) : ℝ) ≤ 1)
    have h12 : zInt 1 + zInt 2 ≤ 1 := by
      have h := hpair {1, 2} (by decide) (by decide)
      rw [Finset.sum_filter, Fin.sum_univ_three] at h
      exact_mod_cast (by simpa using h : ((zInt 1 + zInt 2 : ℤ) : ℝ) ≤ 1)
    have hz_nonneg : ∀ i, 0 ≤ zInt i := fun i ↦ by
      have hi := (hz_box i).1; simp only [Pi.intCastAddMonoidHom_apply] at hi
      simpa [l] using (Int.cast_le.mp hi : l i ≤ zInt i)
    simp only [Set.mem_ofPred_eq, Pi.intCastAddMonoidHom_apply]
    exact_mod_cast (by have := hz_nonneg 0; have := hz_nonneg 1; have := hz_nonneg 2; omega :
      zInt 0 + zInt 1 + zInt 2 ≤ 1)
  have hconv : Convex ℝ {y : Fin 3 → ℝ | y 0 + y 1 + y 2 ≤ 1} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢; nlinarith
  have hbound : yHalf 0 + yHalf 1 + yHalf 2 ≤ 1 := convexHull_min hsub hconv hmem_hull
  norm_num [yHalf] at hbound

end Witnesses

end PaperLib.Optimization
