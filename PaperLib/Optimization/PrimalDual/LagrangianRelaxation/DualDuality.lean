/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Separable Finite-Feasible Lagrangian Relaxation and Duality

This module develops the structural duality theory of separable Lagrangian relaxation for a finite
family of subsystems indexed by `ι`, with finite subsystem feasible sets `P.feasible i`
(`Finset (X i)`) and additive coupling maps `P.coupling i : X i → E` into a real inner product
space `E`.

Dualizing the coupling constraint `∑ i, P.coupling i (x i) = P.rhs` with a multiplier `lam : E`
splits the global Lagrangian `P.lagrangian x lam = P.primalObj x + ⟪lam, P.couplingResidual x⟫_ℝ`
additively across subsystems, so the Lagrangian dual function
`P.dualFun lam = sInf ((fun x ↦ P.lagrangian x lam) '' P.feasibleProd)` attains its minimum and
decomposes into independent subsystem dual problems. Even for discrete nonconvex subsystem feasible
sets, `P.dualFun` is concave on `Set.univ` and globally Lipschitz continuous with explicit constant
bounded by the maximal coupling residual norm, every feasible point yields a surrogate support
inequality, and every relaxed minimizer provides a convex subgradient of `-P.dualFun` in the
canonical `TauCeti.subdifferential (innerₗ E)` carrier.

We also formalize the coordinatewise nonnegative slack-variable reformulation of inequality
constraints on `EuclideanSpace ℝ (Fin m)`—showing that boundedness below of the slack-relaxed
Lagrangian characterizes multiplier nonnegativity—together with an explicit two-subsystem finite
separable integer program on `EuclideanSpace ℝ (Fin 1)` witnessing a strict positive duality gap
and nondifferentiability at its unique dual optimum.

## Main definitions

* `PaperLib.Optimization.SeparableProgram`: separable finite-feasible optimization program with
  subsystem objectives `obj`, coupling maps `coupling`, target `rhs`, and finite feasible sets
  `feasible`.
* `PaperLib.Optimization.SeparableProgram.feasibleProd`: product subsystem feasible set
  `∏ i, P.feasible i`.
* `PaperLib.Optimization.SeparableProgram.primalObj`: joint primal objective
  `∑ i, P.obj i (x i)`.
* `PaperLib.Optimization.SeparableProgram.couplingResidual`: additive coupling residual
  `(∑ i, P.coupling i (x i)) - P.rhs`.
* `PaperLib.Optimization.SeparableProgram.IsPrimalFeasible`: primal feasibility predicate
  (`x ∈ P.feasibleProd ∧ P.couplingResidual x = 0`).
* `PaperLib.Optimization.SeparableProgram.subLagrangian`,
  `PaperLib.Optimization.SeparableProgram.lagrangian`: subsystem and global Lagrangians.
* `PaperLib.Optimization.SeparableProgram.subDualFun`,
  `PaperLib.Optimization.SeparableProgram.dualFun`: subsystem and global Lagrangian dual functions.
* `PaperLib.Optimization.SeparableProgram.IsRelaxedMin`,
  `PaperLib.Optimization.SeparableProgram.IsDualOptimal`: relaxed minimizer and dual optimality
  predicates.
* `PaperLib.Optimization.dualityGapWitnessProgram`: concrete two-subsystem finite separable
  integer program over `EuclideanSpace ℝ (Fin 1)`.

## Main results

* **Separable decomposition, attainment, and weak duality**:
  `PaperLib.Optimization.SeparableProgram.lagrangian_eq_neg_inner_add_sum_subLagrangian`,
  `PaperLib.Optimization.SeparableProgram.lagrangian_sub_lagrangian`,
  `PaperLib.Optimization.SeparableProgram.lagrangian_eq_primalObj_of_residual_zero`,
  `PaperLib.Optimization.SeparableProgram.exists_mem_feasible_subLagrangian_eq_subDualFun`,
  `PaperLib.Optimization.SeparableProgram.exists_mem_feasibleProd_lagrangian_eq_dualFun`,
  `PaperLib.Optimization.SeparableProgram.dualFun_eq_neg_inner_add_sum_subDualFun`,
  `PaperLib.Optimization.SeparableProgram.isRelaxedMin_iff_forall_subMin`,
  `PaperLib.Optimization.SeparableProgram.dualFun_le_primalObj`,
  `PaperLib.Optimization.SeparableProgram.isDualOptimal_and_primalMin_of_dualFun_eq_primalObj`.
* **Concavity and global Lipschitz continuity**:
  `PaperLib.Optimization.SeparableProgram.concaveOn_dualFun`,
  `PaperLib.Optimization.SeparableProgram.convexOn_neg_dualFun`,
  `PaperLib.Optimization.SeparableProgram.abs_dualFun_sub_le`,
  `PaperLib.Optimization.SeparableProgram.lipschitzWith_dualFun`,
  `PaperLib.Optimization.SeparableProgram.continuous_dualFun`.
* **Supergradients, surrogate support, and nonzero residuals**:
  `PaperLib.Optimization.SeparableProgram.dualFun_sub_lagrangian_le_inner`,
  `PaperLib.Optimization.SeparableProgram.dualFun_sub_le_inner_of_isRelaxedMin`,
  `PaperLib.Optimization.SeparableProgram.neg_couplingResidual_mem_subdifferential_neg_dualFun`,
  `PaperLib.Optimization.SeparableProgram.isDualOptimal_of_isRelaxedMin_of_residual_zero`,
  `PaperLib.Optimization.SeparableProgram.couplingResidual_ne_zero_of_lagrangian_lt_dualFun`.
* **Nonnegative slack-variable reformulation**:
  `PaperLib.Optimization.forall_le_iff_exists_nonneg_add_eq`,
  `PaperLib.Optimization.bddBelow_inner_nonneg_iff`,
  `PaperLib.Optimization.bddBelow_slackLagrangian_iff`,
  `PaperLib.Optimization.sInf_slackLagrangian_eq_dualFun`,
  `PaperLib.Optimization.SeparableProgram.dualFun_le_primalObj_of_le`.
* **Duality-gap and nondifferentiability witness**:
  `PaperLib.Optimization.dualityGapWitnessProgram_feasible_nonempty`,
  `PaperLib.Optimization.dualityGapWitnessProgram_isPrimalFeasible_iff`,
  `PaperLib.Optimization.dualityGapWitnessProgram_primalMin`,
  `PaperLib.Optimization.dualityGapWitnessProgram_dualFun_eq`,
  `PaperLib.Optimization.dualityGapWitnessProgram_dualFun_cases`,
  `PaperLib.Optimization.dualityGapWitnessProgram_unique_dualOptimal`,
  `PaperLib.Optimization.dualityGapWitnessProgram_strict_gap`,
  `PaperLib.Optimization.dualityGapWitnessProgram_not_differentiableAt`,
  `PaperLib.Optimization.dualityGapWitnessProgram_subdifferential_eq`.

## References

* H. Everett, *Generalized Lagrange Multiplier Method for Solving Problems of Optimum Allocation of
  Resources*, Operations Research 11 (1963), 399–417. DOI: `10.1287/opre.11.3.399`.
* A. M. Geoffrion, *Lagrangean relaxation for integer programming*, Mathematical Programming
  Studies 2 (1974), 82–114. DOI: `10.1007/bfb0120690`.
* M. L. Fisher, *The Lagrangian Relaxation Method for Solving Integer Programming Problems*,
  Management Science 27 (1981), 1–18. DOI: `10.1287/mnsc.27.1.1`.
* G. Nemhauser and L. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988.
  DOI: `10.1002/9781118627372`.
* M. S. Bazaraa, H. D. Sherali, and C. M. Shetty, *Nonlinear Programming*, Wiley, 2005.
  DOI: `10.1002/0471787779`.
* M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics,
  Springer, 2014. DOI: `10.1007/978-3-319-11008-0`.
-/

public section

noncomputable section

open Set
open scoped NNReal InnerProductSpace

namespace PaperLib.Optimization

/-! ### Separable finite-feasible program data and basic operators -/

/-- A separable finite-feasible optimization program indexed by `ι` with subsystem decision types
`X i`, subsystem objectives `obj i`, additive coupling maps `coupling i : X i → E`, coupling target
`rhs : E`, and finite subsystem feasible sets `feasible i : Finset (X i)`. -/
@[ext]
structure SeparableProgram (ι : Type*) (X : ι → Type*) (E : Type*) where
  /-- Subsystem objective cost `obj i : X i → ℝ`. -/
  obj : ∀ i, X i → ℝ
  /-- Subsystem additive coupling contribution `coupling i : X i → E`. -/
  coupling : ∀ i, X i → E
  /-- Coupling constraint right-hand side target `rhs : E`. -/
  rhs : E
  /-- Finite feasible decision set `feasible i : Finset (X i)` for subsystem `i`. -/
  feasible : ∀ i, Finset (X i)

namespace SeparableProgram

section Basic

variable {ι : Type*} {X : ι → Type*} {E : Type*}

/-- The product subsystem feasible set `∏ i, P.feasible i` as a `Finset (∀ i, X i)`. -/
def feasibleProd [Fintype ι] (P : SeparableProgram ι X E) : Finset (∀ i, X i) := by
  classical exact Fintype.piFinset P.feasible

/-- Defining formula for `SeparableProgram.feasibleProd`. -/
theorem feasibleProd_def [Fintype ι] [DecidableEq ι] (P : SeparableProgram ι X E) :
    P.feasibleProd = Fintype.piFinset P.feasible := by
  ext x
  simp only [feasibleProd, Fintype.mem_piFinset]

@[grind =]
theorem mem_feasibleProd_iff [Fintype ι] (P : SeparableProgram ι X E) {x : ∀ i, X i} :
    x ∈ P.feasibleProd ↔ ∀ i, x i ∈ P.feasible i := by
  classical
  simp only [feasibleProd, Fintype.mem_piFinset]

@[simp, grind =]
theorem feasibleProd_nonempty [Fintype ι] (P : SeparableProgram ι X E) :
    P.feasibleProd.Nonempty ↔ ∀ i, (P.feasible i).Nonempty := by
  classical
  simp only [feasibleProd, Fintype.piFinset_nonempty]

/-- The joint primal objective `∑ i, P.obj i (x i)`. -/
def primalObj [Fintype ι] (P : SeparableProgram ι X E) (x : ∀ i, X i) : ℝ :=
  ∑ i, P.obj i (x i)

/-- Defining formula for `SeparableProgram.primalObj`. -/
theorem primalObj_def [Fintype ι] (P : SeparableProgram ι X E) (x : ∀ i, X i) :
    P.primalObj x = ∑ i, P.obj i (x i) := by rfl

end Basic

section Coupling

variable {ι : Type*} {X : ι → Type*} {E : Type*} [Fintype ι] [AddCommGroup E]

/-- The additive coupling residual `(∑ i, P.coupling i (x i)) - P.rhs`. -/
def couplingResidual (P : SeparableProgram ι X E) (x : ∀ i, X i) : E :=
  (∑ i, P.coupling i (x i)) - P.rhs

/-- Defining formula for `SeparableProgram.couplingResidual`. -/
theorem couplingResidual_def (P : SeparableProgram ι X E) (x : ∀ i, X i) :
    P.couplingResidual x = (∑ i, P.coupling i (x i)) - P.rhs := by rfl

@[simp, grind =]
theorem couplingResidual_eq_zero_iff (P : SeparableProgram ι X E) (x : ∀ i, X i) :
    P.couplingResidual x = 0 ↔ ∑ i, P.coupling i (x i) = P.rhs :=
  sub_eq_zero

/-- A joint decision `x` is primal feasible when `x ∈ P.feasibleProd` and its coupling residual
vanishes. -/
def IsPrimalFeasible (P : SeparableProgram ι X E) (x : ∀ i, X i) : Prop :=
  x ∈ P.feasibleProd ∧ P.couplingResidual x = 0

/-- Defining formula for `SeparableProgram.IsPrimalFeasible`. -/
theorem isPrimalFeasible_def (P : SeparableProgram ι X E) (x : ∀ i, X i) :
    P.IsPrimalFeasible x ↔ x ∈ P.feasibleProd ∧ P.couplingResidual x = 0 := Iff.rfl

@[grind =]
theorem isPrimalFeasible_iff (P : SeparableProgram ι X E) (x : ∀ i, X i) :
    P.IsPrimalFeasible x ↔ (∀ i, x i ∈ P.feasible i) ∧ ∑ i, P.coupling i (x i) = P.rhs := by
  simp only [isPrimalFeasible_def, mem_feasibleProd_iff, couplingResidual_eq_zero_iff]

end Coupling

/-! ### Subsystem Lagrangians, global Lagrangian, and dual functions -/

section Lagrangian

variable {ι : Type*} {X : ι → Type*} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subsystem Lagrangian `P.obj i xᵢ + ⟪lam, P.coupling i xᵢ⟫_ℝ` for subsystem `i`. -/
def subLagrangian (P : SeparableProgram ι X E) (i : ι) (xᵢ : X i) (lam : E) : ℝ :=
  P.obj i xᵢ + ⟪lam, P.coupling i xᵢ⟫_ℝ

/-- Defining formula for `SeparableProgram.subLagrangian`. -/
theorem subLagrangian_def (P : SeparableProgram ι X E) (i : ι) (xᵢ : X i) (lam : E) :
    P.subLagrangian i xᵢ lam = P.obj i xᵢ + ⟪lam, P.coupling i xᵢ⟫_ℝ := by rfl

@[simp, grind =]
theorem subLagrangian_zero (P : SeparableProgram ι X E) (i : ι) (xᵢ : X i) :
    P.subLagrangian i xᵢ 0 = P.obj i xᵢ := by
  simp [subLagrangian_def]

/-- The subsystem dual function `sInf ((fun xᵢ ↦ P.subLagrangian i xᵢ lam) '' P.feasible i)`. -/
def subDualFun (P : SeparableProgram ι X E) (i : ι) (lam : E) : ℝ :=
  sInf ((fun xᵢ ↦ P.subLagrangian i xᵢ lam) '' (P.feasible i : Set (X i)))

/-- Defining formula for `SeparableProgram.subDualFun`. -/
theorem subDualFun_def (P : SeparableProgram ι X E) (i : ι) (lam : E) :
    P.subDualFun i lam =
      sInf ((fun xᵢ ↦ P.subLagrangian i xᵢ lam) '' (P.feasible i : Set (X i))) := by rfl

/-- When `P.feasible i` is nonempty, `P.subDualFun i lam` equals the finite infimum `Finset.inf'`
of `P.subLagrangian i · lam` over `P.feasible i`. -/
theorem subDualFun_eq_inf' (P : SeparableProgram ι X E) (i : ι) (lam : E)
    (hne : (P.feasible i).Nonempty) :
    P.subDualFun i lam = (P.feasible i).inf' hne (fun xᵢ ↦ P.subLagrangian i xᵢ lam) := by
  have hbdd : BddBelow ((fun xᵢ ↦ P.subLagrangian i xᵢ lam) '' (P.feasible i : Set (X i))) :=
    ((P.feasible i).finite_toSet.image _).bddBelow
  apply le_antisymm
  · obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image (P.feasible i)
      (fun xᵢ ↦ P.subLagrangian i xᵢ lam) hne
    have hinf : (P.feasible i).inf' hne (fun xᵢ ↦ P.subLagrangian i xᵢ lam) =
        P.subLagrangian i x₀ lam :=
      le_antisymm (Finset.inf'_le _ hx₀) (Finset.le_inf' hne _ hmin)
    rw [hinf, subDualFun_def]
    exact csInf_le hbdd ⟨x₀, hx₀, rfl⟩
  · rw [subDualFun_def]
    refine le_csInf (hne.to_set.image _) ?_
    rintro _ ⟨xᵢ, hxᵢ, rfl⟩
    exact Finset.inf'_le _ hxᵢ

/-- For any `xᵢ ∈ P.feasible i`, `P.subDualFun i lam ≤ P.subLagrangian i xᵢ lam`. -/
theorem subDualFun_le_subLagrangian (P : SeparableProgram ι X E) {i : ι} {xᵢ : X i} (lam : E)
    (hxᵢ : xᵢ ∈ P.feasible i) :
    P.subDualFun i lam ≤ P.subLagrangian i xᵢ lam := by
  rw [subDualFun_eq_inf' P i lam ⟨xᵢ, hxᵢ⟩]
  exact Finset.inf'_le _ hxᵢ

/-- Attainment of the subsystem dual value on a finite nonempty feasible set `P.feasible i`. -/
theorem exists_mem_feasible_subLagrangian_eq_subDualFun (P : SeparableProgram ι X E) (i : ι)
    (lam : E) (hne : (P.feasible i).Nonempty) :
    ∃ xᵢ ∈ P.feasible i, P.subLagrangian i xᵢ lam = P.subDualFun i lam := by
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image (P.feasible i)
    (fun xᵢ ↦ P.subLagrangian i xᵢ lam) hne
  refine ⟨x₀, hx₀, le_antisymm ?_ (P.subDualFun_le_subLagrangian lam hx₀)⟩
  rw [subDualFun_eq_inf' P i lam hne]
  exact Finset.le_inf' hne _ hmin

/-- Lower-bound characterization of `P.subDualFun i lam` when `P.feasible i` is nonempty. -/
theorem le_subDualFun_iff (P : SeparableProgram ι X E) (i : ι) (lam : E)
    (hne : (P.feasible i).Nonempty) {c : ℝ} :
    c ≤ P.subDualFun i lam ↔ ∀ xᵢ ∈ P.feasible i, c ≤ P.subLagrangian i xᵢ lam := by
  rw [subDualFun_eq_inf' P i lam hne, Finset.le_inf'_iff]

variable [Fintype ι]

/-- The global Lagrangian `P.primalObj x + ⟪lam, P.couplingResidual x⟫_ℝ`. -/
def lagrangian (P : SeparableProgram ι X E) (x : ∀ i, X i) (lam : E) : ℝ :=
  P.primalObj x + ⟪lam, P.couplingResidual x⟫_ℝ

/-- Defining formula for `SeparableProgram.lagrangian`. -/
theorem lagrangian_def (P : SeparableProgram ι X E) (x : ∀ i, X i) (lam : E) :
    P.lagrangian x lam = P.primalObj x + ⟪lam, P.couplingResidual x⟫_ℝ := by rfl

@[simp, grind =]
theorem lagrangian_zero (P : SeparableProgram ι X E) (x : ∀ i, X i) :
    P.lagrangian x 0 = P.primalObj x := by
  simp [lagrangian_def]

/-- Exact additive decomposition of the global Lagrangian across subsystems. -/
theorem lagrangian_eq_neg_inner_add_sum_subLagrangian (P : SeparableProgram ι X E)
    (x : ∀ i, X i) (lam : E) :
    P.lagrangian x lam = -⟪lam, P.rhs⟫_ℝ + ∑ i, P.subLagrangian i (x i) lam := by
  simp only [lagrangian_def, primalObj_def, couplingResidual_def, subLagrangian_def,
    inner_sub_right, inner_sum, Finset.sum_add_distrib]
  ring

/-- Affine-in-multiplier increment identity for `P.lagrangian`. -/
theorem lagrangian_sub_lagrangian (P : SeparableProgram ι X E) (x : ∀ i, X i) (lam μ : E) :
    P.lagrangian x μ - P.lagrangian x lam = ⟪P.couplingResidual x, μ - lam⟫_ℝ := by
  rw [lagrangian_def, lagrangian_def, inner_sub_right,
    real_inner_comm (P.couplingResidual x) μ, real_inner_comm (P.couplingResidual x) lam]
  ring

/-- At any decision with vanishing coupling residual, the Lagrangian equals the primal objective. -/
theorem lagrangian_eq_primalObj_of_residual_zero (P : SeparableProgram ι X E) {x : ∀ i, X i}
    (lam : E) (hres : P.couplingResidual x = 0) :
    P.lagrangian x lam = P.primalObj x := by
  simp [lagrangian_def, hres]

/-- The Lagrangian dual function `sInf ((fun x ↦ P.lagrangian x lam) '' P.feasibleProd)`. -/
def dualFun (P : SeparableProgram ι X E) (lam : E) : ℝ :=
  sInf ((fun x ↦ P.lagrangian x lam) '' (P.feasibleProd : Set (∀ i, X i)))

/-- Defining formula for `SeparableProgram.dualFun`. -/
theorem dualFun_def (P : SeparableProgram ι X E) (lam : E) :
    P.dualFun lam =
      sInf ((fun x ↦ P.lagrangian x lam) '' (P.feasibleProd : Set (∀ i, X i))) := by rfl

/-- When every `P.feasible i` is nonempty, `P.dualFun lam` equals `P.feasibleProd.inf'`. -/
theorem dualFun_eq_inf' (P : SeparableProgram ι X E) (lam : E)
    (hne : ∀ i, (P.feasible i).Nonempty) :
    P.dualFun lam =
      P.feasibleProd.inf' (P.feasibleProd_nonempty.2 hne) (fun x ↦ P.lagrangian x lam) := by
  have hneProd : P.feasibleProd.Nonempty := P.feasibleProd_nonempty.2 hne
  have hbdd : BddBelow ((fun x ↦ P.lagrangian x lam) '' (P.feasibleProd : Set (∀ i, X i))) :=
    (P.feasibleProd.finite_toSet.image _).bddBelow
  apply le_antisymm
  · obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image P.feasibleProd
      (fun x ↦ P.lagrangian x lam) hneProd
    have hinf : P.feasibleProd.inf' hneProd (fun x ↦ P.lagrangian x lam) = P.lagrangian x₀ lam :=
      le_antisymm (Finset.inf'_le _ hx₀) (Finset.le_inf' hneProd _ hmin)
    rw [hinf, dualFun_def]
    exact csInf_le hbdd ⟨x₀, hx₀, rfl⟩
  · rw [dualFun_def]
    refine le_csInf (hneProd.to_set.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.inf'_le _ hx

/-- For any `x ∈ P.feasibleProd`, `P.dualFun lam ≤ P.lagrangian x lam`. -/
theorem dualFun_le_lagrangian (P : SeparableProgram ι X E) {x : ∀ i, X i} (lam : E)
    (hx : x ∈ P.feasibleProd) :
    P.dualFun lam ≤ P.lagrangian x lam := by
  have hne : ∀ i, (P.feasible i).Nonempty := P.feasibleProd_nonempty.1 ⟨x, hx⟩
  rw [dualFun_eq_inf' P lam hne]
  exact Finset.inf'_le _ hx

/-- Attainment of the Lagrangian dual value on `P.feasibleProd` when every `P.feasible i` is
nonempty. -/
theorem exists_mem_feasibleProd_lagrangian_eq_dualFun (P : SeparableProgram ι X E) (lam : E)
    (hne : ∀ i, (P.feasible i).Nonempty) :
    ∃ x ∈ P.feasibleProd, P.lagrangian x lam = P.dualFun lam := by
  have hneProd : P.feasibleProd.Nonempty := P.feasibleProd_nonempty.2 hne
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image P.feasibleProd
    (fun x ↦ P.lagrangian x lam) hneProd
  refine ⟨x₀, hx₀, le_antisymm ?_ (P.dualFun_le_lagrangian lam hx₀)⟩
  rw [dualFun_eq_inf' P lam hne]
  exact Finset.le_inf' hneProd _ hmin

/-- Lower-bound characterization of `P.dualFun lam` when every `P.feasible i` is nonempty. -/
theorem le_dualFun_iff (P : SeparableProgram ι X E) (lam : E)
    (hne : ∀ i, (P.feasible i).Nonempty) {c : ℝ} :
    c ≤ P.dualFun lam ↔ ∀ x ∈ P.feasibleProd, c ≤ P.lagrangian x lam := by
  rw [dualFun_eq_inf' P lam hne, Finset.le_inf'_iff]

/-- A joint decision `x` is a relaxed minimizer at multiplier `lam` when `x ∈ P.feasibleProd` and
`P.lagrangian x lam = P.dualFun lam`. -/
def IsRelaxedMin (P : SeparableProgram ι X E) (x : ∀ i, X i) (lam : E) : Prop :=
  x ∈ P.feasibleProd ∧ P.lagrangian x lam = P.dualFun lam

/-- Defining formula for `SeparableProgram.IsRelaxedMin`. -/
theorem isRelaxedMin_def (P : SeparableProgram ι X E) (x : ∀ i, X i) (lam : E) :
    P.IsRelaxedMin x lam ↔ x ∈ P.feasibleProd ∧ P.lagrangian x lam = P.dualFun lam := Iff.rfl

/-- A multiplier `lamStar` is dual optimal when it globally maximizes `P.dualFun` on `E`. -/
def IsDualOptimal (P : SeparableProgram ι X E) (lamStar : E) : Prop :=
  ∀ lam : E, P.dualFun lam ≤ P.dualFun lamStar

/-- Defining formula for `SeparableProgram.IsDualOptimal`. -/
theorem isDualOptimal_def (P : SeparableProgram ι X E) (lamStar : E) :
    P.IsDualOptimal lamStar ↔ ∀ lam : E, P.dualFun lam ≤ P.dualFun lamStar := Iff.rfl

/-! ### Separable decomposition, minimizer characterization, and weak duality -/

/-- **Separable dual decomposition:** when every subsystem feasible set `P.feasible i` is nonempty,
the global dual function splits as `-⟪lam, P.rhs⟫_ℝ + ∑ i, P.subDualFun i lam`. -/
theorem dualFun_eq_neg_inner_add_sum_subDualFun (P : SeparableProgram ι X E) (lam : E)
    (hne : ∀ i, (P.feasible i).Nonempty) :
    P.dualFun lam = -⟪lam, P.rhs⟫_ℝ + ∑ i, P.subDualFun i lam := by
  apply le_antisymm
  · have hchoose : ∀ i, ∃ xᵢ ∈ P.feasible i, P.subLagrangian i xᵢ lam = P.subDualFun i lam :=
      fun i ↦ P.exists_mem_feasible_subLagrangian_eq_subDualFun i lam (hne i)
    choose x hxmem hxmin using hchoose
    have hxProd : x ∈ P.feasibleProd := P.mem_feasibleProd_iff.2 hxmem
    calc
      P.dualFun lam ≤ P.lagrangian x lam := P.dualFun_le_lagrangian lam hxProd
      _ = -⟪lam, P.rhs⟫_ℝ + ∑ i, P.subLagrangian i (x i) lam :=
        P.lagrangian_eq_neg_inner_add_sum_subLagrangian x lam
      _ = -⟪lam, P.rhs⟫_ℝ + ∑ i, P.subDualFun i lam := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ hxmin i
  · rw [P.le_dualFun_iff lam hne]
    intro x hx
    rw [P.lagrangian_eq_neg_inner_add_sum_subLagrangian x lam]
    gcongr with i
    exact P.subDualFun_le_subLagrangian lam (P.mem_feasibleProd_iff.1 hx i)

/-- **Subsystem minimizer characterization:** a joint decision `x` is a relaxed minimizer of
`P.lagrangian · lam` on `P.feasibleProd` if and only if each component `x i` belongs to
`P.feasible i` and attains `P.subDualFun i lam`. -/
theorem isRelaxedMin_iff_forall_subMin (P : SeparableProgram ι X E) (x : ∀ i, X i) (lam : E) :
    P.IsRelaxedMin x lam ↔
      ∀ i, x i ∈ P.feasible i ∧ P.subLagrangian i (x i) lam = P.subDualFun i lam := by
  constructor
  · rintro ⟨hxProd, hmin⟩
    have hxmem : ∀ i, x i ∈ P.feasible i := P.mem_feasibleProd_iff.1 hxProd
    have hne : ∀ i, (P.feasible i).Nonempty := fun i ↦ ⟨x i, hxmem i⟩
    have hsum :
        ∑ i, (P.subLagrangian i (x i) lam - P.subDualFun i lam) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 := P.lagrangian_eq_neg_inner_add_sum_subLagrangian x lam
      have h2 := P.dualFun_eq_neg_inner_add_sum_subDualFun lam hne
      linarith
    have hnonneg :
        ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ P.subLagrangian i (x i) lam - P.subDualFun i lam :=
      fun i _ ↦ sub_nonneg.2 (P.subDualFun_le_subLagrangian lam (hxmem i))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum
    intro i
    exact ⟨hxmem i, sub_eq_zero.1 (hzero i (Finset.mem_univ i))⟩
  · intro h
    have hxProd : x ∈ P.feasibleProd := P.mem_feasibleProd_iff.2 fun i ↦ (h i).1
    have hne : ∀ i, (P.feasible i).Nonempty := fun i ↦ ⟨x i, (h i).1⟩
    refine ⟨hxProd, ?_⟩
    rw [P.lagrangian_eq_neg_inner_add_sum_subLagrangian x lam,
      P.dualFun_eq_neg_inner_add_sum_subDualFun lam hne]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (h i).2

/-- **Weak duality:** for every primal-feasible decision `x` and every multiplier `lam`,
`P.dualFun lam ≤ P.primalObj x`. -/
theorem dualFun_le_primalObj (P : SeparableProgram ι X E) {x : ∀ i, X i} (lam : E)
    (hx : P.IsPrimalFeasible x) :
    P.dualFun lam ≤ P.primalObj x := by
  calc
    P.dualFun lam ≤ P.lagrangian x lam := P.dualFun_le_lagrangian lam hx.1
    _ = P.primalObj x := P.lagrangian_eq_primalObj_of_residual_zero lam hx.2

/-- **Zero-gap optimality certificate:** if `x` is primal feasible and `P.dualFun lamStar =
P.primalObj x`, then `lamStar` is dual optimal and `x` minimizes `P.primalObj` over all
primal-feasible decisions. -/
theorem isDualOptimal_and_primalMin_of_dualFun_eq_primalObj (P : SeparableProgram ι X E)
    {x : ∀ i, X i} {lamStar : E} (hx : P.IsPrimalFeasible x)
    (hgap : P.dualFun lamStar = P.primalObj x) :
    P.IsDualOptimal lamStar ∧ ∀ y, P.IsPrimalFeasible y → P.primalObj x ≤ P.primalObj y := by
  refine ⟨fun lam ↦ ?_, fun y hy ↦ ?_⟩
  · calc
      P.dualFun lam ≤ P.primalObj x := P.dualFun_le_primalObj lam hx
      _ = P.dualFun lamStar := hgap.symm
  · calc
      P.primalObj x = P.dualFun lamStar := hgap.symm
      _ ≤ P.primalObj y := P.dualFun_le_primalObj lamStar hy

/-! ### Concavity and global Lipschitz continuity of the dual function -/

/-- **Concavity of the dual function:** when every `P.feasible i` is nonempty, `P.dualFun` is
concave on `Set.univ`. -/
theorem concaveOn_dualFun (P : SeparableProgram ι X E) (hne : ∀ i, (P.feasible i).Nonempty) :
    ConcaveOn ℝ Set.univ P.dualFun := by
  refine ⟨convex_univ, fun lam _ μ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨x, hx, hxmin⟩ := P.exists_mem_feasibleProd_lagrangian_eq_dualFun (a • lam + b • μ) hne
  have hlam : P.dualFun lam ≤ P.lagrangian x lam := P.dualFun_le_lagrangian lam hx
  have hμ : P.dualFun μ ≤ P.lagrangian x μ := P.dualFun_le_lagrangian μ hx
  have haff :
      P.lagrangian x (a • lam + b • μ) =
        a * P.lagrangian x lam + b * P.lagrangian x μ := by
    simp only [lagrangian_def, inner_add_left, real_inner_smul_left]
    calc
      P.primalObj x + (a * ⟪lam, P.couplingResidual x⟫_ℝ + b * ⟪μ, P.couplingResidual x⟫_ℝ)
          = (a + b) * P.primalObj x +
              (a * ⟪lam, P.couplingResidual x⟫_ℝ + b * ⟪μ, P.couplingResidual x⟫_ℝ) := by
            rw [hab, one_mul]
      _ = a * (P.primalObj x + ⟪lam, P.couplingResidual x⟫_ℝ) +
            b * (P.primalObj x + ⟪μ, P.couplingResidual x⟫_ℝ) := by ring
  rw [smul_eq_mul, smul_eq_mul, ← hxmin, haff]
  exact add_le_add (mul_le_mul_of_nonneg_left hlam ha) (mul_le_mul_of_nonneg_left hμ hb)

/-- **Convexity of `-P.dualFun`:** when every `P.feasible i` is nonempty, `fun lam ↦ -P.dualFun lam`
is convex on `Set.univ`. -/
theorem convexOn_neg_dualFun (P : SeparableProgram ι X E) (hne : ∀ i, (P.feasible i).Nonempty) :
    ConvexOn ℝ Set.univ (fun lam ↦ -P.dualFun lam) :=
  (P.concaveOn_dualFun hne).neg

/-- **Lipschitz bound for `P.dualFun`:** if every `P.feasible i` is nonempty and every
`x ∈ P.feasibleProd` satisfies `‖P.couplingResidual x‖ ≤ M`, then
`|P.dualFun μ - P.dualFun lam| ≤ M * ‖μ - lam‖`. -/
theorem abs_dualFun_sub_le (P : SeparableProgram ι X E) (hne : ∀ i, (P.feasible i).Nonempty)
    {M : ℝ} (hM : ∀ x ∈ P.feasibleProd, ‖P.couplingResidual x‖ ≤ M) (lam μ : E) :
    |P.dualFun μ - P.dualFun lam| ≤ M * ‖μ - lam‖ := by
  have hone : ∀ u v : E, P.dualFun u - P.dualFun v ≤ M * ‖u - v‖ := by
    intro u v
    obtain ⟨x, hx, hxmin⟩ := P.exists_mem_feasibleProd_lagrangian_eq_dualFun v hne
    calc
      P.dualFun u - P.dualFun v
          ≤ P.lagrangian x u - P.lagrangian x v := by
            linarith [P.dualFun_le_lagrangian u hx]
      _ = ⟪P.couplingResidual x, u - v⟫_ℝ := P.lagrangian_sub_lagrangian x v u
      _ ≤ ‖P.couplingResidual x‖ * ‖u - v‖ := real_inner_le_norm _ _
      _ ≤ M * ‖u - v‖ := mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  rw [abs_sub_le_iff]
  refine ⟨hone μ lam, ?_⟩
  simpa only [norm_sub_rev] using hone lam μ

/-- **Global `LipschitzWith` continuity of `P.dualFun`:** if every `P.feasible i` is nonempty and
`∀ x ∈ P.feasibleProd, ‖P.couplingResidual x‖ ≤ (M : ℝ)`, then `P.dualFun` is `LipschitzWith M`. -/
theorem lipschitzWith_dualFun (P : SeparableProgram ι X E) (hne : ∀ i, (P.feasible i).Nonempty)
    {M : ℝ≥0} (hM : ∀ x ∈ P.feasibleProd, ‖P.couplingResidual x‖ ≤ (M : ℝ)) :
    LipschitzWith M P.dualFun := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro μ lam
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
    P.abs_dualFun_sub_le hne hM lam μ

/-- **Continuity of `P.dualFun`:** when every `P.feasible i` is nonempty, `P.dualFun` is
continuous on `E`. -/
theorem continuous_dualFun (P : SeparableProgram ι X E) (hne : ∀ i, (P.feasible i).Nonempty) :
    Continuous P.dualFun := by
  have hneProd : P.feasibleProd.Nonempty := P.feasibleProd_nonempty.2 hne
  let M : ℝ≥0 := ⟨P.feasibleProd.sup' hneProd (fun x ↦ ‖P.couplingResidual x‖), by
    obtain ⟨x₀, hx₀⟩ := hneProd
    exact (norm_nonneg _).trans (Finset.le_sup' (fun x ↦ ‖P.couplingResidual x‖) hx₀)⟩
  have hM : ∀ x ∈ P.feasibleProd, ‖P.couplingResidual x‖ ≤ (M : ℝ) :=
    fun x hx ↦ Finset.le_sup' (fun y ↦ ‖P.couplingResidual y‖) hx
  exact (P.lipschitzWith_dualFun hne hM).continuous

/-! ### Supergradients, surrogate support, and nonzero residuals -/

/-- **Surrogate support inequality:** for every `x ∈ P.feasibleProd` and all multipliers `lam, μ`,
`P.dualFun μ - P.lagrangian x lam ≤ ⟪P.couplingResidual x, μ - lam⟫_ℝ`. -/
theorem dualFun_sub_lagrangian_le_inner (P : SeparableProgram ι X E) {x : ∀ i, X i}
    (hx : x ∈ P.feasibleProd) (lam μ : E) :
    P.dualFun μ - P.lagrangian x lam ≤ ⟪P.couplingResidual x, μ - lam⟫_ℝ := by
  calc
    P.dualFun μ - P.lagrangian x lam
        ≤ P.lagrangian x μ - P.lagrangian x lam := by
          linarith [P.dualFun_le_lagrangian μ hx]
    _ = ⟪P.couplingResidual x, μ - lam⟫_ℝ := P.lagrangian_sub_lagrangian x lam μ

/-- **Exact supergradient inequality:** at any relaxed minimizer `x` of `P.lagrangian · lam`, the
coupling residual `P.couplingResidual x` is a supergradient of `P.dualFun` at `lam`. -/
theorem dualFun_sub_le_inner_of_isRelaxedMin (P : SeparableProgram ι X E) {x : ∀ i, X i} {lam : E}
    (hmin : P.IsRelaxedMin x lam) (μ : E) :
    P.dualFun μ - P.dualFun lam ≤ ⟪P.couplingResidual x, μ - lam⟫_ℝ := by
  rw [← hmin.2]
  exact P.dualFun_sub_lagrangian_le_inner hmin.1 lam μ

/-- **Convex subdifferential membership:** if `x` is a relaxed minimizer at `lam`, then
`-P.couplingResidual x` belongs to the convex subdifferential of `-P.dualFun` at `lam`. -/
theorem neg_couplingResidual_mem_subdifferential_neg_dualFun (P : SeparableProgram ι X E)
    {x : ∀ i, X i} {lam : E} (hmin : P.IsRelaxedMin x lam) :
    -P.couplingResidual x ∈
      TauCeti.subdifferential (innerₗ E) (fun μ ↦ ((-P.dualFun μ : ℝ) : EReal)) lam := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro μ
  have hsup := P.dualFun_sub_le_inner_of_isRelaxedMin hmin μ
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  linarith

/-- **Optimality from zero-residual relaxed minimization:** if `x` is a relaxed minimizer at `lam`
with `P.couplingResidual x = 0`, then `lam` is dual optimal and `x` is primal optimal with
`P.dualFun lam = P.primalObj x`. -/
theorem isDualOptimal_of_isRelaxedMin_of_residual_zero (P : SeparableProgram ι X E)
    {x : ∀ i, X i} {lam : E} (hmin : P.IsRelaxedMin x lam) (hres : P.couplingResidual x = 0) :
    P.IsDualOptimal lam ∧ P.IsPrimalFeasible x ∧ P.dualFun lam = P.primalObj x := by
  have hfeas : P.IsPrimalFeasible x := ⟨hmin.1, hres⟩
  have heq : P.dualFun lam = P.primalObj x := by
    rw [← hmin.2, P.lagrangian_eq_primalObj_of_residual_zero lam hres]
  exact ⟨(P.isDualOptimal_and_primalMin_of_dualFun_eq_primalObj hfeas heq).1, hfeas, heq⟩

/-- **Nonzero coupling residual under strict dual gap:** if `x ∈ P.feasibleProd` satisfies
`P.lagrangian x lam < P.dualFun lamStar`, then `P.couplingResidual x ≠ 0`. -/
theorem couplingResidual_ne_zero_of_lagrangian_lt_dualFun (P : SeparableProgram ι X E)
    {x : ∀ i, X i} {lam lamStar : E} (hx : x ∈ P.feasibleProd)
    (hlt : P.lagrangian x lam < P.dualFun lamStar) :
    P.couplingResidual x ≠ 0 := by
  intro h0
  have hsup := P.dualFun_sub_lagrangian_le_inner hx lam lamStar
  rw [h0, inner_zero_left] at hsup
  linarith

end Lagrangian

end SeparableProgram

/-! ### Nonnegative slack-variable reformulation on `EuclideanSpace ℝ (Fin m)` -/

section SlackReformulation

/-- Coordinatewise inequality `∀ j, u j ≤ b j` on `EuclideanSpace ℝ (Fin m)` holds if and only if
there exists a coordinatewise nonnegative slack vector `z` satisfying `u + z = b`. -/
theorem forall_le_iff_exists_nonneg_add_eq {m : ℕ} (u b : EuclideanSpace ℝ (Fin m)) :
    (∀ j, u j ≤ b j) ↔ ∃ z : EuclideanSpace ℝ (Fin m), (∀ j, 0 ≤ z j) ∧ u + z = b := by
  constructor
  · intro hle
    refine ⟨b - u, fun j ↦ ?_, add_sub_cancel u b⟩
    simp only [PiLp.sub_apply, sub_nonneg]
    exact hle j
  · rintro ⟨z, hz, rfl⟩ j
    simp only [PiLp.add_apply, le_add_iff_nonneg_right]
    exact hz j

/-- The inner product `z ↦ ⟪lam, z⟫_ℝ` is bounded below on the nonnegative orthant of
`EuclideanSpace ℝ (Fin m)` if and only if every coordinate of `lam` is nonnegative. -/
theorem bddBelow_inner_nonneg_iff {m : ℕ} (lam : EuclideanSpace ℝ (Fin m)) :
    BddBelow ((fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪lam, z⟫_ℝ) '' {z | ∀ j, 0 ≤ z j}) ↔
      ∀ j, 0 ≤ lam j := by
  constructor
  · rintro ⟨c, hc⟩ j₀
    by_contra! hneg
    let t : ℝ := max 0 ((c - 1) / lam j₀)
    let z : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j₀ t
    have hz : ∀ j, 0 ≤ z j := by
      intro j
      by_cases hj : j = j₀
      · subst hj
        simp only [z, EuclideanSpace.single, PiLp.single_eq_same]
        exact le_max_left _ _
      · simp [z, EuclideanSpace.single, hj]
    have hcz : c ≤ ⟪lam, z⟫_ℝ := hc ⟨z, hz, rfl⟩
    have hinner : ⟪lam, z⟫_ℝ = t * lam j₀ := by
      simp [z, EuclideanSpace.inner_single_right]
    have ht : (c - 1) / lam j₀ ≤ t := le_max_right _ _
    have hmul : t * lam j₀ ≤ c - 1 := by
      have h1 := mul_le_mul_of_nonpos_right ht hneg.le
      rwa [div_mul_cancel₀ _ hneg.ne] at h1
    linarith
  · intro hlam
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hz j) (hlam j)

/-- For a separable program into `EuclideanSpace ℝ (Fin m)` with nonempty subsystem feasible sets,
the slack-relaxed Lagrangian `(x, z) ↦ P.lagrangian x lam + ⟪lam, z⟫_ℝ` on
`P.feasibleProd × {z | ∀ j, 0 ≤ z j}` is bounded below if and only if `∀ j, 0 ≤ lam j`. -/
theorem bddBelow_slackLagrangian_iff {ι : Type*} [Fintype ι] {X : ι → Type*} {m : ℕ}
    (P : SeparableProgram ι X (EuclideanSpace ℝ (Fin m)))
    (hne : ∀ i, (P.feasible i).Nonempty) (lam : EuclideanSpace ℝ (Fin m)) :
    BddBelow ((fun p : (∀ i, X i) × EuclideanSpace ℝ (Fin m) ↦
        P.lagrangian p.1 lam + ⟪lam, p.2⟫_ℝ) ''
        ((P.feasibleProd : Set (∀ i, X i)) ×ˢ {z | ∀ j, 0 ≤ z j})) ↔
      ∀ j, 0 ≤ lam j := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨x₀, hx₀⟩ := P.feasibleProd_nonempty.2 hne
    rw [← bddBelow_inner_nonneg_iff]
    refine ⟨c - P.lagrangian x₀ lam, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hcz : c ≤ P.lagrangian x₀ lam + ⟪lam, z⟫_ℝ := hc ⟨(x₀, z), ⟨hx₀, hz⟩, rfl⟩
    linarith
  · intro hlam
    refine ⟨P.dualFun lam, ?_⟩
    rintro _ ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    have hinner : 0 ≤ ⟪lam, z⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hz j) (hlam j)
    linarith [P.dualFun_le_lagrangian lam hx]

/-- When `∀ j, 0 ≤ lam j`, the infimum of the slack-relaxed Lagrangian over
`P.feasibleProd × {z | ∀ j, 0 ≤ z j}` equals `P.dualFun lam` (attained at slack `z = 0`). -/
theorem sInf_slackLagrangian_eq_dualFun {ι : Type*} [Fintype ι] {X : ι → Type*} {m : ℕ}
    (P : SeparableProgram ι X (EuclideanSpace ℝ (Fin m)))
    (hne : ∀ i, (P.feasible i).Nonempty) {lam : EuclideanSpace ℝ (Fin m)}
    (hlam : ∀ j, 0 ≤ lam j) :
    sInf ((fun p : (∀ i, X i) × EuclideanSpace ℝ (Fin m) ↦
        P.lagrangian p.1 lam + ⟪lam, p.2⟫_ℝ) ''
        ((P.feasibleProd : Set (∀ i, X i)) ×ˢ {z | ∀ j, 0 ≤ z j})) =
      P.dualFun lam := by
  obtain ⟨x₀, hx₀, hmin⟩ := P.exists_mem_feasibleProd_lagrangian_eq_dualFun lam hne
  have hbdd := (bddBelow_slackLagrangian_iff P hne lam).2 hlam
  have h0mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ {z : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ z j} :=
    fun _ ↦ le_rfl
  apply le_antisymm
  · have hle : sInf _ ≤ P.lagrangian x₀ lam + ⟪lam, (0 : EuclideanSpace ℝ (Fin m))⟫_ℝ :=
      csInf_le hbdd ⟨(x₀, 0), ⟨hx₀, h0mem⟩, rfl⟩
    simpa only [inner_zero_right, add_zero, hmin] using hle
  · refine le_csInf ⟨_, ⟨(x₀, 0), ⟨hx₀, h0mem⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    have hinner : 0 ≤ ⟪lam, z⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hz j) (hlam j)
    linarith [P.dualFun_le_lagrangian lam hx]

/-- **Weak duality for coordinatewise inequality-constrained separable programs:** if
`x ∈ P.feasibleProd`, `∀ j, (∑ i, P.coupling i (x i)) j ≤ P.rhs j`, and `∀ j, 0 ≤ lam j`, then
`P.dualFun lam ≤ P.primalObj x`. -/
theorem SeparableProgram.dualFun_le_primalObj_of_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    {m : ℕ} (P : SeparableProgram ι X (EuclideanSpace ℝ (Fin m))) {x : ∀ i, X i}
    {lam : EuclideanSpace ℝ (Fin m)} (hx : x ∈ P.feasibleProd)
    (hineq : ∀ j, (∑ i, P.coupling i (x i)) j ≤ P.rhs j) (hlam : ∀ j, 0 ≤ lam j) :
    P.dualFun lam ≤ P.primalObj x := by
  have hinner : ⟪lam, P.couplingResidual x⟫_ℝ ≤ 0 := by
    rw [SeparableProgram.couplingResidual_def, PiLp.inner_apply]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [PiLp.sub_apply, real_inner_eq_re_inner, RCLike.re_to_real]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hineq j)) (hlam j)
  calc
    P.dualFun lam ≤ P.lagrangian x lam := P.dualFun_le_lagrangian lam hx
    _ = P.primalObj x + ⟪lam, P.couplingResidual x⟫_ℝ := P.lagrangian_def x lam
    _ ≤ P.primalObj x := by linarith

end SlackReformulation

/-! ### Explicit two-subsystem duality-gap and nondifferentiability witness -/

section DualityGapWitness

/-- Concrete two-subsystem finite-feasible separable program over `EuclideanSpace ℝ (Fin 1)`:
subsystems `0` and `1` both have feasible set `{0, 1}` with costs `x₀ ↦ 2 * x₀` and `x₁ ↦ 3 * x₁`,
couplings `x₀ ↦ ![2 * x₀]` and `x₁ ↦ ![x₁]`, and coupling target `rhs = ![1]`. -/
def dualityGapWitnessProgram :
    SeparableProgram (Fin 2) (fun _ ↦ ℕ) (EuclideanSpace ℝ (Fin 1)) where
  obj := fun
    | 0, x₀ => 2 * (x₀ : ℝ)
    | 1, x₁ => 3 * (x₁ : ℝ)
  coupling := fun
    | 0, x₀ => WithLp.toLp 2 ![2 * (x₀ : ℝ)]
    | 1, x₁ => WithLp.toLp 2 ![(x₁ : ℝ)]
  rhs := WithLp.toLp 2 ![1]
  feasible := fun
    | 0 => {0, 1}
    | 1 => {0, 1}

/-- Defining formula for `PaperLib.Optimization.dualityGapWitnessProgram`. -/
theorem dualityGapWitnessProgram_def :
    dualityGapWitnessProgram =
      { obj := fun
          | 0, x₀ => 2 * (x₀ : ℝ)
          | 1, x₁ => 3 * (x₁ : ℝ)
        coupling := fun
          | 0, x₀ => WithLp.toLp 2 ![2 * (x₀ : ℝ)]
          | 1, x₁ => WithLp.toLp 2 ![(x₁ : ℝ)]
        rhs := WithLp.toLp 2 ![1]
        feasible := fun
          | 0 => {0, 1}
          | 1 => {0, 1} } := by rfl

private lemma fin1_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp [mul_comm]

/-- Every subsystem feasible set of `dualityGapWitnessProgram` is nonempty. -/
theorem dualityGapWitnessProgram_feasible_nonempty :
    ∀ i, (dualityGapWitnessProgram.feasible i).Nonempty := by
  intro i
  fin_cases i <;> exact ⟨0, by simp [dualityGapWitnessProgram]⟩

/-- The unique primal-feasible decision of `dualityGapWitnessProgram` is `(0, 1)`. -/
theorem dualityGapWitnessProgram_isPrimalFeasible_iff (x : Fin 2 → ℕ) :
    dualityGapWitnessProgram.IsPrimalFeasible x ↔ x 0 = 0 ∧ x 1 = 1 := by
  rw [SeparableProgram.isPrimalFeasible_iff]
  constructor
  · rintro ⟨hmem, hsum⟩
    have h0 : x 0 = 0 ∨ x 0 = 1 := by
      simpa [dualityGapWitnessProgram] using hmem 0
    have h1 : x 1 = 0 ∨ x 1 = 1 := by
      simpa [dualityGapWitnessProgram] using hmem 1
    have hcoord : (∑ i : Fin 2, dualityGapWitnessProgram.coupling i (x i)) 0 =
        dualityGapWitnessProgram.rhs 0 := congrArg (fun v ↦ v 0) hsum
    rw [Fin.sum_univ_two] at hcoord
    simp only [PiLp.add_apply, dualityGapWitnessProgram] at hcoord
    rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1
    · rw [hx0, hx1] at hcoord
      norm_num at hcoord
    · exact ⟨hx0, hx1⟩
    · rw [hx0, hx1] at hcoord
      norm_num at hcoord
    · rw [hx0, hx1] at hcoord
      norm_num at hcoord
  · rintro ⟨hx0, hx1⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp [dualityGapWitnessProgram, hx0]
      · simp [dualityGapWitnessProgram, hx1]
    · ext j
      fin_cases j
      rw [Fin.sum_univ_two]
      simp [dualityGapWitnessProgram, hx0, hx1]

/-- The witness program is primal feasible with exact primal minimum `3`, attained at `![0, 1]`. -/
theorem dualityGapWitnessProgram_primalMin :
    dualityGapWitnessProgram.IsPrimalFeasible ![0, 1] ∧
      dualityGapWitnessProgram.primalObj ![0, 1] = 3 ∧
      ∀ x, dualityGapWitnessProgram.IsPrimalFeasible x →
        3 ≤ dualityGapWitnessProgram.primalObj x := by
  have hfeas : dualityGapWitnessProgram.IsPrimalFeasible ![0, 1] :=
    (dualityGapWitnessProgram_isPrimalFeasible_iff ![0, 1]).2 ⟨rfl, rfl⟩
  have hval : dualityGapWitnessProgram.primalObj ![0, 1] = 3 := by
    rw [SeparableProgram.primalObj_def, Fin.sum_univ_two]
    simp [dualityGapWitnessProgram]
  refine ⟨hfeas, hval, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hx1⟩ := (dualityGapWitnessProgram_isPrimalFeasible_iff x).1 hx
  rw [SeparableProgram.primalObj_def, Fin.sum_univ_two]
  simp [dualityGapWitnessProgram, hx0, hx1]

/-- Closed-form expression for the dual function of `dualityGapWitnessProgram`. -/
theorem dualityGapWitnessProgram_dualFun_eq (lam : EuclideanSpace ℝ (Fin 1)) :
    dualityGapWitnessProgram.dualFun lam =
      -lam 0 + min 0 (2 + 2 * lam 0) + min 0 (3 + lam 0) := by
  rw [dualityGapWitnessProgram.dualFun_eq_neg_inner_add_sum_subDualFun lam
    dualityGapWitnessProgram_feasible_nonempty, Fin.sum_univ_two]
  have hrhs : ⟪lam, dualityGapWitnessProgram.rhs⟫_ℝ = lam 0 := by
    rw [fin1_inner_eq]
    simp [dualityGapWitnessProgram]
  have hsub0 : dualityGapWitnessProgram.subDualFun 0 lam = min 0 (2 + 2 * lam 0) := by
    rw [SeparableProgram.subDualFun_eq_inf' _ 0 lam
      (dualityGapWitnessProgram_feasible_nonempty 0)]
    change ({0, 1} : Finset ℕ).inf' _ (fun x₀ ↦ dualityGapWitnessProgram.subLagrangian 0 x₀ lam) = _
    rw [Finset.inf'_insert (by simp : ({1} : Finset ℕ).Nonempty), Finset.inf'_singleton]
    simp only [SeparableProgram.subLagrangian_def, dualityGapWitnessProgram, fin1_inner_eq]
    norm_num
    ring_nf
  have hsub1 : dualityGapWitnessProgram.subDualFun 1 lam = min 0 (3 + lam 0) := by
    rw [SeparableProgram.subDualFun_eq_inf' _ 1 lam
      (dualityGapWitnessProgram_feasible_nonempty 1)]
    change ({0, 1} : Finset ℕ).inf' _ (fun x₁ ↦ dualityGapWitnessProgram.subLagrangian 1 x₁ lam) = _
    rw [Finset.inf'_insert (by simp : ({1} : Finset ℕ).Nonempty), Finset.inf'_singleton]
    simp only [SeparableProgram.subLagrangian_def, dualityGapWitnessProgram, fin1_inner_eq]
    norm_num
  rw [hrhs, hsub0, hsub1]
  ring

/-- Exact piecewise affine characterization of `dualityGapWitnessProgram.dualFun`. -/
theorem dualityGapWitnessProgram_dualFun_cases (lam : EuclideanSpace ℝ (Fin 1)) :
    (-1 ≤ lam 0 → dualityGapWitnessProgram.dualFun lam = -lam 0) ∧
      (-3 ≤ lam 0 ∧ lam 0 ≤ -1 → dualityGapWitnessProgram.dualFun lam = lam 0 + 2) ∧
      (lam 0 ≤ -3 → dualityGapWitnessProgram.dualFun lam = 2 * lam 0 + 5) := by
  rw [dualityGapWitnessProgram_dualFun_eq]
  refine ⟨fun h1 ↦ ?_, fun h31 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [min_eq_left (by linarith [h1]), min_eq_left (by linarith [h1])]
    ring
  · rw [min_eq_right (by linarith [h31.2]), min_eq_left (by linarith [h31.1])]
    ring
  · rw [min_eq_right (by linarith [h3]), min_eq_right (by linarith [h3])]
    ring

/-- The multiplier `λ* = ![-1]` is the unique dual maximizer of `dualityGapWitnessProgram`, with
optimal dual value `1`. -/
theorem dualityGapWitnessProgram_unique_dualOptimal :
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    dualityGapWitnessProgram.dualFun lamStar = 1 ∧
      dualityGapWitnessProgram.IsDualOptimal lamStar ∧
      ∀ lam, dualityGapWitnessProgram.IsDualOptimal lam → lam = lamStar := by
  dsimp only
  set lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hstar : dualityGapWitnessProgram.dualFun lamStar = 1 := by
    rw [dualityGapWitnessProgram_dualFun_eq]
    have h0 : lamStar 0 = -1 := rfl
    rw [h0]
    norm_num
  have hstrict : ∀ lam : EuclideanSpace ℝ (Fin 1), lam ≠ lamStar →
      dualityGapWitnessProgram.dualFun lam < 1 := by
    intro lam hne
    have hcoord : lam 0 ≠ -1 := by
      intro heq
      apply hne
      ext j
      fin_cases j
      exact heq
    rw [dualityGapWitnessProgram_dualFun_eq]
    have hle1 : min 0 (2 + 2 * lam 0) ≤ 0 := min_le_left _ _
    have hle2 : min 0 (2 + 2 * lam 0) ≤ 2 + 2 * lam 0 := min_le_right _ _
    have hle3 : min 0 (3 + lam 0) ≤ 0 := min_le_left _ _
    rcases lt_or_gt_of_ne hcoord with hlt | hgt <;> linarith
  have hopt : dualityGapWitnessProgram.IsDualOptimal lamStar := by
    intro lam
    rw [hstar]
    by_cases h : lam = lamStar
    · rw [h, hstar]
    · exact (hstrict lam h).le
  refine ⟨hstar, hopt, fun lam hlam ↦ ?_⟩
  by_contra hne
  have h1 := hstrict lam hne
  have h2 := hlam lamStar
  linarith

/-- **Strict positive duality gap:** the optimal dual value `1` of `dualityGapWitnessProgram` is
strictly below its optimal primal value `3`, yielding a duality gap of `2 > 0`. -/
theorem dualityGapWitnessProgram_strict_gap :
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    dualityGapWitnessProgram.IsDualOptimal lamStar ∧
      dualityGapWitnessProgram.IsPrimalFeasible ![0, 1] ∧
      dualityGapWitnessProgram.dualFun lamStar = 1 ∧
      dualityGapWitnessProgram.primalObj ![0, 1] = 3 ∧
      dualityGapWitnessProgram.dualFun lamStar < dualityGapWitnessProgram.primalObj ![0, 1] := by
  dsimp only
  obtain ⟨hval, hopt, _⟩ := dualityGapWitnessProgram_unique_dualOptimal
  obtain ⟨hfeas, hprimal, _⟩ := dualityGapWitnessProgram_primalMin
  exact ⟨hopt, hfeas, hval, hprimal, by linarith⟩

/-- **Nondifferentiability at the unique dual optimum:** `dualityGapWitnessProgram.dualFun` is not
Fréchet differentiable at `λ* = ![-1]`. -/
theorem dualityGapWitnessProgram_not_differentiableAt :
    ¬ DifferentiableAt ℝ dualityGapWitnessProgram.dualFun (WithLp.toLp 2 ![-1]) := by
  set lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  set e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  intro hdiff
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ lamStar + t • e
  have hφ : HasDerivAt φ e 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • e) ((1 : ℝ) • e) 0 := (hasDerivAt_id (0 : ℝ)).smul_const e
    simpa only [φ, one_smul] using h1.const_add lamStar
  have hcomp : HasDerivAt (fun t : ℝ ↦ dualityGapWitnessProgram.dualFun (φ t))
      (fderiv ℝ dualityGapWitnessProgram.dualFun lamStar e) 0 := by
    have h0 : lamStar = φ 0 := by simp [φ]
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hφ h0
  have hval : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      dualityGapWitnessProgram.dualFun (φ t) = 1 - |t| := by
    intro t ht1 _ht2
    have hcoord : (φ t) 0 = -1 + t := by
      simp [φ, lamStar, e]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht, (dualityGapWitnessProgram_dualFun_cases (φ t)).1 (by linarith), hcoord]
      ring
    · rw [abs_of_neg ht, (dualityGapWitnessProgram_dualFun_cases (φ t)).2.1
        ⟨by linarith, by linarith⟩, hcoord]
      ring
  have hright : HasDerivWithinAt (fun t : ℝ ↦ dualityGapWitnessProgram.dualFun (φ t)) (-1)
      (Set.Ici 0) 0 := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) (Set.Ici 0) 0 := by
      have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) ((0 : ℝ) - 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
      simpa only [zero_sub] using hsub.hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by simpa using hval 0 (by norm_num) (by norm_num))
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with t htball ht0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at htball
    rw [hval t htball.1.le htball.2.le, abs_of_nonneg ht0]
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ dualityGapWitnessProgram.dualFun (φ t)) 1
      (Set.Iic 0) 0 := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ (1 : ℝ) + t) 1 (Set.Iic 0) 0 := by
      have hadd : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) ((0 : ℝ) + 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
      simpa only [zero_add] using hadd.hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by simpa using hval 0 (by norm_num) (by norm_num))
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with t htball ht0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at htball
    rw [hval t htball.1.le htball.2.le, abs_of_nonpos ht0]
    ring
  have eqR : fderiv ℝ dualityGapWitnessProgram.dualFun lamStar e = -1 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hcomp.hasDerivWithinAt hright
  have eqL : fderiv ℝ dualityGapWitnessProgram.dualFun lamStar e = 1 :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hcomp.hasDerivWithinAt hleft
  linarith

/-- Exact subdifferential of `-dualityGapWitnessProgram.dualFun` at `λ* = ![-1]`, matching
`∂(-q)(-1) = [-1, 1]`. -/
theorem dualityGapWitnessProgram_subdifferential_eq :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun μ ↦ (-dualityGapWitnessProgram.dualFun μ : EReal)) (WithLp.toLp 2 ![-1]) =
      {v : EuclideanSpace ℝ (Fin 1) | -1 ≤ v 0 ∧ v 0 ≤ 1} := by
  set lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hstar : dualityGapWitnessProgram.dualFun lamStar = 1 :=
    dualityGapWitnessProgram_unique_dualOptimal.1
  ext v
  simp only [← EReal.coe_neg]
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    let μ0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let μ2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
    have h0 := h μ0
    have h2 := h μ2
    have hv0 : dualityGapWitnessProgram.dualFun μ0 = 0 := by
      have hc : μ0 0 = 0 := rfl
      rw [(dualityGapWitnessProgram_dualFun_cases μ0).1 (by linarith [hc]), hc, neg_zero]
    have hv2 : dualityGapWitnessProgram.dualFun μ2 = 0 := by
      have hc : μ2 0 = -2 := rfl
      rw [(dualityGapWitnessProgram_dualFun_cases μ2).2.1 ⟨by linarith [hc], by linarith [hc]⟩, hc]
      norm_num
    have hi0 : innerₗ (EuclideanSpace ℝ (Fin 1)) (μ0 - lamStar) v = v 0 := by
      rw [innerₗ_apply_apply, fin1_inner_eq]
      have hc0 : (μ0 - lamStar) 0 = 1 := by
        simp [μ0, lamStar]
      rw [hc0, one_mul]
    have hi2 : innerₗ (EuclideanSpace ℝ (Fin 1)) (μ2 - lamStar) v = -v 0 := by
      rw [innerₗ_apply_apply, fin1_inner_eq]
      have hc2 : (μ2 - lamStar) 0 = -1 := by
        simp [μ2, lamStar]
        norm_num
      rw [hc2]
      ring
    rw [hstar, hv0, hi0] at h0
    rw [hstar, hv2, hi2] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hv1, hv2⟩ μ
    have hi : innerₗ (EuclideanSpace ℝ (Fin 1)) (μ - lamStar) v = (μ 0 + 1) * v 0 := by
      rw [innerₗ_apply_apply, fin1_inner_eq]
      have hc : (μ - lamStar) 0 = μ 0 + 1 := by
        simp [lamStar]
      rw [hc]
    rw [hstar, hi]
    rcases le_total (-1) (μ 0) with hμ | hμ
    · have hq := (dualityGapWitnessProgram_dualFun_cases μ).1 hμ
      rw [hq]
      nlinarith
    · rw [dualityGapWitnessProgram_dualFun_eq]
      have hle1 : min 0 (2 + 2 * μ 0) ≤ 2 + 2 * μ 0 := min_le_right _ _
      have hle2 : min 0 (3 + μ 0) ≤ 0 := min_le_left _ _
      nlinarith

end DualityGapWitness

end PaperLib.Optimization
