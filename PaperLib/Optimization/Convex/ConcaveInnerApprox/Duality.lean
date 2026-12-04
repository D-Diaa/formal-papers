/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Convex.ConcaveInnerApprox.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Conic.FinitelyGenerated

/-!
# Polyhedral Concave Inner Approximation Duality, KKT, Big-$M$, and Univariate Bounds

This module develops the dual linear-programming theory, Karush–Kuhn–Tucker (KKT) optimality
characterization, mixed-integer Big-$M$ exactness, closed-form univariate piecewise-linear bounds,
and low-dimensional sharpness witnesses for `PaperLib.Optimization.concaveInnerApprox`:

1. **Affine-majorant dual, KKT conditions, and Big-$M$ linearization**:
   `PaperLib.Optimization.innerApproxDualFeasible`, `PaperLib.Optimization.concaveInnerApproxDual`,
   `PaperLib.Optimization.IsInnerApproxKKT`, and `PaperLib.Optimization.IsInnerApproxBigM`,
   together with their `_def`/`_iff`/projection APIs and the reduction to
   `Optimization.simplexLPEqIneqDualFeasible`.
2. **Unconditional strong duality, dual attainment, KKT equivalence, and Big-$M$ exactness**:
   the algebraic gap identity (`PaperLib.Optimization.innerApprox_duality_gap_identity`), weak
   duality (`PaperLib.Optimization.innerApprox_weak_duality`,
   `PaperLib.Optimization.concaveInnerApprox_le_concaveInnerApproxDual`), unconditional zero-gap
   strong duality on `convexHull ℝ (Set.range z)`
   (`PaperLib.Optimization.concaveInnerApprox_eq_concaveInnerApproxDual`), dual attainment via
   closedness of finitely generated nonnegative linear images
   (`PaperLib.Optimization.exists_isMinOn_concaveInnerApproxDual`), exact KKT optimality
   equivalence (`PaperLib.Optimization.isInnerApproxKKT_iff_isMaxOn_and_isMinOn`,
   `PaperLib.Optimization.isMaxOn_innerApproxFeasible_iff_exists_isInnerApproxKKT`), Big-$M$
   soundness and completeness (`PaperLib.Optimization.IsInnerApproxBigM.isInnerApproxKKT`,
   `PaperLib.Optimization.exists_isInnerApproxBigM_of_isInnerApproxKKT`), and general dual-slack
   norm bounds (`PaperLib.Optimization.innerApprox_dualSlack_le_of_sum_abs_le`,
   `PaperLib.Optimization.innerApprox_dualSlack_le_of_norm_le`).
3. **Univariate exact interpolation, Big-$M$ bounds, and Lipschitz preservation**: closed-form KKT
   solution and exact affine interpolation on each grid subinterval
   (`PaperLib.Optimization.innerApprox_oneDim_kkt`,
   `PaperLib.Optimization.concaveInnerApprox_oneDim_eq`), uniform secant-slope Big-$M$ bounds
   (`PaperLib.Optimization.innerApprox_oneDim_dualSlack_le`,
   `PaperLib.Optimization.exists_isInnerApproxBigM_oneDim`), Lipschitz approximation error bounds
   (`PaperLib.Optimization.innerApprox_oneDim_sub_le`), Lipschitz constant preservation
   (`PaperLib.Optimization.lipschitzOnWith_concaveInnerApprox_oneDim`), and Lipschitz dual-slack
   bounds (`PaperLib.Optimization.innerApprox_oneDim_dualSlack_le_of_lipschitz`).
4. **Nontrivial witnesses**: strict univariate gap with exact Big-$M$ threshold, non-concave
   underestimation failure, and `Fin.snoc` refinement improvement.

## Main declarations

- `PaperLib.Optimization.innerApproxDualFeasible`, `PaperLib.Optimization.concaveInnerApproxDual`,
  `PaperLib.Optimization.IsInnerApproxKKT`, `PaperLib.Optimization.IsInnerApproxBigM`.
- `PaperLib.Optimization.innerApprox_duality_gap_identity`,
  `PaperLib.Optimization.innerApprox_weak_duality`,
  `PaperLib.Optimization.concaveInnerApprox_le_concaveInnerApproxDual`,
  `PaperLib.Optimization.concaveInnerApprox_eq_concaveInnerApproxDual`,
  `PaperLib.Optimization.exists_isMinOn_concaveInnerApproxDual`,
  `PaperLib.Optimization.isInnerApproxKKT_iff_isMaxOn_and_isMinOn`,
  `PaperLib.Optimization.isMaxOn_innerApproxFeasible_iff_exists_isInnerApproxKKT`,
  `PaperLib.Optimization.IsInnerApproxBigM.isInnerApproxKKT`,
  `PaperLib.Optimization.exists_isInnerApproxBigM_of_isInnerApproxKKT`,
  `PaperLib.Optimization.innerApprox_dualSlack_le_of_sum_abs_le`,
  `PaperLib.Optimization.innerApprox_dualSlack_le_of_norm_le`.
- `PaperLib.Optimization.innerApprox_oneDim_kkt`,
  `PaperLib.Optimization.concaveInnerApprox_oneDim_eq`,
  `PaperLib.Optimization.innerApprox_oneDim_dualSlack_le`,
  `PaperLib.Optimization.exists_isInnerApproxBigM_oneDim`,
  `PaperLib.Optimization.innerApprox_oneDim_sub_le`,
  `PaperLib.Optimization.lipschitzOnWith_concaveInnerApprox_oneDim`,
  `PaperLib.Optimization.innerApprox_oneDim_dualSlack_le_of_lipschitz`.
-/

public section

open Optimization Set
open scoped BigOperators InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Affine-Majorant Dual, KKT Conditions, and Big-$M$ Linearization -/

/-- The dual feasible set of affine majorants `(η, lam) ∈ ℝ × (Fin n → ℝ)` satisfying
`φ (z j) ≤ η + ∑ k, lam k * z j k` for every sample point `z j`. -/
def innerApproxDualFeasible {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ) :
    Set (ℝ × (Fin n → ℝ)) :=
  {p | ∀ j : Fin τ, φ (z j) ≤ p.1 + ∑ k : Fin n, p.2 k * z j k}

/-- Definitional unfolding of `PaperLib.Optimization.innerApproxDualFeasible`. -/
theorem innerApproxDualFeasible_def {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ) :
    innerApproxDualFeasible z φ =
      {p | ∀ j : Fin τ, φ (z j) ≤ p.1 + ∑ k : Fin n, p.2 k * z j k} := by rfl

/-- Membership characterization for `PaperLib.Optimization.innerApproxDualFeasible`. -/
@[grind =]
theorem mem_innerApproxDualFeasible_iff {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {p : ℝ × (Fin n → ℝ)} :
    p ∈ innerApproxDualFeasible z φ ↔
      ∀ j : Fin τ, φ (z j) ≤ p.1 + ∑ k : Fin n, p.2 k * z j k := Iff.rfl

/-- `innerApproxDualFeasible z φ` is always nonempty, witnessed by zero slope and constant offset
`∑ j, |φ (z j)|`. -/
theorem innerApproxDualFeasible_nonempty {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) : (innerApproxDualFeasible z φ).Nonempty := by
  refine ⟨(∑ j : Fin τ, |φ (z j)|, 0), fun j ↦ ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact (le_abs_self (φ (z j))).trans
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg (φ (z i))) (Finset.mem_univ j))

/-- Identification of `innerApproxDualFeasible z φ` with the preimage of the equality-only
simplex LP dual feasible set `simplexLPEqIneqDualFeasible`. -/
theorem innerApproxDualFeasible_eq_simplexLPEqIneqDualFeasible {τ n : ℕ}
    (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ) :
    innerApproxDualFeasible z φ =
      (fun p : ℝ × (Fin n → ℝ) ↦ (p.1, Fin.elim0, p.2)) ⁻¹'
        simplexLPEqIneqDualFeasible (fun j ↦ φ (z j)) Fin.elim0 (fun k j ↦ z j k) := by
  ext ⟨η, lam⟩
  simp only [mem_innerApproxDualFeasible_iff, Set.mem_preimage,
    mem_simplexLPEqIneqDualFeasible_iff, IsEmpty.forall_iff, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, true_and]

/-- Membership equivalence between `innerApproxDualFeasible` and `simplexLPEqIneqDualFeasible`. -/
theorem mem_innerApproxDualFeasible_iff_mem_simplexLPEqIneqDualFeasible {τ n : ℕ}
    {z : Fin τ → Fin n → ℝ} {φ : (Fin n → ℝ) → ℝ} {η : ℝ} {lam : Fin n → ℝ} :
    (η, lam) ∈ innerApproxDualFeasible z φ ↔
      (η, Fin.elim0, lam) ∈
        simplexLPEqIneqDualFeasible (fun j ↦ φ (z j)) Fin.elim0 (fun k j ↦ z j k) := by
  rw [innerApproxDualFeasible_eq_simplexLPEqIneqDualFeasible]
  rfl

/-- The affine-majorant dual optimal value at `x` for `concaveInnerApprox z φ x`, defined via
`simplexLPEqIneqDualOptVal`. -/
noncomputable def concaveInnerApproxDual {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  simplexLPEqIneqDualOptVal (fun j ↦ φ (z j)) Fin.elim0 Fin.elim0 (fun k j ↦ z j k) x

/-- Definitional unfolding of `PaperLib.Optimization.concaveInnerApproxDual`. -/
theorem concaveInnerApproxDual_def {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    concaveInnerApproxDual z φ x =
      simplexLPEqIneqDualOptVal (fun j ↦ φ (z j)) Fin.elim0 Fin.elim0 (fun k j ↦ z j k) x := by rfl

private lemma image_innerApproxDualFeasible_eq_simplexLPEqIneq {τ n : ℕ}
    (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ((fun p : ℝ × (Fin n → ℝ) ↦ p.1 + ∑ k : Fin n, p.2 k * x k) ''
        innerApproxDualFeasible z φ) =
      ((fun p : ℝ × (Fin 0 → ℝ) × (Fin n → ℝ) ↦
          p.1 + (∑ j : Fin 0, p.2.1 j * Fin.elim0 j) + ∑ k : Fin n, p.2.2 k * x k) ''
        simplexLPEqIneqDualFeasible (fun j ↦ φ (z j)) Fin.elim0 (fun k j ↦ z j k)) := by
  ext v
  simp only [Set.mem_image, mem_innerApproxDualFeasible_iff, mem_simplexLPEqIneqDualFeasible_iff,
    IsEmpty.forall_iff, Finset.univ_eq_empty, Finset.sum_empty, add_zero, true_and]
  exact ⟨fun ⟨⟨η, lam⟩, h, hv⟩ ↦ ⟨(η, Fin.elim0, lam), h, hv⟩,
    fun ⟨⟨η, _, lam⟩, h, hv⟩ ↦ ⟨(η, lam), h, hv⟩⟩

/-- Infimum formula for `concaveInnerApproxDual z φ x` over `innerApproxDualFeasible z φ`. -/
theorem concaveInnerApproxDual_eq_sInf {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    concaveInnerApproxDual z φ x =
      sInf ((fun p : ℝ × (Fin n → ℝ) ↦ p.1 + ∑ k : Fin n, p.2 k * x k) ''
        innerApproxDualFeasible z φ) := by
  rw [concaveInnerApproxDual_def, simplexLPEqIneqDualOptVal_def,
    image_innerApproxDualFeasible_eq_simplexLPEqIneq]

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for `concaveInnerApprox z φ x`: primal
feasibility `μ ∈ innerApproxFeasible z x`, dual feasibility
`(η, lam) ∈ innerApproxDualFeasible z φ`, and complementary slackness
`μ j * (η + ∑ k, lam k * z j k - φ (z j)) = 0` for all `j`. -/
def IsInnerApproxKKT {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (μ : Fin τ → ℝ) (η : ℝ) (lam : Fin n → ℝ) : Prop :=
  μ ∈ innerApproxFeasible z x ∧ (η, lam) ∈ innerApproxDualFeasible z φ ∧
    ∀ j : Fin τ, μ j * (η + ∑ k : Fin n, lam k * z j k - φ (z j)) = 0

/-- Definitional unfolding of `PaperLib.Optimization.IsInnerApproxKKT`. -/
theorem isInnerApproxKKT_def {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (μ : Fin τ → ℝ) (η : ℝ) (lam : Fin n → ℝ) :
    IsInnerApproxKKT z φ x μ η lam =
      (μ ∈ innerApproxFeasible z x ∧ (η, lam) ∈ innerApproxDualFeasible z φ ∧
        ∀ j : Fin τ, μ j * (η + ∑ k : Fin n, lam k * z j k - φ (z j)) = 0) := by rfl

/-- Characterization of `PaperLib.Optimization.IsInnerApproxKKT`. -/
@[grind =]
theorem isInnerApproxKKT_iff {τ n : ℕ} {z : Fin τ → Fin n → ℝ} {φ : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {μ : Fin τ → ℝ} {η : ℝ} {lam : Fin n → ℝ} :
    IsInnerApproxKKT z φ x μ η lam ↔
      μ ∈ innerApproxFeasible z x ∧ (η, lam) ∈ innerApproxDualFeasible z φ ∧
        ∀ j : Fin τ, μ j * (η + ∑ k : Fin n, lam k * z j k - φ (z j)) = 0 := Iff.rfl

/-- Primal feasibility projection from `PaperLib.Optimization.IsInnerApproxKKT`. -/
theorem IsInnerApproxKKT.innerApproxFeasible {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {μ : Fin τ → ℝ} {η : ℝ} {lam : Fin n → ℝ}
    (h : IsInnerApproxKKT z φ x μ η lam) : μ ∈ innerApproxFeasible z x := h.1

/-- Dual feasibility projection from `PaperLib.Optimization.IsInnerApproxKKT`. -/
theorem IsInnerApproxKKT.innerApproxDualFeasible {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {μ : Fin τ → ℝ} {η : ℝ} {lam : Fin n → ℝ}
    (h : IsInnerApproxKKT z φ x μ η lam) : (η, lam) ∈ innerApproxDualFeasible z φ := h.2.1

/-- Complementary slackness projection from `PaperLib.Optimization.IsInnerApproxKKT`. -/
theorem IsInnerApproxKKT.compSlack {τ n : ℕ} {z : Fin τ → Fin n → ℝ} {φ : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {μ : Fin τ → ℝ} {η : ℝ} {lam : Fin n → ℝ}
    (h : IsInnerApproxKKT z φ x μ η lam) (j : Fin τ) :
    μ j * (η + ∑ k : Fin n, lam k * z j k - φ (z j)) = 0 := h.2.2 j

/-- If `IsInnerApproxKKT z φ x μ η lam` holds and `μ j ≠ 0`, then the affine majorant is tight
at sample point `z j`. -/
theorem IsInnerApproxKKT.eq_of_ne_zero {τ n : ℕ} {z : Fin τ → Fin n → ℝ} {φ : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {μ : Fin τ → ℝ} {η : ℝ} {lam : Fin n → ℝ}
    (h : IsInnerApproxKKT z φ x μ η lam) {j : Fin τ} (hj : μ j ≠ 0) :
    φ (z j) = η + ∑ k : Fin n, lam k * z j k := by
  have hzero := (mul_eq_zero.mp (h.compSlack j)).resolve_left hj
  linarith

/-- Big-$M$ mixed-integer linearization of the KKT conditions for `concaveInnerApprox z φ x` with
constants `M₁, M₂` and binary indicators `u : Fin τ → ℝ`. -/
def IsInnerApproxBigM {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (M₁ M₂ : ℝ) (μ : Fin τ → ℝ) (η : ℝ) (lam : Fin n → ℝ)
    (u : Fin τ → ℝ) : Prop :=
  μ ∈ innerApproxFeasible z x ∧ (η, lam) ∈ innerApproxDualFeasible z φ ∧
    ∀ j : Fin τ, IsBinary (u j) ∧ μ j ≤ M₁ * u j ∧
      η + ∑ k : Fin n, lam k * z j k - φ (z j) ≤ M₂ * (1 - u j)

/-- Definitional unfolding of `PaperLib.Optimization.IsInnerApproxBigM`. -/
theorem isInnerApproxBigM_def {τ n : ℕ} (z : Fin τ → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (M₁ M₂ : ℝ) (μ : Fin τ → ℝ) (η : ℝ) (lam : Fin n → ℝ)
    (u : Fin τ → ℝ) :
    IsInnerApproxBigM z φ x M₁ M₂ μ η lam u =
      (μ ∈ innerApproxFeasible z x ∧ (η, lam) ∈ innerApproxDualFeasible z φ ∧
        ∀ j : Fin τ, IsBinary (u j) ∧ μ j ≤ M₁ * u j ∧
          η + ∑ k : Fin n, lam k * z j k - φ (z j) ≤ M₂ * (1 - u j)) := by rfl

/-- Characterization of `PaperLib.Optimization.IsInnerApproxBigM`. -/
@[grind =]
theorem isInnerApproxBigM_iff {τ n : ℕ} {z : Fin τ → Fin n → ℝ} {φ : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {M₁ M₂ : ℝ} {μ : Fin τ → ℝ} {η : ℝ} {lam : Fin n → ℝ}
    {u : Fin τ → ℝ} :
    IsInnerApproxBigM z φ x M₁ M₂ μ η lam u ↔
      μ ∈ innerApproxFeasible z x ∧ (η, lam) ∈ innerApproxDualFeasible z φ ∧
        ∀ j : Fin τ, IsBinary (u j) ∧ μ j ≤ M₁ * u j ∧
          η + ∑ k : Fin n, lam k * z j k - φ (z j) ≤ M₂ * (1 - u j) := Iff.rfl

/-- Primal feasibility projection from `PaperLib.Optimization.IsInnerApproxBigM`. -/
theorem IsInnerApproxBigM.innerApproxFeasible {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {M₁ M₂ : ℝ} {μ : Fin τ → ℝ} {η : ℝ}
    {lam : Fin n → ℝ} {u : Fin τ → ℝ} (h : IsInnerApproxBigM z φ x M₁ M₂ μ η lam u) :
    μ ∈ innerApproxFeasible z x := h.1

/-- Dual feasibility projection from `PaperLib.Optimization.IsInnerApproxBigM`. -/
theorem IsInnerApproxBigM.innerApproxDualFeasible {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {M₁ M₂ : ℝ} {μ : Fin τ → ℝ} {η : ℝ}
    {lam : Fin n → ℝ} {u : Fin τ → ℝ} (h : IsInnerApproxBigM z φ x M₁ M₂ μ η lam u) :
    (η, lam) ∈ innerApproxDualFeasible z φ := h.2.1

/-- Increasing Big-$M$ constants preserves `PaperLib.Optimization.IsInnerApproxBigM`. -/
theorem IsInnerApproxBigM.mono_constants {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {M₁ M₂ M₁' M₂' : ℝ} {μ : Fin τ → ℝ} {η : ℝ}
    {lam : Fin n → ℝ} {u : Fin τ → ℝ} (h : IsInnerApproxBigM z φ x M₁ M₂ μ η lam u)
    (h1 : M₁ ≤ M₁') (h2 : M₂ ≤ M₂') : IsInnerApproxBigM z φ x M₁' M₂' μ η lam u :=
  ⟨h.1, h.2.1, fun j ↦
    let ⟨hu, hmu, hd⟩ := h.2.2 j
    ⟨hu, hmu.trans (mul_le_mul_of_nonneg_right h1 hu.nonneg),
      hd.trans (mul_le_mul_of_nonneg_right h2 hu.one_sub.nonneg)⟩⟩

/-! ### 2. Strong Duality, Dual Attainment, KKT Equivalence, and Big-$M$ Exactness -/

/-- Exact algebraic duality-gap identity for `innerApproxFeasible z x` and any affine functional
`(η, lam)`. -/
theorem innerApprox_duality_gap_identity {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} {μ : Fin τ → ℝ} (hμ : μ ∈ innerApproxFeasible z x)
    (η : ℝ) (lam : Fin n → ℝ) :
    (η + ∑ k : Fin n, lam k * x k) - ∑ j : Fin τ, μ j * φ (z j) =
      ∑ j : Fin τ, μ j * (η + ∑ k : Fin n, lam k * z j k - φ (z j)) := by
  have hμ' := mem_innerApproxFeasible_iff.mp hμ
  have h1 : ∑ j : Fin τ, μ j * (η + ∑ k : Fin n, lam k * z j k - φ (z j)) =
      (∑ j : Fin τ, μ j) * η + (∑ j : Fin τ, ∑ k : Fin n, μ j * (lam k * z j k)) -
        ∑ j : Fin τ, μ j * φ (z j) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_mul]
  have h2 : ∑ j : Fin τ, ∑ k : Fin n, μ j * (lam k * z j k) = ∑ k : Fin n, lam k * x k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hμ'.2 k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, hμ'.1.2, one_mul, h2]

/-- **Weak duality**: for any primal feasible `μ ∈ innerApproxFeasible z x` and dual feasible
`(η, lam) ∈ innerApproxDualFeasible z φ`, the primal objective is bounded above by the dual
objective. -/
theorem innerApprox_weak_duality {τ n : ℕ} {z : Fin τ → Fin n → ℝ} {φ : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {μ : Fin τ → ℝ} {η : ℝ} {lam : Fin n → ℝ}
    (hμ : μ ∈ innerApproxFeasible z x) (hp : (η, lam) ∈ innerApproxDualFeasible z φ) :
    ∑ j : Fin τ, μ j * φ (z j) ≤ η + ∑ k : Fin n, lam k * x k := by
  have hgap := innerApprox_duality_gap_identity z φ hμ η lam
  have hnn : 0 ≤ ∑ j : Fin τ, μ j * (η + ∑ k : Fin n, lam k * z j k - φ (z j)) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg ((mem_innerApproxFeasible_iff.mp hμ).1.1 j) (sub_nonneg.mpr (hp j))
  linarith

/-- Whenever `x ∈ convexHull ℝ (Set.range z)`, the dual objective image over
`innerApproxDualFeasible z φ` is bounded below. -/
theorem bddBelow_image_innerApproxDualFeasible {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range z)) :
    BddBelow ((fun p : ℝ × (Fin n → ℝ) ↦ p.1 + ∑ k : Fin n, p.2 k * x k) ''
      innerApproxDualFeasible z φ) := by
  obtain ⟨μ, hμ⟩ := (innerApproxFeasible_nonempty_iff_mem_convexHull z x).mpr hx
  refine ⟨∑ j : Fin τ, μ j * φ (z j), ?_⟩
  rintro _ ⟨⟨η, lam⟩, hp, rfl⟩
  exact innerApprox_weak_duality hμ hp

/-- Every dual feasible affine majorant `(η, lam)` gives an upper bound on
`concaveInnerApproxDual z φ x` when `x ∈ convexHull ℝ (Set.range z)`. -/
theorem concaveInnerApproxDual_le_of_mem {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range z))
    {p : ℝ × (Fin n → ℝ)} (hp : p ∈ innerApproxDualFeasible z φ) :
    concaveInnerApproxDual z φ x ≤ p.1 + ∑ k : Fin n, p.2 k * x k := by
  rw [concaveInnerApproxDual_eq_sInf]
  exact csInf_le (bddBelow_image_innerApproxDualFeasible z φ hx) ⟨p, hp, rfl⟩

/-- **Weak duality for optimal values**: whenever `x ∈ convexHull ℝ (Set.range z)`,
`concaveInnerApprox z φ x ≤ concaveInnerApproxDual z φ x`. -/
theorem concaveInnerApprox_le_concaveInnerApproxDual {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range z)) :
    concaveInnerApprox z φ x ≤ concaveInnerApproxDual z φ x := by
  have hne : (innerApproxFeasible z x).Nonempty :=
    (innerApproxFeasible_nonempty_iff_mem_convexHull z x).mpr hx
  rw [concaveInnerApprox_eq_sSup, concaveInnerApproxDual_eq_sInf]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  refine le_csInf ((innerApproxDualFeasible_nonempty z φ).image _) ?_
  rintro _ ⟨⟨η, lam⟩, hp, rfl⟩
  exact innerApprox_weak_duality hμ hp

/-- **Unconditional strong duality**: whenever `x ∈ convexHull ℝ (Set.range z)`,
`concaveInnerApprox z φ x = concaveInnerApproxDual z φ x`. -/
theorem concaveInnerApprox_eq_concaveInnerApproxDual {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range z)) :
    concaveInnerApprox z φ x = concaveInnerApproxDual z φ x := by
  rw [concaveInnerApprox_def, concaveInnerApproxDual_def]
  refine simplexLPEqIneqOptVal_eq_simplexLPEqIneqDualOptVal _ _ _ _ _ ?_
  rw [← innerApproxFeasible_eq_simplexLPEqIneqFeasible]
  exact (innerApproxFeasible_nonempty_iff_mem_convexHull z x).mpr hx

private noncomputable def dualStandardFormMap {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (x : Fin n → ℝ) : (Bool ⊕ (Bool × Fin n) ⊕ Fin τ → ℝ) →ₗ[ℝ] (Fin τ → ℝ) × ℝ where
  toFun u :=
    (fun j ↦ (u (.inl true) - u (.inl false)) +
        (∑ k : Fin n, (u (.inr (.inl (true, k))) - u (.inr (.inl (false, k)))) * z j k) -
        u (.inr (.inr j)),
      (u (.inl true) - u (.inl false)) +
        ∑ k : Fin n, (u (.inr (.inl (true, k))) - u (.inr (.inl (false, k)))) * x k)
  map_add' u v := by
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · dsimp only [Prod.fst_add, Pi.add_apply]
      have hs : ∑ k : Fin n, ((u (.inr (.inl (true, k))) + v (.inr (.inl (true, k)))) -
          (u (.inr (.inl (false, k))) + v (.inr (.inl (false, k))))) * z j k =
          (∑ k : Fin n, (u (.inr (.inl (true, k))) - u (.inr (.inl (false, k)))) * z j k) +
          ∑ k : Fin n, (v (.inr (.inl (true, k))) - v (.inr (.inl (false, k)))) * z j k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs]; ring
    · dsimp only [Prod.snd_add, Pi.add_apply]
      have hs : ∑ k : Fin n, ((u (.inr (.inl (true, k))) + v (.inr (.inl (true, k)))) -
          (u (.inr (.inl (false, k))) + v (.inr (.inl (false, k))))) * x k =
          (∑ k : Fin n, (u (.inr (.inl (true, k))) - u (.inr (.inl (false, k)))) * x k) +
          ∑ k : Fin n, (v (.inr (.inl (true, k))) - v (.inr (.inl (false, k)))) * x k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs]; ring
  map_smul' r u := by
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · dsimp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hs : ∑ k : Fin n, (r * u (.inr (.inl (true, k))) - r * u (.inr (.inl (false, k)))) *
          z j k = r * ∑ k : Fin n,
          (u (.inr (.inl (true, k))) - u (.inr (.inl (false, k)))) * z j k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs]; ring
    · dsimp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hs : ∑ k : Fin n, (r * u (.inr (.inl (true, k))) - r * u (.inr (.inl (false, k)))) *
          x k = r * ∑ k : Fin n,
          (u (.inr (.inl (true, k))) - u (.inr (.inl (false, k)))) * x k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs]; ring

private lemma isClosed_innerApproxDualObj_image {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    IsClosed ((fun p : ℝ × (Fin n → ℝ) ↦ p.1 + ∑ k : Fin n, p.2 k * x k) ''
      innerApproxDualFeasible z φ) := by
  have himg :
      ((fun p : ℝ × (Fin n → ℝ) ↦ p.1 + ∑ k : Fin n, p.2 k * x k) ''
          innerApproxDualFeasible z φ) =
        (fun v : ℝ ↦ (fun j : Fin τ ↦ φ (z j), v)) ⁻¹'
          (dualStandardFormMap z x '' {u | ∀ i, 0 ≤ u i}) := by
    ext v
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, mem_innerApproxDualFeasible_iff]
    constructor
    · rintro ⟨⟨η, lam⟩, hfeas, rfl⟩
      let u : Bool ⊕ (Bool × Fin n) ⊕ Fin τ → ℝ := fun i ↦
        match i with
        | .inl true => max η 0
        | .inl false => max (-η) 0
        | .inr (.inl (true, k)) => max (lam k) 0
        | .inr (.inl (false, k)) => max (-lam k) 0
        | .inr (.inr j) => η + (∑ k : Fin n, lam k * z j k) - φ (z j)
      have hη : max η 0 - max (-η) 0 = η := by
        rcases le_total 0 η with h | h <;> simp [h]
      have hlam : ∀ k, max (lam k) 0 - max (-lam k) 0 = lam k := fun k ↦ by
        rcases le_total 0 (lam k) with h | h <;> simp [h]
      refine ⟨u, ?_, ?_⟩
      · rintro (b | ⟨b, k⟩ | j)
        · cases b <;> exact le_max_right _ _
        · cases b <;> exact le_max_right _ _
        · exact sub_nonneg.mpr (hfeas j)
      · ext j
        · simp only [dualStandardFormMap, LinearMap.coe_mk, AddHom.coe_mk, u, hη, hlam]
          ring
        · simp only [dualStandardFormMap, LinearMap.coe_mk, AddHom.coe_mk, u, hη, hlam]
    · rintro ⟨u, hu, heq⟩
      let η : ℝ := u (.inl true) - u (.inl false)
      let lam : Fin n → ℝ := fun k ↦ u (.inr (.inl (true, k))) - u (.inr (.inl (false, k)))
      have heq1 := congrArg Prod.fst heq
      have heq2 := congrArg Prod.snd heq
      refine ⟨(η, lam), fun j ↦ ?_, heq2⟩
      have hj := congrFun heq1 j
      have hslack : 0 ≤ u (.inr (.inr j)) := hu (.inr (.inr j))
      dsimp only [dualStandardFormMap, LinearMap.coe_mk, AddHom.coe_mk] at hj
      linarith
  rw [himg]
  exact (dualStandardFormMap z x).isClosed_image_nonneg.preimage
    (continuous_const.prodMk continuous_id)

/-- **Dual attainment**: whenever `x ∈ convexHull ℝ (Set.range z)`, there exists a dual feasible
affine majorant `(η, lam) ∈ innerApproxDualFeasible z φ` minimizing the dual objective and
attaining `concaveInnerApproxDual z φ x`. -/
theorem exists_isMinOn_concaveInnerApproxDual {τ n : ℕ} (z : Fin τ → Fin n → ℝ)
    (φ : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range z)) :
    ∃ p ∈ innerApproxDualFeasible z φ,
      IsMinOn (fun q ↦ q.1 + ∑ k : Fin n, q.2 k * x k) (innerApproxDualFeasible z φ) p ∧
        p.1 + ∑ k : Fin n, p.2 k * x k = concaveInnerApproxDual z φ x := by
  have hne : ((fun p : ℝ × (Fin n → ℝ) ↦ p.1 + ∑ k : Fin n, p.2 k * x k) ''
      innerApproxDualFeasible z φ).Nonempty :=
    (innerApproxDualFeasible_nonempty z φ).image _
  have hmem := (isClosed_innerApproxDualObj_image z φ x).csInf_mem hne
    (bddBelow_image_innerApproxDualFeasible z φ hx)
  rw [← concaveInnerApproxDual_eq_sInf z φ x] at hmem
  rcases hmem with ⟨p, hp, hval⟩
  exact ⟨p, hp, fun q hq ↦ hval.symm ▸ concaveInnerApproxDual_le_of_mem hx hq, hval⟩

/-- **KKT characterization of primal–dual optimality**: a triple `(μ, η, lam)` satisfies
`IsInnerApproxKKT z φ x μ η lam` if and only if `μ` is primal optimal on `innerApproxFeasible z x`
and `(η, lam)` is dual optimal on `innerApproxDualFeasible z φ`. -/
theorem isInnerApproxKKT_iff_isMaxOn_and_isMinOn {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {μ : Fin τ → ℝ} {η : ℝ} {lam : Fin n → ℝ} :
    IsInnerApproxKKT z φ x μ η lam ↔
      (μ ∈ innerApproxFeasible z x ∧
        IsMaxOn (fun ν ↦ ∑ j : Fin τ, ν j * φ (z j)) (innerApproxFeasible z x) μ) ∧
      ((η, lam) ∈ innerApproxDualFeasible z φ ∧
        IsMinOn (fun p ↦ p.1 + ∑ k : Fin n, p.2 k * x k)
          (innerApproxDualFeasible z φ) (η, lam)) := by
  constructor
  · rintro ⟨hμ, hp, hcs⟩
    have hgap0 : ∑ j : Fin τ, μ j * (η + ∑ k : Fin n, lam k * z j k - φ (z j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hcs j
    have heq : ∑ j : Fin τ, μ j * φ (z j) = η + ∑ k : Fin n, lam k * x k := by
      linarith [innerApprox_duality_gap_identity z φ hμ η lam]
    refine ⟨⟨hμ, fun ν hν ↦ ?_⟩, ⟨hp, fun q hq ↦ ?_⟩⟩
    · exact (innerApprox_weak_duality hν hp).trans_eq heq.symm
    · exact heq.symm.trans_le (innerApprox_weak_duality hμ hq)
  · rintro ⟨⟨hμ, hmax⟩, ⟨hp, hmin⟩⟩
    have hx : x ∈ convexHull ℝ (Set.range z) :=
      (innerApproxFeasible_nonempty_iff_mem_convexHull z x).mp ⟨μ, hμ⟩
    have hprimal : ∑ j : Fin τ, μ j * φ (z j) = concaveInnerApprox z φ x := by
      rw [concaveInnerApprox_eq_sSup]
      exact le_antisymm (le_csSup (bddAbove_image_innerApproxFeasible z φ x) ⟨μ, hμ, rfl⟩)
        (csSup_le ⟨_, ⟨μ, hμ, rfl⟩⟩ (by rintro _ ⟨ν, hν, rfl⟩; exact hmax hν))
    have hdual : η + ∑ k : Fin n, lam k * x k = concaveInnerApproxDual z φ x := by
      rw [concaveInnerApproxDual_eq_sInf]
      exact le_antisymm
        (le_csInf ⟨_, ⟨(η, lam), hp, rfl⟩⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq))
        (csInf_le (bddBelow_image_innerApproxDualFeasible z φ hx) ⟨(η, lam), hp, rfl⟩)
    have hstrong := concaveInnerApprox_eq_concaveInnerApproxDual z φ hx
    have hsum0 : ∑ j : Fin τ, μ j * (η + ∑ k : Fin n, lam k * z j k - φ (z j)) = 0 := by
      linarith [innerApprox_duality_gap_identity z φ hμ η lam]
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin τ)),
        0 ≤ μ j * (η + ∑ k : Fin n, lam k * z j k - φ (z j)) :=
      fun j _ ↦ mul_nonneg ((mem_innerApproxFeasible_iff.mp hμ).1.1 j) (sub_nonneg.mpr (hp j))
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum0
    exact ⟨hμ, hp, fun j ↦ hsum0 j (Finset.mem_univ j)⟩

/-- Primal optimality of `μ ∈ innerApproxFeasible z x` is equivalent to the existence of dual
multipliers `(η, lam)` forming a KKT triple at `x`. -/
theorem isMaxOn_innerApproxFeasible_iff_exists_isInnerApproxKKT {τ n : ℕ}
    {z : Fin τ → Fin n → ℝ} {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {μ : Fin τ → ℝ} :
    (μ ∈ innerApproxFeasible z x ∧
        IsMaxOn (fun ν ↦ ∑ j : Fin τ, ν j * φ (z j)) (innerApproxFeasible z x) μ) ↔
      ∃ η lam, IsInnerApproxKKT z φ x μ η lam := by
  constructor
  · rintro ⟨hμ, hmax⟩
    have hx : x ∈ convexHull ℝ (Set.range z) :=
      (innerApproxFeasible_nonempty_iff_mem_convexHull z x).mp ⟨μ, hμ⟩
    obtain ⟨⟨η, lam⟩, hp, hmin, _⟩ := exists_isMinOn_concaveInnerApproxDual z φ hx
    exact ⟨η, lam, isInnerApproxKKT_iff_isMaxOn_and_isMinOn.mpr ⟨⟨hμ, hmax⟩, ⟨hp, hmin⟩⟩⟩
  · rintro ⟨η, lam, hkkt⟩
    exact (isInnerApproxKKT_iff_isMaxOn_and_isMinOn.mp hkkt).1

/-- **Big-$M$ soundness**: for arbitrary `M₁, M₂ : ℝ`, any tuple satisfying `IsInnerApproxBigM`
satisfies `IsInnerApproxKKT` (and hence primal and dual optimality). -/
theorem IsInnerApproxBigM.isInnerApproxKKT {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {M₁ M₂ : ℝ} {μ : Fin τ → ℝ} {η : ℝ}
    {lam : Fin n → ℝ} {u : Fin τ → ℝ} (h : IsInnerApproxBigM z φ x M₁ M₂ μ η lam u) :
    IsInnerApproxKKT z φ x μ η lam := by
  refine ⟨h.1, h.2.1, fun j ↦ ?_⟩
  rcases h.2.2 j with ⟨hu, hmu, hslack⟩
  rcases hu with hu0 | hu1
  · rw [hu0, mul_zero] at hmu
    have hμ0 : μ j = 0 := le_antisymm hmu ((mem_innerApproxFeasible_iff.mp h.1).1.1 j)
    rw [hμ0, zero_mul]
  · rw [hu1, sub_self, mul_zero] at hslack
    have hs0 : η + ∑ k : Fin n, lam k * z j k - φ (z j) = 0 :=
      le_antisymm hslack (sub_nonneg.mpr (h.2.1 j))
    rw [hs0, mul_zero]

/-- **Big-$M$ completeness**: any KKT triple `(μ, η, lam)` admits binary indicators `u` satisfying
`IsInnerApproxBigM` whenever `1 ≤ M₁` and `M₂` dominates every dual slack. -/
theorem exists_isInnerApproxBigM_of_isInnerApproxKKT {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {M₁ M₂ : ℝ} {μ : Fin τ → ℝ} {η : ℝ}
    {lam : Fin n → ℝ} (h : IsInnerApproxKKT z φ x μ η lam) (hM₁ : 1 ≤ M₁)
    (hM₂ : ∀ j : Fin τ, η + ∑ k : Fin n, lam k * z j k - φ (z j) ≤ M₂) :
    ∃ u : Fin τ → ℝ, IsInnerApproxBigM z φ x M₁ M₂ μ η lam u := by
  classical
  let u : Fin τ → ℝ := fun j ↦ if 0 < μ j then 1 else 0
  refine ⟨u, h.1, h.2.1, fun j ↦ ⟨isBinary_ite (0 < μ j), ?_, ?_⟩⟩
  · dsimp only [u]
    split_ifs with hj
    · rw [mul_one]
      exact (probSimplex_le_one (mem_innerApproxFeasible_iff.mp h.1).1 j).trans hM₁
    · rw [mul_zero]
      exact le_of_not_gt hj
  · dsimp only [u]
    split_ifs with hj
    · rw [sub_self, mul_zero]
      have heq := h.eq_of_ne_zero hj.ne'
      linarith
    · rw [sub_zero, mul_one]
      exact hM₂ j

/-- General dual-slack upper bound via coordinatewise `ℓ¹` variation: if `(η, lam)` is dual
feasible, active at sample point `z j₀`, and `∑ k, |lam k * (z j k - z j₀ k)| ≤ D`, then the dual
slack at `z j` lies in `[0, D + (φ (z j₀) - φ (z j))]`. -/
theorem innerApprox_dualSlack_le_of_sum_abs_le {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {η : ℝ} {lam : Fin n → ℝ} {j j₀ : Fin τ} {D : ℝ}
    (hp : (η, lam) ∈ innerApproxDualFeasible z φ)
    (hact : η + ∑ k : Fin n, lam k * z j₀ k = φ (z j₀))
    (hD : ∑ k : Fin n, |lam k * (z j k - z j₀ k)| ≤ D) :
    0 ≤ η + ∑ k : Fin n, lam k * z j k - φ (z j) ∧
      η + ∑ k : Fin n, lam k * z j k - φ (z j) ≤ D + (φ (z j₀) - φ (z j)) := by
  refine ⟨sub_nonneg.mpr (hp j), ?_⟩
  have hid : η + ∑ k : Fin n, lam k * z j k - φ (z j) =
      (∑ k : Fin n, lam k * (z j k - z j₀ k)) + (φ (z j₀) - φ (z j)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← hact]
    ring
  have hsum_le : ∑ k : Fin n, lam k * (z j k - z j₀ k) ≤ D :=
    (Finset.sum_le_sum fun k _ ↦ le_abs_self _).trans hD
  linarith

/-- General dual-slack upper bound via Euclidean Cauchy–Schwarz: if `(η, lam)` is dual feasible,
active at `z j₀`, and `‖WithLp.toLp 2 lam‖ * ‖WithLp.toLp 2 (z j - z j₀)‖ ≤ D`, then the dual
slack at `z j` lies in `[0, D + (φ (z j₀) - φ (z j))]`. -/
theorem innerApprox_dualSlack_le_of_norm_le {τ n : ℕ} {z : Fin τ → Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} {η : ℝ} {lam : Fin n → ℝ} {j j₀ : Fin τ} {D : ℝ}
    (hp : (η, lam) ∈ innerApproxDualFeasible z φ)
    (hact : η + ∑ k : Fin n, lam k * z j₀ k = φ (z j₀))
    (hD : ‖WithLp.toLp 2 lam‖ * ‖WithLp.toLp 2 (z j - z j₀)‖ ≤ D) :
    0 ≤ η + ∑ k : Fin n, lam k * z j k - φ (z j) ∧
      η + ∑ k : Fin n, lam k * z j k - φ (z j) ≤ D + (φ (z j₀) - φ (z j)) := by
  refine ⟨sub_nonneg.mpr (hp j), ?_⟩
  have hid : η + ∑ k : Fin n, lam k * z j k - φ (z j) =
      ⟪WithLp.toLp 2 lam, WithLp.toLp 2 (z j - z j₀)⟫_ℝ + (φ (z j₀) - φ (z j)) := by
    have hinner : ⟪WithLp.toLp 2 lam, WithLp.toLp 2 (z j - z j₀)⟫_ℝ =
        ∑ k : Fin n, lam k * (z j k - z j₀ k) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Pi.sub_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hinner]
    simp only [mul_sub, Finset.sum_sub_distrib, ← hact]
    ring
  have hcs : ⟪WithLp.toLp 2 lam, WithLp.toLp 2 (z j - z j₀)⟫_ℝ ≤ D :=
    (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)).trans hD
  linarith

/-! ### 3. Univariate Exact Interpolation, Big-$M$ Bounds, and Lipschitz Preservation -/

/-- Exact convex-hull characterization for a nonempty monotone 1D grid `z₀ : Fin τ → ℝ`:
`convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))` equals the closed coordinate interval
`[z₀ ⟨0, hτ⟩, z₀ ⟨τ - 1, ...⟩]`. -/
theorem convexHull_range_oneDim_eq {τ : ℕ} (hτ : 0 < τ) {z₀ : Fin τ → ℝ} (hz₀ : Monotone z₀) :
    convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j)) =
      {y : Fin 1 → ℝ | z₀ ⟨0, hτ⟩ ≤ y 0 ∧ y 0 ≤ z₀ ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩} := by
  let z : Fin τ → Fin 1 → ℝ := fun j _ ↦ z₀ j
  let j0 : Fin τ := ⟨0, hτ⟩
  let jL : Fin τ := ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩
  let S : Set (Fin 1 → ℝ) := {y : Fin 1 → ℝ | z₀ j0 ≤ y 0 ∧ y 0 ≤ z₀ jL}
  have hconvS : Convex ℝ S := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, S]
    have hlo : z₀ j0 = a * z₀ j0 + b * z₀ j0 := by rw [← add_mul, hab, one_mul]
    have hhi : z₀ jL = a * z₀ jL + b * z₀ jL := by rw [← add_mul, hab, one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb],
      by linarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]⟩
  refine le_antisymm (convexHull_min ?_ hconvS) ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨hz₀ (Fin.le_def.mpr (Nat.zero_le _)), hz₀ (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))⟩
  · intro y hy
    rcases eq_or_lt_of_le (hz₀ (Fin.le_def.mpr (Nat.le_sub_one_of_lt j0.isLt) : j0 ≤ jL)) with
        heq | hlt
    · have hy0 : y = z j0 := funext fun k ↦ by
        rw [Fin.eq_zero k]; exact le_antisymm (hy.2.trans heq.symm.le) hy.1
      rw [hy0]
      exact subset_convexHull ℝ (Set.range z) (Set.mem_range_self j0)
    · have hden : 0 < z₀ jL - z₀ j0 := sub_pos.mpr hlt
      let t : ℝ := (y 0 - z₀ j0) / (z₀ jL - z₀ j0)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hy.2 _)
      have hy_seg : (1 - t) • z j0 + t • z jL = y := funext fun k ↦ by
        rw [Fin.eq_zero k]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, t]
        field_simp [hden.ne']; ring
      rw [← hy_seg]
      exact (convex_convexHull ℝ (Set.range z))
        (subset_convexHull ℝ (Set.range z) (Set.mem_range_self j0))
        (subset_convexHull ℝ (Set.range z) (Set.mem_range_self jL))
        (sub_nonneg.mpr ht1) ht0 (by ring)

/-- Equivalence between concavity of `φ : (Fin 1 → ℝ) → ℝ` on `convexHull ℝ (Set.range z)` and
concavity of `t ↦ φ (fun _ ↦ t)` on `[z₀ ⟨0, hτ⟩, z₀ ⟨τ - 1, ...⟩]`. -/
theorem concaveOn_convexHull_oneDim_iff {τ : ℕ} (hτ : 0 < τ) {z₀ : Fin τ → ℝ}
    (hz₀ : Monotone z₀) (φ : (Fin 1 → ℝ) → ℝ) :
    ConcaveOn ℝ (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) φ ↔
      ConcaveOn ℝ (Set.Icc (z₀ ⟨0, hτ⟩) (z₀ ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩))
        (fun t ↦ φ (fun _ ↦ t)) := by
  rw [convexHull_range_oneDim_eq hτ hz₀]
  let S : Set (Fin 1 → ℝ) :=
    {y : Fin 1 → ℝ | z₀ ⟨0, hτ⟩ ≤ y 0 ∧ y 0 ≤ z₀ ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩}
  let I : Set ℝ := Set.Icc (z₀ ⟨0, hτ⟩) (z₀ ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩)
  have hconvS : Convex ℝ S := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, S]
    have hlo : z₀ ⟨0, hτ⟩ = a * z₀ ⟨0, hτ⟩ + b * z₀ ⟨0, hτ⟩ := by rw [← add_mul, hab, one_mul]
    have hhi : z₀ ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩ =
        a * z₀ ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩ + b * z₀ ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩ := by
      rw [← add_mul, hab, one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb],
      by linarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]⟩
  constructor
  · intro hφ
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have key := hφ.2 (x := fun _ ↦ x) hx (y := fun _ ↦ y) hy ha hb hab
    have hsm : (a • (fun _ : Fin 1 ↦ x) + b • (fun _ : Fin 1 ↦ y)) = fun _ ↦ a * x + b * y :=
      funext fun k ↦ by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsm] at key
    simpa [smul_eq_mul] using key
  · intro hφ
    refine ⟨hconvS, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx_eq : x = fun _ ↦ x 0 := funext fun k ↦ by rw [Fin.eq_zero k]
    have hy_eq : y = fun _ ↦ y 0 := funext fun k ↦ by rw [Fin.eq_zero k]
    have hsm : a • x + b • y = fun _ ↦ a * x 0 + b * y 0 :=
      funext fun k ↦ by rw [Fin.eq_zero k]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsm]
    have key := hφ.2 hx hy ha hb hab
    have h1 : (fun t ↦ φ (fun _ ↦ t)) (x 0) = φ x := congrArg φ hx_eq.symm
    have h2 : (fun t ↦ φ (fun _ ↦ t)) (y 0) = φ y := congrArg φ hy_eq.symm
    have h3 : (fun t ↦ φ (fun _ ↦ t)) (a • x 0 + b • y 0) = φ (fun _ ↦ a * x 0 + b * y 0) := by
      simp [smul_eq_mul]
    rw [h1, h2, h3] at key
    exact key

private lemma oneDim_dist_eq (x y : Fin 1 → ℝ) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, Pi.norm_def]
  simp [Finset.univ_unique, Real.norm_eq_abs]

private noncomputable def oneDimWeights {τ : ℕ} (t : ℝ) (j j₁ : Fin τ) : Fin τ → ℝ :=
  (1 - t) • Pi.single j 1 + t • Pi.single j₁ 1

private lemma sum_oneDim_weights_mul {τ : ℕ} (t : ℝ) (j j₁ : Fin τ) (F : Fin τ → ℝ) :
    ∑ i : Fin τ, oneDimWeights t j j₁ i * F i = (1 - t) * F j + t * F j₁ := by
  simp only [oneDimWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin τ, ((1 - t) * (Pi.single j (1 : ℝ) : Fin τ → ℝ) i) * F i =
      (1 - t) * F j := by
    rw [Finset.sum_eq_single j (fun i _ h ↦ by simp [Pi.single_eq_of_ne h]) (by simp)]
    simp
  have hs2 : ∑ i : Fin τ, (t * (Pi.single j₁ (1 : ℝ) : Fin τ → ℝ) i) * F i = t * F j₁ := by
    rw [Finset.sum_eq_single j₁ (fun i _ h ↦ by simp [Pi.single_eq_of_ne h]) (by simp)]
    simp
  rw [hs1, hs2]

private lemma oneDim_weights_mem {τ : ℕ} {z₀ : Fin τ → ℝ} (hz₀ : StrictMono z₀)
    {j j₁ : Fin τ} (hj₁ : j₁.1 = j.1 + 1) {x : Fin 1 → ℝ} (hxL : z₀ j ≤ x 0) (hxR : x 0 ≤ z₀ j₁) :
    oneDimWeights ((x 0 - z₀ j) / (z₀ j₁ - z₀ j)) j j₁ ∈
      innerApproxFeasible (fun i (_ : Fin 1) ↦ z₀ i) x := by
  set t := (x 0 - z₀ j) / (z₀ j₁ - z₀ j)
  have hjlt : j < j₁ := Fin.lt_def.mpr (by omega)
  have hden : 0 < z₀ j₁ - z₀ j := sub_pos.mpr (hz₀ hjlt)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxL) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hxR _)
  refine mem_innerApproxFeasible_iff.mpr ⟨⟨fun i ↦ ?_, ?_⟩, fun k ↦ ?_⟩
  · simp only [oneDimWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [hjlt.ne, sub_nonneg.mpr ht1]
    · by_cases hij1 : i = j₁
      · subst hij1; simp [hjlt.ne', ht0]
      · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij1]
  · calc ∑ i : Fin τ, oneDimWeights t j j₁ i
        = ∑ i : Fin τ, oneDimWeights t j j₁ i * 1 := by simp only [mul_one]
      _ = (1 - t) * 1 + t * 1 := sum_oneDim_weights_mul t j j₁ (fun _ ↦ 1)
      _ = 1 := by ring
  · rw [Fin.eq_zero k, sum_oneDim_weights_mul t j j₁ z₀]
    dsimp only [t]
    field_simp [hden.ne']; ring

private lemma oneDim_secant_anti {τ : ℕ} {z₀ : Fin τ → ℝ} (hz₀ : StrictMono z₀)
    {φ : (Fin 1 → ℝ) → ℝ}
    (hφ : ConcaveOn ℝ (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) φ)
    {i j k l : Fin τ} (hij : i < j) (hkl : k < l) (hik : i ≤ k) (hjl : j ≤ l) :
    (φ (fun _ ↦ z₀ l) - φ (fun _ ↦ z₀ k)) / (z₀ l - z₀ k) ≤
      (φ (fun _ ↦ z₀ j) - φ (fun _ ↦ z₀ i)) / (z₀ j - z₀ i) := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hg : ConcaveOn ℝ (Set.Icc (z₀ ⟨0, hτ⟩) (z₀ ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩))
      (fun t ↦ φ (fun _ ↦ t)) :=
    (concaveOn_convexHull_oneDim_iff hτ hz₀.monotone φ).mp hφ
  have hmem : ∀ m : Fin τ, z₀ m ∈ Set.Icc (z₀ ⟨0, hτ⟩) (z₀ ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩) :=
    fun m ↦ ⟨hz₀.monotone (Fin.le_def.mpr (Nat.zero_le _)),
      hz₀.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt m.isLt))⟩
  have hanti_r : ∀ {a b c : Fin τ}, a < b → b < c →
      (φ (fun _ ↦ z₀ c) - φ (fun _ ↦ z₀ a)) / (z₀ c - z₀ a) ≤
        (φ (fun _ ↦ z₀ b) - φ (fun _ ↦ z₀ a)) / (z₀ b - z₀ a) := fun {a b c} hab hbc ↦ by
    have key := hg.neg.secant_mono_aux2 (hmem a) (hmem c) (hz₀ hab) (hz₀ hbc)
    simp only [Pi.neg_apply] at key
    linarith [show (-φ (fun _ ↦ z₀ b) - -φ (fun _ ↦ z₀ a)) / (z₀ b - z₀ a) =
        -((φ (fun _ ↦ z₀ b) - φ (fun _ ↦ z₀ a)) / (z₀ b - z₀ a)) by ring,
      show (-φ (fun _ ↦ z₀ c) - -φ (fun _ ↦ z₀ a)) / (z₀ c - z₀ a) =
        -((φ (fun _ ↦ z₀ c) - φ (fun _ ↦ z₀ a)) / (z₀ c - z₀ a)) by ring]
  have hanti_l : ∀ {a b c : Fin τ}, a < b → b < c →
      (φ (fun _ ↦ z₀ c) - φ (fun _ ↦ z₀ b)) / (z₀ c - z₀ b) ≤
        (φ (fun _ ↦ z₀ c) - φ (fun _ ↦ z₀ a)) / (z₀ c - z₀ a) := fun {a b c} hab hbc ↦ by
    have key := hg.neg.secant_mono_aux3 (hmem a) (hmem c) (hz₀ hab) (hz₀ hbc)
    simp only [Pi.neg_apply] at key
    linarith [show (-φ (fun _ ↦ z₀ c) - -φ (fun _ ↦ z₀ a)) / (z₀ c - z₀ a) =
        -((φ (fun _ ↦ z₀ c) - φ (fun _ ↦ z₀ a)) / (z₀ c - z₀ a)) by ring,
      show (-φ (fun _ ↦ z₀ c) - -φ (fun _ ↦ z₀ b)) / (z₀ c - z₀ b) =
        -((φ (fun _ ↦ z₀ c) - φ (fun _ ↦ z₀ b)) / (z₀ c - z₀ b)) by ring]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact (hg.slope_anti_adjacent (hmem j) (hmem l) (hz₀ hjk) (hz₀ hkl)).trans
      (hg.slope_anti_adjacent (hmem i) (hmem k) (hz₀ hij) (hz₀ hjk))
  · exact hg.slope_anti_adjacent (hmem i) (hmem l) (hz₀ hij) (hz₀ hkl)
  · have h1 : (φ (fun _ ↦ z₀ j) - φ (fun _ ↦ z₀ k)) / (z₀ j - z₀ k) ≤
        (φ (fun _ ↦ z₀ j) - φ (fun _ ↦ z₀ i)) / (z₀ j - z₀ i) := by
      rcases eq_or_lt_of_le hik with rfl | hik' <;> [exact le_rfl; exact hanti_l hik' hkj]
    have h2 : (φ (fun _ ↦ z₀ l) - φ (fun _ ↦ z₀ k)) / (z₀ l - z₀ k) ≤
        (φ (fun _ ↦ z₀ j) - φ (fun _ ↦ z₀ k)) / (z₀ j - z₀ k) := by
      rcases eq_or_lt_of_le hjl with rfl | hjl' <;> [exact le_rfl; exact hanti_r hkj hjl']
    exact h2.trans h1

/-- **Univariate closed-form KKT solution**: on any subinterval `[z₀ j, z₀ j₁]` with
`j₁.1 = j.1 + 1`, the linear interpolation weights `(1 - t) e_j + t e_{j₁}` and secant affine
majorant `(η, lam)` satisfy `IsInnerApproxKKT`. -/
theorem innerApprox_oneDim_kkt {τ : ℕ} {z₀ : Fin τ → ℝ} (hz₀ : StrictMono z₀)
    {φ : (Fin 1 → ℝ) → ℝ}
    (hφ : ConcaveOn ℝ (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) φ)
    {j j₁ : Fin τ} (hj₁ : j₁.1 = j.1 + 1) {x : Fin 1 → ℝ}
    (hxL : z₀ j ≤ x 0) (hxR : x 0 ≤ z₀ j₁) :
    let t := (x 0 - z₀ j) / (z₀ j₁ - z₀ j)
    let lam := (φ (fun _ ↦ z₀ j₁) - φ (fun _ ↦ z₀ j)) / (z₀ j₁ - z₀ j)
    let η := φ (fun _ ↦ z₀ j) - lam * z₀ j
    IsInnerApproxKKT (fun i (_ : Fin 1) ↦ z₀ i) φ x
      ((1 - t) • (Pi.single j (1 : ℝ) : Fin τ → ℝ) + t • Pi.single j₁ 1) η (fun _ ↦ lam) := by
  intro t lam η
  have hjlt : j < j₁ := Fin.lt_def.mpr (by omega)
  have hden : 0 < z₀ j₁ - z₀ j := sub_pos.mpr (hz₀ hjlt)
  have hprimal : oneDimWeights t j j₁ ∈ innerApproxFeasible (fun i (_ : Fin 1) ↦ z₀ i) x :=
    oneDim_weights_mem hz₀ hj₁ hxL hxR
  have hact_j : η + ∑ _k : Fin 1, lam * z₀ j = φ (fun _ ↦ z₀ j) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, η]; ring
  have hact_j1 : η + ∑ _k : Fin 1, lam * z₀ j₁ = φ (fun _ ↦ z₀ j₁) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, η, lam]
    field_simp [hden.ne']; ring
  have hdual : (η, fun _ : Fin 1 ↦ lam) ∈
      innerApproxDualFeasible (fun i (_ : Fin 1) ↦ z₀ i) φ := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hslope := oneDim_secant_anti hz₀ hφ hij hjlt hij.le hjlt.le
      have hmul : lam * (z₀ j - z₀ i) ≤ φ (fun _ ↦ z₀ j) - φ (fun _ ↦ z₀ i) :=
        (le_div_iff₀ (sub_pos.mpr (hz₀ hij))).mp hslope
      dsimp only [η]; linarith
    · linarith [show η + lam * z₀ i = φ (fun _ ↦ z₀ i) by simpa using hact_j]
    · rcases eq_or_lt_of_le (show j₁ ≤ i from Fin.le_def.mpr (by omega)) with rfl | hj1i
      · linarith [show η + lam * z₀ j₁ = φ (fun _ ↦ z₀ j₁) by simpa using hact_j1]
      · have hslope := oneDim_secant_anti hz₀ hφ hjlt hj1i hjlt.le hj1i.le
        have hmul : φ (fun _ ↦ z₀ i) - φ (fun _ ↦ z₀ j₁) ≤ lam * (z₀ i - z₀ j₁) :=
          (div_le_iff₀ (sub_pos.mpr (hz₀ hj1i))).mp hslope
        linarith [show η + lam * z₀ j₁ = φ (fun _ ↦ z₀ j₁) by simpa using hact_j1]
  refine ⟨hprimal, hdual, fun i ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [show η + ∑ _k : Fin 1, lam * z₀ i - φ (fun _ ↦ z₀ i) = 0 by linarith, mul_zero]
  · by_cases hij1 : i = j₁
    · subst hij1
      rw [show η + ∑ _k : Fin 1, lam * z₀ i - φ (fun _ ↦ z₀ i) = 0 by linarith, mul_zero]
    · have hμ0 : oneDimWeights t j j₁ i = 0 := by
        simp [oneDimWeights, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij1]
      change oneDimWeights t j j₁ i * _ = 0
      rw [hμ0, zero_mul]

/-- **Univariate exact piecewise-linear interpolation**: on `[z₀ j, z₀ j₁]` with `j₁.1 = j.1 + 1`,
`concaveInnerApprox` agrees identically with the secant interpolant `(1 - t) φ(z_j) + t φ(z_{j₁})`
and the dual affine function `η + lam * x 0`. -/
theorem concaveInnerApprox_oneDim_eq {τ : ℕ} {z₀ : Fin τ → ℝ} (hz₀ : StrictMono z₀)
    {φ : (Fin 1 → ℝ) → ℝ}
    (hφ : ConcaveOn ℝ (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) φ)
    {j j₁ : Fin τ} (hj₁ : j₁.1 = j.1 + 1) {x : Fin 1 → ℝ}
    (hxL : z₀ j ≤ x 0) (hxR : x 0 ≤ z₀ j₁) :
    let t := (x 0 - z₀ j) / (z₀ j₁ - z₀ j)
    let lam := (φ (fun _ ↦ z₀ j₁) - φ (fun _ ↦ z₀ j)) / (z₀ j₁ - z₀ j)
    let η := φ (fun _ ↦ z₀ j) - lam * z₀ j
    concaveInnerApprox (fun i (_ : Fin 1) ↦ z₀ i) φ x =
      (1 - t) * φ (fun _ ↦ z₀ j) + t * φ (fun _ ↦ z₀ j₁) ∧
    concaveInnerApprox (fun i (_ : Fin 1) ↦ z₀ i) φ x = η + lam * x 0 := by
  intro t lam η
  have hden : 0 < z₀ j₁ - z₀ j := sub_pos.mpr (hz₀ (Fin.lt_def.mpr (by omega)))
  obtain ⟨⟨hμ, hmax⟩, _⟩ :=
    isInnerApproxKKT_iff_isMaxOn_and_isMinOn.mp (innerApprox_oneDim_kkt hz₀ hφ hj₁ hxL hxR)
  have hval : concaveInnerApprox (fun i (_ : Fin 1) ↦ z₀ i) φ x =
      ∑ i : Fin τ, oneDimWeights t j j₁ i * φ (fun _ ↦ z₀ i) := by
    rw [concaveInnerApprox_eq_sSup]
    exact le_antisymm
      (csSup_le ⟨_, ⟨_, hμ, rfl⟩⟩ (by rintro _ ⟨ν, hν, rfl⟩; exact hmax hν))
      (le_csSup (bddAbove_image_innerApproxFeasible _ _ _) ⟨_, hμ, rfl⟩)
  have hsum := sum_oneDim_weights_mul t j j₁ (fun i ↦ φ (fun _ ↦ z₀ i))
  have hlin : (1 - t) * φ (fun _ ↦ z₀ j) + t * φ (fun _ ↦ z₀ j₁) = η + lam * x 0 := by
    dsimp only [t, η, lam]; field_simp [hden.ne']; ring
  exact ⟨hval.trans hsum, hval.trans (hsum.trans hlin)⟩

/-- **Uniform univariate Big-$M$ dual-slack bound**: on any subinterval `[z₀ j, z₀ j₁]`, the dual
slack of `(η, lam)` at every grid point `z₀ i` is bounded uniformly by
`(Smax - Smin) * (z₀ (τ - 1) - z₀ 0)`. -/
theorem innerApprox_oneDim_dualSlack_le {τ : ℕ} (hτ : 2 ≤ τ) {z₀ : Fin τ → ℝ}
    (hz₀ : StrictMono z₀) {φ : (Fin 1 → ℝ) → ℝ}
    (hφ : ConcaveOn ℝ (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) φ)
    {j j₁ : Fin τ} (hj₁ : j₁.1 = j.1 + 1) (i : Fin τ) :
    let j0 : Fin τ := ⟨0, by omega⟩
    let j1 : Fin τ := ⟨1, by omega⟩
    let j2 : Fin τ := ⟨τ - 2, by omega⟩
    let jL : Fin τ := ⟨τ - 1, by omega⟩
    let Smax := (φ (fun _ ↦ z₀ j1) - φ (fun _ ↦ z₀ j0)) / (z₀ j1 - z₀ j0)
    let Smin := (φ (fun _ ↦ z₀ jL) - φ (fun _ ↦ z₀ j2)) / (z₀ jL - z₀ j2)
    let lam := (φ (fun _ ↦ z₀ j₁) - φ (fun _ ↦ z₀ j)) / (z₀ j₁ - z₀ j)
    let η := φ (fun _ ↦ z₀ j) - lam * z₀ j
    0 ≤ η + lam * z₀ i - φ (fun _ ↦ z₀ i) ∧
      η + lam * z₀ i - φ (fun _ ↦ z₀ i) ≤ (Smax - Smin) * (z₀ jL - z₀ j0) := by
  intro j0 j1 j2 jL Smax Smin lam η
  have hjlt : j < j₁ := Fin.lt_def.mpr (by omega)
  have hkkt := innerApprox_oneDim_kkt hz₀ hφ hj₁ (x := fun _ ↦ z₀ j) le_rfl (hz₀ hjlt).le
  have hnn : 0 ≤ η + lam * z₀ i - φ (fun _ ↦ z₀ i) := by
    have hdi := hkkt.innerApproxDualFeasible i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at hdi
    linarith
  refine ⟨hnn, ?_⟩
  have hj1_lt : j₁.1 < τ := j₁.isLt
  have hj2_le : j ≤ j2 := Fin.le_def.mpr (by change j.1 ≤ τ - 2; omega)
  have hj1_le : j₁ ≤ jL := Fin.le_def.mpr (Nat.le_sub_one_of_lt hj1_lt)
  have h0_le_j : j0 ≤ j := Fin.le_def.mpr (Nat.zero_le _)
  have h1_le_j1 : j1 ≤ j₁ := Fin.le_def.mpr (by change 1 ≤ j₁.1; omega)
  have hS_range : Smin ≤ lam ∧ lam ≤ Smax :=
    ⟨oneDim_secant_anti hz₀ hφ hjlt (Fin.lt_def.mpr (by change τ - 2 < τ - 1; omega)) hj2_le hj1_le,
      oneDim_secant_anti hz₀ hφ (Fin.lt_def.mpr (by change 0 < 1; decide)) hjlt h0_le_j h1_le_j1⟩
  have hspan_nn : 0 ≤ z₀ jL - z₀ j0 :=
    sub_nonneg.mpr (hz₀.monotone (Fin.le_def.mpr (by change 0 ≤ τ - 1; omega)))
  have hden : 0 < z₀ j₁ - z₀ j := sub_pos.mpr (hz₀ hjlt)
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_val : i.1 < j.1 := hij
    have hslope_le : (φ (fun _ ↦ z₀ j) - φ (fun _ ↦ z₀ i)) / (z₀ j - z₀ i) ≤ Smax :=
      oneDim_secant_anti hz₀ hφ (Fin.lt_def.mpr (by change 0 < 1; decide)) hij
        (Fin.le_def.mpr (Nat.zero_le _)) (Fin.le_def.mpr (by change 1 ≤ j.1; omega))
    have hdz : 0 < z₀ j - z₀ i := sub_pos.mpr (hz₀ hij)
    have hdz_le : z₀ j - z₀ i ≤ z₀ jL - z₀ j0 :=
      sub_le_sub (hz₀.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)))
        (hz₀.monotone (Fin.le_def.mpr (Nat.zero_le _)))
    rw [show η + lam * z₀ i - φ (fun _ ↦ z₀ i) =
        ((φ (fun _ ↦ z₀ j) - φ (fun _ ↦ z₀ i)) / (z₀ j - z₀ i) - lam) * (z₀ j - z₀ i) by
      dsimp only [η]; field_simp [hdz.ne']; ring]
    exact (mul_le_mul_of_nonneg_right (by linarith [hS_range.1]) hdz.le).trans
      (mul_le_mul_of_nonneg_left hdz_le (sub_nonneg.mpr (hS_range.1.trans hS_range.2)))
  · rw [show η + lam * z₀ i - φ (fun _ ↦ z₀ i) = 0 by dsimp only [η]; ring]
    exact mul_nonneg (sub_nonneg.mpr (hS_range.1.trans hS_range.2)) hspan_nn
  · rcases eq_or_lt_of_le (show j₁ ≤ i from Fin.le_def.mpr (by omega)) with rfl | hj1i
    · rw [show η + lam * z₀ j₁ - φ (fun _ ↦ z₀ j₁) = 0 by
        dsimp only [η, lam]; field_simp [hden.ne']; ring]
      exact mul_nonneg (sub_nonneg.mpr (hS_range.1.trans hS_range.2)) hspan_nn
    · have hji_lt : j < i := hjlt.trans hj1i
      have hiL : i ≤ jL := Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)
      have hSmin_le : Smin ≤ (φ (fun _ ↦ z₀ i) - φ (fun _ ↦ z₀ j)) / (z₀ i - z₀ j) :=
        oneDim_secant_anti hz₀ hφ hji_lt
          (Fin.lt_def.mpr (by change τ - 2 < τ - 1; omega)) hj2_le hiL
      have hdz : 0 < z₀ i - z₀ j := sub_pos.mpr (hz₀ hji_lt)
      have hdz_le : z₀ i - z₀ j ≤ z₀ jL - z₀ j0 :=
        sub_le_sub (hz₀.monotone hiL) (hz₀.monotone (Fin.le_def.mpr (Nat.zero_le _)))
      rw [show η + lam * z₀ i - φ (fun _ ↦ z₀ i) =
          (lam - (φ (fun _ ↦ z₀ i) - φ (fun _ ↦ z₀ j)) / (z₀ i - z₀ j)) * (z₀ i - z₀ j) by
        dsimp only [η]; field_simp [hdz.ne']; ring]
      exact (mul_le_mul_of_nonneg_right (by linarith [hS_range.2]) hdz.le).trans
        (mul_le_mul_of_nonneg_left hdz_le (sub_nonneg.mpr (hS_range.1.trans hS_range.2)))

/-- **Uniform univariate Big-$M$ KKT linearization**: `M₁ := 1` and
`M₂ := (Smax - Smin) * (z₀ (τ - 1) - z₀ 0)` suffice globally across all grid intervals. -/
theorem exists_isInnerApproxBigM_oneDim {τ : ℕ} (hτ : 2 ≤ τ) {z₀ : Fin τ → ℝ}
    (hz₀ : StrictMono z₀) {φ : (Fin 1 → ℝ) → ℝ}
    (hφ : ConcaveOn ℝ (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) φ)
    {j j₁ : Fin τ} (hj₁ : j₁.1 = j.1 + 1) {x : Fin 1 → ℝ}
    (hxL : z₀ j ≤ x 0) (hxR : x 0 ≤ z₀ j₁) :
    let j0 : Fin τ := ⟨0, by omega⟩
    let j1 : Fin τ := ⟨1, by omega⟩
    let j2 : Fin τ := ⟨τ - 2, by omega⟩
    let jL : Fin τ := ⟨τ - 1, by omega⟩
    let Smax := (φ (fun _ ↦ z₀ j1) - φ (fun _ ↦ z₀ j0)) / (z₀ j1 - z₀ j0)
    let Smin := (φ (fun _ ↦ z₀ jL) - φ (fun _ ↦ z₀ j2)) / (z₀ jL - z₀ j2)
    let t := (x 0 - z₀ j) / (z₀ j₁ - z₀ j)
    let lam := (φ (fun _ ↦ z₀ j₁) - φ (fun _ ↦ z₀ j)) / (z₀ j₁ - z₀ j)
    let η := φ (fun _ ↦ z₀ j) - lam * z₀ j
    ∃ u : Fin τ → ℝ,
      IsInnerApproxBigM (fun i (_ : Fin 1) ↦ z₀ i) φ x 1 ((Smax - Smin) * (z₀ jL - z₀ j0))
        ((1 - t) • (Pi.single j (1 : ℝ) : Fin τ → ℝ) + t • Pi.single j₁ 1) η (fun _ ↦ lam) u := by
  intro j0 j1 j2 jL Smax Smin t lam η
  refine exists_isInnerApproxBigM_of_isInnerApproxKKT
    (innerApprox_oneDim_kkt hz₀ hφ hj₁ hxL hxR) le_rfl fun i ↦ ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] using
    (innerApprox_oneDim_dualSlack_le hτ hz₀ hφ hj₁ i).2

/-- **Univariate Lipschitz approximation error bound**: if `φ` is `L`-Lipschitz and concave on
`convexHull ℝ (Set.range z)`, then on `[z₀ j, z₀ j₁]` we have
`0 ≤ φ x - concaveInnerApprox z φ x ≤ 2 * t * (1 - t) * L * (z₀ j₁ - z₀ j)` and
`2 * t * (1 - t) * L * (z₀ j₁ - z₀ j) ≤ (1 / 2) * L * (z₀ j₁ - z₀ j)`. -/
theorem innerApprox_oneDim_sub_le {τ : ℕ} {z₀ : Fin τ → ℝ} (hz₀ : StrictMono z₀)
    {φ : (Fin 1 → ℝ) → ℝ}
    (hφ : ConcaveOn ℝ (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) φ)
    {L : NNReal}
    (hLip : LipschitzOnWith L φ (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))))
    {j j₁ : Fin τ} (hj₁ : j₁.1 = j.1 + 1) {x : Fin 1 → ℝ}
    (hxL : z₀ j ≤ x 0) (hxR : x 0 ≤ z₀ j₁) :
    let t := (x 0 - z₀ j) / (z₀ j₁ - z₀ j)
    0 ≤ φ x - concaveInnerApprox (fun i (_ : Fin 1) ↦ z₀ i) φ x ∧
      φ x - concaveInnerApprox (fun i (_ : Fin 1) ↦ z₀ i) φ x ≤
        2 * t * (1 - t) * (L : ℝ) * (z₀ j₁ - z₀ j) ∧
      2 * t * (1 - t) * (L : ℝ) * (z₀ j₁ - z₀ j) ≤ (1 / 2 : ℝ) * (L : ℝ) * (z₀ j₁ - z₀ j) := by
  intro t
  let z : Fin τ → Fin 1 → ℝ := fun i _ ↦ z₀ i
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hden : 0 < z₀ j₁ - z₀ j := sub_pos.mpr (hz₀ (Fin.lt_def.mpr (by omega)))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxL) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hxR _)
  have hx_mem : x ∈ convexHull ℝ (Set.range z) := by
    rw [convexHull_range_oneDim_eq hτ hz₀.monotone]
    exact ⟨le_trans (hz₀.monotone (Fin.le_def.mpr (Nat.zero_le _))) hxL,
      le_trans hxR (hz₀.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j₁.isLt)))⟩
  have hzj_mem : z j ∈ convexHull ℝ (Set.range z) := subset_convexHull ℝ _ (Set.mem_range_self j)
  have hzj1_mem : z j₁ ∈ convexHull ℝ (Set.range z) := subset_convexHull ℝ _ (Set.mem_range_self j₁)
  have hbd_j : φ x - φ (z j) ≤ (L : ℝ) * (x 0 - z₀ j) := by
    have h := (le_abs_self _).trans (hLip.dist_le_mul x hx_mem (z j) hzj_mem)
    rw [oneDim_dist_eq] at h
    simpa only [z, abs_of_nonneg (sub_nonneg.mpr hxL)] using h
  have hbd_j1 : φ x - φ (z j₁) ≤ (L : ℝ) * (z₀ j₁ - x 0) := by
    have h := (le_abs_self _).trans (hLip.dist_le_mul x hx_mem (z j₁) hzj1_mem)
    rw [oneDim_dist_eq, abs_of_nonpos (sub_nonpos.mpr hxR), neg_sub] at h
    exact h
  have hval := (concaveInnerApprox_oneDim_eq hz₀ hφ hj₁ hxL hxR).1
  have hquad : 2 * t * (1 - t) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * t - 1)]
  refine ⟨sub_nonneg.mpr (concaveInnerApprox_le_of_concaveOn z hφ hx_mem), ?_,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hquad L.coe_nonneg) hden.le⟩
  have hxj : x 0 - z₀ j = t * (z₀ j₁ - z₀ j) := by dsimp only [t]; field_simp [hden.ne']
  have hj1x : z₀ j₁ - x 0 = (1 - t) * (z₀ j₁ - z₀ j) := by
    dsimp only [t]; field_simp [hden.ne']; ring
  rw [hval, show φ x - ((1 - t) * φ (z j) + t * φ (z j₁)) =
      (1 - t) * (φ x - φ (z j)) + t * (φ x - φ (z j₁)) by ring]
  calc (1 - t) * (φ x - φ (z j)) + t * (φ x - φ (z j₁))
      ≤ (1 - t) * ((L : ℝ) * (x 0 - z₀ j)) + t * ((L : ℝ) * (z₀ j₁ - x 0)) :=
        add_le_add (mul_le_mul_of_nonneg_left hbd_j (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left hbd_j1 ht0)
    _ = 2 * t * (1 - t) * (L : ℝ) * (z₀ j₁ - z₀ j) := by rw [hxj, hj1x]; ring

private lemma exists_oneDim_interval_mem {τ : ℕ} (hτ : 2 ≤ τ) {z₀ : Fin τ → ℝ}
    {y : ℝ} (hyL : z₀ ⟨0, by omega⟩ ≤ y) (hyR : y ≤ z₀ ⟨τ - 1, by omega⟩) :
    ∃ j j₁ : Fin τ, j₁.1 = j.1 + 1 ∧ z₀ j ≤ y ∧ y ≤ z₀ j₁ := by
  have haux : ∀ k : ℕ, (hk : k + 1 < τ) → z₀ ⟨0, by omega⟩ ≤ y → y ≤ z₀ ⟨k + 1, hk⟩ →
      ∃ j j₁ : Fin τ, j₁.1 = j.1 + 1 ∧ z₀ j ≤ y ∧ y ≤ z₀ j₁ := by
    intro k
    induction k with
    | zero => intro hk h0 h1; exact ⟨⟨0, by omega⟩, ⟨1, hk⟩, rfl, h0, h1⟩
    | succ k ih =>
      intro hk h0 h2
      by_cases hmid : y ≤ z₀ ⟨k + 1, by omega⟩
      · exact ih (by omega) h0 hmid
      · exact ⟨⟨k + 1, by omega⟩, ⟨k + 2, hk⟩, rfl, le_of_not_ge hmid, h2⟩
  have hlt : τ - 2 + 1 < τ := by omega
  have hfin : (⟨τ - 2 + 1, hlt⟩ : Fin τ) = ⟨τ - 1, by omega⟩ :=
    Fin.ext (show τ - 2 + 1 = τ - 1 by omega)
  exact haux (τ - 2) hlt hyL (hfin ▸ hyR)

/-- **Lipschitz preservation**: if `φ : (Fin 1 → ℝ) → ℝ` is `K`-Lipschitz on `Set.range z` and
concave on `convexHull ℝ (Set.range z)`, then `concaveInnerApprox z φ` is `K`-Lipschitz on
`convexHull ℝ (Set.range z)`. -/
theorem lipschitzOnWith_concaveInnerApprox_oneDim {τ : ℕ} {z₀ : Fin τ → ℝ} (hz₀ : StrictMono z₀)
    {φ : (Fin 1 → ℝ) → ℝ}
    (hφ : ConcaveOn ℝ (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) φ)
    {K : NNReal}
    (hLip : LipschitzOnWith K φ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) :
    LipschitzOnWith K (concaveInnerApprox (fun j (_ : Fin 1) ↦ z₀ j) φ)
      (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) := by
  let z : Fin τ → Fin 1 → ℝ := fun j _ ↦ z₀ j
  refine LipschitzOnWith.of_le_add_mul K fun x hx y hy ↦ ?_
  by_cases hτ : 2 ≤ τ
  · have hτ0 : 0 < τ := by omega
    rw [convexHull_range_oneDim_eq hτ0 hz₀.monotone] at hy
    obtain ⟨j, j₁, hj₁, hyL, hyR⟩ := exists_oneDim_interval_mem hτ hy.1 hy.2
    have hden : 0 < z₀ j₁ - z₀ j := sub_pos.mpr (hz₀ (Fin.lt_def.mpr (by omega)))
    let lam : ℝ := (φ (z j₁) - φ (z j)) / (z₀ j₁ - z₀ j)
    let η : ℝ := φ (z j) - lam * z₀ j
    have hkkt := innerApprox_oneDim_kkt hz₀ hφ hj₁ hyL hyR
    have hy_eq := (concaveInnerApprox_oneDim_eq hz₀ hφ hj₁ hyL hyR).2
    obtain ⟨μx, hμx, _, hval_x⟩ := exists_isMaxOn_concaveInnerApprox z φ hx
    have hx_le : concaveInnerApprox z φ x ≤ η + lam * x 0 := by
      have hweak := innerApprox_weak_duality hμx hkkt.innerApproxDualFeasible
      dsimp only [z] at hval_x
      rw [hval_x, Fin.sum_univ_one] at hweak
      exact hweak
    have hlam_abs : |lam| ≤ (K : ℝ) := by
      have hdist_z : dist (z j₁) (z j) = z₀ j₁ - z₀ j := by
        rw [oneDim_dist_eq]; exact abs_of_pos hden
      have hdiff : |φ (z j₁) - φ (z j)| ≤ (K : ℝ) * (z₀ j₁ - z₀ j) := by
        simpa only [Real.dist_eq, hdist_z] using
          hLip.dist_le_mul (z j₁) (Set.mem_range_self j₁) (z j) (Set.mem_range_self j)
      dsimp only [lam]; rw [abs_div, abs_of_pos hden]; exact (div_le_iff₀ hden).mpr hdiff
    have hdiff_le : concaveInnerApprox z φ x - concaveInnerApprox z φ y ≤
        (K : ℝ) * dist x y := by
      calc concaveInnerApprox z φ x - concaveInnerApprox z φ y
          ≤ (η + lam * x 0) - (η + lam * y 0) := sub_le_sub hx_le (le_of_eq hy_eq.symm)
        _ = lam * (x 0 - y 0) := by ring
        _ ≤ |lam * (x 0 - y 0)| := le_abs_self _
        _ = |lam| * |x 0 - y 0| := abs_mul _ _
        _ ≤ (K : ℝ) * dist x y := by
          rw [← oneDim_dist_eq x y]
          exact mul_le_mul_of_nonneg_right hlam_abs dist_nonneg
    linarith
  · have hτ_le : τ ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hτ_le with rfl | rfl
    · have hemp : Set.range z = ∅ := Set.range_eq_empty z
      simp only [z] at hemp; rw [hemp, convexHull_empty] at hx; exact False.elim hx
    · have h0 : Set.range z = {z 0} := by ext w; simp [Fin.eq_zero, eq_comm]
      rw [h0, convexHull_singleton] at hx hy; rw [hx, hy]; simp

/-- **Lipschitz dual-slack bound**: on any subinterval `[z₀ j, z₀ j₁]`, if `φ` is `K`-Lipschitz on
`Set.range z`, concave on `convexHull ℝ (Set.range z)`, and bounded in `[φMin, φMax]` on
`Set.range z`, then every dual slack is bounded by `K * (z₀ (τ - 1) - z₀ 0) + (φMax - φMin)`. -/
theorem innerApprox_oneDim_dualSlack_le_of_lipschitz {τ : ℕ} (hτ : 2 ≤ τ) {z₀ : Fin τ → ℝ}
    (hz₀ : StrictMono z₀) {φ : (Fin 1 → ℝ) → ℝ}
    (hφ : ConcaveOn ℝ (convexHull ℝ (Set.range (fun j (_ : Fin 1) ↦ z₀ j))) φ)
    {K : NNReal} (hLip : LipschitzOnWith K φ (Set.range (fun j (_ : Fin 1) ↦ z₀ j)))
    {j j₁ : Fin τ} (hj₁ : j₁.1 = j.1 + 1) {φMin φMax : ℝ}
    (hφMin : ∀ i : Fin τ, φMin ≤ φ (fun _ ↦ z₀ i))
    (hφMax : ∀ i : Fin τ, φ (fun _ ↦ z₀ i) ≤ φMax) (i : Fin τ) :
    let j0 : Fin τ := ⟨0, by omega⟩
    let jL : Fin τ := ⟨τ - 1, by omega⟩
    let lam := (φ (fun _ ↦ z₀ j₁) - φ (fun _ ↦ z₀ j)) / (z₀ j₁ - z₀ j)
    let η := φ (fun _ ↦ z₀ j) - lam * z₀ j
    0 ≤ η + lam * z₀ i - φ (fun _ ↦ z₀ i) ∧
      η + lam * z₀ i - φ (fun _ ↦ z₀ i) ≤ (K : ℝ) * (z₀ jL - z₀ j0) + (φMax - φMin) := by
  intro j0 jL lam η
  let z : Fin τ → Fin 1 → ℝ := fun m _ ↦ z₀ m
  have hden : 0 < z₀ j₁ - z₀ j := sub_pos.mpr (hz₀ (Fin.lt_def.mpr (by omega)))
  have hkkt :=
    innerApprox_oneDim_kkt hz₀ hφ hj₁ (x := z j) le_rfl (hz₀ (Fin.lt_def.mpr (by omega))).le
  have hact : η + ∑ _k : Fin 1, lam * z j 0 = φ (z j) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, η, z]; ring
  have hlam_abs : |lam| ≤ (K : ℝ) := by
    have hdist_z : dist (z j₁) (z j) = z₀ j₁ - z₀ j := by
      rw [oneDim_dist_eq]; exact abs_of_pos hden
    have hdiff : |φ (z j₁) - φ (z j)| ≤ (K : ℝ) * (z₀ j₁ - z₀ j) := by
      simpa only [Real.dist_eq, hdist_z] using
        hLip.dist_le_mul (z j₁) (Set.mem_range_self j₁) (z j) (Set.mem_range_self j)
    dsimp only [lam]; rw [abs_div, abs_of_pos hden]; exact (div_le_iff₀ hden).mpr hdiff
  have hdz_abs : |z₀ i - z₀ j| ≤ z₀ jL - z₀ j0 := by
    have hlo : z₀ j0 ≤ z₀ i := hz₀.monotone (Fin.le_def.mpr (Nat.zero_le _))
    have hhi : z₀ i ≤ z₀ jL := hz₀.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
    have hjlo : z₀ j0 ≤ z₀ j := hz₀.monotone (Fin.le_def.mpr (Nat.zero_le _))
    have hjhi : z₀ j ≤ z₀ jL := hz₀.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
    rw [abs_le]; constructor <;> linarith
  have hD : ∑ _k : Fin 1, |lam * (z i 0 - z j 0)| ≤ (K : ℝ) * (z₀ jL - z₀ j0) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, abs_mul, z]
    exact mul_le_mul hlam_abs hdz_abs (abs_nonneg _) K.coe_nonneg
  have hbd := innerApprox_dualSlack_le_of_sum_abs_le hkkt.innerApproxDualFeasible hact hD
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at hbd
  exact ⟨hbd.1, hbd.2.trans (add_le_add le_rfl (sub_le_sub (hφMax j) (hφMin i)))⟩

/-! ### 4. Nontrivial Low-Dimensional Witnesses -/

private theorem concaveInnerApprox_strict_gap_fin_one_aux :
    let z : Fin 3 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ)
    let φ : (Fin 1 → ℝ) → ℝ := fun y ↦ -(y 0) ^ 2
    let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
    concaveInnerApprox z φ x = -(1 / 2 : ℝ) ∧ concaveInnerApprox z φ x < φ x := by
  intro z φ x
  have hmem : ![1 / 2, 1 / 2, (0 : ℝ)] ∈ innerApproxFeasible z x := by
    refine (mem_innerApproxFeasible_iff).mpr ⟨⟨fun j ↦ ?_, ?_⟩, fun k ↦ ?_⟩
    · fin_cases j <;> norm_num
    · rw [Fin.sum_univ_three]; norm_num
    · fin_cases k; simp [z, x, Fin.sum_univ_three]
  have hval : concaveInnerApprox z φ x = -(1 / 2 : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [concaveInnerApprox_eq_sSup]
      refine csSup_le ⟨_, ⟨_, hmem, rfl⟩⟩ ?_
      rintro _ ⟨μ, hμ, rfl⟩
      have hμ' := (mem_innerApproxFeasible_iff).mp hμ
      have hsum1 : μ 0 + μ 1 + μ 2 = 1 := by
        simpa [Fin.sum_univ_three, add_assoc] using hμ'.1.2
      have hx0 : μ 0 * 0 + μ 1 * 1 + μ 2 * 2 = 1 / 2 := by
        simpa [z, x, Fin.sum_univ_three, add_assoc] using hμ'.2 0
      have hnn2 : 0 ≤ μ 2 := hμ'.1.1 2
      simp only [φ, z, Fin.sum_univ_three]
      norm_num
      linarith
    · calc -(1 / 2 : ℝ) = ∑ j : Fin 3, ![1 / 2, 1 / 2, (0 : ℝ)] j * φ (z j) := by
            simp [φ, z, Fin.sum_univ_three]
        _ ≤ concaveInnerApprox z φ x := le_concaveInnerApprox_of_mem hmem
  refine ⟨hval, ?_⟩
  rw [hval]
  simp only [φ, x]
  norm_num

/-- Strict univariate gap, KKT certificate, and exact Big-$M$ threshold witness on `Fin 1`:
for `z = ![0, 1, 2]`, `φ(t) = -t^2`, and `x = 1/2`, the KKT triple `(![1/2, 1/2, 0], 0, -1)`
attains `concaveInnerApprox z φ x = -1/2 < -1/4 = φ x`, satisfies `IsInnerApproxBigM` with
`u = ![1, 1, 0]` whenever `1 ≤ M₁` and `2 ≤ M₂`, and fails at `j = 2` whenever `M₂ < 2`. -/
private theorem exists_isInnerApproxKKT_strict_gap_fin_one_witness :
    let z : Fin 3 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ)
    let φ : (Fin 1 → ℝ) → ℝ := fun y ↦ -(y 0) ^ 2
    let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let μ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    let η : ℝ := 0
    let lam : Fin 1 → ℝ := fun _ ↦ -1
    let u : Fin 3 → ℝ := ![1, 1, 0]
    IsInnerApproxKKT z φ x μ η lam ∧
      concaveInnerApprox z φ x = -(1 / 2 : ℝ) ∧ concaveInnerApprox z φ x < φ x ∧
      (∀ M₁ M₂ : ℝ, 1 ≤ M₁ → 2 ≤ M₂ → IsInnerApproxBigM z φ x M₁ M₂ μ η lam u) ∧
      (∀ M₁ M₂ : ℝ, M₂ < 2 → ¬ IsInnerApproxBigM z φ x M₁ M₂ μ η lam u) := by
  intro z φ x μ η lam u
  have hkkt : IsInnerApproxKKT z φ x μ η lam := by
    refine ⟨(mem_innerApproxFeasible_iff).mpr ⟨⟨fun j ↦ ?_, ?_⟩, fun k ↦ ?_⟩,
      fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> norm_num [μ]
    · rw [Fin.sum_univ_three]; norm_num [μ]
    · rw [Fin.eq_zero k, Fin.sum_univ_three]; norm_num [μ, z, x]
    · fin_cases j <;> norm_num [φ, z, η, lam]
    · fin_cases j <;> norm_num [μ, φ, z, η, lam]
  have hgap := concaveInnerApprox_strict_gap_fin_one_aux
  refine ⟨hkkt, hgap.1, hgap.2, fun M₁ M₂ hM₁ hM₂ ↦ ?_, fun M₁ M₂ hlt hbig ↦ ?_⟩
  · refine ⟨hkkt.innerApproxFeasible, hkkt.innerApproxDualFeasible, fun j ↦ ?_⟩
    fin_cases j
    · refine ⟨isBinary_one, ?_, ?_⟩ <;> norm_num [μ, u, η, lam, φ, z]; linarith
    · refine ⟨isBinary_one, ?_, ?_⟩ <;> norm_num [μ, u, η, lam, φ, z]; linarith
    · refine ⟨isBinary_zero, ?_, ?_⟩ <;> norm_num [μ, u, η, lam, φ, z]; linarith
  · have h2 := (hbig.2.2 2).2.2
    norm_num [u, η, lam, φ, z] at h2
    linarith

/-- Non-concave sharpness witness on `Fin 1`: for `z = ![0, 1, 2]` and the convex function
`ψ(t) = t^2`, we have `concaveInnerApprox z ψ (1/2) = 1 > 1/4 = ψ (1/2)`. -/
private theorem concaveInnerApprox_nonconcave_gt_fin_one_witness :
    let z : Fin 3 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ)
    let ψ : (Fin 1 → ℝ) → ℝ := fun y ↦ (y 0) ^ 2
    let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
    concaveInnerApprox z ψ x = (1 : ℝ) ∧ ψ x < concaveInnerApprox z ψ x := by
  intro z ψ x
  have hmem : ![3 / 4, 0, (1 / 4 : ℝ)] ∈ innerApproxFeasible z x := by
    refine (mem_innerApproxFeasible_iff).mpr ⟨⟨fun j ↦ ?_, ?_⟩, fun k ↦ ?_⟩
    · fin_cases j <;> norm_num
    · rw [Fin.sum_univ_three]; norm_num
    · rw [Fin.eq_zero k, Fin.sum_univ_three]; norm_num [z, x]
  have hdual : ((0 : ℝ), fun _ : Fin 1 ↦ (2 : ℝ)) ∈ innerApproxDualFeasible z ψ := by
    intro j
    fin_cases j <;> simp [ψ, z]; norm_num
  have hval : concaveInnerApprox z ψ x = (1 : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [concaveInnerApprox_eq_sSup]
      refine csSup_le (⟨_, ⟨_, hmem, rfl⟩⟩) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      have hweak := innerApprox_weak_duality hμ hdual
      simpa [x, Finset.sum_const, Finset.card_univ] using hweak
    · calc (1 : ℝ) = ∑ j : Fin 3, ![3 / 4, 0, (1 / 4 : ℝ)] j * ψ (z j) := by
            simp [ψ, z, Fin.sum_univ_three]; norm_num
        _ ≤ concaveInnerApprox z ψ x := le_concaveInnerApprox_of_mem hmem
  refine ⟨hval, ?_⟩
  rw [hval]; norm_num [ψ, x]

/-- Refinement improvement witness on `Fin 1`: appending `1/2` to `(0, 1, 2)` via `Fin.snoc`
strictly increases `concaveInnerApprox` at `x = 1/2` from `-1/2` to `-1/4`. -/
private theorem concaveInnerApprox_snoc_strict_improvement_fin_one_witness :
    let z : Fin 3 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ)
    let y : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let φ : (Fin 1 → ℝ) → ℝ := fun w ↦ -(w 0) ^ 2
    let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
    concaveInnerApprox z φ x = -(1 / 2 : ℝ) ∧
      concaveInnerApprox (Fin.snoc z y) φ x = -(1 / 4 : ℝ) ∧
      concaveInnerApprox z φ x < concaveInnerApprox (Fin.snoc z y) φ x := by
  intro z y φ x
  have hgap := concaveInnerApprox_strict_gap_fin_one_aux
  have hφ : ConcaveOn ℝ (convexHull ℝ (Set.range (Fin.snoc z y))) φ := by
    refine ⟨convex_convexHull ℝ _, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hlin : (a • u + b • v) 0 = a * u 0 + b * v 0 := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [φ, smul_eq_mul, hlin]
    nlinarith [sq_nonneg (u 0 - v 0), mul_nonneg ha hb, show a = 1 - b by linarith]
  have hsnoc : concaveInnerApprox (Fin.snoc z y) φ x = -(1 / 4 : ℝ) := by
    have hv := concaveInnerApprox_apply_vertex_eq (Fin.snoc z y) hφ (Fin.last 3)
    have hlast : (Fin.snoc z y : Fin 4 → Fin 1 → ℝ) (Fin.last 3) = x := by
      rw [Fin.snoc_last]
    rw [hlast] at hv
    rw [hv]; norm_num [φ, x]
  refine ⟨hgap.1, hsnoc, ?_⟩
  rw [hgap.1, hsnoc]; norm_num

end PaperLib.Optimization

