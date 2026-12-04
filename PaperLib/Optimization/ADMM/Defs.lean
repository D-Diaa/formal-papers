/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Alternating Direction Method of Multipliers: Primal–Dual Variational Foundations

Foundational primal–dual definitions, optimality characterizations, one-step variational
inequalities, and Euclidean matrix-operator specializations for the two-block Alternating Direction
Method of Multipliers (ADMM) solving
`min_{x ∈ X, z ∈ Z} (θ₁ x + θ₂ z)` subject to `A x + B z = c`
on real Hilbert spaces `X`, `Z`, and `Y`:

1. **Lagrangians and residuals (`Optimization.ADMM`)**: `primalResidual`, `dualResidual`,
   `lagrangian`, `augLagrangian`, `scaledPenalty_eq`, `augLagrangian_scaled`, `xSubproblemObj`,
   and `zSubproblemObj` with `_def` and `@[simp, grind =]` `_apply` APIs.
2. **KKT triples and Lagrangian saddle points**: `IsKKT`, `IsSaddlePoint`, exact two-way
   equivalence `isKKT_iff_isSaddlePoint` under properness of `θ₁` and `θ₂`, constrained primal
   optimality `IsKKT.primal_le`, and augmented-Lagrangian saddle-point domination
   `IsKKT.augLagrangian_saddle` for `0 ≤ ρ`.
3. **General ADMM step, trajectories, variational inequalities, and fixed-point KKT equivalence**:
   `IsADMMStep`, `isADMMStep_iff_augLagrangian_of_finite`, `IsADMMTrajectory`,
   `IsADMMStep.neg_adjoint_mem_subdifferential_z`, `IsADMMStep.variational_inequality_z`,
   `IsADMMStep.neg_adjoint_mem_subdifferential_x`, `IsADMMStep.variational_inequality_x`,
   `isADMMStep_of_subdifferential`, `isADMMStep_iff_subdifferential`, and
   `isADMMStep_self_iff_isKKT`.
4. **Euclidean matrix-operator and quadratic-plus-proximal specialization**:
   `euclideanMatrixCLM`, `euclideanMatrixCLM_adjoint`, `posDef_add_smul_transpose_mul_of_posDef`,
   `posDef_add_smul_transpose_mul_of_ker`, `euclideanQuadXUpdate`,
   `isMinOn_euclideanQuadXSubproblem`, `consensusProxZUpdate`, `isMinOn_consensusProxZSubproblem`,
   `consensusScaledADMMStep`, and `isADMMStep_consensusScaledADMMStep`.
5. **Non-vacuity and non-tautology witnesses**: `exists_nontrivial_kkt_and_admm_fixedPoint` and
   `exists_feasible_not_isKKT_and_not_admm_fixedPoint` on any nontrivial real Hilbert space.

## Main declarations

- **Residuals, Lagrangians & block subproblems (`Optimization.ADMM`)**: `primalResidual` (`_def`,
  `_apply`), `dualResidual` (`_def`, `_apply`), `lagrangian` (`_def`, `_apply`), `augLagrangian`
  (`_def`, `_apply`), `scaledPenalty_eq`, `augLagrangian_scaled`, `xSubproblemObj` (`_def`,
  `_apply`), `zSubproblemObj` (`_def`, `_apply`).
- **KKT & saddle-point optimality (`Optimization.ADMM`)**: `IsKKT` (`isKKT_def`, `isKKT_iff`),
  `IsSaddlePoint` (`isSaddlePoint_def`, `isSaddlePoint_iff`), `isKKT_iff_isSaddlePoint`,
  `IsKKT.primal_le`, `IsKKT.augLagrangian_saddle`.
- **General ADMM step, trajectories & variational inequalities (`Optimization.ADMM`)**:
  `IsADMMStep` (`isADMMStep_def`, `isADMMStep_iff`), `isADMMStep_iff_augLagrangian_of_finite`,
  `IsADMMTrajectory` (`isADMMTrajectory_def`, `isADMMTrajectory_iff`),
  `IsADMMStep.neg_adjoint_mem_subdifferential_z`, `IsADMMStep.variational_inequality_z`,
  `IsADMMStep.neg_adjoint_mem_subdifferential_x`, `IsADMMStep.variational_inequality_x`,
  `isADMMStep_of_subdifferential`, `isADMMStep_iff_subdifferential`, `isADMMStep_self_iff_isKKT`.
- **Euclidean quadratic-plus-proximal specialization (`Optimization.ADMM`)**:
  `euclideanMatrixCLM` (`_def`, `_apply`, `_adjoint`), `posDef_add_smul_transpose_mul_of_posDef`,
  `posDef_add_smul_transpose_mul_of_ker`, `euclideanQuadXUpdate` (`_def`),
  `isMinOn_euclideanQuadXSubproblem`, `consensusProxZUpdate` (`_def`),
  `isMinOn_consensusProxZSubproblem`, `consensusScaledADMMStep` (`_def`),
  `isADMMStep_consensusScaledADMMStep`.
- **Nontrivial witnesses (`Optimization.ADMM`)**: `exists_nontrivial_kkt_and_admm_fixedPoint`,
  `exists_feasible_not_isKKT_and_not_admm_fixedPoint`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Optimization.ADMM

/-! ### 1. Residuals, Lagrangians, and Block Subproblem Objectives -/

section ResidualsAndLagrangians

variable {X Z Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Primal feasibility residual `A x + B z - c` of the two-block linear constraint
`A x + B z = c`. -/
def primalResidual (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (x : X) (z : Z) : Y :=
  A x + B z - c

/-- Definitional unfolding of `Optimization.ADMM.primalResidual`. -/
theorem primalResidual_def (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) :
    primalResidual A B c = fun x z ↦ A x + B z - c := rfl

/-- Pointwise evaluation of `Optimization.ADMM.primalResidual`. -/
@[simp, grind =]
theorem primalResidual_apply (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (x : X) (z : Z) :
    primalResidual A B c x z = A x + B z - c := rfl

section DualRes

variable [CompleteSpace X] [CompleteSpace Y]

/-- ADMM dual residual `ρ • A† (B (zNext - z))` in `X` induced by a `z`-block update `z → zNext`. -/
def dualResidual (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (ρ : ℝ) (z zNext : Z) : X :=
  ρ • A.adjoint (B (zNext - z))

/-- Definitional unfolding of `Optimization.ADMM.dualResidual`. -/
theorem dualResidual_def (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (ρ : ℝ) :
    dualResidual A B ρ = fun z zNext ↦ ρ • A.adjoint (B (zNext - z)) := rfl

/-- Pointwise evaluation of `Optimization.ADMM.dualResidual`. -/
@[simp, grind =]
theorem dualResidual_apply (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (ρ : ℝ) (z zNext : Z) :
    dualResidual A B ρ z zNext = ρ • A.adjoint (B (zNext - z)) := rfl

end DualRes

/-- Unaugmented extended-real Lagrangian
`L₀(x, z, lam) = θ₁ x + θ₂ z + ((⟪lam, A x + B z - c⟫ : ℝ) : EReal)`. -/
def lagrangian (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (x : X) (z : Z) (lam : Y) : EReal :=
  θ₁ x + θ₂ z + ((⟪lam, primalResidual A B c x z⟫ : ℝ) : EReal)

/-- Definitional unfolding of `Optimization.ADMM.lagrangian`. -/
theorem lagrangian_def (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) :
    lagrangian θ₁ θ₂ A B c = fun x z lam ↦
      θ₁ x + θ₂ z + ((⟪lam, primalResidual A B c x z⟫ : ℝ) : EReal) := rfl

/-- Pointwise evaluation of `Optimization.ADMM.lagrangian`. -/
@[simp, grind =]
theorem lagrangian_apply (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (x : X) (z : Z) (lam : Y) :
    lagrangian θ₁ θ₂ A B c x z lam =
      θ₁ x + θ₂ z + ((⟪lam, A x + B z - c⟫ : ℝ) : EReal) := rfl

/-- Augmented extended-real Lagrangian
`L_ρ(x, z, lam) = θ₁ x + θ₂ z + ((⟪lam, r⟫ + (ρ / 2) * ‖r‖ ^ 2 : ℝ) : EReal)` where
`r = A x + B z - c`. -/
def augLagrangian (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (ρ : ℝ) (x : X) (z : Z) (lam : Y) : EReal :=
  θ₁ x + θ₂ z +
    ((⟪lam, primalResidual A B c x z⟫ + ρ / 2 * ‖primalResidual A B c x z‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `Optimization.ADMM.augLagrangian`. -/
theorem augLagrangian_def (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (ρ : ℝ) :
    augLagrangian θ₁ θ₂ A B c ρ = fun x z lam ↦
      θ₁ x + θ₂ z +
        ((⟪lam, primalResidual A B c x z⟫ + ρ / 2 * ‖primalResidual A B c x z‖ ^ 2 : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `Optimization.ADMM.augLagrangian`. -/
@[simp, grind =]
theorem augLagrangian_apply (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (ρ : ℝ) (x : X) (z : Z) (lam : Y) :
    augLagrangian θ₁ θ₂ A B c ρ x z lam =
      θ₁ x + θ₂ z + ((⟪lam, A x + B z - c⟫ + ρ / 2 * ‖A x + B z - c‖ ^ 2 : ℝ) : EReal) := rfl

/-- Decoupled `x`-block augmented objective
`x' ↦ θ₁ x' + ((⟪lam, A x' + B z - c⟫ + (ρ / 2) * ‖A x' + B z - c‖ ^ 2 : ℝ) : EReal)`. -/
def xSubproblemObj (θ₁ : X → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (ρ : ℝ)
    (z : Z) (lam : Y) (x' : X) : EReal :=
  θ₁ x' + ((⟪lam, A x' + B z - c⟫ + ρ / 2 * ‖A x' + B z - c‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `Optimization.ADMM.xSubproblemObj`. -/
theorem xSubproblemObj_def (θ₁ : X → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (ρ : ℝ)
    (z : Z) (lam : Y) :
    xSubproblemObj θ₁ A B c ρ z lam = fun x' ↦
      θ₁ x' + ((⟪lam, A x' + B z - c⟫ + ρ / 2 * ‖A x' + B z - c‖ ^ 2 : ℝ) : EReal) := rfl

/-- Pointwise evaluation of `Optimization.ADMM.xSubproblemObj`. -/
@[simp, grind =]
theorem xSubproblemObj_apply (θ₁ : X → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (ρ : ℝ)
    (z : Z) (lam : Y) (x' : X) :
    xSubproblemObj θ₁ A B c ρ z lam x' =
      θ₁ x' + ((⟪lam, A x' + B z - c⟫ + ρ / 2 * ‖A x' + B z - c‖ ^ 2 : ℝ) : EReal) := rfl

/-- Decoupled `z`-block augmented objective
`z' ↦ θ₂ z' + ((⟪lam, A xNext + B z' - c⟫ + (ρ / 2) * ‖A xNext + B z' - c‖ ^ 2 : ℝ) : EReal)`. -/
def zSubproblemObj (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (ρ : ℝ)
    (xNext : X) (lam : Y) (z' : Z) : EReal :=
  θ₂ z' + ((⟪lam, A xNext + B z' - c⟫ + ρ / 2 * ‖A xNext + B z' - c‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `Optimization.ADMM.zSubproblemObj`. -/
theorem zSubproblemObj_def (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (ρ : ℝ)
    (xNext : X) (lam : Y) :
    zSubproblemObj θ₂ A B c ρ xNext lam = fun z' ↦
      θ₂ z' + ((⟪lam, A xNext + B z' - c⟫ + ρ / 2 * ‖A xNext + B z' - c‖ ^ 2 : ℝ) : EReal) := rfl

/-- Pointwise evaluation of `Optimization.ADMM.zSubproblemObj`. -/
@[simp, grind =]
theorem zSubproblemObj_apply (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (ρ : ℝ)
    (xNext : X) (lam : Y) (z' : Z) :
    zSubproblemObj θ₂ A B c ρ xNext lam z' =
      θ₂ z' + ((⟪lam, A xNext + B z' - c⟫ + ρ / 2 * ‖A xNext + B z' - c‖ ^ 2 : ℝ) : EReal) := rfl

/-- Scaled-dual completion of the square (`lam = ρ • u`):
`⟪ρ • u, r⟫ + (ρ / 2) * ‖r‖ ^ 2 = (ρ / 2) * ‖r + u‖ ^ 2 - (ρ / 2) * ‖u‖ ^ 2`. -/
theorem scaledPenalty_eq (ρ : ℝ) (r u : Y) :
    ⟪ρ • u, r⟫ + ρ / 2 * ‖r‖ ^ 2 = ρ / 2 * ‖r + u‖ ^ 2 - ρ / 2 * ‖u‖ ^ 2 := by
  rw [real_inner_smul_left, norm_add_sq_real r u, real_inner_comm r u]
  ring

/-- Scaled-dual form of `augLagrangian` at `lam = ρ • u`. -/
theorem augLagrangian_scaled (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (ρ : ℝ) (x : X) (z : Z) (u : Y) :
    augLagrangian θ₁ θ₂ A B c ρ x z (ρ • u) =
      θ₁ x + θ₂ z +
        (((ρ / 2 * ‖A x + B z - c + u‖ ^ 2 - ρ / 2 * ‖u‖ ^ 2) : ℝ) : EReal) := by
  rw [augLagrangian_apply, scaledPenalty_eq]

/-- A triple `(xStar, zStar, lamStar)` is a *Lagrangian saddle point* if `θ₁ xStar` and `θ₂ zStar`
are finite real numbers and
`lagrangian θ₁ θ₂ A B c xStar zStar lam ≤ lagrangian θ₁ θ₂ A B c xStar zStar lamStar ≤
  lagrangian θ₁ θ₂ A B c x z lamStar` for all `(x, z, lam)`. -/
def IsSaddlePoint (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (xStar : X) (zStar : Z) (lamStar : Y) : Prop :=
  θ₁ xStar ≠ ⊥ ∧ θ₁ xStar ≠ ⊤ ∧ θ₂ zStar ≠ ⊥ ∧ θ₂ zStar ≠ ⊤ ∧
    (∀ lam : Y, lagrangian θ₁ θ₂ A B c xStar zStar lam ≤
      lagrangian θ₁ θ₂ A B c xStar zStar lamStar) ∧
    (∀ (x : X) (z : Z), lagrangian θ₁ θ₂ A B c xStar zStar lamStar ≤
      lagrangian θ₁ θ₂ A B c x z lamStar)

/-- Definitional unfolding of `Optimization.ADMM.IsSaddlePoint`. -/
theorem isSaddlePoint_def (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (xStar : X) (zStar : Z) (lamStar : Y) :
    IsSaddlePoint θ₁ θ₂ A B c xStar zStar lamStar =
      (θ₁ xStar ≠ ⊥ ∧ θ₁ xStar ≠ ⊤ ∧ θ₂ zStar ≠ ⊥ ∧ θ₂ zStar ≠ ⊤ ∧
        (∀ lam : Y, lagrangian θ₁ θ₂ A B c xStar zStar lam ≤
          lagrangian θ₁ θ₂ A B c xStar zStar lamStar) ∧
        (∀ (x : X) (z : Z), lagrangian θ₁ θ₂ A B c xStar zStar lamStar ≤
          lagrangian θ₁ θ₂ A B c x z lamStar)) := rfl

/-- Characterization of `Optimization.ADMM.IsSaddlePoint`. -/
@[simp, grind =]
theorem isSaddlePoint_iff {θ₁ : X → EReal} {θ₂ : Z → EReal} {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y}
    {c : Y} {xStar : X} {zStar : Z} {lamStar : Y} :
    IsSaddlePoint θ₁ θ₂ A B c xStar zStar lamStar ↔
      θ₁ xStar ≠ ⊥ ∧ θ₁ xStar ≠ ⊤ ∧ θ₂ zStar ≠ ⊥ ∧ θ₂ zStar ≠ ⊤ ∧
        (∀ lam : Y, lagrangian θ₁ θ₂ A B c xStar zStar lam ≤
          lagrangian θ₁ θ₂ A B c xStar zStar lamStar) ∧
        (∀ (x : X) (z : Z), lagrangian θ₁ θ₂ A B c xStar zStar lamStar ≤
          lagrangian θ₁ θ₂ A B c x z lamStar) := Iff.rfl

/-- General (possibly multi-valued) `ρ`-ADMM step relation `(z, lam) → (xNext, zNext, lamNext)`:
1. `xNext` globally minimizes `xSubproblemObj θ₁ A B c ρ z lam` with `θ₁ xNext` finite;
2. `zNext` globally minimizes `zSubproblemObj θ₂ A B c ρ xNext lam` with `θ₂ zNext` finite;
3. `lamNext = lam + ρ • (A xNext + B zNext - c)`. -/
def IsADMMStep (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (ρ : ℝ) (z : Z) (lam : Y) (xNext : X) (zNext : Z) (lamNext : Y) : Prop :=
  θ₁ xNext ≠ ⊥ ∧ θ₁ xNext ≠ ⊤ ∧
    IsMinOn (xSubproblemObj θ₁ A B c ρ z lam) univ xNext ∧
    θ₂ zNext ≠ ⊥ ∧ θ₂ zNext ≠ ⊤ ∧
    IsMinOn (zSubproblemObj θ₂ A B c ρ xNext lam) univ zNext ∧
    lamNext = lam + ρ • (A xNext + B zNext - c)

/-- Definitional unfolding of `Optimization.ADMM.IsADMMStep`. -/
theorem isADMMStep_def (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (ρ : ℝ) (z : Z) (lam : Y) (xNext : X) (zNext : Z) (lamNext : Y) :
    IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext =
      (θ₁ xNext ≠ ⊥ ∧ θ₁ xNext ≠ ⊤ ∧
        IsMinOn (xSubproblemObj θ₁ A B c ρ z lam) univ xNext ∧
        θ₂ zNext ≠ ⊥ ∧ θ₂ zNext ≠ ⊤ ∧
        IsMinOn (zSubproblemObj θ₂ A B c ρ xNext lam) univ zNext ∧
        lamNext = lam + ρ • (A xNext + B zNext - c)) := rfl

/-- Characterization of `Optimization.ADMM.IsADMMStep`. -/
@[simp, grind =]
theorem isADMMStep_iff {θ₁ : X → EReal} {θ₂ : Z → EReal} {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y}
    {c : Y} {ρ : ℝ} {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y} :
    IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext ↔
      θ₁ xNext ≠ ⊥ ∧ θ₁ xNext ≠ ⊤ ∧
        IsMinOn (xSubproblemObj θ₁ A B c ρ z lam) univ xNext ∧
        θ₂ zNext ≠ ⊥ ∧ θ₂ zNext ≠ ⊤ ∧
        IsMinOn (zSubproblemObj θ₂ A B c ρ xNext lam) univ zNext ∧
        lamNext = lam + ρ • (A xNext + B zNext - c) := Iff.rfl

private lemma ereal_add_coe_le_iff {a b : EReal} {r : ℝ} (ha : a ≠ ⊥) :
    a + (r : EReal) ≤ b + (r : EReal) ↔ a ≤ b := by
  induction b with
  | bot =>
    rw [EReal.bot_add]
    have hlt : (⊥ : EReal) < a + (r : EReal) := by
      induction a with
      | bot => exact absurd rfl ha
      | top => simp
      | coe s => rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
    exact ⟨fun h ↦ absurd h (not_le_of_gt hlt), fun h ↦ absurd (le_antisymm h bot_le) ha⟩
  | top => simp
  | coe t =>
    induction a with
    | bot => exact absurd rfl ha
    | top => simp [← EReal.coe_add]
    | coe s =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `θ₂ z` is finite (`θ₂ z ≠ ⊥` and `θ₂ z ≠ ⊤`), `IsADMMStep` is equivalent to minimizing
`augLagrangian` directly in each alternating primal coordinate. -/
theorem isADMMStep_iff_augLagrangian_of_finite {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ}
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y}
    (hz_bot : θ₂ z ≠ ⊥) (hz_top : θ₂ z ≠ ⊤) :
    IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext ↔
      θ₁ xNext ≠ ⊥ ∧ θ₁ xNext ≠ ⊤ ∧
        IsMinOn (fun x' ↦ augLagrangian θ₁ θ₂ A B c ρ x' z lam) univ xNext ∧
        θ₂ zNext ≠ ⊥ ∧ θ₂ zNext ≠ ⊤ ∧
        IsMinOn (fun z' ↦ augLagrangian θ₁ θ₂ A B c ρ xNext z' lam) univ zNext ∧
        lamNext = lam + ρ • (A xNext + B zNext - c) := by
  have hx_eq : ∀ x' : X, augLagrangian θ₁ θ₂ A B c ρ x' z lam =
      xSubproblemObj θ₁ A B c ρ z lam x' + ((θ₂ z).toReal : EReal) := fun x' ↦ by
    rw [augLagrangian_apply, xSubproblemObj_apply, ← EReal.coe_toReal hz_top hz_bot]; ac_rfl
  have hz_eq : ∀ (hxb : θ₁ xNext ≠ ⊥) (hxt : θ₁ xNext ≠ ⊤) (z' : Z),
      augLagrangian θ₁ θ₂ A B c ρ xNext z' lam =
        zSubproblemObj θ₂ A B c ρ xNext lam z' + ((θ₁ xNext).toReal : EReal) :=
    fun hxb hxt z' ↦ by
      rw [augLagrangian_apply, zSubproblemObj_apply, ← EReal.coe_toReal hxt hxb]; ac_rfl
  have hx_nb : ∀ hxb : θ₁ xNext ≠ ⊥, xSubproblemObj θ₁ A B c ρ z lam xNext ≠ ⊥ := fun hxb ↦ by
    rw [xSubproblemObj_apply]; exact EReal.add_ne_bot_iff.mpr ⟨hxb, EReal.coe_ne_bot _⟩
  have hz_nb : ∀ hzb : θ₂ zNext ≠ ⊥, zSubproblemObj θ₂ A B c ρ xNext lam zNext ≠ ⊥ := fun hzb ↦ by
    rw [zSubproblemObj_apply]; exact EReal.add_ne_bot_iff.mpr ⟨hzb, EReal.coe_ne_bot _⟩
  simp only [isADMMStep_iff, isMinOn_univ_iff]
  refine ⟨fun ⟨hxb, hxt, hxmin, hzb, hzt, hzmin, hlam⟩ ↦
      ⟨hxb, hxt, fun x' ↦ ?_, hzb, hzt, fun z' ↦ ?_, hlam⟩,
    fun ⟨hxb, hxt, hxmin, hzb, hzt, hzmin, hlam⟩ ↦
      ⟨hxb, hxt, fun x' ↦ ?_, hzb, hzt, fun z' ↦ ?_, hlam⟩⟩
  · rw [hx_eq xNext, hx_eq x']; exact (ereal_add_coe_le_iff (hx_nb hxb)).mpr (hxmin x')
  · rw [hz_eq hxb hxt zNext, hz_eq hxb hxt z']
    exact (ereal_add_coe_le_iff (hz_nb hzb)).mpr (hzmin z')
  · have hm := hxmin x'; rw [hx_eq xNext, hx_eq x'] at hm
    exact (ereal_add_coe_le_iff (hx_nb hxb)).mp hm
  · have hm := hzmin z'; rw [hz_eq hxb hxt zNext, hz_eq hxb hxt z'] at hm
    exact (ereal_add_coe_le_iff (hz_nb hzb)).mp hm

/-- Multi-step `ρ`-ADMM trajectory starting from `(z₀, lam₀)` with `x (k + 1)`, `z (k + 1)`, and
`lam (k + 1)` generated sequentially by `IsADMMStep` from `(z k, lam k)` for every `k : ℕ`. -/
def IsADMMTrajectory (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (ρ : ℝ) (z₀ : Z) (lam₀ : Y) (x : ℕ → X) (z : ℕ → Z) (lam : ℕ → Y) : Prop :=
  z 0 = z₀ ∧ lam 0 = lam₀ ∧
    ∀ k : ℕ, IsADMMStep θ₁ θ₂ A B c ρ (z k) (lam k) (x (k + 1)) (z (k + 1)) (lam (k + 1))

/-- Definitional unfolding of `Optimization.ADMM.IsADMMTrajectory`. -/
theorem isADMMTrajectory_def (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y)
    (B : Z →L[ℝ] Y) (c : Y) (ρ : ℝ) (z₀ : Z) (lam₀ : Y) (x : ℕ → X) (z : ℕ → Z)
    (lam : ℕ → Y) :
    IsADMMTrajectory θ₁ θ₂ A B c ρ z₀ lam₀ x z lam =
      (z 0 = z₀ ∧ lam 0 = lam₀ ∧
        ∀ k : ℕ,
          IsADMMStep θ₁ θ₂ A B c ρ (z k) (lam k) (x (k + 1)) (z (k + 1)) (lam (k + 1))) := rfl

/-- Characterization of `Optimization.ADMM.IsADMMTrajectory`. -/
@[simp, grind =]
theorem isADMMTrajectory_iff {θ₁ : X → EReal} {θ₂ : Z → EReal} {A : X →L[ℝ] Y}
    {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ} {z₀ : Z} {lam₀ : Y} {x : ℕ → X} {z : ℕ → Z}
    {lam : ℕ → Y} :
    IsADMMTrajectory θ₁ θ₂ A B c ρ z₀ lam₀ x z lam ↔
      z 0 = z₀ ∧ lam 0 = lam₀ ∧
        ∀ k : ℕ,
          IsADMMStep θ₁ θ₂ A B c ρ (z k) (lam k) (x (k + 1)) (z (k + 1)) (lam (k + 1)) :=
  Iff.rfl

end ResidualsAndLagrangians

/-! ### 2. KKT Triples, Saddle-Point Equivalence, and Variational Inequalities -/

section HilbertKKTAndStep

variable {X Z Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A primal–dual triple `(xStar, zStar, lamStar)` is a *Karush–Kuhn–Tucker (KKT) point* for the
two-block linearly constrained problem if `A xStar + B zStar = c`,
`-A† lamStar ∈ ∂θ₁(xStar)`, and `-B† lamStar ∈ ∂θ₂(zStar)`. -/
def IsKKT (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (xStar : X) (zStar : Z) (lamStar : Y) : Prop :=
  A xStar + B zStar = c ∧
    -(A.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ X) θ₁ xStar ∧
    -(B.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ Z) θ₂ zStar

/-- Definitional unfolding of `Optimization.ADMM.IsKKT`. -/
theorem isKKT_def (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (xStar : X) (zStar : Z) (lamStar : Y) :
    IsKKT θ₁ θ₂ A B c xStar zStar lamStar =
      (A xStar + B zStar = c ∧
        -(A.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ X) θ₁ xStar ∧
        -(B.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ Z) θ₂ zStar) := rfl

/-- Characterization of `Optimization.ADMM.IsKKT`. -/
@[simp, grind =]
theorem isKKT_iff {θ₁ : X → EReal} {θ₂ : Z → EReal} {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {xStar : X} {zStar : Z} {lamStar : Y} :
    IsKKT θ₁ θ₂ A B c xStar zStar lamStar ↔
      A xStar + B zStar = c ∧
        -(A.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ X) θ₁ xStar ∧
        -(B.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ Z) θ₂ zStar := Iff.rfl

/-- **Equivalence of KKT triples and Lagrangian saddle points** for proper functionals `θ₁` and
`θ₂` on real Hilbert spaces. -/
theorem isKKT_iff_isSaddlePoint {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {xStar : X} {zStar : Z} {lamStar : Y} :
    IsKKT θ₁ θ₂ A B c xStar zStar lamStar ↔
      IsSaddlePoint θ₁ θ₂ A B c xStar zStar lamStar := by
  have hθ₁_nb : ∀ x, θ₁ x ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₁).1
  have hθ₂_nb : ∀ z, θ₂ z ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₂).1
  refine ⟨fun ⟨hfeas, hsub1, hsub2⟩ ↦ ?_, fun ⟨hx_bot, hx_top, hz_bot, hz_top, hdual, hprim⟩ ↦ ?_⟩
  · obtain ⟨hx_bot, hx_top, hx_le⟩ := (TauCeti.mem_subdifferential_iff (innerₗ X)).mp hsub1
    obtain ⟨hz_bot, hz_top, hz_le⟩ := (TauCeti.mem_subdifferential_iff (innerₗ Z)).mp hsub2
    have hr0 : A xStar + B zStar - c = 0 := sub_eq_zero.mpr hfeas
    refine ⟨hx_bot, hx_top, hz_bot, hz_top, fun lam ↦ by simp [lagrangian_apply, hr0],
      fun x z ↦ ?_⟩
    rw [lagrangian_apply, lagrangian_apply, hr0, inner_zero_right, EReal.coe_zero, add_zero]
    rcases eq_or_ne (θ₁ x) ⊤ with hxt | hxt
    · rw [hxt, EReal.top_add_of_ne_bot (hθ₂_nb z), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    rcases eq_or_ne (θ₂ z) ⊤ with hzt | hzt
    · rw [hzt, EReal.add_top_of_ne_bot (hθ₁_nb x), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    have hx_r := hx_le x; have hz_r := hz_le z
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hxt (hθ₁_nb x), innerₗ_apply_apply,
      inner_neg_right, A.adjoint_inner_right, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx_r
    rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal hzt (hθ₂_nb z), innerₗ_apply_apply,
      inner_neg_right, B.adjoint_inner_right, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz_r
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot,
      ← EReal.coe_toReal hxt (hθ₁_nb x), ← EReal.coe_toReal hzt (hθ₂_nb z),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hlin : ⟪lamStar, A x + B z - c⟫ = ⟪A (x - xStar), lamStar⟫ + ⟪B (z - zStar), lamStar⟫ := by
      rw [← hfeas, show A x + B z - (A xStar + B zStar) = A (x - xStar) + B (z - zStar) by
        simp only [map_sub]; abel, inner_add_right, real_inner_comm lamStar (A (x - xStar)),
        real_inner_comm lamStar (B (z - zStar))]
    linarith
  · set rStar : Y := A xStar + B zStar - c
    have hr0 : A xStar + B zStar - c = 0 := by
      have hd := hdual (lamStar + rStar)
      rw [lagrangian_apply, lagrangian_apply, ← EReal.coe_toReal hx_top hx_bot,
        ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hd
      have hexp : ⟪lamStar + rStar, rStar⟫ = ⟪lamStar, rStar⟫ + ‖rStar‖ ^ 2 := by
        rw [inner_add_left, real_inner_self_eq_norm_sq]
      dsimp only [rStar] at hexp; rw [hexp] at hd
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hfeas : A xStar + B zStar = c := sub_eq_zero.mp hr0
    refine ⟨hfeas, (TauCeti.mem_subdifferential_iff (innerₗ X)).mpr ⟨hx_bot, hx_top, fun x ↦ ?_⟩,
      (TauCeti.mem_subdifferential_iff (innerₗ Z)).mpr ⟨hz_bot, hz_top, fun z ↦ ?_⟩⟩
    · rcases eq_or_ne (θ₁ x) ⊤ with hxt | hxt
      · rw [hxt]; exact le_top
      have hp := hprim x zStar
      rw [lagrangian_apply, lagrangian_apply, hr0, inner_zero_right, EReal.coe_zero, add_zero,
        show A x + B zStar - c = A (x - xStar) by rw [← hfeas, map_sub]; abel,
        ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_toReal hxt (hθ₁_nb x), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hp
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hxt (hθ₁_nb x), innerₗ_apply_apply,
        inner_neg_right, A.adjoint_inner_right, real_inner_comm lamStar (A (x - xStar)),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    · rcases eq_or_ne (θ₂ z) ⊤ with hzt | hzt
      · rw [hzt]; exact le_top
      have hp := hprim xStar z
      rw [lagrangian_apply, lagrangian_apply, hr0, inner_zero_right, EReal.coe_zero, add_zero,
        show A xStar + B z - c = B (z - zStar) by rw [← hfeas, map_sub]; abel,
        ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_toReal hzt (hθ₂_nb z), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hp
      rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal hzt (hθ₂_nb z), innerₗ_apply_apply,
        inner_neg_right, B.adjoint_inner_right, real_inner_comm lamStar (B (z - zStar)),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Every KKT triple solves the constrained primal problem: for any feasible `(x, z)` with
`A x + B z = c`, `θ₁ xStar + θ₂ zStar ≤ θ₁ x + θ₂ z`. -/
theorem IsKKT.primal_le {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {xStar : X} {zStar : Z} {lamStar : Y}
    (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar) {x : X} {z : Z} (hfeas : A x + B z = c) :
    θ₁ xStar + θ₂ zStar ≤ θ₁ x + θ₂ z := by
  have hp := ((isKKT_iff_isSaddlePoint hθ₁ hθ₂).mp hkkt).2.2.2.2.2 x z
  simpa [lagrangian_apply, sub_eq_zero.mpr hkkt.1, sub_eq_zero.mpr hfeas] using hp

/-- For `0 ≤ ρ`, every KKT triple is also a saddle point of `augLagrangian θ₁ θ₂ A B c ρ`. -/
theorem IsKKT.augLagrangian_saddle {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {xStar : X} {zStar : Z} {lamStar : Y}
    (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar) :
    (∀ lam : Y, augLagrangian θ₁ θ₂ A B c ρ xStar zStar lam ≤
      augLagrangian θ₁ θ₂ A B c ρ xStar zStar lamStar) ∧
    (∀ (x : X) (z : Z), augLagrangian θ₁ θ₂ A B c ρ xStar zStar lamStar ≤
      augLagrangian θ₁ θ₂ A B c ρ x z lamStar) := by
  have hsad := (isKKT_iff_isSaddlePoint hθ₁ hθ₂).mp hkkt
  have hr0 : A xStar + B zStar - c = 0 := sub_eq_zero.mpr hkkt.1
  refine ⟨fun lam ↦ by simp [augLagrangian_apply, hr0], fun x z ↦ ?_⟩
  have hlag_eq : augLagrangian θ₁ θ₂ A B c ρ xStar zStar lamStar =
      lagrangian θ₁ θ₂ A B c xStar zStar lamStar := by simp [augLagrangian_apply, hr0]
  rw [hlag_eq]
  refine (hsad.2.2.2.2.2 x z).trans ?_
  rw [lagrangian_apply, augLagrangian_apply]
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
  have hnn : 0 ≤ ρ / 2 * ‖A x + B z - c‖ ^ 2 := by positivity
  linarith

private lemma neg_grad_mem_subdifferential_of_isMin_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    {q : E → ℝ} {uPlus g : E} (hu_bot : φ uPlus ≠ ⊥) (hu_top : φ uPlus ≠ ⊤)
    (hq : HasFDerivAt q (innerSL ℝ g) uPlus)
    (hmin : ∀ u : E, φ uPlus + (q uPlus : EReal) ≤ φ u + (q u : EReal)) :
    -g ∈ TauCeti.subdifferential (innerₗ E) φ uPlus := by
  have hφ_nb : ∀ u, φ u ≠ ⊥ := (TauCeti.isProper_iff.mp hφ).1
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hu_bot, hu_top, fun u ↦ ?_⟩
  rcases eq_or_ne (φ u) ⊤ with hut | hut
  · rw [hut]; exact le_top
  rw [← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_toReal hut (hφ_nb u),
    innerₗ_apply_apply, inner_neg_right, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hd : HasDerivAt (fun t : ℝ ↦ q (uPlus + t • (u - uPlus))) ⟪g, u - uPlus⟫ 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ uPlus + t • (u - uPlus)) (u - uPlus) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u - uPlus)).const_add uPlus
    simpa [Function.comp_def] using
      (by simpa using hq : HasFDerivAt q (innerSL ℝ g) _).comp_hasDerivAt (0 : ℝ) hpath
  have hslope_lim : Tendsto (fun t : ℝ ↦ (q (uPlus + t • (u - uPlus)) - q uPlus) / t)
      (𝓝[>] 0) (𝓝 ⟪g, u - uPlus⟫) := by
    simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (φ uPlus).toReal - (φ u).toReal ≤ (q (uPlus + t • (u - uPlus)) - q uPlus) / t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hseg := hconv (x := (uPlus, (φ uPlus).toReal)) (y := (u, (φ u).toReal))
      (by simp [EReal.coe_toReal hu_top hu_bot]) (by simp [EReal.coe_toReal hut (hφ_nb u)])
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      show (1 - t) • uPlus + t • u = uPlus + t • (u - uPlus) by module] at hseg
    have hm := (hmin (uPlus + t • (u - uPlus))).trans (add_le_add hseg le_rfl)
    rw [(EReal.coe_toReal hu_top hu_bot).symm, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EReal.toReal_coe] at hm
    rw [le_div_iff₀ ht.1]; linarith
  have hlim_le := ge_of_tendsto hslope_lim hev
  rw [real_inner_comm g (u - uPlus)]; linarith

private lemma hasFDerivAt_augPenalty {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] Y) (r₀ lam : Y) (ρ : ℝ) (u : E) :
    HasFDerivAt (fun u' : E ↦ ⟪lam, T u' + r₀⟫ + ρ / 2 * ‖T u' + r₀‖ ^ 2)
      (innerSL ℝ (T.adjoint (lam + ρ • (T u + r₀)))) u := by
  have h2 : HasFDerivAt (fun y : Y ↦ ρ / 2 * ‖y‖ ^ 2)
      ((ρ / 2) • (2 • innerSL ℝ (T u + r₀))) (T u + r₀) := by
    convert ((hasStrictFDerivAt_norm_sq (T u + r₀)).hasFDerivAt).const_smul (ρ / 2) using 1
  refine (((innerSL ℝ lam).hasFDerivAt.add h2).comp u
    ((T.hasFDerivAt).add_const r₀)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, innerSL_apply_apply,
    nsmul_eq_mul, smul_eq_mul, T.adjoint_inner_left, inner_add_left, real_inner_smul_left]; ring

private lemma isMinOn_augPenalty_of_mem_subdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → EReal} {T : E →L[ℝ] Y} {r₀ lam : Y} {ρ : ℝ} (hρ : 0 ≤ ρ) {uPlus : E}
    (hsub : -(T.adjoint (lam + ρ • (T uPlus + r₀))) ∈
      TauCeti.subdifferential (innerₗ E) φ uPlus) :
    φ uPlus ≠ ⊥ ∧ φ uPlus ≠ ⊤ ∧
      ∀ u : E, φ uPlus + ((⟪lam, T uPlus + r₀⟫ + ρ / 2 * ‖T uPlus + r₀‖ ^ 2 : ℝ) : EReal) ≤
        φ u + ((⟪lam, T u + r₀⟫ + ρ / 2 * ‖T u + r₀‖ ^ 2 : ℝ) : EReal) := by
  have hu_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) hsub
  have hu_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hsub
  have hnb : ∀ u, φ u ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ E) hsub
  refine ⟨hu_bot, hu_top, fun u ↦ ?_⟩
  rcases eq_or_ne (φ u) ⊤ with hut | hut
  · rw [hut, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub hut
  set d : Y := T (u - uPlus)
  rw [innerₗ_apply_apply, inner_neg_right, T.adjoint_inner_right,
    show T (u - uPlus) = d from rfl, inner_add_right, real_inner_smul_right,
    real_inner_comm lam d] at hle
  have hTu : T u + r₀ = (T uPlus + r₀) + d := by dsimp only [d]; rw [map_sub]; abel
  have hquad : ρ / 2 * ‖(T uPlus + r₀) + d‖ ^ 2 - ρ / 2 * ‖T uPlus + r₀‖ ^ 2 =
      ρ * ⟪d, T uPlus + r₀⟫ + ρ / 2 * ‖d‖ ^ 2 := by
    have hsq : ‖(T uPlus + r₀) + d‖ ^ 2 - ‖T uPlus + r₀‖ ^ 2 =
        2 * ⟪d, T uPlus + r₀⟫ + ‖d‖ ^ 2 := by
      rw [norm_add_sq_real (T uPlus + r₀) d, real_inner_comm (T uPlus + r₀) d]; ring
    linear_combination (ρ / 2) * hsq
  have hlin : ⟪lam, (T uPlus + r₀) + d⟫ - ⟪lam, T uPlus + r₀⟫ = ⟪lam, d⟫ := by
    rw [inner_add_right]; ring
  have hnn : 0 ≤ ρ / 2 * ‖d‖ ^ 2 := by positivity
  rw [← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_toReal hut (hnb u),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hTu]
  linarith

omit [CompleteSpace X] in
/-- Subdifferential optimality condition for the `z`-update of an ADMM step:
`-B† lamNext ∈ ∂θ₂(zNext)`. -/
theorem IsADMMStep.neg_adjoint_mem_subdifferential_z {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ}
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y}
    (hstep : IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext) :
    -(B.adjoint lamNext) ∈ TauCeti.subdifferential (innerₗ Z) θ₂ zNext := by
  obtain ⟨-, -, -, hz_bot, hz_top, hz_min, hlam⟩ := hstep
  let q₂ : Z → ℝ := fun z' ↦ ⟪lam, B z' + (A xNext - c)⟫ + ρ / 2 * ‖B z' + (A xNext - c)‖ ^ 2
  have hq₂_deriv : HasFDerivAt q₂ (innerSL ℝ (B.adjoint lamNext)) zNext := by
    have hd := hasFDerivAt_augPenalty B (A xNext - c) lam ρ zNext
    have hlam' : lam + ρ • (B zNext + (A xNext - c)) = lamNext := by
      rw [hlam, show B zNext + (A xNext - c) = A xNext + B zNext - c by abel]
    rwa [hlam'] at hd
  refine neg_grad_mem_subdifferential_of_isMin_add hθ₂ hconv₂ hz_bot hz_top hq₂_deriv fun z' ↦ ?_
  have hm : zSubproblemObj θ₂ A B c ρ xNext lam zNext ≤
      zSubproblemObj θ₂ A B c ρ xNext lam z' := hz_min (mem_univ z')
  have heq : ∀ w : Z, zSubproblemObj θ₂ A B c ρ xNext lam w = θ₂ w + (q₂ w : EReal) := fun w ↦ by
    dsimp only [zSubproblemObj_apply, q₂]
    rw [show A xNext + B w - c = B w + (A xNext - c) by abel]
  rwa [heq zNext, heq z'] at hm

omit [CompleteSpace X] in
/-- Real-valued variational inequality for the `z`-update of an ADMM step: for every `z' : Z` with
`θ₂ z' ≠ ⊤`, `0 ≤ (θ₂ z').toReal - (θ₂ zNext).toReal + ⟪lamNext, B (z' - zNext)⟫`. -/
theorem IsADMMStep.variational_inequality_z {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ}
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y}
    (hstep : IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext)
    {z' : Z} (hz' : θ₂ z' ≠ ⊤) :
    0 ≤ (θ₂ z').toReal - (θ₂ zNext).toReal + ⟪lamNext, B (z' - zNext)⟫ := by
  have hsub := hstep.neg_adjoint_mem_subdifferential_z hθ₂ hconv₂
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Z) hsub hz'
  rw [innerₗ_apply_apply, inner_neg_right, B.adjoint_inner_right,
    real_inner_comm lamNext (B (z' - zNext))] at hle
  linarith

omit [CompleteSpace Z] in
/-- Subdifferential optimality condition for the `x`-update of an ADMM step:
`-A† lamNext + dualResidual A B ρ z zNext ∈ ∂θ₁(xNext)`. -/
theorem IsADMMStep.neg_adjoint_mem_subdifferential_x {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ}
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y}
    (hstep : IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext) :
    -(A.adjoint lamNext) + dualResidual A B ρ z zNext ∈
      TauCeti.subdifferential (innerₗ X) θ₁ xNext := by
  obtain ⟨hx_bot, hx_top, hx_min, -, -, -, hlam⟩ := hstep
  let q₁ : X → ℝ := fun x' ↦ ⟪lam, A x' + (B z - c)⟫ + ρ / 2 * ‖A x' + (B z - c)‖ ^ 2
  let g₁ : X := A.adjoint lamNext - dualResidual A B ρ z zNext
  have hq₁_deriv : HasFDerivAt q₁ (innerSL ℝ g₁) xNext := by
    have hd := hasFDerivAt_augPenalty A (B z - c) lam ρ xNext
    have hg_eq : A.adjoint (lam + ρ • (A xNext + (B z - c))) = g₁ := by
      dsimp only [g₁, dualResidual]
      rw [← map_smul, ← map_sub, hlam]
      congr 1; simp only [map_sub]; module
    rwa [hg_eq] at hd
  have hmem := neg_grad_mem_subdifferential_of_isMin_add hθ₁ hconv₁ hx_bot hx_top hq₁_deriv
    fun x' ↦ ?_
  · have hneg : -g₁ = -(A.adjoint lamNext) + dualResidual A B ρ z zNext := by
      dsimp only [g₁]; abel
    rwa [hneg] at hmem
  · have hm : xSubproblemObj θ₁ A B c ρ z lam xNext ≤
        xSubproblemObj θ₁ A B c ρ z lam x' := hx_min (mem_univ x')
    have heq : ∀ w : X, xSubproblemObj θ₁ A B c ρ z lam w = θ₁ w + (q₁ w : EReal) := fun w ↦ by
      dsimp only [xSubproblemObj_apply, q₁]
      rw [show A w + B z - c = A w + (B z - c) by abel]
    rwa [heq xNext, heq x'] at hm

omit [CompleteSpace Z] in
/-- Real-valued variational inequality for the `x`-update of an ADMM step: for every `x' : X` with
`θ₁ x' ≠ ⊤`,
`0 ≤ (θ₁ x').toReal - (θ₁ xNext).toReal + ⟪lamNext - ρ • B (zNext - z), A (x' - xNext)⟫`. -/
theorem IsADMMStep.variational_inequality_x {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ}
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y}
    (hstep : IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext)
    {x' : X} (hx' : θ₁ x' ≠ ⊤) :
    0 ≤ (θ₁ x').toReal - (θ₁ xNext).toReal +
      ⟪lamNext - ρ • B (zNext - z), A (x' - xNext)⟫ := by
  have hsub := hstep.neg_adjoint_mem_subdifferential_x hθ₁ hconv₁
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hsub hx'
  have hadj : ⟪x' - xNext, -(A.adjoint lamNext) + dualResidual A B ρ z zNext⟫ =
      -⟪lamNext - ρ • B (zNext - z), A (x' - xNext)⟫ := by
    have hlin : -(A.adjoint lamNext) + dualResidual A B ρ z zNext =
        -(A.adjoint (lamNext - ρ • B (zNext - z))) := by
      rw [dualResidual_apply, ← map_smul, A.adjoint.map_sub, neg_sub]; abel
    rw [hlin, inner_neg_right, A.adjoint_inner_right, real_inner_comm]
  rw [innerₗ_apply_apply, hadj] at hle
  linarith

/-- **Converse subdifferential sufficiency for `IsADMMStep`** (`0 ≤ ρ`, requiring neither
properness nor convexity of `θ₁` and `θ₂`): if
`-A† lamNext + dualResidual A B ρ z zNext ∈ ∂θ₁(xNext)`, `-B† lamNext ∈ ∂θ₂(zNext)`, and
`lamNext = lam + ρ • (A xNext + B zNext - c)`, then `(z, lam) → (xNext, zNext, lamNext)` is a
valid `ρ`-ADMM step. -/
theorem isADMMStep_of_subdifferential {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y}
    (hx : -(A.adjoint lamNext) + dualResidual A B ρ z zNext ∈
      TauCeti.subdifferential (innerₗ X) θ₁ xNext)
    (hz : -(B.adjoint lamNext) ∈ TauCeti.subdifferential (innerₗ Z) θ₂ zNext)
    (hlam : lamNext = lam + ρ • (A xNext + B zNext - c)) :
    IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext := by
  have hx' : -(A.adjoint (lam + ρ • (A xNext + (B z - c)))) ∈
      TauCeti.subdifferential (innerₗ X) θ₁ xNext := by
    have hlin : -(A.adjoint (lam + ρ • (A xNext + (B z - c)))) =
        -(A.adjoint lamNext) + dualResidual A B ρ z zNext := by
      have harg : lam + ρ • (A xNext + (B z - c)) = lamNext - ρ • B (zNext - z) := by
        rw [hlam, map_sub]; module
      rw [harg, map_sub, map_smul, neg_sub, dualResidual_apply]; abel
    rwa [hlin]
  have hz' : -(B.adjoint (lam + ρ • (B zNext + (A xNext - c)))) ∈
      TauCeti.subdifferential (innerₗ Z) θ₂ zNext := by
    rwa [show lam + ρ • (B zNext + (A xNext - c)) = lamNext by
      rw [hlam, show B zNext + (A xNext - c) = A xNext + B zNext - c by abel]]
  obtain ⟨hxb, hxt, hxmin⟩ := isMinOn_augPenalty_of_mem_subdifferential hρ hx'
  obtain ⟨hzb, hzt, hzmin⟩ := isMinOn_augPenalty_of_mem_subdifferential hρ hz'
  refine ⟨hxb, hxt, isMinOn_univ_iff.mpr fun x' ↦ ?_, hzb, hzt, isMinOn_univ_iff.mpr fun z' ↦ ?_,
    hlam⟩
  · simpa only [xSubproblemObj_apply, show A xNext + (B z - c) = A xNext + B z - c by abel,
      show A x' + (B z - c) = A x' + B z - c by abel] using hxmin x'
  · simpa only [zSubproblemObj_apply, show B zNext + (A xNext - c) = A xNext + B zNext - c by abel,
      show B z' + (A xNext - c) = A xNext + B z' - c by abel] using hzmin z'

/-- **Exact subdifferential characterization of `IsADMMStep`** (`0 ≤ ρ`) for proper functionals
`θ₁` and `θ₂` with convex real epigraphs. -/
theorem isADMMStep_iff_subdifferential {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z : Z} {lam : Y} {xNext : X} {zNext : Z} {lamNext : Y} :
    IsADMMStep θ₁ θ₂ A B c ρ z lam xNext zNext lamNext ↔
      -(A.adjoint lamNext) + dualResidual A B ρ z zNext ∈
        TauCeti.subdifferential (innerₗ X) θ₁ xNext ∧
      -(B.adjoint lamNext) ∈ TauCeti.subdifferential (innerₗ Z) θ₂ zNext ∧
      lamNext = lam + ρ • (A xNext + B zNext - c) :=
  ⟨fun hstep ↦ ⟨hstep.neg_adjoint_mem_subdifferential_x hθ₁ hconv₁,
      hstep.neg_adjoint_mem_subdifferential_z hθ₂ hconv₂, hstep.2.2.2.2.2.2⟩,
    fun ⟨hx, hz, hlam⟩ ↦ isADMMStep_of_subdifferential hρ hx hz hlam⟩

/-- **Fixed-point KKT equivalence for ADMM** (`0 < ρ`): `(xStar, zStar, lamStar)` is a fixed point
of `IsADMMStep` (`(zStar, lamStar) → (xStar, zStar, lamStar)`) if and only if it is a KKT point
(`IsKKT`). -/
theorem isADMMStep_self_iff_isKKT {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar : X} {zStar : Z} {lamStar : Y} :
    IsADMMStep θ₁ θ₂ A B c ρ zStar lamStar xStar zStar lamStar ↔
      IsKKT θ₁ θ₂ A B c xStar zStar lamStar := by
  rw [isADMMStep_iff_subdifferential hθ₁ hθ₂ hconv₁ hconv₂ hρ.le, isKKT_iff]
  simp only [dualResidual_apply, sub_self, map_zero, smul_zero, add_zero]
  refine ⟨fun ⟨hx, hz, hlam⟩ ↦ ⟨?_, hx, hz⟩, fun ⟨hfeas, hx, hz⟩ ↦ ⟨hx, hz, ?_⟩⟩
  · have hsmul : ρ • (A xStar + B zStar - c) = 0 := by
      have h0 : lamStar + ρ • (A xStar + B zStar - c) - lamStar = 0 := by rw [← hlam, sub_self]
      simpa using h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hρ.ne')
  · simp [sub_eq_zero.mpr hfeas]

end HilbertKKTAndStep

/-! ### 3. Euclidean Matrix-Operator and Quadratic-Plus-Proximal Specialization -/

section EuclideanADMM

/-- Continuous linear operator `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ p` induced by a real
rectangular matrix `M : Matrix p n ℝ`. -/
def euclideanMatrixCLM {p n : Type*} [Fintype p] [Fintype n] [DecidableEq n]
    (M : Matrix p n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ p :=
  M.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `Optimization.ADMM.euclideanMatrixCLM`. -/
theorem euclideanMatrixCLM_def {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq n] (M : Matrix p n ℝ) :
    euclideanMatrixCLM M = M.toEuclideanLin.toContinuousLinearMap := rfl

/-- Pointwise evaluation of `Optimization.ADMM.euclideanMatrixCLM`. -/
@[simp, grind =]
theorem euclideanMatrixCLM_apply {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq n] (M : Matrix p n ℝ) (x : EuclideanSpace ℝ n) :
    euclideanMatrixCLM M x = M.toEuclideanLin x := rfl

/-- The Hilbert adjoint of `euclideanMatrixCLM M` is `euclideanMatrixCLM M.transpose`. -/
@[simp, grind =]
theorem euclideanMatrixCLM_adjoint {p n : Type*} [Fintype p] [DecidableEq p] [Fintype n]
    [DecidableEq n] (M : Matrix p n ℝ) :
    (euclideanMatrixCLM M).adjoint = euclideanMatrixCLM M.transpose := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ ?_
  rw [(euclideanMatrixCLM M).adjoint_inner_left, euclideanMatrixCLM_apply,
    euclideanMatrixCLM_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Adding `ρ • (Aᵀ * A)` (`0 ≤ ρ`) to a positive definite matrix `P` preserves positive
definiteness. -/
theorem posDef_add_smul_transpose_mul_of_posDef {p n : Type*} [Fintype p] [Finite n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix p n ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : (P + ρ • (A.transpose * A)).PosDef := by
  have hAtA : (A.transpose * A).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self A
  exact hP.add_posSemidef (hAtA.smul hρ)

/-- Adding `ρ • (Aᵀ * A)` (`0 < ρ`) to a positive semidefinite matrix `P` yields a strictly positive
definite matrix whenever `A` has trivial kernel (`∀ v, A.mulVec v = 0 → v = 0`). -/
theorem posDef_add_smul_transpose_mul_of_ker {p n : Type*} [Fintype p] [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) {A : Matrix p n ℝ}
    (hker : ∀ v : n → ℝ, A.mulVec v = 0 → v = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    (P + ρ • (A.transpose * A)).PosDef := by
  have hAtA_pd : (A.transpose * A).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hAx_ne : A.mulVec x ≠ 0 := fun h0 ↦ hx (hker x h0)
      obtain ⟨i, hi⟩ : ∃ i, A.mulVec x i ≠ 0 := Function.ne_iff.mp hAx_ne
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (A.mulVec x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact Matrix.PosDef.posSemidef_add hP (hAtA_pd.smul hρ)

/-- Closed-form Euclidean quadratic ADMM `x`-update
`(P + ρ • (Aᵀ * A))⁻¹.toEuclideanLin (-q - ρ • Aᵀ.toEuclideanLin (B z - c + u))`. -/
def euclideanQuadXUpdate {p n m : Type*} [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (P : Matrix n n ℝ) (q : EuclideanSpace ℝ n) (A : Matrix p n ℝ)
    (B : Matrix p m ℝ) (c : EuclideanSpace ℝ p) (ρ : ℝ) (z : EuclideanSpace ℝ m)
    (u : EuclideanSpace ℝ p) : EuclideanSpace ℝ n :=
  (P + ρ • (A.transpose * A))⁻¹.toEuclideanLin
    (-q - ρ • A.transpose.toEuclideanLin (B.toEuclideanLin z - c + u))

/-- Definitional unfolding of `Optimization.ADMM.euclideanQuadXUpdate`. -/
theorem euclideanQuadXUpdate_def {p n m : Type*} [Fintype p] [DecidableEq p] [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (P : Matrix n n ℝ) (q : EuclideanSpace ℝ n)
    (A : Matrix p n ℝ) (B : Matrix p m ℝ) (c : EuclideanSpace ℝ p) (ρ : ℝ)
    (z : EuclideanSpace ℝ m) (u : EuclideanSpace ℝ p) :
    euclideanQuadXUpdate P q A B c ρ z u =
      (P + ρ • (A.transpose * A))⁻¹.toEuclideanLin
        (-q - ρ • A.transpose.toEuclideanLin (B.toEuclideanLin z - c + u)) := rfl

private lemma inner_posSemidef_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ n) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫ := by
  have heq : ⟪v, M.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ M.mulVec v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v.ofLp

/-- **Exact optimality of the closed-form Euclidean quadratic `x`-update**: whenever
`P + ρ • (Aᵀ * A)` is positive definite, `euclideanQuadXUpdate P q A B c ρ z u` globally minimizes
`x ↦ (1 / 2) * ⟪x, P x⟫ + ⟪q, x⟫ + (ρ / 2) * ‖A x + B z - c + u‖ ^ 2` over `EuclideanSpace ℝ n`. -/
theorem isMinOn_euclideanQuadXSubproblem {p n m : Type*} [Fintype p] [DecidableEq p]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {P : Matrix n n ℝ} (hPsymm : P.IsSymm) (q : EuclideanSpace ℝ n)
    (A : Matrix p n ℝ) (B : Matrix p m ℝ) (c : EuclideanSpace ℝ p) (ρ : ℝ)
    (hM : (P + ρ • (A.transpose * A)).PosDef) (z : EuclideanSpace ℝ m) (u : EuclideanSpace ℝ p) :
    let xPlus := euclideanQuadXUpdate P q A B c ρ z u
    IsMinOn (fun x : EuclideanSpace ℝ n ↦
      1 / 2 * ⟪x, P.toEuclideanLin x⟫ + ⟪q, x⟫ +
        ρ / 2 * ‖A.toEuclideanLin x + B.toEuclideanLin z - c + u‖ ^ 2) univ xPlus := by
  intro xPlus x _
  set M : Matrix n n ℝ := P + ρ • (A.transpose * A)
  set r₀ : EuclideanSpace ℝ p := B.toEuclideanLin z - c + u
  have hM_det : M.det ≠ 0 := hM.det_pos.ne'
  have hx_sol : M.toEuclideanLin xPlus = -q - ρ • A.transpose.toEuclideanLin r₀ := by
    dsimp only [xPlus, euclideanQuadXUpdate, M, r₀]
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hM_det
        (-q - ρ • A.transpose.toEuclideanLin r₀)
  set d : EuclideanSpace ℝ n := x - xPlus
  have hx_eq : x = xPlus + d := by dsimp only [d]; abel
  have hP_adj : ∀ w₁ w₂ : EuclideanSpace ℝ n,
      ⟪w₁, P.toEuclideanLin w₂⟫ = ⟪w₂, P.toEuclideanLin w₁⟫ := fun w₁ w₂ ↦ by
    have hct : Pᴴ = P := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPsymm.eq]
    calc ⟪w₁, P.toEuclideanLin w₂⟫ = ⟪P.toEuclideanLin.adjoint w₁, w₂⟫ :=
          (LinearMap.adjoint_inner_left P.toEuclideanLin w₂ w₁).symm
      _ = ⟪Pᴴ.toEuclideanLin w₁, w₂⟫ := by rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      _ = ⟪w₂, P.toEuclideanLin w₁⟫ := by rw [hct, real_inner_comm]
  have hAt_adj : ∀ (v : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ p),
      ⟪A.toEuclideanLin v, w⟫ = ⟪v, A.transpose.toEuclideanLin w⟫ := fun v w ↦ by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hAtA : ∀ v : EuclideanSpace ℝ n,
      ‖A.toEuclideanLin v‖ ^ 2 = ⟪v, (A.transpose * A).toEuclideanLin v⟫ := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, hAt_adj, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]
  have hquad_P : 1 / 2 * ⟪xPlus + d, P.toEuclideanLin (xPlus + d)⟫ -
      1 / 2 * ⟪xPlus, P.toEuclideanLin xPlus⟫ =
      ⟪d, P.toEuclideanLin xPlus⟫ + 1 / 2 * ⟪d, P.toEuclideanLin d⟫ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hP_adj xPlus d]
    ring
  have hquad_A : ρ / 2 * ‖A.toEuclideanLin (xPlus + d) + r₀‖ ^ 2 -
      ρ / 2 * ‖A.toEuclideanLin xPlus + r₀‖ ^ 2 =
      ρ * ⟪d, A.transpose.toEuclideanLin (A.toEuclideanLin xPlus + r₀)⟫ +
        ρ / 2 * ⟪d, (A.transpose * A).toEuclideanLin d⟫ := by
    have hnorm : ‖A.toEuclideanLin (xPlus + d) + r₀‖ ^ 2 - ‖A.toEuclideanLin xPlus + r₀‖ ^ 2 =
        2 * ⟪d, A.transpose.toEuclideanLin (A.toEuclideanLin xPlus + r₀)⟫ +
          ⟪d, (A.transpose * A).toEuclideanLin d⟫ := by
      rw [map_add, show A.toEuclideanLin xPlus + A.toEuclideanLin d + r₀ =
          (A.toEuclideanLin xPlus + r₀) + A.toEuclideanLin d by abel,
        norm_add_sq_real (A.toEuclideanLin xPlus + r₀) (A.toEuclideanLin d),
        real_inner_comm (A.toEuclideanLin d) (A.toEuclideanLin xPlus + r₀),
        hAt_adj d (A.toEuclideanLin xPlus + r₀), hAtA d]; ring
    linear_combination (ρ / 2) * hnorm
  have hgrad_zero : P.toEuclideanLin xPlus + q +
      ρ • A.transpose.toEuclideanLin (A.toEuclideanLin xPlus + r₀) = 0 := by
    have hM_apply : M.toEuclideanLin xPlus =
        P.toEuclideanLin xPlus + ρ • (A.transpose * A).toEuclideanLin xPlus := by
      dsimp only [M]; simp [Matrix.toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply]
    have hmul_x : (A.transpose * A).toEuclideanLin xPlus =
        A.transpose.toEuclideanLin (A.toEuclideanLin xPlus) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [map_add, smul_add, ← hmul_x, show P.toEuclideanLin xPlus + q +
      (ρ • (A.transpose * A).toEuclideanLin xPlus + ρ • A.transpose.toEuclideanLin r₀) =
      M.toEuclideanLin xPlus + q + ρ • A.transpose.toEuclideanLin r₀ by rw [hM_apply]; abel, hx_sol]
    abel
  have hM_quad : 1 / 2 * ⟪d, P.toEuclideanLin d⟫ +
      ρ / 2 * ⟪d, (A.transpose * A).toEuclideanLin d⟫ = 1 / 2 * ⟪d, M.toEuclideanLin d⟫ := by
    have hMd : M.toEuclideanLin d =
        P.toEuclideanLin d + ρ • (A.transpose * A).toEuclideanLin d := by
      dsimp only [M]; simp [Matrix.toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hMd, inner_add_right, real_inner_smul_right]; ring
  have hlin_zero : ⟪d, P.toEuclideanLin xPlus⟫ + ⟪q, d⟫ +
      ρ * ⟪d, A.transpose.toEuclideanLin (A.toEuclideanLin xPlus + r₀)⟫ = 0 := by
    have hz0 : ⟪d, P.toEuclideanLin xPlus + q +
        ρ • A.transpose.toEuclideanLin (A.toEuclideanLin xPlus + r₀)⟫ = 0 := by
      rw [hgrad_zero, inner_zero_right]
    rwa [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_comm q d] at hz0
  have hdiff : (1 / 2 * ⟪x, P.toEuclideanLin x⟫ + ⟪q, x⟫ +
        ρ / 2 * ‖A.toEuclideanLin x + B.toEuclideanLin z - c + u‖ ^ 2) -
      (1 / 2 * ⟪xPlus, P.toEuclideanLin xPlus⟫ + ⟪q, xPlus⟫ +
        ρ / 2 * ‖A.toEuclideanLin xPlus + B.toEuclideanLin z - c + u‖ ^ 2) =
      1 / 2 * ⟪d, M.toEuclideanLin d⟫ := by
    rw [show A.toEuclideanLin x + B.toEuclideanLin z - c + u =
        A.toEuclideanLin (xPlus + d) + r₀ by rw [hx_eq]; dsimp only [r₀]; abel,
      show A.toEuclideanLin xPlus + B.toEuclideanLin z - c + u =
        A.toEuclideanLin xPlus + r₀ by dsimp only [r₀]; abel]
    conv_lhs => enter [1, 1, 1]; rw [hx_eq]
    conv_lhs => enter [1, 1, 2]; rw [hx_eq, inner_add_right]
    linarith [hquad_P, hquad_A, hM_quad, hlin_zero]
  have hnn : 0 ≤ ⟪d, M.toEuclideanLin d⟫ := inner_posSemidef_nonneg hM.posSemidef d
  change 1 / 2 * ⟪xPlus, P.toEuclideanLin xPlus⟫ + ⟪q, xPlus⟫ +
      ρ / 2 * ‖A.toEuclideanLin xPlus + B.toEuclideanLin z - c + u‖ ^ 2 ≤
    1 / 2 * ⟪x, P.toEuclideanLin x⟫ + ⟪q, x⟫ +
      ρ / 2 * ‖A.toEuclideanLin x + B.toEuclideanLin z - c + u‖ ^ 2
  linarith

/-- Closed-form consensus ADMM `z`-update `prox_{ρ⁻¹ θ₂}(xNext + u)` for `A = I`, `B = -I`,
`c = 0`. -/
def consensusProxZUpdate {H : Type*} [NormedAddCommGroup H]
    (θ₂ : H → EReal) (ρ : ℝ) (xNext u : H) : H :=
  TauCeti.proximalMap θ₂ (Real.toNNReal ρ⁻¹) (xNext + u)

/-- Definitional unfolding of `Optimization.ADMM.consensusProxZUpdate`. -/
theorem consensusProxZUpdate_def {H : Type*} [NormedAddCommGroup H]
    (θ₂ : H → EReal) (ρ : ℝ) (xNext u : H) :
    consensusProxZUpdate θ₂ ρ xNext u =
      TauCeti.proximalMap θ₂ (Real.toNNReal ρ⁻¹) (xNext + u) := rfl

/-- Exact global optimality of `consensusProxZUpdate` for the consensus `z`-subproblem (`0 < ρ`). -/
theorem isMinOn_consensusProxZSubproblem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {θ₂ : H → EReal} (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₂ : Convex ℝ {p : H × ℝ | θ₂ p.1 ≤ (p.2 : EReal)}) (hlsc₂ : LowerSemicontinuous θ₂)
    {ρ : ℝ} (hρ : 0 < ρ) (xNext u : H) :
    let zNext := consensusProxZUpdate θ₂ ρ xNext u
    θ₂ zNext ≠ ⊥ ∧ θ₂ zNext ≠ ⊤ ∧
      IsMinOn (zSubproblemObj θ₂ (ContinuousLinearMap.id ℝ H) (-ContinuousLinearMap.id ℝ H) 0 ρ
        xNext (ρ • u)) univ zNext := by
  intro zNext
  have hθ₂_nb : ∀ w, θ₂ w ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₂).1
  let τ : ℝ≥0 := Real.toNNReal ρ⁻¹
  have hτ_coe : (τ : ℝ) = ρ⁻¹ := Real.coe_toNNReal ρ⁻¹ (inv_nonneg.mpr hρ.le)
  have hτ_pos : 0 < τ := NNReal.coe_pos.mp (hτ_coe ▸ inv_pos.mpr hρ)
  have hzt : θ₂ zNext ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hθ₂ hconv₂ hlsc₂ hτ_pos (xNext + u)
  refine ⟨hθ₂_nb zNext, hzt, fun z' _ ↦ ?_⟩
  change zSubproblemObj θ₂ (.id ℝ H) (-.id ℝ H) 0 ρ xNext (ρ • u) zNext ≤
    zSubproblemObj θ₂ (.id ℝ H) (-.id ℝ H) 0 ρ xNext (ρ • u) z'
  simp only [zSubproblemObj_apply, ContinuousLinearMap.id_apply, neg_apply, sub_zero]
  rw [scaledPenalty_eq, scaledPenalty_eq]
  rcases eq_or_ne (θ₂ z') ⊤ with hz't | hz't
  · rw [hz't, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  have hp := TauCeti.moreauEnvelope_le_toReal_add_div hθ₂ hconv₂ hlsc₂ hτ_pos (xNext + u) hz't
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hθ₂ hconv₂ hlsc₂ hτ_pos (xNext + u)] at hp
  change (θ₂ zNext).toReal + ‖(xNext + u) - zNext‖ ^ 2 / (2 * (τ : ℝ)) ≤
      (θ₂ z').toReal + ‖(xNext + u) - z'‖ ^ 2 / (2 * (τ : ℝ)) at hp
  have hdiv : ∀ w : H, ‖(xNext + u) - w‖ ^ 2 / (2 * (τ : ℝ)) = ρ / 2 * ‖xNext + -w + u‖ ^ 2 :=
    fun w ↦ by rw [hτ_coe, show (xNext + u) - w = xNext + -w + u by abel]; field_simp [hρ.ne']
  rw [hdiv zNext, hdiv z'] at hp
  rw [← EReal.coe_toReal hzt (hθ₂_nb zNext), ← EReal.coe_toReal hz't (hθ₂_nb z'),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- One full scaled-dual consensus ADMM iteration `(z, u) ↦ (xNext, zNext, uNext)` on
`EuclideanSpace ℝ n` for `θ₁(x) = (1 / 2) * ⟪x, P x⟫ + ⟪q, x⟫` and general `θ₂`. -/
def consensusScaledADMMStep {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (q : EuclideanSpace ℝ n) (θ₂ : EuclideanSpace ℝ n → EReal) (ρ : ℝ)
    (z u : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ n :=
  let xNext := euclideanQuadXUpdate P q (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ) 0 ρ z u
  let zNext := consensusProxZUpdate θ₂ ρ xNext u
  (xNext, zNext, u + xNext - zNext)

/-- Definitional unfolding of `Optimization.ADMM.consensusScaledADMMStep`. -/
theorem consensusScaledADMMStep_def {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (q : EuclideanSpace ℝ n) (θ₂ : EuclideanSpace ℝ n → EReal) (ρ : ℝ)
    (z u : EuclideanSpace ℝ n) :
    consensusScaledADMMStep P q θ₂ ρ z u =
      let xNext := euclideanQuadXUpdate P q (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ) 0 ρ z u
      let zNext := consensusProxZUpdate θ₂ ρ xNext u
      (xNext, zNext, u + xNext - zNext) := rfl

/-- **Soundness of `consensusScaledADMMStep` as a valid `ρ`-ADMM step**: for symmetric positive
semidefinite `P`, proper lower semicontinuous `θ₂` with convex real epigraph, and `0 < ρ`,
`consensusScaledADMMStep` produces a valid `IsADMMStep` with unscaled multipliers `ρ • u` and
`ρ • uNext`. -/
theorem isADMMStep_consensusScaledADMMStep {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hPsd : P.PosSemidef) (q : EuclideanSpace ℝ n)
    {θ₂ : EuclideanSpace ℝ n → EReal} (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₂ : Convex ℝ {p : EuclideanSpace ℝ n × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    (hlsc₂ : LowerSemicontinuous θ₂) {ρ : ℝ} (hρ : 0 < ρ)
    (z u : EuclideanSpace ℝ n) :
    let step := consensusScaledADMMStep P q θ₂ ρ z u
    IsADMMStep
      (fun x' : EuclideanSpace ℝ n ↦ ((1 / 2 * ⟪x', P.toEuclideanLin x'⟫ + ⟪q, x'⟫ : ℝ) : EReal))
      θ₂ (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) 0 ρ
      z (ρ • u) step.1 step.2.1 (ρ • step.2.2) := by
  intro step
  have hM : (P + ρ • ((1 : Matrix n n ℝ).transpose * 1)).PosDef :=
    posDef_add_smul_transpose_mul_of_ker hPsd (fun v hv ↦ by simpa using hv) hρ
  have hxmin_real := isMinOn_euclideanQuadXSubproblem hPsd.1.isSymm q (1 : Matrix n n ℝ)
    (-1 : Matrix n n ℝ) 0 ρ hM z u
  have hz_all := isMinOn_consensusProxZSubproblem hθ₂ hconv₂ hlsc₂ hρ step.1 u
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x' _ ↦ ?_, hz_all.1, hz_all.2.1,
    hz_all.2.2, ?_⟩
  · change xSubproblemObj _ (.id ℝ _) (-.id ℝ _) 0 ρ z (ρ • u) step.1 ≤
      xSubproblemObj _ (.id ℝ _) (-.id ℝ _) 0 ρ z (ρ • u) x'
    simp only [xSubproblemObj_apply, ContinuousLinearMap.id_apply, neg_apply, sub_zero]
    rw [scaledPenalty_eq, scaledPenalty_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hm : 1 / 2 * ⟪step.1, P.toEuclideanLin step.1⟫ + ⟪q, step.1⟫ +
          ρ / 2 * ‖(1 : Matrix n n ℝ).toEuclideanLin step.1 +
            (-1 : Matrix n n ℝ).toEuclideanLin z - 0 + u‖ ^ 2 ≤
        1 / 2 * ⟪x', P.toEuclideanLin x'⟫ + ⟪q, x'⟫ +
          ρ / 2 * ‖(1 : Matrix n n ℝ).toEuclideanLin x' +
            (-1 : Matrix n n ℝ).toEuclideanLin z - 0 + u‖ ^ 2 := hxmin_real (mem_univ x')
    have hone : ∀ w : EuclideanSpace ℝ n, (1 : Matrix n n ℝ).toEuclideanLin w = w := fun w ↦ by
      simp [Matrix.toEuclideanLin]
    rw [hone step.1, hone x', show (-1 : Matrix n n ℝ).toEuclideanLin z = -z by
      rw [map_neg, LinearMap.neg_apply, hone], sub_zero, sub_zero] at hm
    linarith
  · dsimp only [step, consensusScaledADMMStep]
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero]; module

end EuclideanADMM

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]

omit [CompleteSpace H] [Nontrivial H] in
private lemma convex_epigraph_shifted_half_norm_sq (v : H) :
    Convex ℝ {p : H × ℝ | ((‖p.1 - v‖ ^ 2 / 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  intro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    EReal.coe_le_coe_iff] at h₁ h₂ ⊢
  have hconv0 := TauCeti.convex_epigraph_half_norm_sq (x := (x₁ - v, r₁)) (y := (x₂ - v, r₂))
    (by simpa [mem_ofPred_eq] using h₁) (by simpa [mem_ofPred_eq] using h₂) ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, EReal.coe_le_coe_iff]
    at hconv0
  rwa [show a • x₁ + b • x₂ - v = a • (x₁ - v) + b • (x₂ - v) by
    calc a • x₁ + b • x₂ - v = a • x₁ + b • x₂ - (a + b) • v := by rw [hab, one_smul]
      _ = a • (x₁ - v) + b • (x₂ - v) := by module]

/-- **Nontrivial positive witness**: on any nontrivial real Hilbert space `H` and for any `0 < ρ`,
there exist proper convex functionals `θ₁, θ₂ : H → EReal` and a triple `(xStar, zStar, lamStar)`
with `xStar ≠ 0`, `zStar ≠ 0`, and `lamStar ≠ 0` that is simultaneously a KKT point, a Lagrangian
saddle point, and a fixed point of `IsADMMStep`. -/
theorem exists_nontrivial_kkt_and_admm_fixedPoint {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (θ₁ θ₂ : H → EReal) (xStar zStar lamStar : H),
      TauCeti.IsProper θ₁ ∧ TauCeti.IsProper θ₂ ∧
      xStar ≠ 0 ∧ zStar ≠ 0 ∧ lamStar ≠ 0 ∧
      IsKKT θ₁ θ₂ (.id ℝ H) (-.id ℝ H) 0 xStar zStar lamStar ∧
      IsSaddlePoint θ₁ θ₂ (.id ℝ H) (-.id ℝ H) 0 xStar zStar lamStar ∧
      IsADMMStep θ₁ θ₂ (.id ℝ H) (-.id ℝ H) 0 ρ zStar lamStar xStar zStar lamStar := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let θ₁ : H → EReal := fun x ↦ ((‖x - v‖ ^ 2 / 2 : ℝ) : EReal)
  let θ₂ : H → EReal := fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
  have hθ₁ : TauCeti.IsProper θ₁ := TauCeti.isProper_iff.mpr
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hθ₂ : TauCeti.IsProper θ₂ := TauCeti.isProper_half_norm_sq
  let w : H := (1 / 2 : ℝ) • v
  have hw_ne : w ≠ 0 := smul_ne_zero (by norm_num) hv
  have hkkt : IsKKT θ₁ θ₂ (.id ℝ H) (-.id ℝ H) 0 w w w := by
    refine ⟨by simp, (TauCeti.mem_subdifferential_iff (innerₗ H)).mpr
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x ↦ ?_⟩,
      (TauCeti.mem_subdifferential_iff (innerₗ H)).mpr
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩⟩
    · simp only [θ₁, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        innerₗ_apply_apply, inner_neg_right, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hdiff : ‖x - v‖ ^ 2 / 2 - (‖w - v‖ ^ 2 / 2 - ⟪x - w, w⟫) = ‖x - w‖ ^ 2 / 2 := by
        rw [show w - v = -w by dsimp only [w]; module, norm_neg,
          show x - v = (x - w) - w by dsimp only [w]; module, norm_sub_sq_real (x - w) w]; ring
      linarith [show 0 ≤ ‖x - w‖ ^ 2 / 2 by positivity]
    · simp only [θ₂, map_neg, ContinuousLinearMap.adjoint_id, neg_apply,
        ContinuousLinearMap.id_apply, neg_neg, innerₗ_apply_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hdiff : ‖z‖ ^ 2 / 2 - (‖w‖ ^ 2 / 2 + ⟪z - w, w⟫) = ‖z - w‖ ^ 2 / 2 := by
        rw [show z = (z - w) + w by abel, norm_add_sq_real (z - w) w, add_sub_cancel_right]; ring
      linarith [show 0 ≤ ‖z - w‖ ^ 2 / 2 by positivity]
  exact ⟨θ₁, θ₂, w, w, w, hθ₁, hθ₂, hw_ne, hw_ne, hw_ne, hkkt,
    (isKKT_iff_isSaddlePoint hθ₁ hθ₂).mp hkkt,
    (isADMMStep_self_iff_isKKT hθ₁ hθ₂ (convex_epigraph_shifted_half_norm_sq v)
      TauCeti.convex_epigraph_half_norm_sq hρ).mpr hkkt⟩

/-- **Feasible non-KKT / non-fixed-point witness**: on any nontrivial real Hilbert space `H` and
for any `0 < ρ`, there exist proper convex functionals `θ₁, θ₂ : H → EReal` such that `(0, 0, 0)`
is primal feasible with finite objective values, yet satisfies neither `IsKKT` nor fixed-point
`IsADMMStep`. -/
theorem exists_feasible_not_isKKT_and_not_admm_fixedPoint {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (θ₁ θ₂ : H → EReal),
      TauCeti.IsProper θ₁ ∧ TauCeti.IsProper θ₂ ∧
      primalResidual (.id ℝ H) (-.id ℝ H) 0 (0 : H) (0 : H) = 0 ∧
      θ₁ 0 ≠ ⊤ ∧ θ₂ 0 ≠ ⊤ ∧
      ¬ IsKKT θ₁ θ₂ (.id ℝ H) (-.id ℝ H) 0 0 0 0 ∧
      ¬ IsADMMStep θ₁ θ₂ (.id ℝ H) (-.id ℝ H) 0 ρ 0 0 0 0 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let θ₁ : H → EReal := fun x ↦ ((‖x - v‖ ^ 2 / 2 : ℝ) : EReal)
  let θ₂ : H → EReal := fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)
  have hθ₁ : TauCeti.IsProper θ₁ := TauCeti.isProper_iff.mpr
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hθ₂ : TauCeti.IsProper θ₂ := TauCeti.isProper_half_norm_sq
  have hnot_kkt : ¬ IsKKT θ₁ θ₂ (.id ℝ H) (-.id ℝ H) 0 0 0 0 := fun hkkt ↦ by
    have hv_le := ((TauCeti.mem_subdifferential_iff (innerₗ H)).mp hkkt.2.1).2.2 v
    change ((‖(0 : H) - v‖ ^ 2 / 2 : ℝ) : EReal) +
        ((⟪v - 0, -((ContinuousLinearMap.id ℝ H).adjoint 0)⟫ : ℝ) : EReal) ≤
      ((‖v - v‖ ^ 2 / 2 : ℝ) : EReal) at hv_le
    rw [map_zero, neg_zero, inner_zero_right, ← EReal.coe_add, EReal.coe_le_coe_iff,
      zero_sub, norm_neg, sub_self, norm_zero] at hv_le
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    linarith [show 0 < ‖v‖ ^ 2 / 2 by positivity]
  exact ⟨θ₁, θ₂, hθ₁, hθ₂, by simp, EReal.coe_ne_top _, EReal.coe_ne_top _, hnot_kkt, fun hfp ↦
    hnot_kkt ((isADMMStep_self_iff_isKKT hθ₁ hθ₂ (convex_epigraph_shifted_half_norm_sq v)
      TauCeti.convex_epigraph_half_norm_sq hρ).mp hfp)⟩

end Witnesses

end Optimization.ADMM

end
