/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Completed-Square Proximal Subproblems, KKT Optimality, and Adaptive Penalty Schedules

This module develops the primal-dual variational foundations of two-block Gauss-Seidel linearized
alternating direction methods on real Hilbert spaces:

- two-block linear feasibility (`PaperLib.Optimization.IsTwoBlockFeasible`), constrained global
  optimality (`PaperLib.Optimization.IsTwoBlockOpt`), the quadratic augmented Lagrangian
  (`PaperLib.Optimization.twoBlockAugLag`), and Karush-Kuhn-Tucker triples
  (`PaperLib.Optimization.IsTwoBlockKKT`);
- KKT sufficiency for constrained global optimality and augmented Lagrangian saddle-point bounds,
  equivalence with the four-block auxiliary splitting formulation, and Hilbert completed-square
  identities reducing linearized subproblems to Moreau-Yosida resolvents;
- the Gauss-Seidel linearized primal-dual step (`PaperLib.Optimization.ladmapStepX`,
  `PaperLib.Optimization.ladmapStepY`, `PaperLib.Optimization.ladmapStepLam`,
  `PaperLib.Optimization.ladmapStep`), iterate subgradient optimality inclusions, and the monotone
  upper-bounded adaptive penalty schedule (`PaperLib.Optimization.ladmapPenaltyFactor`,
  `PaperLib.Optimization.ladmapNextBeta`, `PaperLib.Optimization.ladmapAdaptiveRun`).

## Main definitions

- `PaperLib.Optimization.IsTwoBlockFeasible`, `PaperLib.Optimization.IsTwoBlockOpt`,
  `PaperLib.Optimization.IsFourBlockAuxFeasible`, `PaperLib.Optimization.IsFourBlockAuxOpt`:
  two-block and decoupled four-block auxiliary splitting feasibility and optimality.
- `PaperLib.Optimization.twoBlockAugLag`, `PaperLib.Optimization.IsTwoBlockKKT`: quadratic
  two-block augmented Lagrangian and Karush-Kuhn-Tucker optimality triples.
- `PaperLib.Optimization.ladmapProxParam`, `PaperLib.Optimization.ladmapTildeLam`,
  `PaperLib.Optimization.ladmapHatLam`, `PaperLib.Optimization.ladmapStepX`,
  `PaperLib.Optimization.ladmapStepY`, `PaperLib.Optimization.ladmapStepLam`,
  `PaperLib.Optimization.ladmapStep`: Gauss-Seidel linearized ADMM update operators.
- `PaperLib.Optimization.ladmapDualProgress`, `PaperLib.Optimization.ladmapPenaltyFactor`,
  `PaperLib.Optimization.ladmapNextBeta`, `PaperLib.Optimization.ladmapAdaptiveRun`: adaptive
  penalty schedule and coupled state sequence.

## Main results

- `PaperLib.Optimization.isTwoBlockOpt_iff_isFourBlockAuxOpt`: equivalence of two-block and
  four-block auxiliary constrained optimization.
- `PaperLib.Optimization.augLag_completed_square`,
  `PaperLib.Optimization.linearized_prox_completed_square`,
  `PaperLib.Optimization.isMinOn_linearized_subproblem_iff`: completed-square identities and
  Moreau-Yosida resolvent characterization of linearized subproblems.
- `PaperLib.Optimization.IsTwoBlockKKT.isTwoBlockOpt`,
  `PaperLib.Optimization.IsTwoBlockKKT.le_twoBlockAugLag`: KKT sufficiency for constrained global
  optimality and augmented Lagrangian saddle-point inequality.
- `PaperLib.Optimization.ladmapStepX_subgrad_mem`, `PaperLib.Optimization.ladmapStepY_subgrad_mem`,
  `PaperLib.Optimization.ladmapStepY_subgrad_tilde_mem`,
  `PaperLib.Optimization.ladmapStepX_subgrad_stepLam_mem`,
  `PaperLib.Optimization.ladmapStepY_subgrad_stepLam_mem`: iterate subgradient inclusions.
- `PaperLib.Optimization.ladmapAdaptiveRun_beta_bounds`: adaptive penalty monotonicity and
  upper-bound invariants.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/CBO9780511804441.
- Z. Lin, R. Liu, and H. Li, *Linearized alternating direction method with parallel splitting and
  adaptive penalty for separable convex programs in machine learning*, Machine Learning **99**
  (2015), 287–325, doi:10.1007/s10994-014-5469-5.
-/

public section

noncomputable section

open Set
open scoped NNReal InnerProductSpace InnerProduct

namespace PaperLib.Optimization

/-! ### 1. Two-block feasibility, constrained optimality, and augmented Lagrangian -/

section FeasibilityAndOpt

variable {X₁ X₂ W : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Linear feasibility `A x + B y = c` for a two-block splitting problem. -/
def IsTwoBlockFeasible (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (x : X₁) (y : X₂) : Prop :=
  A x + B y = c

/-- Definitional expansion of `PaperLib.Optimization.IsTwoBlockFeasible`. -/
theorem isTwoBlockFeasible_def (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (x : X₁) (y : X₂) :
    IsTwoBlockFeasible A B c x y ↔ A x + B y = c := by
  rfl

/-- Simp characterization of `PaperLib.Optimization.IsTwoBlockFeasible`. -/
@[simp, grind =]
theorem isTwoBlockFeasible_iff {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {x : X₁} {y : X₂} :
    IsTwoBlockFeasible A B c x y ↔ A x + B y = c := by
  rfl

/-- Constrained global optimality of `(xStar, yStar)` for minimizing `f x + g y` subject to
`A x + B y = c`, requiring finite values at the minimizer. -/
def IsTwoBlockOpt (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (xStar : X₁) (yStar : X₂) : Prop :=
  IsTwoBlockFeasible A B c xStar yStar ∧ f xStar ≠ ⊤ ∧ g yStar ≠ ⊤ ∧
    ∀ x y, IsTwoBlockFeasible A B c x y → f xStar + g yStar ≤ f x + g y

/-- Definitional expansion of `PaperLib.Optimization.IsTwoBlockOpt`. -/
theorem isTwoBlockOpt_def (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (xStar : X₁) (yStar : X₂) :
    IsTwoBlockOpt f g A B c xStar yStar ↔
      IsTwoBlockFeasible A B c xStar yStar ∧ f xStar ≠ ⊤ ∧ g yStar ≠ ⊤ ∧
        ∀ x y, IsTwoBlockFeasible A B c x y → f xStar + g yStar ≤ f x + g y := by
  rfl

/-- Real-valued specialization of `PaperLib.Optimization.IsTwoBlockOpt`. -/
theorem isTwoBlockOpt_coe_iff {f : X₁ → ℝ} {g : X₂ → ℝ}
    {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {xStar : X₁} {yStar : X₂} :
    IsTwoBlockOpt (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A B c xStar yStar ↔
      A xStar + B yStar = c ∧ ∀ x y, A x + B y = c → f xStar + g yStar ≤ f x + g y := by
  rw [isTwoBlockOpt_def, isTwoBlockFeasible_iff]
  refine ⟨fun ⟨hfeas, _, _, hle⟩ ↦ ⟨hfeas, fun x y hxy ↦ ?_⟩,
    fun ⟨hfeas, hle⟩ ↦ ⟨hfeas, EReal.coe_ne_top _, EReal.coe_ne_top _, fun x y hxy ↦ ?_⟩⟩
  · have h := hle x y hxy
    rwa [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  · rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hle x y hxy

/-- Feasibility predicate `A u + B v = c ∧ x = u ∧ y = v` for the decoupled four-block auxiliary
reformulation of `A x + B y = c`. -/
def IsFourBlockAuxFeasible (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    (q : X₁ × X₂ × X₁ × X₂) : Prop :=
  A q.2.2.1 + B q.2.2.2 = c ∧ q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2

/-- Definitional expansion of `PaperLib.Optimization.IsFourBlockAuxFeasible`. -/
theorem isFourBlockAuxFeasible_def (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    (q : X₁ × X₂ × X₁ × X₂) :
    IsFourBlockAuxFeasible A B c q ↔
      A q.2.2.1 + B q.2.2.2 = c ∧ q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2 := by
  rfl

/-- Constrained global optimality for minimizing `f x + g y` over four-block auxiliary quadruples
`q = (x, y, u, v)` satisfying `IsFourBlockAuxFeasible A B c q`. -/
def IsFourBlockAuxOpt (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (qStar : X₁ × X₂ × X₁ × X₂) : Prop :=
  IsFourBlockAuxFeasible A B c qStar ∧ f qStar.1 ≠ ⊤ ∧ g qStar.2.1 ≠ ⊤ ∧
    ∀ q, IsFourBlockAuxFeasible A B c q → f qStar.1 + g qStar.2.1 ≤ f q.1 + g q.2.1

/-- Definitional expansion of `PaperLib.Optimization.IsFourBlockAuxOpt`. -/
theorem isFourBlockAuxOpt_def (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (qStar : X₁ × X₂ × X₁ × X₂) :
    IsFourBlockAuxOpt f g A B c qStar ↔
      IsFourBlockAuxFeasible A B c qStar ∧ f qStar.1 ≠ ⊤ ∧ g qStar.2.1 ≠ ⊤ ∧
        ∀ q, IsFourBlockAuxFeasible A B c q → f qStar.1 + g qStar.2.1 ≤ f q.1 + g q.2.1 := by
  rfl

/-- **Equivalence of two-block and four-block auxiliary constrained optimization**: `(xStar, yStar)`
is a two-block constrained global minimizer if and only if `(xStar, yStar, xStar, yStar)` is a
four-block auxiliary constrained global minimizer. -/
theorem isTwoBlockOpt_iff_isFourBlockAuxOpt {f : X₁ → EReal} {g : X₂ → EReal}
    {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {xStar : X₁} {yStar : X₂} :
    IsTwoBlockOpt f g A B c xStar yStar ↔
      IsFourBlockAuxOpt f g A B c (xStar, yStar, xStar, yStar) := by
  rw [isTwoBlockOpt_def, isFourBlockAuxOpt_def, isTwoBlockFeasible_iff, isFourBlockAuxFeasible_def]
  refine ⟨fun ⟨hfeas, hfx, hgy, hmin⟩ ↦ ⟨⟨hfeas, rfl, rfl⟩, hfx, hgy, ?_⟩,
    fun ⟨⟨hfeas, _, _⟩, hfx, hgy, hmin⟩ ↦ ⟨hfeas, hfx, hgy, fun x y hxy ↦ ?_⟩⟩
  · rintro ⟨x, y, u, v⟩ ⟨huv, hx, hy⟩
    dsimp only at huv hx hy ⊢
    rw [hx, hy]
    exact hmin u v huv
  · exact hmin (x, y, x, y) ⟨hxy, rfl, rfl⟩

end FeasibilityAndOpt

section AugmentedLagrangianAndSquares

/-- The quadratic two-block augmented Lagrangian
`f x + g y + ⟪lam, A x + B y - c⟫_ℝ + (β / 2) * ‖A x + B y - c‖ ^ 2`. -/
def twoBlockAugLag {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f : X₁ → ℝ) (g : X₂ → ℝ)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ) (x : X₁) (y : X₂) (lam : W) : ℝ :=
  f x + g y + ⟪lam, A x + B y - c⟫_ℝ + (β / 2) * ‖A x + B y - c‖ ^ 2

/-- Definitional expansion of `PaperLib.Optimization.twoBlockAugLag`. -/
theorem twoBlockAugLag_def {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f : X₁ → ℝ) (g : X₂ → ℝ)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ) (x : X₁) (y : X₂) (lam : W) :
    twoBlockAugLag f g A B c β x y lam =
      f x + g y + ⟪lam, A x + B y - c⟫_ℝ + (β / 2) * ‖A x + B y - c‖ ^ 2 := by
  rfl

/-- Along the feasible affine subspace `A x + B y = c`, `twoBlockAugLag` reduces to `f x + g y` for
every multiplier `lam` and penalty `β`. -/
@[simp]
theorem twoBlockAugLag_of_feasible {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : X₁ → ℝ} {g : X₂ → ℝ}
    {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {x : X₁} {y : X₂}
    (hxy : A x + B y = c) (β : ℝ) (lam : W) :
    twoBlockAugLag f g A B c β x y lam = f x + g y := by
  simp [twoBlockAugLag_def, hxy]

/-- **Completed-square identity for the augmented Lagrangian penalty**: for `β ≠ 0` and any residual
`r : W` and multiplier `lam : W`,
`⟪lam, r⟫_ℝ + (β / 2) * ‖r‖ ^ 2 = (β / 2) * ‖r + β⁻¹ • lam‖ ^ 2 - (1 / (2 * β)) * ‖lam‖ ^ 2`. -/
theorem augLag_completed_square {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {β : ℝ} (hβ : β ≠ 0) (r lam : W) :
    ⟪lam, r⟫_ℝ + (β / 2) * ‖r‖ ^ 2 =
      (β / 2) * ‖r + β⁻¹ • lam‖ ^ 2 - (1 / (2 * β)) * ‖lam‖ ^ 2 := by
  have hsq : ‖r + β⁻¹ • lam‖ ^ 2 =
      ‖r‖ ^ 2 + 2 * β⁻¹ * ⟪lam, r⟫_ℝ + (β⁻¹) ^ 2 * ‖lam‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm r lam,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hsq]
  field_simp [hβ]
  ring

/-- **Completed-square identity for linearized proximal subproblems**: for `β ≠ 0`, `η ≠ 0`, and
any `x xk grad : X`,
`⟪grad, x - xk⟫_ℝ + (β * η / 2) * ‖x - xk‖ ^ 2 =
(β * η / 2) * ‖x - (xk - (β * η)⁻¹ • grad)‖ ^ 2 - (1 / (2 * β * η)) * ‖grad‖ ^ 2`. -/
theorem linearized_prox_completed_square {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β η : ℝ} (hβ : β ≠ 0) (hη : η ≠ 0) (x xk grad : X) :
    ⟪grad, x - xk⟫_ℝ + (β * η / 2) * ‖x - xk‖ ^ 2 =
      (β * η / 2) * ‖x - (xk - (β * η)⁻¹ • grad)‖ ^ 2 - (1 / (2 * β * η)) * ‖grad‖ ^ 2 := by
  have hprod : β * η ≠ 0 := mul_ne_zero hβ hη
  have hshift : x - (xk - (β * η)⁻¹ • grad) = (x - xk) + (β * η)⁻¹ • grad := by abel
  rw [hshift, augLag_completed_square hprod (x - xk) grad]
  ring

/-- Proximal step parameter `Real.toNNReal (β * η)⁻¹` associated with penalty `β` and proximal
weight `η`. -/
def ladmapProxParam (β η : ℝ) : ℝ≥0 :=
  Real.toNNReal (β * η)⁻¹

/-- Definitional expansion of `PaperLib.Optimization.ladmapProxParam`. -/
theorem ladmapProxParam_def (β η : ℝ) :
    ladmapProxParam β η = Real.toNNReal (β * η)⁻¹ := by
  rfl

/-- Coercion of `ladmapProxParam β η` to `ℝ` for `0 ≤ β` and `0 ≤ η`. -/
@[simp]
theorem coe_ladmapProxParam {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η) :
    ((ladmapProxParam β η : ℝ≥0) : ℝ) = (β * η)⁻¹ :=
  Real.coe_toNNReal _ (inv_nonneg.mpr (mul_nonneg hβ hη))

/-- Positivity of `ladmapProxParam β η` for `0 < β` and `0 < η`. -/
theorem ladmapProxParam_pos {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    0 < ladmapProxParam β η :=
  Real.toNNReal_pos.mpr (inv_pos.mpr (mul_pos hβ hη))

/-- **Equivalence of the linearized subproblem and the Moreau-Yosida resolvent**: for any potential
`φ : X → EReal` avoiding `⊥`, `0 < β`, and `0 < η`, `p` globally minimizes
`x ↦ φ x + ((⟪grad, x - xk⟫_ℝ + (β * η / 2) * ‖x - xk‖ ^ 2 : ℝ) : EReal)` if and only if `p`
belongs to `TauCeti.moreauYosidaResolvent φ (ladmapProxParam β η) (xk - (β * η)⁻¹ • grad)`. -/
theorem isMinOn_linearized_subproblem_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {φ : X → EReal} (hbot : ∀ x, φ x ≠ ⊥) {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (xk grad p : X) :
    IsMinOn (fun x ↦ φ x + ((⟪grad, x - xk⟫_ℝ + (β * η / 2) * ‖x - xk‖ ^ 2 : ℝ) : EReal))
        Set.univ p ↔
      p ∈ TauCeti.moreauYosidaResolvent φ (ladmapProxParam β η) (xk - (β * η)⁻¹ • grad) := by
  have hτ := ladmapProxParam_pos hβ hη
  have hcoe := coe_ladmapProxParam hβ.le hη.le
  set center := xk - (β * η)⁻¹ • grad
  set C : ℝ := (1 / (2 * β * η)) * ‖grad‖ ^ 2
  have hterm (x : X) :
      ⟪grad, x - xk⟫_ℝ + (β * η / 2) * ‖x - xk‖ ^ 2 =
        ‖center - x‖ ^ 2 / (2 * (ladmapProxParam β η : ℝ)) - C := by
    rw [linearized_prox_completed_square hβ.ne' hη.ne' x xk grad, hcoe, norm_sub_rev center x]
    dsimp only [center, C]
    have hβ0 : β ≠ 0 := hβ.ne'
    have hη0 : η ≠ 0 := hη.ne'
    field_simp [hβ0, hη0]
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm]
    have hx := h x
    rw [hterm p, hterm x] at hx
    rcases eq_or_ne (φ x) ⊤ with hxt | hxt
    · rw [hxt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    have hpt : φ p ≠ ⊤ := fun hpt ↦ by
      rw [hpt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hx
      exact EReal.add_ne_top hxt (EReal.coe_ne_top _) hx
    rw [← EReal.coe_toReal hpt (hbot p), ← EReal.coe_toReal hxt (hbot x),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
    rw [← EReal.coe_toReal hpt (hbot p), ← EReal.coe_toReal hxt (hbot x),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · have hx := h x
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm] at hx
    rw [hterm p, hterm x]
    rcases eq_or_ne (φ x) ⊤ with hxt | hxt
    · rw [hxt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    have hpt : φ p ≠ ⊤ := fun hpt ↦ by
      rw [hpt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hx
      exact EReal.add_ne_top hxt (EReal.coe_ne_top _) hx
    rw [← EReal.coe_toReal hpt (hbot p), ← EReal.coe_toReal hxt (hbot x),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
    rw [← EReal.coe_toReal hpt (hbot p), ← EReal.coe_toReal hxt (hbot x),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

end AugmentedLagrangianAndSquares

/-! ### 2. Karush-Kuhn-Tucker triples and saddle optimality -/

section KKTTriples

variable {X₁ X₂ W : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Karush-Kuhn-Tucker optimality predicate for `wStar = (xStar, yStar, lamStar)`: primal
feasibility `A xStar + B yStar = c` together with `-A† lamStar ∈ ∂f(xStar)` and
`-B† lamStar ∈ ∂g(yStar)`. -/
def IsTwoBlockKKT (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (wStar : X₁ × X₂ × W) : Prop :=
  A wStar.1 + B wStar.2.1 = c ∧
    -(A.adjoint wStar.2.2) ∈ TauCeti.subdifferential (innerₗ X₁) f wStar.1 ∧
    -(B.adjoint wStar.2.2) ∈ TauCeti.subdifferential (innerₗ X₂) g wStar.2.1

/-- Definitional expansion of `PaperLib.Optimization.IsTwoBlockKKT`. -/
theorem isTwoBlockKKT_def (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (wStar : X₁ × X₂ × W) :
    IsTwoBlockKKT f g A B c wStar ↔
      A wStar.1 + B wStar.2.1 = c ∧
        -(A.adjoint wStar.2.2) ∈ TauCeti.subdifferential (innerₗ X₁) f wStar.1 ∧
        -(B.adjoint wStar.2.2) ∈ TauCeti.subdifferential (innerₗ X₂) g wStar.2.1 := by
  rfl

/-- Real-valued characterization of `PaperLib.Optimization.IsTwoBlockKKT`. -/
theorem isTwoBlockKKT_coe_iff {f : X₁ → ℝ} {g : X₂ → ℝ}
    {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {wStar : X₁ × X₂ × W} :
    IsTwoBlockKKT (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A B c wStar ↔
      A wStar.1 + B wStar.2.1 = c ∧
        (∀ x, f wStar.1 + ⟪x - wStar.1, -(A.adjoint wStar.2.2)⟫_ℝ ≤ f x) ∧
        (∀ y, g wStar.2.1 + ⟪y - wStar.2.1, -(B.adjoint wStar.2.2)⟫_ℝ ≤ g y) := by
  simp only [isTwoBlockKKT_def, TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply]

/-- Primal feasibility projection from `PaperLib.Optimization.IsTwoBlockKKT`. -/
theorem IsTwoBlockKKT.feasible {f : X₁ → EReal} {g : X₂ → EReal}
    {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {wStar : X₁ × X₂ × W}
    (hw : IsTwoBlockKKT f g A B c wStar) : A wStar.1 + B wStar.2.1 = c :=
  hw.1

/-- First-block subgradient inclusion from `PaperLib.Optimization.IsTwoBlockKKT`. -/
theorem IsTwoBlockKKT.subgrad_x {f : X₁ → EReal} {g : X₂ → EReal}
    {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {wStar : X₁ × X₂ × W}
    (hw : IsTwoBlockKKT f g A B c wStar) :
    -(A.adjoint wStar.2.2) ∈ TauCeti.subdifferential (innerₗ X₁) f wStar.1 :=
  hw.2.1

/-- Second-block subgradient inclusion from `PaperLib.Optimization.IsTwoBlockKKT`. -/
theorem IsTwoBlockKKT.subgrad_y {f : X₁ → EReal} {g : X₂ → EReal}
    {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {wStar : X₁ × X₂ × W}
    (hw : IsTwoBlockKKT f g A B c wStar) :
    -(B.adjoint wStar.2.2) ∈ TauCeti.subdifferential (innerₗ X₂) g wStar.2.1 :=
  hw.2.2

/-- **KKT sufficiency for constrained global optimality**: every KKT triple `wStar` of potentials
`f, g` avoiding `⊥` yields a constrained global minimizer `(wStar.1, wStar.2.1)` of `f x + g y`
subject to `A x + B y = c`. -/
theorem IsTwoBlockKKT.isTwoBlockOpt {f : X₁ → EReal} {g : X₂ → EReal}
    {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {wStar : X₁ × X₂ × W}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥)
    (hw : IsTwoBlockKKT f g A B c wStar) :
    IsTwoBlockOpt f g A B c wStar.1 wStar.2.1 := by
  have hfx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ X₁) hw.subgrad_x
  have hgy_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ X₂) hw.subgrad_y
  refine ⟨hw.feasible, hfx_top, hgy_top, fun x y hxy ↦ ?_⟩
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · rw [hxt, EReal.top_add_of_ne_bot (hg_bot y)]; exact le_top
  rcases eq_or_ne (g y) ⊤ with hyt | hyt
  · rw [hyt, EReal.add_top_of_ne_bot (hf_bot x)]; exact le_top
  have hx_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X₁) hw.subgrad_x hxt
  have hy_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X₂) hw.subgrad_y hyt
  rw [innerₗ_apply_apply, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right] at hx_ineq hy_ineq
  have hlin : ⟪A (x - wStar.1), wStar.2.2⟫_ℝ + ⟪B (y - wStar.2.1), wStar.2.2⟫_ℝ = 0 := by
    rw [← inner_add_left, map_sub, map_sub,
      show A x - A wStar.1 + (B y - B wStar.2.1) = (A x + B y) - (A wStar.1 + B wStar.2.1) by abel,
      hxy, hw.feasible, sub_self, inner_zero_left]
  rw [← EReal.coe_toReal hfx_top (hf_bot wStar.1), ← EReal.coe_toReal hgy_top (hg_bot wStar.2.1),
    ← EReal.coe_toReal hxt (hf_bot x), ← EReal.coe_toReal hyt (hg_bot y),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Augmented Lagrangian saddle inequality**: at any KKT triple `wStar` of real-valued potentials
`f, g` and any `0 ≤ β`, `twoBlockAugLag` satisfies the global saddle-point bound
`twoBlockAugLag f g A B c β wStar.1 wStar.2.1 lam ≤
twoBlockAugLag f g A B c β x y wStar.2.2`. -/
theorem IsTwoBlockKKT.le_twoBlockAugLag {f : X₁ → ℝ} {g : X₂ → ℝ}
    {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {wStar : X₁ × X₂ × W}
    (hw : IsTwoBlockKKT (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A B c wStar)
    {β : ℝ} (hβ : 0 ≤ β) (x : X₁) (y : X₂) (lam : W) :
    twoBlockAugLag f g A B c β wStar.1 wStar.2.1 lam ≤
      twoBlockAugLag f g A B c β x y wStar.2.2 := by
  obtain ⟨hfeas, hx_sub, hy_sub⟩ := isTwoBlockKKT_coe_iff.mp hw
  rw [twoBlockAugLag_of_feasible hfeas, twoBlockAugLag_def]
  have hx := hx_sub x
  have hy := hy_sub y
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at hx hy
  have hpair : ⟪wStar.2.2, A x + B y - c⟫_ℝ =
      ⟪A (x - wStar.1), wStar.2.2⟫_ℝ + ⟪B (y - wStar.2.1), wStar.2.2⟫_ℝ := by
    rw [← inner_add_left, real_inner_comm, map_sub, map_sub, ← hfeas]
    congr 1; abel
  have hpen : 0 ≤ (β / 2) * ‖A x + B y - c‖ ^ 2 := by positivity
  linarith

end KKTTriples

/-! ### 3. Gauss-Seidel linearized ADMM update operators and subgradient inclusions -/

section MultiplierUpdates

variable {X₁ X₂ W : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Auxiliary pre-update multiplier `lam + β • (A x + B y - c)` entering the linearized `x`-step. -/
def ladmapTildeLam (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ)
    (x : X₁) (y : X₂) (lam : W) : W :=
  lam + β • (A x + B y - c)

/-- Definitional expansion of `PaperLib.Optimization.ladmapTildeLam`. -/
theorem ladmapTildeLam_def (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ)
    (x : X₁) (y : X₂) (lam : W) :
    ladmapTildeLam A B c β x y lam = lam + β • (A x + B y - c) := by
  rfl

/-- Gauss-Seidel intermediate multiplier `lam + β • (A xNext + B y - c)` entering the linearized
`y`-step after `xNext` has been computed. -/
def ladmapHatLam (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ)
    (xNext : X₁) (y : X₂) (lam : W) : W :=
  lam + β • (A xNext + B y - c)

/-- Definitional expansion of `PaperLib.Optimization.ladmapHatLam`. -/
theorem ladmapHatLam_def (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ)
    (xNext : X₁) (y : X₂) (lam : W) :
    ladmapHatLam A B c β xNext y lam = lam + β • (A xNext + B y - c) := by
  rfl

/-- Algebraic relation `ladmapHatLam = ladmapTildeLam + β • A (xNext - x)`. -/
theorem ladmapHatLam_eq_tildeLam_add (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ)
    (x xNext : X₁) (y : X₂) (lam : W) :
    ladmapHatLam A B c β xNext y lam = ladmapTildeLam A B c β x y lam + β • A (xNext - x) := by
  rw [ladmapHatLam_def, ladmapTildeLam_def, map_sub, smul_sub]
  module

/-- Dual multiplier update `lam + β • (A xNext + B yNext - c)`. -/
def ladmapStepLam (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ)
    (xNext : X₁) (yNext : X₂) (lam : W) : W :=
  lam + β • (A xNext + B yNext - c)

/-- Definitional expansion of `PaperLib.Optimization.ladmapStepLam`. -/
theorem ladmapStepLam_def (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ)
    (xNext : X₁) (yNext : X₂) (lam : W) :
    ladmapStepLam A B c β xNext yNext lam = lam + β • (A xNext + B yNext - c) := by
  rfl

/-- Difference formula `ladmapStepLam - lam = β • (A xNext + B yNext - c)`. -/
@[simp]
theorem ladmapStepLam_sub_self (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ)
    (xNext : X₁) (yNext : X₂) (lam : W) :
    ladmapStepLam A B c β xNext yNext lam - lam = β • (A xNext + B yNext - c) := by
  rw [ladmapStepLam_def, add_sub_cancel_left]

/-- Relation `ladmapHatLam = ladmapStepLam - β • B (yNext - y)`. -/
theorem ladmapHatLam_eq_stepLam_sub (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ)
    (xNext : X₁) (y yNext : X₂) (lam : W) :
    ladmapHatLam A B c β xNext y lam =
      ladmapStepLam A B c β xNext yNext lam - β • B (yNext - y) := by
  rw [ladmapHatLam_def, ladmapStepLam_def, map_sub, smul_sub]
  module

/-- Relation `ladmapTildeLam = ladmapStepLam - β • A (xNext - x) - β • B (yNext - y)`. -/
theorem ladmapTildeLam_eq_stepLam_sub (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (β : ℝ)
    (x xNext : X₁) (y yNext : X₂) (lam : W) :
    ladmapTildeLam A B c β x y lam =
      ladmapStepLam A B c β xNext yNext lam - β • A (xNext - x) - β • B (yNext - y) := by
  rw [ladmapTildeLam_def, ladmapStepLam_def, map_sub, map_sub, smul_sub, smul_sub]
  module

end MultiplierUpdates

section PrimalUpdatesAndSubgradients

/-- Linearized first-block primal update
`prox_{(β ηA)⁻¹ f}(x - (β ηA)⁻¹ • A†(ladmapTildeLam A B c β x y lam))`. -/
def ladmapStepX {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (f : X₁ → EReal) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    (ηA β : ℝ) (x : X₁) (y : X₂) (lam : W) : X₁ :=
  TauCeti.proximalMap f (ladmapProxParam β ηA)
    (x - (β * ηA)⁻¹ • A.adjoint (ladmapTildeLam A B c β x y lam))

/-- Definitional expansion of `PaperLib.Optimization.ladmapStepX`. -/
theorem ladmapStepX_def {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (f : X₁ → EReal) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    (ηA β : ℝ) (x : X₁) (y : X₂) (lam : W) :
    ladmapStepX f A B c ηA β x y lam =
      TauCeti.proximalMap f (ladmapProxParam β ηA)
        (x - (β * ηA)⁻¹ • A.adjoint (ladmapTildeLam A B c β x y lam)) := by
  rfl

/-- Gauss-Seidel linearized second-block primal update
`prox_{(β ηB)⁻¹ g}(y - (β ηB)⁻¹ • B†(ladmapHatLam A B c β xNext y lam))`. -/
def ladmapStepY {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (g : X₂ → EReal) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    (ηB β : ℝ) (xNext : X₁) (y : X₂) (lam : W) : X₂ :=
  TauCeti.proximalMap g (ladmapProxParam β ηB)
    (y - (β * ηB)⁻¹ • B.adjoint (ladmapHatLam A B c β xNext y lam))

/-- Definitional expansion of `PaperLib.Optimization.ladmapStepY`. -/
theorem ladmapStepY_def {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (g : X₂ → EReal) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    (ηB β : ℝ) (xNext : X₁) (y : X₂) (lam : W) :
    ladmapStepY g A B c ηB β xNext y lam =
      TauCeti.proximalMap g (ladmapProxParam β ηB)
        (y - (β * ηB)⁻¹ • B.adjoint (ladmapHatLam A B c β xNext y lam)) := by
  rfl

/-- Combined Gauss-Seidel linearized ADMM primal-dual transition `w ↦ (xNext, yNext, lamNext)` at
penalty `β`. -/
def ladmapStep {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (f : X₁ → EReal) (g : X₂ → EReal) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    (ηA ηB β : ℝ) (w : X₁ × X₂ × W) : X₁ × X₂ × W :=
  let xNext := ladmapStepX f A B c ηA β w.1 w.2.1 w.2.2
  let yNext := ladmapStepY g A B c ηB β xNext w.2.1 w.2.2
  (xNext, yNext, ladmapStepLam A B c β xNext yNext w.2.2)

/-- Definitional expansion of `PaperLib.Optimization.ladmapStep`. -/
theorem ladmapStep_def {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB β : ℝ) (w : X₁ × X₂ × W) :
    ladmapStep f g A B c ηA ηB β w =
      let xNext := ladmapStepX f A B c ηA β w.1 w.2.1 w.2.2
      let yNext := ladmapStepY g A B c ηB β xNext w.2.1 w.2.2
      (xNext, yNext, ladmapStepLam A B c β xNext yNext w.2.2) := by
  rfl

/-- First-component projection of `PaperLib.Optimization.ladmapStep`. -/
@[simp]
theorem ladmapStep_fst {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB β : ℝ) (w : X₁ × X₂ × W) :
    (ladmapStep f g A B c ηA ηB β w).1 = ladmapStepX f A B c ηA β w.1 w.2.1 w.2.2 := by
  rfl

/-- Second-component projection of `PaperLib.Optimization.ladmapStep`. -/
@[simp]
theorem ladmapStep_snd_fst {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB β : ℝ) (w : X₁ × X₂ × W) :
    (ladmapStep f g A B c ηA ηB β w).2.1 =
      ladmapStepY g A B c ηB β (ladmapStepX f A B c ηA β w.1 w.2.1 w.2.2) w.2.1 w.2.2 := by
  rfl

/-- Multiplier-component projection of `PaperLib.Optimization.ladmapStep`. -/
@[simp]
theorem ladmapStep_snd_snd {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB β : ℝ) (w : X₁ × X₂ × W) :
    (ladmapStep f g A B c ηA ηB β w).2.2 =
      ladmapStepLam A B c β (ladmapStepX f A B c ηA β w.1 w.2.1 w.2.2)
        (ladmapStepY g A B c ηB β (ladmapStepX f A B c ηA β w.1 w.2.1 w.2.2) w.2.1 w.2.2)
        w.2.2 := by
  rfl

/-- Finiteness `f (ladmapStepX ...) ≠ ⊤` under proper convex lower semicontinuous hypotheses. -/
theorem ladmapStepX_ne_top {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {f : X₁ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA β : ℝ} (hηA : 0 < ηA) (hβ : 0 < β) (x : X₁) (y : X₂) (lam : W) :
    f (ladmapStepX f A B c ηA β x y lam) ≠ ⊤ :=
  TauCeti.apply_proximalMap_ne_top hf hf_conv hf_lsc (ladmapProxParam_pos hβ hηA) _

/-- Finiteness `g (ladmapStepY ...) ≠ ⊤` under proper convex lower semicontinuous hypotheses. -/
theorem ladmapStepY_ne_top {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {g : X₂ → EReal}
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηB β : ℝ} (hηB : 0 < ηB) (hβ : 0 < β) (xNext : X₁) (y : X₂) (lam : W) :
    g (ladmapStepY g A B c ηB β xNext y lam) ≠ ⊤ :=
  TauCeti.apply_proximalMap_ne_top hg hg_conv hg_lsc (ladmapProxParam_pos hβ hηB) _

/-- **First-block iterate subgradient inclusion**:
`-(β * ηA) • (xNext - x) - A† tildeLam ∈ ∂f(xNext)`. -/
theorem ladmapStepX_subgrad_mem {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {f : X₁ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA β : ℝ} (hηA : 0 < ηA) (hβ : 0 < β) (x : X₁) (y : X₂) (lam : W) :
    (-(β * ηA) • (ladmapStepX f A B c ηA β x y lam - x) -
        A.adjoint (ladmapTildeLam A B c β x y lam)) ∈
      TauCeti.subdifferential (innerₗ X₁) f (ladmapStepX f A B c ηA β x y lam) := by
  have hτ := ladmapProxParam_pos hβ hηA
  have hres := TauCeti.proximalMap_mem_moreauYosidaResolvent hf hf_conv hf_lsc hτ
    (x - (β * ηA)⁻¹ • A.adjoint (ladmapTildeLam A B c β x y lam))
  have hsub := (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf hf_conv hτ).mp hres
  rw [← ladmapStepX_def, coe_ladmapProxParam hβ.le hηA.le, inv_inv] at hsub
  have hprod : β * ηA ≠ 0 := (mul_pos hβ hηA).ne'
  have hvec : (β * ηA) •
      (x - (β * ηA)⁻¹ • A.adjoint (ladmapTildeLam A B c β x y lam) -
        ladmapStepX f A B c ηA β x y lam) =
      -(β * ηA) • (ladmapStepX f A B c ηA β x y lam - x) -
        A.adjoint (ladmapTildeLam A B c β x y lam) := by
    rw [smul_sub, smul_sub, smul_inv_smul₀ hprod]
    module
  rwa [← hvec]

/-- **Second-block iterate subgradient inclusion**:
`-(β * ηB) • (yNext - y) - B† hatLam ∈ ∂g(yNext)`. -/
theorem ladmapStepY_subgrad_mem {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {g : X₂ → EReal}
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηB β : ℝ} (hηB : 0 < ηB) (hβ : 0 < β) (xNext : X₁) (y : X₂) (lam : W) :
    (-(β * ηB) • (ladmapStepY g A B c ηB β xNext y lam - y) -
        B.adjoint (ladmapHatLam A B c β xNext y lam)) ∈
      TauCeti.subdifferential (innerₗ X₂) g (ladmapStepY g A B c ηB β xNext y lam) := by
  have hτ := ladmapProxParam_pos hβ hηB
  have hres := TauCeti.proximalMap_mem_moreauYosidaResolvent hg hg_conv hg_lsc hτ
    (y - (β * ηB)⁻¹ • B.adjoint (ladmapHatLam A B c β xNext y lam))
  have hsub := (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg hg_conv hτ).mp hres
  rw [← ladmapStepY_def, coe_ladmapProxParam hβ.le hηB.le, inv_inv] at hsub
  have hprod : β * ηB ≠ 0 := (mul_pos hβ hηB).ne'
  have hvec : (β * ηB) •
      (y - (β * ηB)⁻¹ • B.adjoint (ladmapHatLam A B c β xNext y lam) -
        ladmapStepY g A B c ηB β xNext y lam) =
      -(β * ηB) • (ladmapStepY g A B c ηB β xNext y lam - y) -
        B.adjoint (ladmapHatLam A B c β xNext y lam) := by
    rw [smul_sub, smul_sub, smul_inv_smul₀ hprod]
    module
  rwa [← hvec]

/-- **Second-block subgradient inclusion in terms of `ladmapTildeLam`**:
`-β • (ηB • (yNext - y) + B†(A (xNext - x))) - B† tildeLam ∈ ∂g(yNext)`. -/
theorem ladmapStepY_subgrad_tilde_mem {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {g : X₂ → EReal}
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηB β : ℝ} (hηB : 0 < ηB) (hβ : 0 < β) (x xNext : X₁) (y : X₂) (lam : W) :
    (-β • (ηB • (ladmapStepY g A B c ηB β xNext y lam - y) + B.adjoint (A (xNext - x))) -
        B.adjoint (ladmapTildeLam A B c β x y lam)) ∈
      TauCeti.subdifferential (innerₗ X₂) g (ladmapStepY g A B c ηB β xNext y lam) := by
  have hsub := ladmapStepY_subgrad_mem hg hg_conv hg_lsc A B c hηB hβ xNext y lam
  have hvec : -β • (ηB • (ladmapStepY g A B c ηB β xNext y lam - y) + B.adjoint (A (xNext - x))) -
      B.adjoint (ladmapTildeLam A B c β x y lam) =
      -(β * ηB) • (ladmapStepY g A B c ηB β xNext y lam - y) -
        B.adjoint (ladmapHatLam A B c β xNext y lam) := by
    rw [ladmapHatLam_eq_tildeLam_add A B c β x xNext y lam, map_add,
      ContinuousLinearMap.map_smul]
    module
  rwa [hvec]

/-- **First-block subgradient inclusion referenced to the updated multiplier `ladmapStepLam`**:
`-A† lamNext + β • (A†(A (xNext - x) + B (yNext - y)) - ηA • (xNext - x)) ∈ ∂f(xNext)`. -/
theorem ladmapStepX_subgrad_stepLam_mem {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {f : X₁ → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X₁ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηA β : ℝ} (hηA : 0 < ηA) (hβ : 0 < β) (x : X₁) (y yNext : X₂) (lam : W) :
    let xNext := ladmapStepX f A B c ηA β x y lam
    (-(A.adjoint (ladmapStepLam A B c β xNext yNext lam)) +
        β • (A.adjoint (A (xNext - x) + B (yNext - y)) - ηA • (xNext - x))) ∈
      TauCeti.subdifferential (innerₗ X₁) f xNext := by
  intro xNext
  have hsub := ladmapStepX_subgrad_mem hf hf_conv hf_lsc A B c hηA hβ x y lam
  have hvec : -(A.adjoint (ladmapStepLam A B c β xNext yNext lam)) +
      β • (A.adjoint (A (xNext - x) + B (yNext - y)) - ηA • (xNext - x)) =
      -(β * ηA) • (xNext - x) - A.adjoint (ladmapTildeLam A B c β x y lam) := by
    rw [ladmapTildeLam_eq_stepLam_sub A B c β x xNext y yNext lam]
    simp only [map_sub, map_add, ContinuousLinearMap.map_smul]
    module
  rwa [hvec]

/-- **Second-block subgradient inclusion referenced to the updated multiplier `ladmapStepLam`**:
`-B† lamNext + β • (B†(B (yNext - y)) - ηB • (yNext - y)) ∈ ∂g(yNext)`. -/
theorem ladmapStepY_subgrad_stepLam_mem {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {g : X₂ → EReal}
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : X₂ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W)
    {ηB β : ℝ} (hηB : 0 < ηB) (hβ : 0 < β) (xNext : X₁) (y : X₂) (lam : W) :
    let yNext := ladmapStepY g A B c ηB β xNext y lam
    (-(B.adjoint (ladmapStepLam A B c β xNext yNext lam)) +
        β • (B.adjoint (B (yNext - y)) - ηB • (yNext - y))) ∈
      TauCeti.subdifferential (innerₗ X₂) g yNext := by
  intro yNext
  have hsub := ladmapStepY_subgrad_mem hg hg_conv hg_lsc A B c hηB hβ xNext y lam
  have hvec : -(B.adjoint (ladmapStepLam A B c β xNext yNext lam)) +
      β • (B.adjoint (B (yNext - y)) - ηB • (yNext - y)) =
      -(β * ηB) • (yNext - y) - B.adjoint (ladmapHatLam A B c β xNext y lam) := by
    rw [ladmapHatLam_eq_stepLam_sub A B c β xNext y yNext lam]
    simp only [map_sub, ContinuousLinearMap.map_smul]
    module
  rwa [hvec]

end PrimalUpdatesAndSubgradients

/-! ### 4. Adaptive penalty schedule and monotonicity invariants -/

section AdaptivePenalty

/-- Dual-residual progress quantity
`β * max (√ηA * ‖xNext - x‖) (√ηB * ‖yNext - y‖)` governing the adaptive penalty rule and second
stopping criterion. -/
def ladmapDualProgress {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedAddCommGroup X₂]
    (ηA ηB β : ℝ) (x xNext : X₁) (y yNext : X₂) : ℝ :=
  β * max (Real.sqrt ηA * ‖xNext - x‖) (Real.sqrt ηB * ‖yNext - y‖)

/-- Definitional expansion of `PaperLib.Optimization.ladmapDualProgress`. -/
theorem ladmapDualProgress_def {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedAddCommGroup X₂]
    (ηA ηB β : ℝ) (x xNext : X₁) (y yNext : X₂) :
    ladmapDualProgress ηA ηB β x xNext y yNext =
      β * max (Real.sqrt ηA * ‖xNext - x‖) (Real.sqrt ηB * ‖yNext - y‖) := by
  rfl

/-- Adaptive penalty amplification factor `ρ_k`: equals `ρ₀` when
`ladmapDualProgress ηA ηB β x xNext y yNext < ε₂ * ‖c‖` and `1` otherwise. -/
def ladmapPenaltyFactor {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedAddCommGroup W]
    (ηA ηB ρ₀ ε₂ : ℝ) (c : W) (β : ℝ) (x xNext : X₁) (y yNext : X₂) : ℝ := by
  classical
  exact if ladmapDualProgress ηA ηB β x xNext y yNext < ε₂ * ‖c‖ then ρ₀ else 1

/-- Definitional expansion of `PaperLib.Optimization.ladmapPenaltyFactor`. -/
theorem ladmapPenaltyFactor_def {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedAddCommGroup W]
    (ηA ηB ρ₀ ε₂ : ℝ) (c : W) (β : ℝ) (x xNext : X₁) (y yNext : X₂) :
    ladmapPenaltyFactor ηA ηB ρ₀ ε₂ c β x xNext y yNext =
      @ite ℝ (ladmapDualProgress ηA ηB β x xNext y yNext < ε₂ * ‖c‖)
        (Classical.propDecidable _) ρ₀ 1 := by
  rfl

/-- Next penalty parameter `min βMax (ladmapPenaltyFactor ... * β)`. -/
def ladmapNextBeta {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedAddCommGroup W]
    (ηA ηB βMax ρ₀ ε₂ : ℝ) (c : W) (β : ℝ) (x xNext : X₁) (y yNext : X₂) : ℝ :=
  min βMax (ladmapPenaltyFactor ηA ηB ρ₀ ε₂ c β x xNext y yNext * β)

/-- Definitional expansion of `PaperLib.Optimization.ladmapNextBeta`. -/
theorem ladmapNextBeta_def {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedAddCommGroup W]
    (ηA ηB βMax ρ₀ ε₂ : ℝ) (c : W) (β : ℝ) (x xNext : X₁) (y yNext : X₂) :
    ladmapNextBeta ηA ηB βMax ρ₀ ε₂ c β x xNext y yNext =
      min βMax (ladmapPenaltyFactor ηA ηB ρ₀ ε₂ c β x xNext y yNext * β) := by
  rfl

/-- Whenever `1 ≤ ρ₀`, the adaptive amplification factor is at least `1`. -/
theorem one_le_ladmapPenaltyFactor {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedAddCommGroup W]
    {ρ₀ : ℝ} (hρ : 1 ≤ ρ₀) (ηA ηB ε₂ : ℝ) (c : W) (β : ℝ)
    (x xNext : X₁) (y yNext : X₂) :
    1 ≤ ladmapPenaltyFactor ηA ηB ρ₀ ε₂ c β x xNext y yNext := by
  rw [ladmapPenaltyFactor_def]
  split_ifs <;> linarith

/-- Monotonicity and upper cap `β ≤ ladmapNextBeta ... ≤ βMax` for `0 ≤ β ≤ βMax` and `1 ≤ ρ₀`. -/
theorem ladmapNextBeta_mem_Icc {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [NormedAddCommGroup X₂] [NormedAddCommGroup W]
    {β βMax ρ₀ : ℝ} (hβ : 0 ≤ β) (hMax : β ≤ βMax) (hρ : 1 ≤ ρ₀)
    (ηA ηB ε₂ : ℝ) (c : W) (x xNext : X₁) (y yNext : X₂) :
    β ≤ ladmapNextBeta ηA ηB βMax ρ₀ ε₂ c β x xNext y yNext ∧
      ladmapNextBeta ηA ηB βMax ρ₀ ε₂ c β x xNext y yNext ≤ βMax := by
  rw [ladmapNextBeta_def]
  have hfac := one_le_ladmapPenaltyFactor hρ ηA ηB ε₂ c β x xNext y yNext
  refine ⟨le_min hMax ?_, min_le_left _ _⟩
  nlinarith

/-- Full coupled adaptive-penalty linearized ADMM state sequence `(w_k, β_k)` initialized at
`(w₀, β₀)`. -/
def ladmapAdaptiveRun {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB βMax ρ₀ ε₂ β₀ : ℝ)
    (w₀ : X₁ × X₂ × W) : ℕ → (X₁ × X₂ × W) × ℝ
  | 0 => (w₀, β₀)
  | k + 1 =>
      let cur := ladmapAdaptiveRun f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀ k
      let wNext := ladmapStep f g A B c ηA ηB cur.2 cur.1
      (wNext, ladmapNextBeta ηA ηB βMax ρ₀ ε₂ c cur.2 cur.1.1 wNext.1 cur.1.2.1 wNext.2.1)

/-- Definitional expansion of `PaperLib.Optimization.ladmapAdaptiveRun` at `0` and `k + 1`. -/
theorem ladmapAdaptiveRun_def {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB βMax ρ₀ ε₂ β₀ : ℝ)
    (w₀ : X₁ × X₂ × W) :
    ladmapAdaptiveRun f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀ 0 = (w₀, β₀) ∧
      ∀ k, ladmapAdaptiveRun f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀ (k + 1) =
        let cur := ladmapAdaptiveRun f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀ k
        let wNext := ladmapStep f g A B c ηA ηB cur.2 cur.1
        (wNext, ladmapNextBeta ηA ηB βMax ρ₀ ε₂ c cur.2 cur.1.1 wNext.1 cur.1.2.1 wNext.2.1) := by
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- **Adaptive penalty schedule invariants**: for `0 < β₀ ≤ βMax` and `1 ≤ ρ₀`, the adaptive
penalty sequence `β_k = (ladmapAdaptiveRun ... k).2` satisfies
`0 < β₀ ≤ β_k ≤ β_{k+1} ≤ βMax` for every `k : ℕ`. -/
theorem ladmapAdaptiveRun_beta_bounds {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (f : X₁ → EReal) (g : X₂ → EReal)
    (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W) (c : W) (ηA ηB : ℝ)
    {βMax ρ₀ : ℝ} (ε₂ : ℝ) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hMax : β₀ ≤ βMax) (hρ : 1 ≤ ρ₀)
    (w₀ : X₁ × X₂ × W) (k : ℕ) :
    let run := ladmapAdaptiveRun f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀
    0 < (run k).2 ∧ β₀ ≤ (run k).2 ∧ (run k).2 ≤ (run (k + 1)).2 ∧ (run k).2 ≤ βMax := by
  intro run
  have hmain : ∀ n, β₀ ≤ (run n).2 ∧ (run n).2 ≤ βMax := by
    intro n
    induction n with
    | zero =>
        dsimp only [run]
        rw [(ladmapAdaptiveRun_def f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀).1]
        exact ⟨le_rfl, hMax⟩
    | succ n ih =>
        have hrec := (ladmapAdaptiveRun_def f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀).2 n
        have hstep := ladmapNextBeta_mem_Icc (hβ₀.le.trans ih.1) ih.2 hρ ηA ηB ε₂ c
          (run n).1.1 (ladmapStep f g A B c ηA ηB (run n).2 (run n).1).1
          (run n).1.2.1 (ladmapStep f g A B c ηA ηB (run n).2 (run n).1).2.1
        dsimp only [run] at hrec ih ⊢
        rw [hrec]
        exact ⟨ih.1.trans hstep.1, hstep.2⟩
  obtain ⟨hlo, hhi⟩ := hmain k
  have hrec := (ladmapAdaptiveRun_def f g A B c ηA ηB βMax ρ₀ ε₂ β₀ w₀).2 k
  have hstep := ladmapNextBeta_mem_Icc (hβ₀.le.trans hlo) hhi hρ ηA ηB ε₂ c
    (run k).1.1 (ladmapStep f g A B c ηA ηB (run k).2 (run k).1).1
    (run k).1.2.1 (ladmapStep f g A B c ηA ηB (run k).2 (run k).1).2.1
  refine ⟨hβ₀.trans_le hlo, hlo, ?_, hhi⟩
  dsimp only [run] at hrec ⊢
  rw [hrec]
  exact hstep.1

/-- Nontrivial witness for `PaperLib.Optimization.IsTwoBlockKKT` on `ℝ`: the constrained problem
`min_{x + y = 1} (1/2) x^2 + (1/2) y^2` admits the non-zero KKT triple `(1/2, 1/2, -1/2)`. -/
theorem exists_nontrivial_isTwoBlockKKT :
    Nontrivial ℝ ∧
      ∃ (f g : ℝ → ℝ) (wStar : ℝ × ℝ × ℝ),
        wStar.1 ≠ 0 ∧ wStar.2.2 ≠ 0 ∧
        IsTwoBlockKKT (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal))
          (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) wStar := by
  refine ⟨inferInstance, fun x ↦ (1 / 2 : ℝ) * x ^ 2, fun y ↦ (1 / 2 : ℝ) * y ^ 2,
    (1 / 2, 1 / 2, -1 / 2), by norm_num, by norm_num, ?_⟩
  rw [isTwoBlockKKT_coe_iff]
  refine ⟨by simp; norm_num, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (x - 1 / 2)]
  · rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    simp only [ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (y - 1 / 2)]

end AdaptivePenalty

end PaperLib.Optimization
