/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.Cocoercive
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Optimization.PrimalDual.SaddlePointDynamics
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.SaddlePoint

import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiable Saddle-Point Operators and Smooth Convex-Concave Minimax Theory

Gradient-based saddle-point operators `G_f(x, y) = (∇_x f(x, y), -∇_y f(x, y))` on complete
real Hilbert product spaces `WithLp 2 (H₁ × H₂)`, `R`-smooth saddle functions, global minimax
value equalities, (strong) monotonicity of `G_f`, and first-order saddle-point optimality
characterizations in Lean with standard Lean axioms.

## Main declarations

- **Saddle operator (`Optimization`)**:
  `saddleOperator`, `saddleOperator_def`, `saddleOperator_eq_saddleGradOp`,
  `saddleOperator_fst`, `saddleOperator_snd`, `saddleOperator_toLp`, `norm_saddleOperator_sq`,
  `norm_saddleOperator_sub_sq`, `inner_saddleOperator`, `inner_saddleOperator_sub`,
  `eq_saddleOperator_of_hasGradientAt`, `saddleOperator_eq_toLp_of_hasGradientAt`,
  `saddleOperator_const`, `saddleOperator_zero`, `saddleOperator_add`, `saddleOperator_smul`.
- **Smooth saddle functions (`Optimization`)**:
  `IsSmoothSaddleFunction`, `isSmoothSaddleFunction_def`, `isSmoothSaddleFunction_iff`,
  `IsSmoothSaddleFunction.nonneg`, `IsSmoothSaddleFunction.differentiable_fst`,
  `IsSmoothSaddleFunction.differentiable_snd`,
  `IsSmoothSaddleFunction.norm_saddleOperator_sub_le`,
  `IsSmoothSaddleFunction.norm_saddleOperator_sub_sq_le`,
  `IsSmoothSaddleFunction.lipschitzWith_saddleOperator`,
  `isSmoothSaddleFunction_iff_lipschitzWith`, `IsSmoothSaddleFunction.continuous_saddleOperator`,
  `IsSmoothSaddleFunction.mono`, `isSmoothSaddleFunction_const`, `IsSmoothSaddleFunction.add`,
  `IsSmoothSaddleFunction.smul`.
- **Global saddle points, monotonicity, and optimality (`Optimization`)**:
  `isSaddlePointOn_univ_iff`, `isSaddlePointOn_univ_iff_isMaxOn_isMinOn`,
  `ciSup_eq_and_ciInf_eq_of_isSaddlePointOn_univ`, `ereal_iInf_iSup_eq_of_isSaddlePointOn_univ`,
  `ciInf_ciSup_eq_of_isSaddlePointOn_univ`, `isStronglyMonotoneOperatorOn_univ_saddleOperator`,
  `inner_saddleOperator_sub_nonneg`, `isMonotoneOperatorOn_univ_saddleOperator`,
  `IsSmoothSaddleFunction.isMonotoneOperatorOn_univ_saddleOperator`,
  `isSaddlePointOn_univ_iff_saddleOperator_eq_zero_of_differentiableAt`,
  `isSaddlePointOn_univ_iff_saddleOperator_eq_zero`,
  `isSaddlePointOn_univ_toLp_iff_saddleOperator_eq_zero`,
  `IsSmoothSaddleFunction.isSaddlePointOn_univ_iff_saddleOperator_eq_zero`,
  `inner_saddleOperator_sub_nonneg_of_isSaddlePointOn`,
  `saddleOperator_bilinearSaddleObj_witness`.
-/

@[expose] public section

noncomputable section

open Set

namespace Optimization

/-! ### Gradient-Based Saddle-Point Operator -/

section SaddleOperator

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Saddle-point gradient operator `G_f(x, y) = (∇_x f(x, y), -∇_y f(x, y))` on
`WithLp 2 (H₁ × H₂)`. -/
def saddleOperator (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  saddleGradOp (fun x y ↦ gradient (fun x' ↦ f x' y) x)
    (fun x y ↦ gradient (fun y' ↦ f x y') y) z

/-- Definitional unfolding of `Optimization.saddleOperator`. -/
theorem saddleOperator_def (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    saddleOperator f z =
      saddleGradOp (fun x y ↦ gradient (fun x' ↦ f x' y) x)
        (fun x y ↦ gradient (fun y' ↦ f x y') y) z := rfl

/-- Function-level equality between `Optimization.saddleOperator f` and
`Optimization.saddleGradOp` applied to the partial gradients of `f`. -/
theorem saddleOperator_eq_saddleGradOp (f : H₁ → H₂ → ℝ) :
    saddleOperator f =
      saddleGradOp (fun x y ↦ gradient (fun x' ↦ f x' y) x)
        (fun x y ↦ gradient (fun y' ↦ f x y') y) := rfl

/-- First coordinate of `Optimization.saddleOperator`. -/
@[simp, grind =]
theorem saddleOperator_fst (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    (saddleOperator f z).fst = gradient (fun x ↦ f x z.snd) z.fst := rfl

/-- Second coordinate of `Optimization.saddleOperator`. -/
@[simp, grind =]
theorem saddleOperator_snd (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    (saddleOperator f z).snd = -gradient (fun y ↦ f z.fst y) z.snd := rfl

/-- Evaluation of `Optimization.saddleOperator` on `WithLp.toLp 2 (x, y)`. -/
theorem saddleOperator_toLp (f : H₁ → H₂ → ℝ) (x : H₁) (y : H₂) :
    saddleOperator f (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (gradient (fun x' ↦ f x' y) x, -gradient (fun y' ↦ f x y') y) := rfl

/-- Squared Hilbert product norm `‖G_f(x, y)‖² = ‖∇_x f(x, y)‖² + ‖∇_y f(x, y)‖²`. -/
theorem norm_saddleOperator_sq (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    ‖saddleOperator f z‖ ^ 2 =
      ‖gradient (fun x ↦ f x z.snd) z.fst‖ ^ 2 +
        ‖gradient (fun y ↦ f z.fst y) z.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, saddleOperator_fst, saddleOperator_snd, norm_neg]

/-- Squared Hilbert product norm of `saddleOperator f z₁ - saddleOperator f z₂`. -/
theorem norm_saddleOperator_sub_sq (f : H₁ → H₂ → ℝ) (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ‖saddleOperator f z₁ - saddleOperator f z₂‖ ^ 2 =
      ‖gradient (fun x ↦ f x z₁.snd) z₁.fst - gradient (fun x ↦ f x z₂.snd) z₂.fst‖ ^ 2 +
        ‖gradient (fun y ↦ f z₁.fst y) z₁.snd - gradient (fun y ↦ f z₂.fst y) z₂.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, saddleOperator_fst,
    saddleOperator_fst, saddleOperator_snd, saddleOperator_snd, neg_sub_neg,
    norm_sub_rev (gradient (fun y ↦ f z₂.fst y) z₂.snd)]

/-- Inner product of `Optimization.saddleOperator f z` with `w`. -/
theorem inner_saddleOperator (f : H₁ → H₂ → ℝ) (z w : WithLp 2 (H₁ × H₂)) :
    inner ℝ (saddleOperator f z) w =
      inner ℝ (gradient (fun x ↦ f x z.snd) z.fst) w.fst -
        inner ℝ (gradient (fun y ↦ f z.fst y) z.snd) w.snd := by
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd,
    saddleOperator_fst, saddleOperator_snd, inner_neg_left, sub_eq_add_neg]

/-- Inner product of `saddleOperator f z₁ - saddleOperator f z₂` with `w`. -/
theorem inner_saddleOperator_sub (f : H₁ → H₂ → ℝ) (z₁ z₂ w : WithLp 2 (H₁ × H₂)) :
    inner ℝ (saddleOperator f z₁ - saddleOperator f z₂) w =
      inner ℝ (gradient (fun x ↦ f x z₁.snd) z₁.fst -
        gradient (fun x ↦ f x z₂.snd) z₂.fst) w.fst -
      inner ℝ (gradient (fun y ↦ f z₁.fst y) z₁.snd -
        gradient (fun y ↦ f z₂.fst y) z₂.snd) w.snd := by
  rw [inner_sub_left, inner_saddleOperator, inner_saddleOperator, inner_sub_left, inner_sub_left]
  ring

/-- Explicit characterization of `saddleOperator f (WithLp.toLp 2 (x, y))` from partial
`HasGradientAt` witnesses `gx` and `gy`. -/
theorem eq_saddleOperator_of_hasGradientAt {f : H₁ → H₂ → ℝ} {x gx : H₁} {y gy : H₂}
    (hx : HasGradientAt (fun x' ↦ f x' y) gx x)
    (hy : HasGradientAt (fun y' ↦ f x y') gy y) :
    saddleOperator f (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (gx, -gy) := by
  rw [saddleOperator_toLp, hx.gradient, hy.gradient]

/-- Pointwise `WithLp 2` form of `Optimization.eq_saddleOperator_of_hasGradientAt`. -/
theorem saddleOperator_eq_toLp_of_hasGradientAt {f : H₁ → H₂ → ℝ} {z : WithLp 2 (H₁ × H₂)}
    {gx : H₁} {gy : H₂}
    (hx : HasGradientAt (fun x ↦ f x z.snd) gx z.fst)
    (hy : HasGradientAt (fun y ↦ f z.fst y) gy z.snd) :
    saddleOperator f z = WithLp.toLp 2 (gx, -gy) := by
  rw [← WithLp.toLp_ofLp 2 z]
  exact eq_saddleOperator_of_hasGradientAt hx hy

/-- The saddle operator of any constant bivariate function is zero. -/
@[simp]
theorem saddleOperator_const (c : ℝ) (z : WithLp 2 (H₁ × H₂)) :
    saddleOperator (fun (_ : H₁) (_ : H₂) ↦ c) z = 0 := by
  rw [WithLp.ext_iff, Prod.ext_iff]
  simp [gradient_fun_const]

/-- The saddle operator of the zero function is zero. -/
@[simp]
theorem saddleOperator_zero (z : WithLp 2 (H₁ × H₂)) :
    saddleOperator (0 : H₁ → H₂ → ℝ) z = 0 :=
  saddleOperator_const 0 z

/-- Pointwise additivity of `Optimization.saddleOperator` at a partially differentiable point. -/
theorem saddleOperator_add {f g : H₁ → H₂ → ℝ} {z : WithLp 2 (H₁ × H₂)}
    (hfx : DifferentiableAt ℝ (fun x ↦ f x z.snd) z.fst)
    (hfy : DifferentiableAt ℝ (fun y ↦ f z.fst y) z.snd)
    (hgx : DifferentiableAt ℝ (fun x ↦ g x z.snd) z.fst)
    (hgy : DifferentiableAt ℝ (fun y ↦ g z.fst y) z.snd) :
    saddleOperator (fun x y ↦ f x y + g x y) z = saddleOperator f z + saddleOperator g z := by
  have hx : HasGradientAt (fun x ↦ f x z.snd + g x z.snd)
      (gradient (fun x ↦ f x z.snd) z.fst + gradient (fun x ↦ g x z.snd) z.fst) z.fst := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_add]
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp hfx.hasGradientAt).add
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp hgx.hasGradientAt)
  have hy : HasGradientAt (fun y ↦ f z.fst y + g z.fst y)
      (gradient (fun y ↦ f z.fst y) z.snd + gradient (fun y ↦ g z.fst y) z.snd) z.snd := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_add]
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp hfy.hasGradientAt).add
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp hgy.hasGradientAt)
  rw [saddleOperator_eq_toLp_of_hasGradientAt hx hy, WithLp.ext_iff, Prod.ext_iff]
  simp [neg_add_rev, add_comm]

/-- Scalar homogeneity of `Optimization.saddleOperator` at a partially differentiable point. -/
theorem saddleOperator_smul {f : H₁ → H₂ → ℝ} {z : WithLp 2 (H₁ × H₂)} (c : ℝ)
    (hfx : DifferentiableAt ℝ (fun x ↦ f x z.snd) z.fst)
    (hfy : DifferentiableAt ℝ (fun y ↦ f z.fst y) z.snd) :
    saddleOperator (c • f) z = c • saddleOperator f z := by
  have hx : HasGradientAt (fun x ↦ c * f x z.snd)
      (c • gradient (fun x ↦ f x z.snd) z.fst) z.fst := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp hfx.hasGradientAt).const_smul c
  have hy : HasGradientAt (fun y ↦ c * f z.fst y)
      (c • gradient (fun y ↦ f z.fst y) z.snd) z.snd := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp hfy.hasGradientAt).const_smul c
  rw [saddleOperator_eq_toLp_of_hasGradientAt hx hy, WithLp.ext_iff, Prod.ext_iff]
  simp

end SaddleOperator

/-! ### Smooth Saddle Functions -/

section SmoothSaddle

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- `f : H₁ → H₂ → ℝ` is an `R`-smooth saddle function if `0 ≤ R`, both partial slices are
globally differentiable, and `Optimization.saddleOperator f` is globally `R`-Lipschitz. -/
def IsSmoothSaddleFunction (R : ℝ) (f : H₁ → H₂ → ℝ) : Prop :=
  0 ≤ R ∧
    (∀ y : H₂, Differentiable ℝ (fun x ↦ f x y)) ∧
    (∀ x : H₁, Differentiable ℝ (fun y ↦ f x y)) ∧
    ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
      ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ R * ‖z₁ - z₂‖

/-- Definitional unfolding of `Optimization.IsSmoothSaddleFunction`. -/
theorem isSmoothSaddleFunction_def (R : ℝ) (f : H₁ → H₂ → ℝ) :
    IsSmoothSaddleFunction R f =
      (0 ≤ R ∧
        (∀ y : H₂, Differentiable ℝ (fun x ↦ f x y)) ∧
        (∀ x : H₁, Differentiable ℝ (fun y ↦ f x y)) ∧
        ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
          ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ R * ‖z₁ - z₂‖) := rfl

/-- Logical equivalence unfolding `Optimization.IsSmoothSaddleFunction`. -/
@[simp, grind =]
theorem isSmoothSaddleFunction_iff {R : ℝ} {f : H₁ → H₂ → ℝ} :
    IsSmoothSaddleFunction R f ↔
      0 ≤ R ∧
        (∀ y : H₂, Differentiable ℝ (fun x ↦ f x y)) ∧
        (∀ x : H₁, Differentiable ℝ (fun y ↦ f x y)) ∧
        ∀ z₁ z₂ : WithLp 2 (H₁ × H₂),
          ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ R * ‖z₁ - z₂‖ := Iff.rfl

/-- Nonnegativity of the smoothness modulus `R`. -/
theorem IsSmoothSaddleFunction.nonneg {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) : 0 ≤ R := hf.1

/-- Global partial differentiability in the primal variable `x`. -/
theorem IsSmoothSaddleFunction.differentiable_fst {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (y : H₂) : Differentiable ℝ (fun x ↦ f x y) := hf.2.1 y

/-- Global partial differentiability in the dual variable `y`. -/
theorem IsSmoothSaddleFunction.differentiable_snd {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (x : H₁) : Differentiable ℝ (fun y ↦ f x y) := hf.2.2.1 x

/-- Norm Lipschitz bound `‖G_f(z₁) - G_f(z₂)‖ ≤ R * ‖z₁ - z₂‖`. -/
theorem IsSmoothSaddleFunction.norm_saddleOperator_sub_le {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ R * ‖z₁ - z₂‖ := hf.2.2.2 z₁ z₂

/-- Squared-norm Lipschitz bound `‖G_f(z₁) - G_f(z₂)‖² ≤ R² * ‖z₁ - z₂‖²`. -/
theorem IsSmoothSaddleFunction.norm_saddleOperator_sub_sq_le {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ‖saddleOperator f z₁ - saddleOperator f z₂‖ ^ 2 ≤ R ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
  have hsq : ‖saddleOperator f z₁ - saddleOperator f z₂‖ ^ 2 ≤ (R * ‖z₁ - z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hf.norm_saddleOperator_sub_le z₁ z₂) 2
  simpa only [mul_pow] using hsq

/-- `LipschitzWith (Real.toNNReal R)` reformulation for `Optimization.saddleOperator f`. -/
theorem IsSmoothSaddleFunction.lipschitzWith_saddleOperator {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) :
    LipschitzWith (Real.toNNReal R) (saddleOperator f) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal R hf.nonneg] using
      hf.norm_saddleOperator_sub_le z₁ z₂

/-- Equivalence between `Optimization.IsSmoothSaddleFunction R f` and
`LipschitzWith (Real.toNNReal R)` of `Optimization.saddleOperator f`. -/
theorem isSmoothSaddleFunction_iff_lipschitzWith {R : ℝ} {f : H₁ → H₂ → ℝ} :
    IsSmoothSaddleFunction R f ↔
      0 ≤ R ∧
        (∀ y : H₂, Differentiable ℝ (fun x ↦ f x y)) ∧
        (∀ x : H₁, Differentiable ℝ (fun y ↦ f x y)) ∧
        LipschitzWith (Real.toNNReal R) (saddleOperator f) := by
  refine ⟨fun hf ↦ ⟨hf.nonneg, hf.differentiable_fst, hf.differentiable_snd,
    hf.lipschitzWith_saddleOperator⟩, ?_⟩
  rintro ⟨hR, hdx, hdy, hlip⟩
  refine ⟨hR, hdx, hdy, fun z₁ z₂ ↦ ?_⟩
  have hd := hlip.dist_le_mul z₁ z₂
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal R hR] at hd

/-- Continuity of `Optimization.saddleOperator f` for an `R`-smooth saddle function. -/
theorem IsSmoothSaddleFunction.continuous_saddleOperator {R : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) : Continuous (saddleOperator f) :=
  hf.lipschitzWith_saddleOperator.continuous

/-- Monotonicity of `Optimization.IsSmoothSaddleFunction` in the modulus `R ≤ R'`. -/
theorem IsSmoothSaddleFunction.mono {R R' : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (hRR' : R ≤ R') : IsSmoothSaddleFunction R' f :=
  ⟨hf.nonneg.trans hRR', hf.differentiable_fst, hf.differentiable_snd, fun z₁ z₂ ↦
    (hf.norm_saddleOperator_sub_le z₁ z₂).trans
      (mul_le_mul_of_nonneg_right hRR' (norm_nonneg _))⟩

/-- Every constant bivariate function is `0`-smooth. -/
theorem isSmoothSaddleFunction_const (c : ℝ) :
    IsSmoothSaddleFunction 0 (fun (_ : H₁) (_ : H₂) ↦ c) :=
  ⟨le_rfl, fun _ ↦ differentiable_const c, fun _ ↦ differentiable_const c, fun _ _ ↦ by simp⟩

/-- Sum of an `R₁`-smooth and an `R₂`-smooth saddle function is `(R₁ + R₂)`-smooth. -/
theorem IsSmoothSaddleFunction.add {R₁ R₂ : ℝ} {f₁ f₂ : H₁ → H₂ → ℝ}
    (hf₁ : IsSmoothSaddleFunction R₁ f₁) (hf₂ : IsSmoothSaddleFunction R₂ f₂) :
    IsSmoothSaddleFunction (R₁ + R₂) (fun x y ↦ f₁ x y + f₂ x y) := by
  refine ⟨add_nonneg hf₁.nonneg hf₂.nonneg,
    fun y ↦ (hf₁.differentiable_fst y).add (hf₂.differentiable_fst y),
    fun x ↦ (hf₁.differentiable_snd x).add (hf₂.differentiable_snd x), fun z₁ z₂ ↦ ?_⟩
  rw [saddleOperator_add (hf₁.differentiable_fst _ _) (hf₁.differentiable_snd _ _)
      (hf₂.differentiable_fst _ _) (hf₂.differentiable_snd _ _),
    saddleOperator_add (hf₁.differentiable_fst _ _) (hf₁.differentiable_snd _ _)
      (hf₂.differentiable_fst _ _) (hf₂.differentiable_snd _ _)]
  calc
    ‖(saddleOperator f₁ z₁ + saddleOperator f₂ z₁) -
        (saddleOperator f₁ z₂ + saddleOperator f₂ z₂)‖
      = ‖(saddleOperator f₁ z₁ - saddleOperator f₁ z₂) +
          (saddleOperator f₂ z₁ - saddleOperator f₂ z₂)‖ := by congr 1; abel
    _ ≤ ‖saddleOperator f₁ z₁ - saddleOperator f₁ z₂‖ +
          ‖saddleOperator f₂ z₁ - saddleOperator f₂ z₂‖ := norm_add_le _ _
    _ ≤ R₁ * ‖z₁ - z₂‖ + R₂ * ‖z₁ - z₂‖ :=
        add_le_add (hf₁.norm_saddleOperator_sub_le z₁ z₂) (hf₂.norm_saddleOperator_sub_le z₁ z₂)
    _ = (R₁ + R₂) * ‖z₁ - z₂‖ := by ring

/-- Nonnegative scalar multiple `c • f` of an `R`-smooth saddle function is `(c * R)`-smooth. -/
theorem IsSmoothSaddleFunction.smul {R c : ℝ} {f : H₁ → H₂ → ℝ}
    (hf : IsSmoothSaddleFunction R f) (hc : 0 ≤ c) :
    IsSmoothSaddleFunction (c * R) (c • f) := by
  refine ⟨mul_nonneg hc hf.nonneg,
    fun y ↦ (hf.differentiable_fst y).const_smul c,
    fun x ↦ (hf.differentiable_snd x).const_smul c, fun z₁ z₂ ↦ ?_⟩
  rw [saddleOperator_smul c (hf.differentiable_fst _ _) (hf.differentiable_snd _ _),
    saddleOperator_smul c (hf.differentiable_fst _ _) (hf.differentiable_snd _ _),
    ← smul_sub, norm_smul, Real.norm_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.norm_saddleOperator_sub_le z₁ z₂) hc

end SmoothSaddle

/-! ### Global Unconstrained Saddle Points and Minimax Value Equalities -/

section SaddlePoint

variable {H₁ H₂ : Type*}

/-- Global unconstrained saddle-point characterization `f x₀ y ≤ f x₀ y₀ ≤ f x y₀`. -/
theorem isSaddlePointOn_univ_iff {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂} :
    IsSaddlePointOn Set.univ Set.univ f x₀ y₀ ↔
      (∀ y, f x₀ y ≤ f x₀ y₀) ∧ (∀ x, f x₀ y₀ ≤ f x y₀) := by
  refine ⟨fun h ↦ ⟨fun y ↦ h x₀ (mem_univ x₀) y (mem_univ y),
    fun x ↦ h x (mem_univ x) y₀ (mem_univ y₀)⟩, ?_⟩
  rintro ⟨hy, hx⟩ x _ y _
  exact (hy y).trans (hx x)

/-- Equivalence between `IsSaddlePointOn Set.univ Set.univ f x₀ y₀` and slice `IsMaxOn` /
`IsMinOn` optimality. -/
theorem isSaddlePointOn_univ_iff_isMaxOn_isMinOn {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂} :
    IsSaddlePointOn Set.univ Set.univ f x₀ y₀ ↔
      IsMaxOn (fun y ↦ f x₀ y) Set.univ y₀ ∧ IsMinOn (fun x ↦ f x y₀) Set.univ x₀ := by
  rw [isSaddlePointOn_univ_iff]
  exact ⟨fun ⟨hy, hx⟩ ↦ ⟨fun y _ ↦ hy y, fun x _ ↦ hx x⟩,
    fun ⟨hy, hx⟩ ↦ ⟨fun y ↦ hy (mem_univ y), fun x ↦ hx (mem_univ x)⟩⟩

/-- At a global saddle point `(x₀, y₀)`, `⨆ y, f x₀ y = f x₀ y₀` and `⨅ x, f x y₀ = f x₀ y₀`. -/
theorem ciSup_eq_and_ciInf_eq_of_isSaddlePointOn_univ {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂}
    (h : IsSaddlePointOn Set.univ Set.univ f x₀ y₀) :
    (⨆ y, f x₀ y) = f x₀ y₀ ∧ (⨅ x, f x y₀) = f x₀ y₀ := by
  have ⟨hy, hx⟩ := isSaddlePointOn_univ_iff.mp h
  have : Nonempty H₁ := ⟨x₀⟩
  have : Nonempty H₂ := ⟨y₀⟩
  have hbddAbove : BddAbove (Set.range (fun y ↦ f x₀ y)) :=
    ⟨f x₀ y₀, by rintro _ ⟨y, rfl⟩; exact hy y⟩
  have hbddBelow : BddBelow (Set.range (fun x ↦ f x y₀)) :=
    ⟨f x₀ y₀, by rintro _ ⟨x, rfl⟩; exact hx x⟩
  exact ⟨le_antisymm (ciSup_le hy) (le_ciSup hbddAbove y₀),
    le_antisymm (ciInf_le hbddBelow x₀) (le_ciInf hx)⟩

/-- Unconditional extended-real minimax value equality at a global saddle point `(x₀, y₀)`. -/
theorem ereal_iInf_iSup_eq_of_isSaddlePointOn_univ {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂}
    (h : IsSaddlePointOn Set.univ Set.univ f x₀ y₀) :
    (⨅ x, ⨆ y, (f x y : EReal)) = (f x₀ y₀ : EReal) ∧
      (⨆ y, ⨅ x, (f x y : EReal)) = (f x₀ y₀ : EReal) := by
  have hE : IsSaddlePointOn Set.univ Set.univ (fun x y ↦ (f x y : EReal)) x₀ y₀ :=
    fun x hx y hy ↦ EReal.coe_le_coe_iff.mpr (h x hx y hy)
  have hval := isSaddlePointOn_value (mem_univ x₀) (mem_univ y₀) hE
  simpa only [mem_univ, iSup_pos, iInf_pos] using hval

/-- Real-valued minimax value equality at a global saddle point `(x₀, y₀)` under slice
boundedness. -/
theorem ciInf_ciSup_eq_of_isSaddlePointOn_univ {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂}
    (h : IsSaddlePointOn Set.univ Set.univ f x₀ y₀)
    (hbddAbove : ∀ x, BddAbove (Set.range (fun y ↦ f x y)))
    (hbddBelow : ∀ y, BddBelow (Set.range (fun x ↦ f x y))) :
    (⨅ x, ⨆ y, f x y) = f x₀ y₀ ∧ (⨆ y, ⨅ x, f x y) = f x₀ y₀ := by
  have ⟨hsup, hinf⟩ := ciSup_eq_and_ciInf_eq_of_isSaddlePointOn_univ h
  have : Nonempty H₁ := ⟨x₀⟩
  have : Nonempty H₂ := ⟨y₀⟩
  have hlow_sup : BddBelow (Set.range (fun x ↦ ⨆ y, f x y)) := by
    refine ⟨f x₀ y₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ((isSaddlePointOn_univ_iff.mp h).2 x).trans (le_ciSup (hbddAbove x) y₀)
  have hupp_inf : BddAbove (Set.range (fun y ↦ ⨅ x, f x y)) := by
    refine ⟨f x₀ y₀, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (ciInf_le (hbddBelow y) x₀).trans ((isSaddlePointOn_univ_iff.mp h).1 y)
  refine ⟨le_antisymm ((ciInf_le hlow_sup x₀).trans_eq hsup)
      (le_ciInf fun x ↦ ((isSaddlePointOn_univ_iff.mp h).2 x).trans (le_ciSup (hbddAbove x) y₀)),
    le_antisymm (ciSup_le fun y ↦
        (ciInf_le (hbddBelow y) x₀).trans ((isSaddlePointOn_univ_iff.mp h).1 y))
      (hinf.symm.trans_le (le_ciSup hupp_inf y₀))⟩

end SaddlePoint

/-! ### Monotonicity and First-Order Saddle-Point Optimality -/

section MonotonicityAndOptimality

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- `Optimization.saddleOperator f` is `μ`-strongly monotone on `Set.univ` when `f` is
partially differentiable, `μ`-strongly convex in `x`, and `μ`-strongly concave in `y`. -/
theorem isStronglyMonotoneOperatorOn_univ_saddleOperator {μ : ℝ} {f : H₁ → H₂ → ℝ}
    (hcx : ∀ y, StrongConvexOn Set.univ μ (fun x ↦ f x y))
    (hcy : ∀ x, StrongConcaveOn Set.univ μ (fun y ↦ f x y))
    (hdx : ∀ y, Differentiable ℝ (fun x ↦ f x y))
    (hdy : ∀ x, Differentiable ℝ (fun y ↦ f x y)) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ (saddleOperator f) := by
  intro z₁ _ z₂ _
  set x₁ := z₁.fst
  set y₁ := z₁.snd
  set x₂ := z₂.fst
  set y₂ := z₂.snd
  set gx₁ := gradient (fun x ↦ f x y₁) x₁
  set gx₂ := gradient (fun x ↦ f x y₂) x₂
  set gy₁ := gradient (fun y ↦ f x₁ y) y₁
  set gy₂ := gradient (fun y ↦ f x₂ y) y₂
  have hfx₁ : HasFDerivAt (fun x ↦ f x y₁) (innerSL ℝ gx₁) x₁ :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdx y₁ x₁).hasGradientAt
  have hfx₂ : HasFDerivAt (fun x ↦ f x y₂) (innerSL ℝ gx₂) x₂ :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdx y₂ x₂).hasGradientAt
  have hfy₁ : HasFDerivAt (fun y ↦ f x₁ y) (innerSL ℝ gy₁) y₁ :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdy x₁ y₁).hasGradientAt
  have hfy₂ : HasFDerivAt (fun y ↦ f x₂ y) (innerSL ℝ gy₂) y₂ :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdy x₂ y₂).hasGradientAt
  have h1 := (hcx y₁).add_inner_add_half_le_of_hasFDerivAt (g := fun _ ↦ gx₁) hfx₁ x₂
  have h2 := (hcx y₂).add_inner_add_half_le_of_hasFDerivAt (g := fun _ ↦ gx₂) hfx₂ x₁
  have h3 := le_add_inner_sub_half_of_strongConcaveOn (hcy x₁) (mem_univ y₁) (mem_univ y₂) hfy₁
  have h4 := le_add_inner_sub_half_of_strongConcaveOn (hcy x₂) (mem_univ y₂) (mem_univ y₁) hfy₂
  have hxrev : x₂ - x₁ = -(x₁ - x₂) := by abel
  have hyrev : y₂ - y₁ = -(y₁ - y₂) := by abel
  rw [hxrev, inner_neg_right, norm_neg] at h1
  rw [hyrev, inner_neg_right, norm_neg] at h3
  rw [WithLp.prod_norm_sq_eq_of_L2, inner_saddleOperator_sub, WithLp.sub_fst, WithLp.sub_snd,
    inner_sub_left, inner_sub_left]
  linarith

/-- `Optimization.saddleOperator f` is monotone on `Set.univ` for every partially differentiable
convex-concave function `f`. -/
theorem isMonotoneOperatorOn_univ_saddleOperator {f : H₁ → H₂ → ℝ} (hf : IsConvexConcave f)
    (hdx : ∀ y, Differentiable ℝ (fun x ↦ f x y))
    (hdy : ∀ x, Differentiable ℝ (fun y ↦ f x y)) :
    GameTheory.IsMonotoneOperatorOn Set.univ (saddleOperator f) := by
  have huniv : (Set.univ : Set (WithLp 2 (H₁ × H₂))) =
      prodSetLp (Set.univ : Set H₁) (Set.univ : Set H₂) := by
    ext z; simp
  rw [huniv, saddleOperator_eq_saddleGradOp]
  exact isMonotoneOperatorOn_saddleGradOp (fun y _ ↦ hf.1 y) (fun x _ ↦ hf.2 x)
    (fun x _ y _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdx y x).hasGradientAt)
    (fun x _ y _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdy x y).hasGradientAt)

/-- Monotonicity inequality `0 ≤ ⟪G_f(z₁) - G_f(z₂), z₁ - z₂⟫` for partially differentiable
convex-concave functions. -/
theorem inner_saddleOperator_sub_nonneg {f : H₁ → H₂ → ℝ} (hf : IsConvexConcave f)
    (hdx : ∀ y, Differentiable ℝ (fun x ↦ f x y))
    (hdy : ∀ x, Differentiable ℝ (fun y ↦ f x y))
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    0 ≤ inner ℝ (saddleOperator f z₁ - saddleOperator f z₂) (z₁ - z₂) :=
  isMonotoneOperatorOn_univ_saddleOperator hf hdx hdy z₁ (mem_univ z₁) z₂ (mem_univ z₂)

/-- Every `R`-smooth convex-concave saddle function induces a monotone `Optimization.saddleOperator`
on `Set.univ`. -/
theorem IsSmoothSaddleFunction.isMonotoneOperatorOn_univ_saddleOperator {R : ℝ}
    {f : H₁ → H₂ → ℝ} (hsmooth : IsSmoothSaddleFunction R f) (hf : IsConvexConcave f) :
    GameTheory.IsMonotoneOperatorOn Set.univ (saddleOperator f) :=
  Optimization.isMonotoneOperatorOn_univ_saddleOperator hf hsmooth.differentiable_fst
    hsmooth.differentiable_snd

private lemma isMinOn_univ_iff_grad_eq_zero_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → ℝ} {u gu : E} (hg : ConvexOn ℝ Set.univ g)
    (hd : HasFDerivAt g (innerSL ℝ gu) u) :
    IsMinOn g Set.univ u ↔ gu = 0 := by
  refine ⟨fun hmin ↦ ?_, fun h0 x _ ↦ ?_⟩
  · let φ : ℝ → ℝ := fun t ↦ g (u + t • gu)
    have hloc : IsLocalMin φ 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa [φ] using hmin (mem_univ (u + t • gu))
    have hpath : HasDerivAt (fun t : ℝ ↦ u + t • gu) gu 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const gu).const_add u
    have hd0 : HasFDerivAt g (innerSL ℝ gu) (u + (0 : ℝ) • gu) := by
      simpa only [zero_smul, add_zero] using hd
    have hφ : HasDerivAt φ (‖gu‖ ^ 2) 0 := by
      simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using
        hd0.comp_hasDerivAt (0 : ℝ) hpath
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hloc.hasDerivAt_eq_zero hφ))
  · have hle := hg.add_inner_le_of_hasFDerivAt (g := fun _ ↦ gu) hd x
    rw [h0, inner_zero_left, add_zero] at hle
    exact hle

/-- Pointwise first-order saddle-point optimality at `z` where `f` is partially differentiable. -/
theorem isSaddlePointOn_univ_iff_saddleOperator_eq_zero_of_differentiableAt
    {f : H₁ → H₂ → ℝ} {z : WithLp 2 (H₁ × H₂)} (hf : IsConvexConcave f)
    (hdx : DifferentiableAt ℝ (fun x ↦ f x z.snd) z.fst)
    (hdy : DifferentiableAt ℝ (fun y ↦ f z.fst y) z.snd) :
    IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp z).1 (WithLp.ofLp z).2 ↔
      saddleOperator f z = 0 := by
  have hfx : HasFDerivAt (fun x ↦ f x z.snd)
      (innerSL ℝ (gradient (fun x ↦ f x z.snd) z.fst)) z.fst :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hdx.hasGradientAt
  have hfy : HasFDerivAt (fun y ↦ f z.fst y)
      (innerSL ℝ (gradient (fun y ↦ f z.fst y) z.snd)) z.snd :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hdy.hasGradientAt
  have hmin_iff := isMinOn_univ_iff_grad_eq_zero_of_convexOn (hf.1 z.snd) hfx
  have hmax_iff := isMaxOn_univ_iff_grad_eq_zero_of_concaveOn (hf.2 z.fst) hfy
  have hzero_iff : saddleOperator f z = 0 ↔
      gradient (fun y ↦ f z.fst y) z.snd = 0 ∧ gradient (fun x ↦ f x z.snd) z.fst = 0 := by
    rw [WithLp.ext_iff, Prod.ext_iff]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.zero_fst, WithLp.zero_snd,
      saddleOperator_fst, saddleOperator_snd, neg_eq_zero]
    exact and_comm
  change IsSaddlePointOn Set.univ Set.univ f z.fst z.snd ↔ saddleOperator f z = 0
  rw [isSaddlePointOn_univ_iff_isMaxOn_isMinOn, hmax_iff, hmin_iff, hzero_iff]

/-- First-order saddle-point optimality for globally partially differentiable convex-concave
functions. -/
theorem isSaddlePointOn_univ_iff_saddleOperator_eq_zero {f : H₁ → H₂ → ℝ}
    {z : WithLp 2 (H₁ × H₂)} (hf : IsConvexConcave f)
    (hdx : ∀ y, Differentiable ℝ (fun x ↦ f x y))
    (hdy : ∀ x, Differentiable ℝ (fun y ↦ f x y)) :
    IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp z).1 (WithLp.ofLp z).2 ↔
      saddleOperator f z = 0 := by
  conv_rhs => rw [← WithLp.toLp_ofLp 2 z, saddleOperator_eq_saddleGradOp]
  exact isSaddlePointOn_univ_iff_saddleGradOp_eq_zero hf.1 hf.2
    (fun x y ↦ (hdx y x).hasGradientAt) (fun x y ↦ (hdy x y).hasGradientAt)
    (WithLp.ofLp z).1 (WithLp.ofLp z).2

/-- Explicit pair `(x, y)` form of
`Optimization.isSaddlePointOn_univ_iff_saddleOperator_eq_zero`. -/
theorem isSaddlePointOn_univ_toLp_iff_saddleOperator_eq_zero {f : H₁ → H₂ → ℝ} {x : H₁} {y : H₂}
    (hf : IsConvexConcave f)
    (hdx : ∀ y', Differentiable ℝ (fun x' ↦ f x' y'))
    (hdy : ∀ x', Differentiable ℝ (fun y' ↦ f x' y')) :
    IsSaddlePointOn Set.univ Set.univ f x y ↔
      saddleOperator f (WithLp.toLp 2 (x, y)) = 0 :=
  isSaddlePointOn_univ_iff_saddleOperator_eq_zero (z := WithLp.toLp 2 (x, y)) hf hdx hdy

/-- Smooth convex-concave convenience form of
`Optimization.isSaddlePointOn_univ_iff_saddleOperator_eq_zero`. -/
theorem IsSmoothSaddleFunction.isSaddlePointOn_univ_iff_saddleOperator_eq_zero {R : ℝ}
    {f : H₁ → H₂ → ℝ} {z : WithLp 2 (H₁ × H₂)} (hsmooth : IsSmoothSaddleFunction R f)
    (hf : IsConvexConcave f) :
    IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp z).1 (WithLp.ofLp z).2 ↔
      saddleOperator f z = 0 :=
  Optimization.isSaddlePointOn_univ_iff_saddleOperator_eq_zero hf
    hsmooth.differentiable_fst hsmooth.differentiable_snd

/-- Variational inequality `0 ≤ ⟪G_f(z), z - zStar⟫` at any global saddle point `zStar`. -/
theorem inner_saddleOperator_sub_nonneg_of_isSaddlePointOn {f : H₁ → H₂ → ℝ}
    (hf : IsConvexConcave f)
    (hdx : ∀ y, Differentiable ℝ (fun x ↦ f x y))
    (hdy : ∀ x, Differentiable ℝ (fun y ↦ f x y))
    {zStar : WithLp 2 (H₁ × H₂)}
    (hzStar : IsSaddlePointOn Set.univ Set.univ f (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2)
    (z : WithLp 2 (H₁ × H₂)) :
    0 ≤ inner ℝ (saddleOperator f z) (z - zStar) := by
  have hz0 : saddleOperator f zStar = 0 :=
    (isSaddlePointOn_univ_iff_saddleOperator_eq_zero hf hdx hdy).mp hzStar
  simpa [hz0] using inner_saddleOperator_sub_nonneg hf hdx hdy z zStar

/-- Non-degenerate witness on `Optimization.bilinearSaddleObj A a b lam` (`0 ≤ lam`):
identifies `saddleOperator` with `bilinearSaddleOp`, proves convex-concavity,
`√(lam ^ 2 + ‖A‖ ^ 2)`-smoothness, `lam`-strong monotonicity, and saddle-point optimality. -/
theorem saddleOperator_bilinearSaddleObj_witness (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    saddleOperator (bilinearSaddleObj A a b lam) = bilinearSaddleOp A a b lam ∧
      IsConvexConcave (bilinearSaddleObj A a b lam) ∧
      IsSmoothSaddleFunction √(lam ^ 2 + ‖A‖ ^ 2) (bilinearSaddleObj A a b lam) ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam
        (saddleOperator (bilinearSaddleObj A a b lam)) ∧
      ∀ xStar yStar,
        IsSaddlePointOn Set.univ Set.univ (bilinearSaddleObj A a b lam) xStar yStar ↔
          saddleOperator (bilinearSaddleObj A a b lam) (WithLp.toLp 2 (xStar, yStar)) = 0 := by
  have hop : saddleOperator (bilinearSaddleObj A a b lam) = bilinearSaddleOp A a b lam := by
    funext z
    rw [saddleOperator_eq_toLp_of_hasGradientAt
      (hasGradientAt_bilinearSaddleObj_fst A a b lam z.fst z.snd)
      (hasGradientAt_bilinearSaddleObj_snd A a b lam z.fst z.snd)]
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    change -(A.adjoint z.fst + b - lam • z.snd) = (bilinearSaddleOp A a b lam z).snd
    rw [bilinearSaddleOp_snd]
    abel
  have hdx : ∀ y, Differentiable ℝ (fun x ↦ bilinearSaddleObj A a b lam x y) :=
    fun y x ↦ (hasGradientAt_bilinearSaddleObj_fst A a b lam x y).differentiableAt
  have hdy : ∀ x, Differentiable ℝ (fun y ↦ bilinearSaddleObj A a b lam x y) :=
    fun x y ↦ (hasGradientAt_bilinearSaddleObj_snd A a b lam x y).differentiableAt
  have hsmooth : IsSmoothSaddleFunction √(lam ^ 2 + ‖A‖ ^ 2) (bilinearSaddleObj A a b lam) :=
    isSmoothSaddleFunction_iff_lipschitzWith.mpr
      ⟨Real.sqrt_nonneg _, hdx, hdy, by rw [hop]; exact lipschitzWith_bilinearSaddleOp A a b lam⟩
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam
      (saddleOperator (bilinearSaddleObj A a b lam)) :=
    isStronglyMonotoneOperatorOn_univ_saddleOperator
      (strongConvexOn_bilinearSaddleObj_fst A a b lam)
      (fun x ↦ strongConcaveOn_iff_strongConvexOn_neg.mpr
        (strongConvexOn_neg_bilinearSaddleObj_snd A a b lam x))
      hdx hdy
  refine ⟨hop, ⟨convexOn_bilinearSaddleObj_fst A a b hlam,
      concaveOn_bilinearSaddleObj_snd A a b hlam⟩, hsmooth, hstrong, fun xStar yStar ↦ ?_⟩
  rw [hop]
  exact isSaddlePointOn_univ_iff_bilinearSaddleOp_eq_zero A a b hlam xStar yStar

end MonotonicityAndOptimality

end Optimization
