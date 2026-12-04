/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Two-Block Partial Gradients and Coordinate-Slice Inheritance on Product Hilbert Spaces

First-order block partial-gradient calculus, Fermat stationarity, joint Lipschitz continuity, and
coordinate-slice convexity and smoothness inheritance on the $\ell^2$ product `WithLp 2 (E₁ × E₂)`
of real Hilbert spaces, proved under standard Lean axioms:

1. **Block partial gradients and product decomposition**:
   `Optimization.partialGrad₁` and `Optimization.partialGrad₂` on `WithLp 2 (E₁ × E₂)`, their
   identifications with the product gradient components `Optimization.partialGrad₁_eq_fst` and
   `Optimization.partialGrad₂_eq_snd`, and the Pythagorean identity
   `Optimization.norm_grad_sq_eq_partialGrad`.
2. **First-order Fermat optimality**:
   `Optimization.grad_eq_zero_of_forall_le` and `Optimization.partialGrad_eq_zero_of_forall_le`,
   showing that at any global minimizer `(xStar, yStar)` where `f` is Fréchet differentiable, the
   full product gradient and both block partial gradients vanish.
3. **Joint Lipschitz estimates and coordinate-slice inheritance**:
   `Optimization.norm_partialGrad₁_sub_le`, `Optimization.norm_partialGrad₂_sub_le`,
   `Optimization.convexOn_slice₁`, `Optimization.convexOn_slice₂`,
   `Optimization.strongConvexOn_slice₁`, `Optimization.strongConvexOn_slice₂`,
   `Optimization.hasLipschitzGrad_slice₁`, and `Optimization.hasLipschitzGrad_slice₂`.
4. **Concrete witnesses and sharpness**:
   `Optimization.blockPartialGradient_quadratic_witness` on the anisotropic quadratic
   $f(x, y) = x^2 + 2 y^2$ over `WithLp 2 (ℝ × ℝ)`, and
   `Optimization.exists_slice_convexOn_not_convexOn` showing via $f(x, y) = x y$ that coordinatewise
   convexity on all slices does not imply joint convexity on `WithLp 2 (ℝ × ℝ)`.

## Main declarations

- **Block partial gradients**: `Optimization.partialGrad₁`, `Optimization.partialGrad₁_def`,
  `Optimization.partialGrad₁_const`, `Optimization.partialGrad₂`, `Optimization.partialGrad₂_def`,
  `Optimization.partialGrad₂_const`, `Optimization.partialGrad₁_eq_fst`,
  `Optimization.partialGrad₂_eq_snd`, `Optimization.norm_grad_sq_eq_partialGrad`.
- **First-order Fermat stationarity**: `Optimization.grad_eq_zero_of_forall_le`,
  `Optimization.partialGrad_eq_zero_of_forall_le`.
- **Joint Lipschitz bounds & slice inheritance**: `Optimization.norm_partialGrad₁_sub_le`,
  `Optimization.norm_partialGrad₂_sub_le`, `Optimization.convexOn_slice₁`,
  `Optimization.convexOn_slice₂`, `Optimization.strongConvexOn_slice₁`,
  `Optimization.strongConvexOn_slice₂`, `Optimization.hasLipschitzGrad_slice₁`,
  `Optimization.hasLipschitzGrad_slice₂`.
- **Witnesses & sharpness**: `Optimization.blockPartialGradient_quadratic_witness`,
  `Optimization.exists_slice_convexOn_not_convexOn`.
-/

public section

open Set
open scoped Gradient InnerProductSpace RealInnerProductSpace

namespace Optimization

section BlockPartialGradients

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- First-block partial gradient `∇ (u ↦ f (WithLp.toLp 2 (u, y))) x` of a scalar function `f`
on `WithLp 2 (E₁ × E₂)`. -/
noncomputable def partialGrad₁ (f : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) (y : E₂) : E₁ :=
  ∇ (fun u : E₁ ↦ f (WithLp.toLp 2 (u, y))) x

omit [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] in
/-- Definitional unfolding of `Optimization.partialGrad₁`. -/
theorem partialGrad₁_def (f : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) (y : E₂) :
    partialGrad₁ f x y = ∇ (fun u : E₁ ↦ f (WithLp.toLp 2 (u, y))) x := by rfl

omit [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] in
@[simp]
theorem partialGrad₁_const (c : ℝ) (x : E₁) (y : E₂) :
    partialGrad₁ (fun _ : WithLp 2 (E₁ × E₂) ↦ c) x y = 0 := by
  rw [partialGrad₁_def, gradient]
  simp

/-- Second-block partial gradient `∇ (v ↦ f (WithLp.toLp 2 (x, v))) y` of a scalar function `f`
on `WithLp 2 (E₁ × E₂)`. -/
noncomputable def partialGrad₂ (f : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) (y : E₂) : E₂ :=
  ∇ (fun v : E₂ ↦ f (WithLp.toLp 2 (x, v))) y

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁] in
/-- Definitional unfolding of `Optimization.partialGrad₂`. -/
theorem partialGrad₂_def (f : WithLp 2 (E₁ × E₂) → ℝ) (x : E₁) (y : E₂) :
    partialGrad₂ f x y = ∇ (fun v : E₂ ↦ f (WithLp.toLp 2 (x, v))) y := by rfl

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁] in
@[simp]
theorem partialGrad₂_const (c : ℝ) (x : E₁) (y : E₂) :
    partialGrad₂ (fun _ : WithLp 2 (E₁ × E₂) ↦ c) x y = 0 := by
  rw [partialGrad₂_def, gradient]
  simp

omit [CompleteSpace E₁] [CompleteSpace E₂] in
private noncomputable def inlL2 : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x, (0 : E₂))
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; ext <;> simp }
    1 fun x ↦ by
      have hsq : ‖WithLp.toLp 2 (x, (0 : E₂))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      have hnorm : ‖WithLp.toLp 2 (x, (0 : E₂))‖ = ‖x‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (x, (0 : E₂))), norm_nonneg x]
      simp [hnorm]

omit [CompleteSpace E₁] [CompleteSpace E₂] in
private noncomputable def inrL2 : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 ((0 : E₁), y)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; ext <;> simp }
    1 fun y ↦ by
      have hsq : ‖WithLp.toLp 2 ((0 : E₁), y)‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      have hnorm : ‖WithLp.toLp 2 ((0 : E₁), y)‖ = ‖y‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : E₁), y)), norm_nonneg y]
      simp [hnorm]

omit [CompleteSpace E₁] [CompleteSpace E₂] in
private lemma hasFDerivAt_toLp_fst (x : E₁) (y : E₂) :
    HasFDerivAt (fun u : E₁ ↦ WithLp.toLp 2 (u, y)) (inlL2 (E₁ := E₁) (E₂ := E₂)) x := by
  have hmap : (fun u : E₁ ↦ WithLp.toLp 2 (u, y)) =
      fun u : E₁ ↦ inlL2 (E₁ := E₁) (E₂ := E₂) u + WithLp.toLp 2 ((0 : E₁), y) := by
    ext u; apply WithLp.ofLp_injective 2; ext <;> simp [inlL2]
  rw [hmap]
  exact (inlL2 (E₁ := E₁) (E₂ := E₂)).hasFDerivAt.add_const _

omit [CompleteSpace E₁] [CompleteSpace E₂] in
private lemma hasFDerivAt_toLp_snd (x : E₁) (y : E₂) :
    HasFDerivAt (fun v : E₂ ↦ WithLp.toLp 2 (x, v)) (inrL2 (E₁ := E₁) (E₂ := E₂)) y := by
  have hmap : (fun v : E₂ ↦ WithLp.toLp 2 (x, v)) =
      fun v : E₂ ↦ inrL2 (E₁ := E₁) (E₂ := E₂) v + WithLp.toLp 2 (x, (0 : E₂)) := by
    ext v; apply WithLp.ofLp_injective 2; ext <;> simp [inrL2]
  rw [hmap]
  exact (inrL2 (E₁ := E₁) (E₂ := E₂)).hasFDerivAt.add_const _

private lemma hasGradientAt_slice₁ {f : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 (x, y))) :
    HasGradientAt (fun u : E₁ ↦ f (WithLp.toLp 2 (u, y)))
      (∇ f (WithLp.toLp 2 (x, y))).fst x := by
  have hcomp := hf.hasGradientAt.hasFDerivAt.comp x (hasFDerivAt_toLp_fst x y)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext h
  change ⟪∇ f (WithLp.toLp 2 (x, y)), WithLp.toLp 2 (h, (0 : E₂))⟫_ℝ =
    ⟪(∇ f (WithLp.toLp 2 (x, y))).fst, h⟫_ℝ
  rw [WithLp.prod_inner_apply]
  simp

private lemma hasGradientAt_slice₂ {f : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 (x, y))) :
    HasGradientAt (fun v : E₂ ↦ f (WithLp.toLp 2 (x, v)))
      (∇ f (WithLp.toLp 2 (x, y))).snd y := by
  have hcomp := hf.hasGradientAt.hasFDerivAt.comp y (hasFDerivAt_toLp_snd x y)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext h
  change ⟪∇ f (WithLp.toLp 2 (x, y)), WithLp.toLp 2 ((0 : E₁), h)⟫_ℝ =
    ⟪(∇ f (WithLp.toLp 2 (x, y))).snd, h⟫_ℝ
  rw [WithLp.prod_inner_apply]
  simp

/-- When `f` is Fréchet differentiable at `(x, y)`, `partialGrad₁ f x y` equals the first
component of `∇ f (WithLp.toLp 2 (x, y))`. -/
theorem partialGrad₁_eq_fst {f : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 (x, y))) :
    partialGrad₁ f x y = (∇ f (WithLp.toLp 2 (x, y))).fst :=
  (hasGradientAt_slice₁ hf).gradient

/-- When `f` is Fréchet differentiable at `(x, y)`, `partialGrad₂ f x y` equals the second
component of `∇ f (WithLp.toLp 2 (x, y))`. -/
theorem partialGrad₂_eq_snd {f : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 (x, y))) :
    partialGrad₂ f x y = (∇ f (WithLp.toLp 2 (x, y))).snd :=
  (hasGradientAt_slice₂ hf).gradient

/-- Pythagorean norm identity `‖∇ f (WithLp.toLp 2 (x, y))‖ ^ 2 = ‖partialGrad₁ f x y‖ ^ 2 +
‖partialGrad₂ f x y‖ ^ 2` when `f` is Fréchet differentiable at `(x, y)`. -/
theorem norm_grad_sq_eq_partialGrad {f : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 (x, y))) :
    ‖∇ f (WithLp.toLp 2 (x, y))‖ ^ 2 = ‖partialGrad₁ f x y‖ ^ 2 + ‖partialGrad₂ f x y‖ ^ 2 := by
  rw [partialGrad₁_eq_fst hf, partialGrad₂_eq_snd hf, WithLp.prod_norm_sq_eq_of_L2]

/-- First-order Fermat optimality on `WithLp 2 (E₁ × E₂)` (full gradient form): if `f` is Fréchet
differentiable at a global minimizer `(xStar, yStar)`, then
`∇ f (WithLp.toLp 2 (xStar, yStar)) = 0`. -/
theorem grad_eq_zero_of_forall_le {f : WithLp 2 (E₁ × E₂) → ℝ} {xStar : E₁} {yStar : E₂}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 (xStar, yStar)))
    (hmin : ∀ x y, f (WithLp.toLp 2 (xStar, yStar)) ≤ f (WithLp.toLp 2 (x, y))) :
    ∇ f (WithLp.toLp 2 (xStar, yStar)) = 0 := by
  have hmin_univ : IsMinOn f univ (WithLp.toLp 2 (xStar, yStar)) :=
    isMinOn_univ_iff.mpr fun z ↦ hmin z.fst z.snd
  have hloc : IsLocalMin f (WithLp.toLp 2 (xStar, yStar)) :=
    hmin_univ.isLocalMin Filter.univ_mem
  have hfderiv :
      HasFDerivAt f
        (InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂)) (∇ f (WithLp.toLp 2 (xStar, yStar))))
        (WithLp.toLp 2 (xStar, yStar)) :=
    hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  exact (InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂))).map_eq_zero_iff.mp
    (hloc.hasFDerivAt_eq_zero hfderiv)

/-- First-order Fermat optimality on `WithLp 2 (E₁ × E₂)` (block partial-gradient form): if `f` is
Fréchet differentiable at a global minimizer `(xStar, yStar)`, then both block partial gradients
`partialGrad₁ f xStar yStar` and `partialGrad₂ f xStar yStar` vanish. -/
theorem partialGrad_eq_zero_of_forall_le {f : WithLp 2 (E₁ × E₂) → ℝ} {xStar : E₁} {yStar : E₂}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 (xStar, yStar)))
    (hmin : ∀ x y, f (WithLp.toLp 2 (xStar, yStar)) ≤ f (WithLp.toLp 2 (x, y))) :
    partialGrad₁ f xStar yStar = 0 ∧ partialGrad₂ f xStar yStar = 0 := by
  have h0 := grad_eq_zero_of_forall_le hf hmin
  refine ⟨?_, ?_⟩
  · rw [partialGrad₁_eq_fst hf, h0]
    rfl
  · rw [partialGrad₂_eq_snd hf, h0]
    rfl

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [InnerProductSpace ℝ E₂] [CompleteSpace E₂] in
private lemma norm_withLp_prod_sub_le (x x' : E₁) (y y' : E₂) :
    ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x', y')‖ ≤ ‖x - x'‖ + ‖y - y'‖ := by
  have hsq : ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x', y')‖ ^ 2 ≤ (‖x - x'‖ + ‖y - y'‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 ≤ (‖x - x'‖ + ‖y - y'‖) ^ 2
    nlinarith [norm_nonneg (x - x'), norm_nonneg (y - y')]
  exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [InnerProductSpace ℝ E₂] [CompleteSpace E₂] in
private lemma norm_fst_le_withLp {z : WithLp 2 (E₁ × E₂)} : ‖z.fst‖ ≤ ‖z‖ := by
  have hsq : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖z.snd‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [InnerProductSpace ℝ E₂] [CompleteSpace E₂] in
private lemma norm_snd_le_withLp {z : WithLp 2 (E₁ × E₂)} : ‖z.snd‖ ≤ ‖z‖ := by
  have hsq : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖z.fst‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Joint Lipschitz continuity of `partialGrad₁ f` under `TauCeti.HasLipschitzGrad M f (∇ f)`. -/
theorem norm_partialGrad₁_sub_le {M : ℝ} {f : WithLp 2 (E₁ × E₂) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f (∇ f)) (x x' : E₁) (y y' : E₂) :
    ‖partialGrad₁ f x y - partialGrad₁ f x' y'‖ ≤ M * (‖x - x'‖ + ‖y - y'‖) := by
  rw [partialGrad₁_eq_fst (hsmooth.hasFDerivAt _).differentiableAt,
    partialGrad₁_eq_fst (hsmooth.hasFDerivAt _).differentiableAt]
  have h1 : ‖(∇ f (WithLp.toLp 2 (x, y))).fst - (∇ f (WithLp.toLp 2 (x', y'))).fst‖ =
      ‖(∇ f (WithLp.toLp 2 (x, y)) - ∇ f (WithLp.toLp 2 (x', y'))).fst‖ := rfl
  rw [h1]
  calc ‖(∇ f (WithLp.toLp 2 (x, y)) - ∇ f (WithLp.toLp 2 (x', y'))).fst‖
      ≤ ‖∇ f (WithLp.toLp 2 (x, y)) - ∇ f (WithLp.toLp 2 (x', y'))‖ := norm_fst_le_withLp
    _ ≤ M * ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x', y')‖ := hsmooth.lipschitz _ _
    _ ≤ M * (‖x - x'‖ + ‖y - y'‖) :=
        mul_le_mul_of_nonneg_left (norm_withLp_prod_sub_le x x' y y') hsmooth.nonneg

/-- Joint Lipschitz continuity of `partialGrad₂ f` under `TauCeti.HasLipschitzGrad M f (∇ f)`. -/
theorem norm_partialGrad₂_sub_le {M : ℝ} {f : WithLp 2 (E₁ × E₂) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f (∇ f)) (x x' : E₁) (y y' : E₂) :
    ‖partialGrad₂ f x y - partialGrad₂ f x' y'‖ ≤ M * (‖x - x'‖ + ‖y - y'‖) := by
  rw [partialGrad₂_eq_snd (hsmooth.hasFDerivAt _).differentiableAt,
    partialGrad₂_eq_snd (hsmooth.hasFDerivAt _).differentiableAt]
  have h1 : ‖(∇ f (WithLp.toLp 2 (x, y))).snd - (∇ f (WithLp.toLp 2 (x', y'))).snd‖ =
      ‖(∇ f (WithLp.toLp 2 (x, y)) - ∇ f (WithLp.toLp 2 (x', y'))).snd‖ := rfl
  rw [h1]
  calc ‖(∇ f (WithLp.toLp 2 (x, y)) - ∇ f (WithLp.toLp 2 (x', y'))).snd‖
      ≤ ‖∇ f (WithLp.toLp 2 (x, y)) - ∇ f (WithLp.toLp 2 (x', y'))‖ := norm_snd_le_withLp
    _ ≤ M * ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x', y')‖ := hsmooth.lipschitz _ _
    _ ≤ M * (‖x - x'‖ + ‖y - y'‖) :=
        mul_le_mul_of_nonneg_left (norm_withLp_prod_sub_le x x' y y') hsmooth.nonneg

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Slice inheritance of `ConvexOn` on the first block `E₁`. -/
theorem convexOn_slice₁ {f : WithLp 2 (E₁ × E₂) → ℝ}
    (hf : ConvexOn ℝ univ f) (y : E₂) :
    ConvexOn ℝ univ (fun u : E₁ ↦ f (WithLp.toLp 2 (u, y))) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hlin : a • WithLp.toLp 2 (u, y) + b • WithLp.toLp 2 (v, y) =
      WithLp.toLp 2 (a • u + b • v, y) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [← add_smul, hab]
  simpa only [hlin] using
    hf.2 (mem_univ (WithLp.toLp 2 (u, y))) (mem_univ (WithLp.toLp 2 (v, y))) ha hb hab

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Slice inheritance of `ConvexOn` on the second block `E₂`. -/
theorem convexOn_slice₂ {f : WithLp 2 (E₁ × E₂) → ℝ}
    (hf : ConvexOn ℝ univ f) (x : E₁) :
    ConvexOn ℝ univ (fun v : E₂ ↦ f (WithLp.toLp 2 (x, v))) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hlin : a • WithLp.toLp 2 (x, u) + b • WithLp.toLp 2 (x, v) =
      WithLp.toLp 2 (x, a • u + b • v) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [← add_smul, hab]
  simpa only [hlin] using
    hf.2 (mem_univ (WithLp.toLp 2 (x, u))) (mem_univ (WithLp.toLp 2 (x, v))) ha hb hab

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Slice inheritance of `StrongConvexOn` on the first block `E₁`. -/
theorem strongConvexOn_slice₁ {m : ℝ} {f : WithLp 2 (E₁ × E₂) → ℝ}
    (hf : StrongConvexOn univ m f) (y : E₂) :
    StrongConvexOn univ m (fun u : E₁ ↦ f (WithLp.toLp 2 (u, y))) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hlin : a • WithLp.toLp 2 (u, y) + b • WithLp.toLp 2 (v, y) =
      WithLp.toLp 2 (a • u + b • v, y) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [← add_smul, hab]
  have hdist : ‖WithLp.toLp 2 (u, y) - WithLp.toLp 2 (v, y)‖ = ‖u - v‖ := by
    have hsq : ‖WithLp.toLp 2 (u, y) - WithLp.toLp 2 (v, y)‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖u - v‖ ^ 2 + ‖y - y‖ ^ 2 = ‖u - v‖ ^ 2
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (u, y) - WithLp.toLp 2 (v, y)), norm_nonneg (u - v)]
  have hsc := hf.2 (mem_univ (WithLp.toLp 2 (u, y))) (mem_univ (WithLp.toLp 2 (v, y))) ha hb hab
  simpa only [hlin, hdist] using hsc

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Slice inheritance of `StrongConvexOn` on the second block `E₂`. -/
theorem strongConvexOn_slice₂ {m : ℝ} {f : WithLp 2 (E₁ × E₂) → ℝ}
    (hf : StrongConvexOn univ m f) (x : E₁) :
    StrongConvexOn univ m (fun v : E₂ ↦ f (WithLp.toLp 2 (x, v))) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hlin : a • WithLp.toLp 2 (x, u) + b • WithLp.toLp 2 (x, v) =
      WithLp.toLp 2 (x, a • u + b • v) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [← add_smul, hab]
  have hdist : ‖WithLp.toLp 2 (x, u) - WithLp.toLp 2 (x, v)‖ = ‖u - v‖ := by
    have hsq : ‖WithLp.toLp 2 (x, u) - WithLp.toLp 2 (x, v)‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖x - x‖ ^ 2 + ‖u - v‖ ^ 2 = ‖u - v‖ ^ 2
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (x, u) - WithLp.toLp 2 (x, v)), norm_nonneg (u - v)]
  have hsc := hf.2 (mem_univ (WithLp.toLp 2 (x, u))) (mem_univ (WithLp.toLp 2 (x, v))) ha hb hab
  simpa only [hlin, hdist] using hsc

/-- Slice inheritance of `TauCeti.HasLipschitzGrad` on the first block `E₁`. -/
theorem hasLipschitzGrad_slice₁ {M : ℝ} {f : WithLp 2 (E₁ × E₂) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f (∇ f)) (y : E₂) :
    TauCeti.HasLipschitzGrad M (fun u : E₁ ↦ f (WithLp.toLp 2 (u, y)))
      (fun u : E₁ ↦ partialGrad₁ f u y) := by
  refine ⟨hsmooth.nonneg, fun u ↦ ?_, fun u v ↦ ?_⟩
  · have hg := hasGradientAt_slice₁ (hsmooth.hasFDerivAt (WithLp.toLp 2 (u, y))).differentiableAt
    dsimp only
    rw [partialGrad₁_eq_fst (hsmooth.hasFDerivAt (WithLp.toLp 2 (u, y))).differentiableAt]
    exact hg.hasFDerivAt
  · simpa using norm_partialGrad₁_sub_le hsmooth u v y y

/-- Slice inheritance of `TauCeti.HasLipschitzGrad` on the second block `E₂`. -/
theorem hasLipschitzGrad_slice₂ {M : ℝ} {f : WithLp 2 (E₁ × E₂) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f (∇ f)) (x : E₁) :
    TauCeti.HasLipschitzGrad M (fun v : E₂ ↦ f (WithLp.toLp 2 (x, v)))
      (fun v : E₂ ↦ partialGrad₂ f x v) := by
  refine ⟨hsmooth.nonneg, fun v ↦ ?_, fun u v ↦ ?_⟩
  · have hg := hasGradientAt_slice₂ (hsmooth.hasFDerivAt (WithLp.toLp 2 (x, v))).differentiableAt
    dsimp only
    rw [partialGrad₂_eq_snd (hsmooth.hasFDerivAt (WithLp.toLp 2 (x, v))).differentiableAt]
    exact hg.hasFDerivAt
  · simpa using norm_partialGrad₂_sub_le hsmooth x x u v

end BlockPartialGradients

section Witnesses

/-- Concrete anisotropic quadratic witness on `WithLp 2 (ℝ × ℝ)`: for
`f (x, y) = x ^ 2 + 2 * y ^ 2`, the block partial gradients are `partialGrad₁ f x y = 2 * x` and
`partialGrad₂ f x y = 4 * y`, and `f` is `2`-strongly convex with `4`-Lipschitz gradient. -/
theorem blockPartialGradient_quadratic_witness :
    let f : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.fst ^ 2 + 2 * z.snd ^ 2
    (∀ x y : ℝ, partialGrad₁ f x y = 2 * x) ∧
      (∀ x y : ℝ, partialGrad₂ f x y = 4 * y) ∧
      StrongConvexOn univ 2 f ∧
      TauCeti.HasLipschitzGrad 4 f (∇ f) := by
  dsimp only
  let f : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.fst ^ 2 + 2 * z.snd ^ 2
  have hgrad_at : ∀ z : WithLp 2 (ℝ × ℝ),
      HasGradientAt f (WithLp.toLp 2 (2 * z.fst, 4 * z.snd)) z := fun z ↦ by
    have hfst : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) (WithLp.fstL 2 ℝ ℝ ℝ) z :=
      (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
    have hsnd : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.snd) (WithLp.sndL 2 ℝ ℝ ℝ) z :=
      (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
    have h1 : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst ^ 2)
        ((2 * z.fst) • WithLp.fstL 2 ℝ ℝ ℝ) z := by
      simpa [two_mul, mul_comm] using hfst.pow 2
    have h2 : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ 2 * w.snd ^ 2)
        ((4 * z.snd) • WithLp.sndL 2 ℝ ℝ ℝ) z := by
      have h2' := (hsnd.pow 2).const_mul (2 : ℝ)
      refine h2'.congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h1.add h2).congr_fderiv ?_
    ext v
    simp [WithLp.prod_inner_apply]
    ring
  have hgrad : ∀ z : WithLp 2 (ℝ × ℝ), ∇ f z = WithLp.toLp 2 (2 * z.fst, 4 * z.snd) :=
    fun z ↦ (hgrad_at z).gradient
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, ?_, ?_⟩
  · rw [partialGrad₁_eq_fst (hgrad_at _).differentiableAt, hgrad]; rfl
  · rw [partialGrad₂_eq_snd (hgrad_at _).differentiableAt, hgrad]; rfl
  · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hnorm_sq : ‖u - v‖ ^ 2 = (u.fst - v.fst) ^ 2 + (u.snd - v.snd) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    have hcomb_fst : (a • u + b • v).fst = a * u.fst + b * v.fst := rfl
    have hcomb_snd : (a • u + b • v).snd = a * u.snd + b * v.snd := rfl
    dsimp only [f]
    rw [hcomb_fst, hcomb_snd, hnorm_sq]
    have ha_eq : a = 1 - b := by linarith
    have h1b : 0 ≤ 1 - b := by linarith
    rw [ha_eq]
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg h1b hb) (sq_nonneg (u.snd - v.snd)),
      sq_nonneg (u.fst - v.fst), sq_nonneg (u.snd - v.snd)]
  · refine ⟨by norm_num, fun z ↦ ?_, fun u v ↦ ?_⟩
    · rw [hgrad z]
      exact (hgrad_at z).hasFDerivAt
    · rw [hgrad u, hgrad v]
      have hsq : ‖WithLp.toLp 2 (2 * u.fst, 4 * u.snd) -
            WithLp.toLp 2 (2 * v.fst, 4 * v.snd)‖ ^ 2 ≤ (4 * ‖u - v‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs]
        change (2 * u.fst - 2 * v.fst) ^ 2 + (4 * u.snd - 4 * v.snd) ^ 2 ≤
          4 ^ 2 * ((u.fst - v.fst) ^ 2 + (u.snd - v.snd) ^ 2)
        nlinarith [sq_nonneg (u.fst - v.fst), sq_nonneg (u.snd - v.snd)]
      exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg _))

/-- Sharpness counterexample showing that coordinatewise convexity on all slices does not imply
joint convexity on `WithLp 2 (ℝ × ℝ)`: the bilinear saddle function `f (x, y) = x * y` is affine
(hence convex) along every horizontal and vertical slice, yet is not jointly convex. -/
theorem exists_slice_convexOn_not_convexOn :
    let f : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.fst * z.snd
    (∀ y, ConvexOn ℝ univ (fun x ↦ f (WithLp.toLp 2 (x, y)))) ∧
      (∀ x, ConvexOn ℝ univ (fun y ↦ f (WithLp.toLp 2 (x, y)))) ∧
      ¬ ConvexOn ℝ univ f := by
  dsimp only
  let f : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.fst * z.snd
  refine ⟨fun y ↦ ?_, fun x ↦ ?_, fun hconv ↦ ?_⟩
  · refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
    change (a * u + b * v) * y ≤ a * (u * y) + b * (v * y)
    exact le_of_eq (by ring)
  · refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
    change x * (a * u + b * v) ≤ a * (x * u) + b * (x * v)
    exact le_of_eq (by ring)
  · have h := hconv.2 (mem_univ (WithLp.toLp 2 ((1 : ℝ), (-1 : ℝ))))
      (mem_univ (WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ))))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hcomb : (1 / 2 : ℝ) • WithLp.toLp 2 ((1 : ℝ), (-1 : ℝ)) +
        (1 / 2 : ℝ) • WithLp.toLp 2 ((-1 : ℝ), (1 : ℝ)) =
        WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) := by
      apply WithLp.ofLp_injective 2
      ext <;> norm_num
    rw [hcomb] at h
    change (0 : ℝ) * 0 ≤ (1 / 2 : ℝ) * (1 * -1) + (1 / 2 : ℝ) * (-1 * 1) at h
    norm_num at h

end Witnesses

end Optimization
