/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import PaperLib.Optimization.Nonconvex.WeaklyConvex

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Affine and Nonlinear Constraint Completion in Hilbert Spaces

Affine and nonlinear constraint-completion lifts on $L^2$-product Hilbert spaces
`WithLp 2 (E₁ × E₂)`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Affine constraint-completion lift (`PaperLib.Optimization.affineLift`,
   `PaperLib.Optimization.affineLiftLinear`)**: lifting `θ ↦ WithLp.toLp 2 (θ, T θ + q)` into
   `WithLp 2 (E₁ × E₂)`, two-sided quadratic norm bounds and operator norm bound
   `‖affineLiftLinear T‖ ≤ √(1 + ‖T‖ ^ 2)`, exact pullback Fréchet derivative via `T.adjoint`,
   preservation of domain-restricted and global `PaperLib.Optimization.IsLipschitzGradOn` with
   constant `(1 + ‖T‖ ^ 2) * L`, and preservation of convexity and nonnegative strong convexity.
2. **Sharpness of `(1 + ‖T‖ ^ 2) * L`
   (`PaperLib.Optimization.isLipschitzGradOn_comp_affineLift_sharp`)**: on any nontrivial real
   Hilbert space `E`, `T = c • id` (`c ≥ 0`), `q = 0`, and `f x = L / 2 * ‖x‖ ^ 2` (`L > 0`)
   attain `‖gLift θ₁ - gLift θ₂‖ = ((1 + ‖T‖ ^ 2) * L) * ‖θ₁ - θ₂‖` everywhere, and no smaller
   constant `L' < (1 + ‖T‖ ^ 2) * L` yields a valid Lipschitz gradient constant for
   `θ ↦ f (affineLift T 0 θ)`.
3. **Nonlinear completion convexity
   (`PaperLib.Optimization.convexOn_comp_completion_of_inner_nonneg`,
   `PaperLib.Optimization.convexOn_comp_completion_of_convex_nonneg`,
   `PaperLib.Optimization.convexOn_comp_completion_of_concave_nonpos`)**: first-order inner-product
   monotonicity criterion ensuring convexity of `θ ↦ f (WithLp.toLp 2 (θ, p θ))` for nonlinear
   completions `p`, together with coordinatewise `EuclideanSpace ℝ ι` cases (convex `p` with
   nonnegative vertical gradient, and concave `p` with nonpositive vertical gradient), plus a
   private sharpness check showing the gradient-sign condition cannot be omitted.

## Main definitions

* `PaperLib.Optimization.affineLift`: affine lift `θ ↦ WithLp.toLp 2 (θ, T θ + q)`.
* `PaperLib.Optimization.affineLiftLinear`: linear part `θ ↦ WithLp.toLp 2 (θ, T θ)`.

## Main results

* `PaperLib.Optimization.norm_affineLiftLinear_sq_eq`,
  `PaperLib.Optimization.norm_sq_le_norm_affineLiftLinear_sq`,
  `PaperLib.Optimization.norm_affineLiftLinear_sq_le`,
  `PaperLib.Optimization.opNorm_affineLiftLinear_le`,
  `PaperLib.Optimization.hasFDerivAt_affineLift`: norm bounds and Fréchet derivative.
* `PaperLib.Optimization.convexOn_comp_affineLift_on`,
  `PaperLib.Optimization.convexOn_comp_affineLift`,
  `PaperLib.Optimization.strongConvexOn_comp_affineLift_on`,
  `PaperLib.Optimization.strongConvexOn_comp_affineLift`: convexity and nonnegative strong
  convexity preservation.
* `PaperLib.Optimization.adjoint_affineLiftLinear`,
  `PaperLib.Optimization.hasFDerivAt_comp_affineLift`,
  `PaperLib.Optimization.isLipschitzGradOn_comp_affineLift`,
  `PaperLib.Optimization.isLipschitzGradOn_univ_comp_affineLift`,
  `PaperLib.Optimization.isLipschitzGradOn_comp_affineLift_sharp`: Hilbert adjoint, pullback
  smoothness preservation, and sharpness of `(1 + ‖T‖ ^ 2) * L`.
* `PaperLib.Optimization.convexOn_comp_completion_of_inner_nonneg`,
  `PaperLib.Optimization.convexOn_comp_completion_of_convex_nonneg`,
  `PaperLib.Optimization.convexOn_comp_completion_of_concave_nonpos`: nonlinear completion
  convexity criteria.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI: `10.1017/cbo9780511804441`.
* Y. Nesterov, *Introductory Lectures on Convex Optimization*, Springer, 2004,
  DOI: `10.1007/978-1-4419-8853-9`.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, DOI: `10.1007/978-3-319-48311-5`.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017,
  DOI: `10.1137/1.9781611974997`.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Affine Constraint-Completion Lift on Normed Spaces -/

section AffineLiftNormed

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Affine constraint-completion lift `θ ↦ WithLp.toLp 2 (θ, T θ + q)` into
`WithLp 2 (E₁ × E₂)`. -/
@[expose]
def affineLift (T : E₁ →L[ℝ] E₂) (q : E₂) (θ : E₁) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (θ, T θ + q)

/-- Definitional unfolding of `PaperLib.Optimization.affineLift`. -/
theorem affineLift_def (T : E₁ →L[ℝ] E₂) (q : E₂) (θ : E₁) :
    affineLift T q θ = WithLp.toLp 2 (θ, T θ + q) := rfl

@[simp, grind =]
theorem affineLift_fst (T : E₁ →L[ℝ] E₂) (q : E₂) (θ : E₁) :
    (affineLift T q θ).fst = θ := rfl

@[simp, grind =]
theorem affineLift_snd (T : E₁ →L[ℝ] E₂) (q : E₂) (θ : E₁) :
    (affineLift T q θ).snd = T θ + q := rfl

/-- Linear part `θ ↦ WithLp.toLp 2 (θ, T θ)` of the affine lift as a continuous linear map
into `WithLp 2 (E₁ × E₂)`. -/
@[expose]
def affineLiftLinear (T : E₁ →L[ℝ] E₂) : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ E₁).prod T)

/-- Definitional unfolding of `PaperLib.Optimization.affineLiftLinear`. -/
theorem affineLiftLinear_def (T : E₁ →L[ℝ] E₂) :
    affineLiftLinear T =
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ E₁).prod T) := rfl

@[simp, grind =]
theorem affineLiftLinear_apply (T : E₁ →L[ℝ] E₂) (θ : E₁) :
    affineLiftLinear T θ = WithLp.toLp 2 (θ, T θ) := rfl

/-- Difference of two affine lifts equals the linear lift applied to the difference. -/
theorem affineLift_sub (T : E₁ →L[ℝ] E₂) (q : E₂) (θ₁ θ₂ : E₁) :
    affineLift T q θ₁ - affineLift T q θ₂ = affineLiftLinear T (θ₁ - θ₂) := by
  rw [WithLp.ext_iff]
  ext <;> simp [affineLift_def, map_sub]

/-- Affine combinations commute with `PaperLib.Optimization.affineLift`. -/
theorem affineLift_affine (T : E₁ →L[ℝ] E₂) (q : E₂) {a b : ℝ} (hab : a + b = 1)
    (θ₁ θ₂ : E₁) :
    affineLift T q (a • θ₁ + b • θ₂) = a • affineLift T q θ₁ + b • affineLift T q θ₂ := by
  rw [WithLp.ext_iff]
  ext
  · simp [affineLift_def]
  · simp only [affineLift_def, WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_smul,
      Prod.snd_add, Prod.smul_snd, map_add, map_smul, smul_add]
    have hq : a • q + b • q = q := by rw [← add_smul, hab, one_smul]
    calc a • T θ₁ + b • T θ₂ + q
        = a • T θ₁ + b • T θ₂ + (a • q + b • q) := by rw [hq]
      _ = a • T θ₁ + a • q + (b • T θ₂ + b • q) := by abel

/-- Exact $L^2$ norm-squared formula `‖affineLiftLinear T θ‖ ^ 2 = ‖θ‖ ^ 2 + ‖T θ‖ ^ 2`. -/
theorem norm_affineLiftLinear_sq_eq (T : E₁ →L[ℝ] E₂) (θ : E₁) :
    ‖affineLiftLinear T θ‖ ^ 2 = ‖θ‖ ^ 2 + ‖T θ‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Lower norm-squared bound `‖θ‖ ^ 2 ≤ ‖affineLiftLinear T θ‖ ^ 2`. -/
theorem norm_sq_le_norm_affineLiftLinear_sq (T : E₁ →L[ℝ] E₂) (θ : E₁) :
    ‖θ‖ ^ 2 ≤ ‖affineLiftLinear T θ‖ ^ 2 := by
  rw [norm_affineLiftLinear_sq_eq]
  linarith [sq_nonneg ‖T θ‖]

/-- Pointwise quadratic norm bound `‖affineLiftLinear T θ‖ ^ 2 ≤ (1 + ‖T‖ ^ 2) * ‖θ‖ ^ 2`. -/
theorem norm_affineLiftLinear_sq_le (T : E₁ →L[ℝ] E₂) (θ : E₁) :
    ‖affineLiftLinear T θ‖ ^ 2 ≤ (1 + ‖T‖ ^ 2) * ‖θ‖ ^ 2 := by
  rw [norm_affineLiftLinear_sq_eq]
  have hT : ‖T θ‖ ^ 2 ≤ (‖T‖ * ‖θ‖) ^ 2 := by
    gcongr
    exact T.le_opNorm θ
  nlinarith

/-- Operator norm bound `‖affineLiftLinear T‖ ≤ Real.sqrt (1 + ‖T‖ ^ 2)`. -/
theorem opNorm_affineLiftLinear_le (T : E₁ →L[ℝ] E₂) :
    ‖affineLiftLinear T‖ ≤ Real.sqrt (1 + ‖T‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun θ ↦ ?_
  have hnonneg : 0 ≤ Real.sqrt (1 + ‖T‖ ^ 2) * ‖θ‖ := by positivity
  rw [← Real.sqrt_sq hnonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact norm_affineLiftLinear_sq_le T θ

/-- Fréchet derivative of `affineLift T q` at any `θ : E₁` is `affineLiftLinear T`. -/
theorem hasFDerivAt_affineLift (T : E₁ →L[ℝ] E₂) (q : E₂) (θ : E₁) :
    HasFDerivAt (affineLift T q) (affineLiftLinear T) θ := by
  have heq : affineLift T q = fun x ↦ affineLiftLinear T x + WithLp.toLp 2 (0, q) := by
    ext x
    rw [WithLp.ext_iff]
    ext <;> simp [affineLift_def]
  rw [heq]
  exact (affineLiftLinear T).hasFDerivAt.add_const (WithLp.toLp 2 (0, q))

/-- Composition with `affineLift T q` preserves convexity on any convex domain `Ω₁` mapped into
`Ω`. -/
theorem convexOn_comp_affineLift_on (T : E₁ →L[ℝ] E₂) (q : E₂) {Ω₁ : Set E₁}
    {Ω : Set (WithLp 2 (E₁ × E₂))} (hΩ₁ : Convex ℝ Ω₁) (hmap : MapsTo (affineLift T q) Ω₁ Ω)
    {f : WithLp 2 (E₁ × E₂) → ℝ} (hf : ConvexOn ℝ Ω f) :
    ConvexOn ℝ Ω₁ (fun θ ↦ f (affineLift T q θ)) := by
  refine ⟨hΩ₁, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [affineLift_affine T q hab]
  exact hf.2 (hmap h₁) (hmap h₂) ha hb hab

/-- Composition with `affineLift T q` preserves global convexity on `Set.univ`. -/
theorem convexOn_comp_affineLift (T : E₁ →L[ℝ] E₂) (q : E₂) {f : WithLp 2 (E₁ × E₂) → ℝ}
    (hf : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (fun θ ↦ f (affineLift T q θ)) :=
  convexOn_comp_affineLift_on T q convex_univ (mapsTo_univ _ _) hf

/-- Composition with `affineLift T q` preserves `μ`-strong convexity on a convex set `Ω₁`
mapped into `Ω` whenever `0 ≤ μ`. -/
theorem strongConvexOn_comp_affineLift_on (T : E₁ →L[ℝ] E₂) (q : E₂) {μ : ℝ} (hμ : 0 ≤ μ)
    {Ω₁ : Set E₁} {Ω : Set (WithLp 2 (E₁ × E₂))} (hΩ₁ : Convex ℝ Ω₁)
    (hmap : MapsTo (affineLift T q) Ω₁ Ω) {f : WithLp 2 (E₁ × E₂) → ℝ}
    (hf : StrongConvexOn Ω μ f) :
    StrongConvexOn Ω₁ μ (fun θ ↦ f (affineLift T q θ)) := by
  refine ⟨hΩ₁, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [affineLift_affine T q hab]
  have hsc := hf.2 (hmap h₁) (hmap h₂) ha hb hab
  have hnorm : ‖θ₁ - θ₂‖ ^ 2 ≤ ‖affineLift T q θ₁ - affineLift T q θ₂‖ ^ 2 := by
    rw [affineLift_sub]
    exact norm_sq_le_norm_affineLiftLinear_sq T (θ₁ - θ₂)
  have hmul : μ / 2 * a * b * ‖θ₁ - θ₂‖ ^ 2 ≤
      μ / 2 * a * b * ‖affineLift T q θ₁ - affineLift T q θ₂‖ ^ 2 := by
    have hc : 0 ≤ μ / 2 * a * b := by positivity
    nlinarith
  simp only [smul_eq_mul] at hsc ⊢
  linarith

/-- Composition with `affineLift T q` preserves global `μ`-strong convexity on `Set.univ`
whenever `0 ≤ μ`. -/
theorem strongConvexOn_comp_affineLift (T : E₁ →L[ℝ] E₂) (q : E₂) {μ : ℝ} (hμ : 0 ≤ μ)
    {f : WithLp 2 (E₁ × E₂) → ℝ} (hf : StrongConvexOn univ μ f) :
    StrongConvexOn univ μ (fun θ ↦ f (affineLift T q θ)) :=
  strongConvexOn_comp_affineLift_on T q hμ convex_univ (mapsTo_univ _ _) hf

end AffineLiftNormed

/-! ### Pullback Gradients, Smoothness Preservation, and Sharpness on Hilbert Spaces -/

section AffineLiftHilbert

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Adjoint of `affineLiftLinear T`:
`(affineLiftLinear T).adjoint gx = (WithLp.ofLp gx).fst + T.adjoint (WithLp.ofLp gx).snd`. -/
theorem adjoint_affineLiftLinear (T : E₁ →L[ℝ] E₂) (gx : WithLp 2 (E₁ × E₂)) :
    (affineLiftLinear T).adjoint gx =
      (WithLp.ofLp gx).fst + T.adjoint (WithLp.ofLp gx).snd := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, affineLiftLinear_apply, WithLp.prod_inner_apply,
    WithLp.ofLp_toLp, inner_add_left, ContinuousLinearMap.adjoint_inner_left]

/-- Pullback Fréchet derivative under `affineLift T q`: if `f` has gradient `gx` at
`affineLift T q θ`, then `θ' ↦ f (affineLift T q θ')` has gradient
`(WithLp.ofLp gx).fst + T.adjoint (WithLp.ofLp gx).snd` at `θ`. -/
theorem hasFDerivAt_comp_affineLift (T : E₁ →L[ℝ] E₂) (q : E₂)
    {f : WithLp 2 (E₁ × E₂) → ℝ} {gx : WithLp 2 (E₁ × E₂)} {θ : E₁}
    (hf : HasFDerivAt f (innerSL ℝ gx) (affineLift T q θ)) :
    HasFDerivAt (fun θ' ↦ f (affineLift T q θ'))
      (innerSL ℝ ((WithLp.ofLp gx).fst + T.adjoint (WithLp.ofLp gx).snd)) θ := by
  have hcomp := hf.comp θ (hasFDerivAt_affineLift T q θ)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← adjoint_affineLiftLinear,
    ContinuousLinearMap.adjoint_inner_left]

/-- Domain-restricted Lipschitz gradient preservation under `affineLift T q`: if `f` has
`L`-Lipschitz gradient `grad` on `Ω` and `MapsTo (affineLift T q) Ω₁ Ω`, then
`θ ↦ f (affineLift T q θ)` has `((1 + ‖T‖ ^ 2) * L)`-Lipschitz gradient
`fun θ ↦ let gx := grad (affineLift T q θ); (WithLp.ofLp gx).fst + T.adjoint (WithLp.ofLp gx).snd`
on `Ω₁`. -/
theorem isLipschitzGradOn_comp_affineLift (T : E₁ →L[ℝ] E₂) (q : E₂) {L : ℝ}
    {f : WithLp 2 (E₁ × E₂) → ℝ} {grad : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)}
    {Ω₁ : Set E₁} {Ω : Set (WithLp 2 (E₁ × E₂))} (hmap : MapsTo (affineLift T q) Ω₁ Ω)
    (hf : IsLipschitzGradOn L f grad Ω) :
    IsLipschitzGradOn ((1 + ‖T‖ ^ 2) * L) (fun θ ↦ f (affineLift T q θ))
      (fun θ ↦ let gx := grad (affineLift T q θ)
        (WithLp.ofLp gx).fst + T.adjoint (WithLp.ofLp gx).snd) Ω₁ := by
  refine isLipschitzGradOn_iff.2 ⟨mul_nonneg (by positivity) hf.nonneg,
    fun θ hθ ↦ hasFDerivAt_comp_affineLift T q (hf.hasFDerivAt (hmap hθ)),
    fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
  dsimp only
  rw [← adjoint_affineLiftLinear, ← adjoint_affineLiftLinear, ← map_sub]
  have h1 : ‖(affineLiftLinear T).adjoint (grad (affineLift T q θ₁) - grad (affineLift T q θ₂))‖ ≤
      ‖(affineLiftLinear T).adjoint‖ * ‖grad (affineLift T q θ₁) - grad (affineLift T q θ₂)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖grad (affineLift T q θ₁) - grad (affineLift T q θ₂)‖ ≤
      L * ‖affineLift T q θ₁ - affineLift T q θ₂‖ :=
    hf.lipschitz (hmap h₁) (hmap h₂)
  have h3 : ‖affineLift T q θ₁ - affineLift T q θ₂‖ ≤ ‖affineLiftLinear T‖ * ‖θ₁ - θ₂‖ := by
    rw [affineLift_sub]
    exact ContinuousLinearMap.le_opNorm _ _
  have hadj : ‖(affineLiftLinear T).adjoint‖ = ‖affineLiftLinear T‖ :=
    ContinuousLinearMap.adjoint.norm_map (affineLiftLinear T)
  have hnorm_sq : ‖affineLiftLinear T‖ ^ 2 ≤ 1 + ‖T‖ ^ 2 := by
    have hle := opNorm_affineLiftLinear_le T
    have hsq := mul_self_le_mul_self (ContinuousLinearMap.opNorm_nonneg _) hle
    rwa [← sq, Real.mul_self_sqrt (by positivity)] at hsq
  calc
    ‖(affineLiftLinear T).adjoint (grad (affineLift T q θ₁) - grad (affineLift T q θ₂))‖
      ≤ ‖affineLiftLinear T‖ * (L * (‖affineLiftLinear T‖ * ‖θ₁ - θ₂‖)) := by
          rw [hadj] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left h3 hf.nonneg))
            (ContinuousLinearMap.opNorm_nonneg _))
    _ = ‖affineLiftLinear T‖ ^ 2 * L * ‖θ₁ - θ₂‖ := by ring
    _ ≤ (1 + ‖T‖ ^ 2) * L * ‖θ₁ - θ₂‖ := by
          gcongr
          exact hf.nonneg

/-- Global Lipschitz gradient preservation under `affineLift T q` on `Set.univ`: if `f`
satisfies `IsLipschitzGradOn L f grad univ`, then `θ ↦ f (affineLift T q θ)` satisfies
`IsLipschitzGradOn ((1 + ‖T‖ ^ 2) * L)` with gradient
`fun θ ↦ let gx := grad (affineLift T q θ); (WithLp.ofLp gx).fst + T.adjoint (WithLp.ofLp gx).snd`
on `Set.univ`. -/
theorem isLipschitzGradOn_univ_comp_affineLift (T : E₁ →L[ℝ] E₂) (q : E₂) {L : ℝ}
    {f : WithLp 2 (E₁ × E₂) → ℝ} {grad : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)}
    (hf : IsLipschitzGradOn L f grad univ) :
    IsLipschitzGradOn ((1 + ‖T‖ ^ 2) * L) (fun θ ↦ f (affineLift T q θ))
      (fun θ ↦ let gx := grad (affineLift T q θ)
        (WithLp.ofLp gx).fst + T.adjoint (WithLp.ofLp gx).snd) univ :=
  isLipschitzGradOn_comp_affineLift T q (mapsTo_univ _ _) hf

/-- Sharpness of the smoothness factor `(1 + ‖T‖ ^ 2) * L`: on any nontrivial real Hilbert space
`E`, taking `T = c • ContinuousLinearMap.id ℝ E` (`0 ≤ c`), `q = 0`, `f x = L / 2 * ‖x‖ ^ 2`
(`0 < L`), and `grad x = L • x`, we have `‖T‖ = c`, `f` is globally `L`-smooth, `f ∘ affineLift T 0`
is globally `((1 + ‖T‖ ^ 2) * L)`-smooth with gradient `gLift`, `gLift` attains the exact
Lipschitz constant `(1 + ‖T‖ ^ 2) * L` on every pair `θ₁, θ₂ : E`, and no smaller constant
`L' < (1 + ‖T‖ ^ 2) * L` yields a valid Lipschitz gradient constant for `f ∘ affineLift T 0`. -/
theorem isLipschitzGradOn_comp_affineLift_sharp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) :
    let T : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
    let f : WithLp 2 (E × E) → ℝ := fun x ↦ L / 2 * ‖x‖ ^ 2
    let grad : WithLp 2 (E × E) → WithLp 2 (E × E) := fun x ↦ L • x
    let gLift : E → E := fun θ ↦
      let gx := grad (affineLift T 0 θ)
      (WithLp.ofLp gx).fst + T.adjoint (WithLp.ofLp gx).snd
    ‖T‖ = c ∧
      IsLipschitzGradOn L f grad univ ∧
      IsLipschitzGradOn ((1 + ‖T‖ ^ 2) * L) (fun θ ↦ f (affineLift T 0 θ)) gLift univ ∧
      (∀ θ₁ θ₂ : E, ‖gLift θ₁ - gLift θ₂‖ = ((1 + ‖T‖ ^ 2) * L) * ‖θ₁ - θ₂‖) ∧
      ∀ L' : ℝ, L' < (1 + ‖T‖ ^ 2) * L →
        ¬ ∃ g' : E → E, IsLipschitzGradOn L' (fun θ ↦ f (affineLift T 0 θ)) g' univ := by
  intro T f grad gLift
  have hTnorm : ‖T‖ = c := by
    simp only [T, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hc]
  have hf : IsLipschitzGradOn L f grad univ := by
    refine isLipschitzGradOn_iff.2 ⟨hL.le, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · have hsq : HasFDerivAt (fun z : WithLp 2 (E × E) ↦ ‖z‖ ^ 2) (2 • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have hsc := hsq.const_smul (L / 2)
      refine hsc.congr_fderiv ?_
      ext v
      simp only [grad, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
        smul_eq_mul, real_inner_smul_left]
      ring
    · simp only [grad, ← smul_sub, norm_smul, Real.norm_of_nonneg hL.le]
      rfl
  have hcomp := isLipschitzGradOn_univ_comp_affineLift T 0 hf
  have hAdj : T.adjoint = T := by
    apply ContinuousLinearMap.ext
    intro x
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [T, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right]
  have hgLift_eq : ∀ θ : E, gLift θ = ((1 + ‖T‖ ^ 2) * L) • θ := fun θ ↦ by
    dsimp only [gLift, grad]
    rw [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, WithLp.ofLp_fst, WithLp.ofLp_snd,
      affineLift_fst, affineLift_snd, add_zero, hAdj]
    simp only [T, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      ← add_smul, hTnorm]
    congr 1
    ring
  have heq : ∀ θ₁ θ₂ : E, ‖gLift θ₁ - gLift θ₂‖ = ((1 + ‖T‖ ^ 2) * L) * ‖θ₁ - θ₂‖ := by
    intro θ₁ θ₂
    rw [hgLift_eq θ₁, hgLift_eq θ₂, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (by positivity) hL.le)]
  refine ⟨hTnorm, hf, hcomp, heq, fun L' hL' ⟨g', hg'⟩ ↦ ?_⟩
  have huniq : ∀ θ : E, g' θ = gLift θ := fun θ ↦ by
    have hfd := (hg'.hasFDerivAt (mem_univ θ)).unique (hcomp.hasFDerivAt (mem_univ θ))
    have hsub : innerSL ℝ (g' θ - gLift θ) = 0 := by
      ext v
      have hv := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ v) hfd
      simp only [innerSL_apply_apply] at hv
      rw [innerSL_apply_apply, inner_sub_left, hv, sub_self, zero_apply]
    have hself := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ (g' θ - gLift θ)) hsub
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply,
      sq_eq_zero_iff, norm_eq_zero] at hself
    exact sub_eq_zero.mp hself
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hlip := hg'.lipschitz (mem_univ v) (mem_univ 0)
  rw [huniq v, huniq 0, heq v 0, sub_zero] at hlip
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  nlinarith

end AffineLiftHilbert

/-! ### Nonlinear Constraint-Completion Convexity -/

section NonlinearCompletion

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- First-order inner-product criterion for convexity of a nonlinear completion
`θ ↦ f (WithLp.toLp 2 (θ, p θ))` on a convex set `Ω₁`: if `f` is convex on `Ω` with Fréchet
derivative `innerSL ℝ (g θ)` along `(θ, p θ) ∈ Ω`, and the vertical gradient component
`(WithLp.ofLp (g (a • θ₁ + b • θ₂))).snd` pairs nonnegatively with the convexity defect
`(a • p θ₁ + b • p θ₂) - p (a • θ₁ + b • θ₂)`, then `θ ↦ f (WithLp.toLp 2 (θ, p θ))` is
convex on `Ω₁`. -/
theorem convexOn_comp_completion_of_inner_nonneg
    {Ω : Set (WithLp 2 (E₁ × E₂))} {Ω₁ : Set E₁} (hΩ₁ : Convex ℝ Ω₁)
    {p : E₁ → E₂} (hp : ∀ θ ∈ Ω₁, WithLp.toLp 2 (θ, p θ) ∈ Ω)
    {f : WithLp 2 (E₁ × E₂) → ℝ} (hf : ConvexOn ℝ Ω f)
    {g : E₁ → WithLp 2 (E₁ × E₂)}
    (hg : ∀ θ ∈ Ω₁, HasFDerivAt f (innerSL ℝ (g θ)) (WithLp.toLp 2 (θ, p θ)))
    (hinner : ∀ θ₁ ∈ Ω₁, ∀ θ₂ ∈ Ω₁, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      0 ≤ ⟪(WithLp.ofLp (g (a • θ₁ + b • θ₂))).snd,
        (a • p θ₁ + b • p θ₂) - p (a • θ₁ + b • θ₂)⟫_ℝ) :
    ConvexOn ℝ Ω₁ (fun θ ↦ f (WithLp.toLp 2 (θ, p θ))) := by
  refine ⟨hΩ₁, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
  set θBar : E₁ := a • θ₁ + b • θ₂
  have hθBar : θBar ∈ Ω₁ := hΩ₁ h₁ h₂ ha hb hab
  set xBar : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (θBar, p θBar)
  set y : WithLp 2 (E₁ × E₂) :=
    a • WithLp.toLp 2 (θ₁, p θ₁) + b • WithLp.toLp 2 (θ₂, p θ₂)
  have hxBar : xBar ∈ Ω := hp θBar hθBar
  have hy : y ∈ Ω := hf.1 (hp θ₁ h₁) (hp θ₂ h₂) ha hb hab
  have htan := (isWeaklyConvexOn_of_convexOn hf).add_inner_sub_half_le_of_hasFDerivAt
    (g := fun _ ↦ g θBar) hxBar hy (hg θBar hθBar)
  have hdiff : y - xBar = WithLp.toLp 2 ((0 : E₁), (a • p θ₁ + b • p θ₂) - p θBar) := by
    rw [WithLp.ext_iff]
    ext <;> simp [y, xBar, θBar]
  have hpair : 0 ≤ ⟪g θBar, y - xBar⟫_ℝ := by
    rw [hdiff, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right, zero_add]
    exact hinner θ₁ h₁ θ₂ h₂ a b ha hb hab
  have hconv_y : f y ≤ a * f (WithLp.toLp 2 (θ₁, p θ₁)) + b * f (WithLp.toLp 2 (θ₂, p θ₂)) := by
    simpa only [y, smul_eq_mul] using hf.2 (hp θ₁ h₁) (hp θ₂ h₂) ha hb hab
  simp only [smul_eq_mul, zero_div, zero_mul, sub_zero] at htan ⊢
  linarith

/-- Coordinatewise nonlinear completion convexity (convex `p`, nonnegative vertical gradient):
if each coordinate `p · i` is convex on `Ω₁` and `(WithLp.ofLp (g θ)).snd i ≥ 0` on `Ω₁`, then
`θ ↦ f (WithLp.toLp 2 (θ, p θ))` is convex on `Ω₁`. -/
theorem convexOn_comp_completion_of_convex_nonneg
    {ι : Type*} [Fintype ι] {Ω : Set (WithLp 2 (E₁ × EuclideanSpace ℝ ι))}
    {Ω₁ : Set E₁} (hΩ₁ : Convex ℝ Ω₁)
    {p : E₁ → EuclideanSpace ℝ ι} (hp : ∀ θ ∈ Ω₁, WithLp.toLp 2 (θ, p θ) ∈ Ω)
    {f : WithLp 2 (E₁ × EuclideanSpace ℝ ι) → ℝ} (hf : ConvexOn ℝ Ω f)
    {g : E₁ → WithLp 2 (E₁ × EuclideanSpace ℝ ι)}
    (hg : ∀ θ ∈ Ω₁, HasFDerivAt f (innerSL ℝ (g θ)) (WithLp.toLp 2 (θ, p θ)))
    (hp_conv : ∀ i : ι, ConvexOn ℝ Ω₁ (fun θ ↦ p θ i))
    (hg_nonneg : ∀ θ ∈ Ω₁, ∀ i : ι, 0 ≤ (WithLp.ofLp (g θ)).snd i) :
    ConvexOn ℝ Ω₁ (fun θ ↦ f (WithLp.toLp 2 (θ, p θ))) := by
  refine convexOn_comp_completion_of_inner_nonneg hΩ₁ hp hf hg
    fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hgrad := hg_nonneg (a • θ₁ + b • θ₂) (hΩ₁ h₁ h₂ ha hb hab) i
  have hdef := (hp_conv i).2 h₁ h₂ ha hb hab
  simp only [smul_eq_mul] at hdef
  rw [real_inner_eq_re_inner ℝ, RCLike.re_to_real, real_inner_comm]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact mul_nonneg hgrad (sub_nonneg.mpr hdef)

/-- Coordinatewise nonlinear completion convexity (concave `p`, nonpositive vertical gradient):
if each coordinate `p · i` is concave on `Ω₁` and `(WithLp.ofLp (g θ)).snd i ≤ 0` on `Ω₁`, then
`θ ↦ f (WithLp.toLp 2 (θ, p θ))` is convex on `Ω₁`. -/
theorem convexOn_comp_completion_of_concave_nonpos
    {ι : Type*} [Fintype ι] {Ω : Set (WithLp 2 (E₁ × EuclideanSpace ℝ ι))}
    {Ω₁ : Set E₁} (hΩ₁ : Convex ℝ Ω₁)
    {p : E₁ → EuclideanSpace ℝ ι} (hp : ∀ θ ∈ Ω₁, WithLp.toLp 2 (θ, p θ) ∈ Ω)
    {f : WithLp 2 (E₁ × EuclideanSpace ℝ ι) → ℝ} (hf : ConvexOn ℝ Ω f)
    {g : E₁ → WithLp 2 (E₁ × EuclideanSpace ℝ ι)}
    (hg : ∀ θ ∈ Ω₁, HasFDerivAt f (innerSL ℝ (g θ)) (WithLp.toLp 2 (θ, p θ)))
    (hp_conc : ∀ i : ι, ConcaveOn ℝ Ω₁ (fun θ ↦ p θ i))
    (hg_nonpos : ∀ θ ∈ Ω₁, ∀ i : ι, (WithLp.ofLp (g θ)).snd i ≤ 0) :
    ConvexOn ℝ Ω₁ (fun θ ↦ f (WithLp.toLp 2 (θ, p θ))) := by
  refine convexOn_comp_completion_of_inner_nonneg hΩ₁ hp hf hg
    fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hgrad := hg_nonpos (a • θ₁ + b • θ₂) (hΩ₁ h₁ h₂ ha hb hab) i
  have hdef := (hp_conc i).2 h₁ h₂ ha hb hab
  simp only [smul_eq_mul] at hdef
  rw [real_inner_eq_re_inner ℝ, RCLike.re_to_real, real_inner_comm]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos hgrad (sub_nonpos.mpr hdef)

/-- Sharpness witness: without the gradient-sign condition, `p θ = θ ^ 2` (convex) and
`f (θ, z) = -z` (convex on `WithLp 2 (ℝ × ℝ)`, vertical gradient `-1 < 0`) yield
`θ ↦ -θ ^ 2`, which is not convex on `Set.univ`. -/
private theorem not_convexOn_comp_completion_without_sign :
    let p : ℝ → ℝ := fun θ ↦ θ ^ 2
    let f : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ -(WithLp.ofLp x).snd
    ConvexOn ℝ univ f ∧ ConvexOn ℝ univ p ∧
      ¬ ConvexOn ℝ univ (fun θ ↦ f (WithLp.toLp 2 (θ, p θ))) := by
  intro p f
  have hf : ConvexOn ℝ univ f :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      simp only [f, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul]
      linarith⟩
  have hp : ConvexOn ℝ univ p := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [p, smul_eq_mul]
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      obtain rfl : b = 1 - a := by linarith
      ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  refine ⟨hf, hp, fun hbad ↦ ?_⟩
  have hmid := hbad.2 (mem_univ (1 : ℝ)) (mem_univ (-1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [f, p, smul_eq_mul] at hmid
  norm_num at hmid

end NonlinearCompletion

end PaperLib.Optimization

end
