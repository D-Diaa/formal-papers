/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fréchet Taylor Remainders, Hessian Coercivity, Separate Convexity, and Schur Positivity

Coordinate-free second-order Taylor analysis, convex compactness separation, Young absorption,
separate-convexity gradient growth, and block Schur-complement positivity on real normed and inner
product spaces:

1. **Fréchet Taylor remainder (Bregman divergence)**: `Convex.taylorRemainder`, linearity, affine
   invariance, integral representation via `fderiv ℝ (fderiv ℝ f)`, and two-sided quadratic bounds.
2. **Strict positive-definite Hessians**: `strictConvexOn_of_hessian_pos`, finite-dimensional
   compact uniform coercivity `exists_hessian_coercive_on_compact`, and ray-monotonicity.
3. **Mazur separation and Young absorption**: compactness and open-convex containment of
   `closedConvexHull ℝ K` with positive `Metric.cthickening`, and sharp `youngEpsilonConst`.
4. **Separate convexity and Dacorogna's Proposition 2.32**: `Convex.IsSeparatelyConvex` (with
   `EuclideanSpace` / `Matrix` bridges) and `p`-growth gradient bounds on `ι → ℝ`, normed spaces,
   coordinate isomorphisms, and Frobenius-normed matrices.
5. **Schur-complement positive-definiteness** (`schur_quadratic_pos_iff`, nontrivial-space,
   coercive, quantitative, and matrix forms) and `[Nontrivial]` non-vacuity / sharpness witnesses.
-/

public section

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

namespace Convex

/-! ### Coordinate-free Fréchet Taylor remainder -/

section TaylorRemainderAPI

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-order Fréchet Taylor remainder (Bregman divergence when `F = ℝ`) of `f : E → F` at `x`
relative to `y`, defined by `f x - f y - fderiv ℝ f y (x - y)`. -/
noncomputable def taylorRemainder (f : E → F) (x y : E) : F := f x - f y - fderiv ℝ f y (x - y)

/-- Definitional unfolding of `Convex.taylorRemainder`. -/
theorem taylorRemainder_def (f : E → F) (x y : E) :
    taylorRemainder f x y = f x - f y - fderiv ℝ f y (x - y) := by rw [taylorRemainder]

@[simp, grind =]
theorem taylorRemainder_self (f : E → F) (x : E) : taylorRemainder f x x = 0 := by
  simp [taylorRemainder]

/-- Formula for `Convex.taylorRemainder` when `f` has Fréchet derivative `f'` at `y`. -/
theorem _root_.HasFDerivAt.taylorRemainder_eq {f : E → F} {f' : E →L[ℝ] F} {y : E}
    (hf : HasFDerivAt f f' y) (x : E) :
    taylorRemainder f x y = f x - f y - f' (x - y) := by rw [taylorRemainder, hf.fderiv]

/-- Additivity of `Convex.taylorRemainder` for maps Fréchet differentiable at `y`. -/
theorem taylorRemainder_add {f g : E → F} {y : E} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (x : E) :
    taylorRemainder (fun z ↦ f z + g z) x y = taylorRemainder f x y + taylorRemainder g x y := by
  have hfg : HasFDerivAt (fun z ↦ f z + g z) (fderiv ℝ f y + fderiv ℝ g y) y :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [hfg.taylorRemainder_eq, taylorRemainder_def, taylorRemainder_def, add_apply]; abel

/-- Scalar homogeneity of `Convex.taylorRemainder`. -/
theorem taylorRemainder_smul (c : ℝ) (f : E → F) (x y : E) :
    taylorRemainder (fun z ↦ c • f z) x y = c • taylorRemainder f x y := by
  rw [taylorRemainder_def, taylorRemainder_def, show (fun z ↦ c • f z) = c • f from rfl,
    fderiv_const_smul_field]
  simp only [Pi.smul_apply, FunLike.coe_smul, smul_sub]

@[simp] theorem taylorRemainder_const (c : F) (x y : E) :
    taylorRemainder (fun _ : E ↦ c) x y = 0 := by simp [taylorRemainder]

@[simp, grind =] theorem taylorRemainder_clm (L : E →L[ℝ] F) (x y : E) :
    taylorRemainder L x y = 0 := by rw [L.hasFDerivAt.taylorRemainder_eq, L.map_sub, sub_self]

@[simp] theorem taylorRemainder_of_affine (L : E →L[ℝ] F) (c : F) (x y : E) :
    taylorRemainder (fun z ↦ L z + c) x y = 0 := by
  rw [(L.hasFDerivAt.add_const c).taylorRemainder_eq, L.map_sub]; abel

/-- Affine invariance of `Convex.taylorRemainder` at a differentiability point `y`. -/
theorem taylorRemainder_add_affine {f : E → F} {y : E} (hf : DifferentiableAt ℝ f y)
    (L : E →L[ℝ] F) (c : F) (x : E) :
    taylorRemainder (fun z ↦ f z + L z + c) x y = taylorRemainder f x y := by
  have h : HasFDerivAt (fun z ↦ f z + L z + c) (fderiv ℝ f y + L) y :=
    (hf.hasFDerivAt.add L.hasFDerivAt).add_const c
  rw [h.taylorRemainder_eq, taylorRemainder_def, add_apply, L.map_sub]; abel

end TaylorRemainderAPI

/-! ### Integral representation and quadratic bounds -/

section TaylorIntegralAndBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma add_smul_sub_mem_segment {x y : E} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    y + s • (x - y) ∈ segment ℝ y x :=
  ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, by module⟩

private lemma contDiffAt_two_along_segment {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x y : E} (hseg : segment ℝ y x ⊆ U) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 f (y + s • (x - y)) :=
  hf.contDiffAt (hU.mem_nhds (hseg (add_smul_sub_mem_segment hs)))

private lemma continuousOn_hessian_along_segment {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x y : E} (hseg : segment ℝ y x ⊆ U) :
    ContinuousOn
      (fun s : ℝ ↦ (1 - s) • fderiv ℝ (fderiv ℝ f) (y + s • (x - y)) (x - y) (x - y))
      (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  intro s hs
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) (y + s • (x - y)) :=
    (((contDiffAt_two_along_segment hU hf hseg hs).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hev := (ContinuousLinearMap.apply ℝ F (x - y)).continuous.continuousAt.comp
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) (x - y)).continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun t : ℝ ↦ y + t • (x - y)) hcont2 (by fun_prop)))
  exact ((continuousAt_const.sub continuousAt_id).smul hev).continuousWithinAt

private lemma integral_one_sub_unit : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_id,
    one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; norm_num

/-- **Integral representation of the Fréchet Taylor remainder** for `C²` `f : E → F` on open
`U ⊇ segment ℝ y x` with complete `F`. -/
theorem taylorRemainder_eq_integral_fderiv_fderiv [CompleteSpace F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x y : E} (hseg : segment ℝ y x ⊆ U) :
    taylorRemainder f x y =
      ∫ s in (0 : ℝ)..1, (1 - s) • fderiv ℝ (fderiv ℝ f) (y + s • (x - y)) (x - y) (x - y) := by
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := f) (x := y) (y := x - y)
    (fun s hs ↦ contDiffAt_two_along_segment hU hf hseg hs)
  simp only [add_sub_cancel, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] at hT
  have hcongr := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ (1 - s) • iteratedFDeriv ℝ 2 f (y + s • (x - y)) (fun _ ↦ x - y))
    fun s _ ↦ congrArg ((1 - s) • ·) (iteratedFDeriv_two_apply _ _ _)
  rw [← hcongr, taylorRemainder_def, hT]; abel

/-- Integral representation of the Fréchet Taylor remainder on an open convex set `U`. -/
theorem taylorRemainder_eq_integral_fderiv_fderiv_of_convex [CompleteSpace F] {f : E → F}
    {U : Set E} (hU : IsOpen U) (hUconv : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    taylorRemainder f x y =
      ∫ s in (0 : ℝ)..1, (1 - s) • fderiv ℝ (fderiv ℝ f) (y + s • (x - y)) (x - y) (x - y) :=
  taylorRemainder_eq_integral_fderiv_fderiv hU hf (hUconv.segment_subset hy hx)

/-- **Quadratic upper bound on a segment**: if `‖D²f(z)‖ ≤ M` on `segment ℝ y x ⊆ U` (`U` open,
`f` `C²` on `U`, `F` complete), then `‖taylorRemainder f x y‖ ≤ (M / 2) * ‖x - y‖ ^ 2`. -/
theorem norm_taylorRemainder_le_of_segment [CompleteSpace F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x y : E} (hseg : segment ℝ y x ⊆ U) {M : ℝ}
    (hM : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) :
    ‖taylorRemainder f x y‖ ≤ (M / 2) * ‖x - y‖ ^ 2 := by
  rw [taylorRemainder_eq_integral_fderiv_fderiv hU hf hseg]
  have hle : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - s) • fderiv ℝ (fderiv ℝ f) (y + s • (x - y)) (x - y) (x - y)‖ ≤
        (1 - s) * (M * ‖x - y‖ ^ 2) := fun s hs ↦ by
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    rw [norm_smul, Real.norm_of_nonneg h1s]
    refine mul_le_mul_of_nonneg_left ?_ h1s
    nlinarith [(fderiv ℝ (fderiv ℝ f) (y + s • (x - y)) (x - y)).le_opNorm (x - y),
      (fderiv ℝ (fderiv ℝ f) (y + s • (x - y))).le_opNorm (x - y),
      hM _ (add_smul_sub_mem_segment ⟨hs.1.le, hs.2⟩), norm_nonneg (x - y),
      norm_nonneg (fderiv ℝ (fderiv ℝ f) (y + s • (x - y)))]
  calc ‖∫ s in (0 : ℝ)..1,
          (1 - s) • fderiv ℝ (fderiv ℝ f) (y + s • (x - y)) (x - y) (x - y)‖
      ≤ ∫ s in (0 : ℝ)..1, (1 - s) * (M * ‖x - y‖ ^ 2) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hle)
          ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * (M * ‖x - y‖ ^ 2)).intervalIntegrable
            0 1)
    _ = (M / 2) * ‖x - y‖ ^ 2 := by
        rw [intervalIntegral.integral_mul_const, integral_one_sub_unit]; ring

/-- **Quadratic upper bound on a convex subset `K₁ ⊆ U`**. -/
theorem norm_taylorRemainder_le_of_convex [CompleteSpace F] {f : E → F} {U K₁ : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hK₁ : Convex ℝ K₁) (hK₁U : K₁ ⊆ U) {M : ℝ}
    (hM : ∀ z ∈ K₁, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) {x y : E} (hx : x ∈ K₁) (hy : y ∈ K₁) :
    ‖taylorRemainder f x y‖ ≤ (M / 2) * ‖x - y‖ ^ 2 :=
  norm_taylorRemainder_le_of_segment hU hf ((hK₁.segment_subset hy hx).trans hK₁U)
    (fun z hz ↦ hM z (hK₁.segment_subset hy hx hz))

/-- **Quadratic lower bound on a segment**: if `c * ‖x - y‖ ^ 2 ≤ D²η(z)(x - y)(x - y)` on
`segment ℝ y x ⊆ U`, then `(c / 2) * ‖x - y‖ ^ 2 ≤ taylorRemainder η x y`. -/
theorem quadratic_le_taylorRemainder_of_segment {η : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hη : ContDiffOn ℝ 2 η U) {x y : E} (hseg : segment ℝ y x ⊆ U) {c : ℝ}
    (hc : ∀ z ∈ segment ℝ y x, c * ‖x - y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ η) z (x - y) (x - y)) :
    (c / 2) * ‖x - y‖ ^ 2 ≤ taylorRemainder η x y := by
  rw [taylorRemainder_eq_integral_fderiv_fderiv hU hη hseg]
  calc (c / 2) * ‖x - y‖ ^ 2
      = ∫ s in (0 : ℝ)..1, (1 - s) * (c * ‖x - y‖ ^ 2) := by
          rw [intervalIntegral.integral_mul_const, integral_one_sub_unit]; ring
    _ ≤ ∫ s in (0 : ℝ)..1,
          (1 - s) • fderiv ℝ (fderiv ℝ η) (y + s • (x - y)) (x - y) (x - y) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * (c * ‖x - y‖ ^ 2)).intervalIntegrable
            0 1)
          (continuousOn_hessian_along_segment hU hη hseg).intervalIntegrable fun s hs ↦ by
            simpa only [smul_eq_mul] using
              mul_le_mul_of_nonneg_left (hc _ (add_smul_sub_mem_segment hs)) (sub_nonneg.mpr hs.2)

/-- **Quadratic lower bound on a convex subset `K₁ ⊆ U`**. -/
theorem quadratic_le_taylorRemainder_of_convex {η : E → ℝ} {U K₁ : Set E} (hU : IsOpen U)
    (hη : ContDiffOn ℝ 2 η U) (hK₁ : Convex ℝ K₁) (hK₁U : K₁ ⊆ U) {c : ℝ}
    (hc : ∀ z ∈ K₁, ∀ v : E, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ η) z v v)
    {x y : E} (hx : x ∈ K₁) (hy : y ∈ K₁) :
    (c / 2) * ‖x - y‖ ^ 2 ≤ taylorRemainder η x y :=
  quadratic_le_taylorRemainder_of_segment hU hη ((hK₁.segment_subset hy hx).trans hK₁U)
    (fun z hz ↦ hc z (hK₁.segment_subset hy hx hz) (x - y))

end TaylorIntegralAndBounds

/-! ### Strict positive-definite Hessian, compact coercivity, and ray-monotonicity -/

section StrictHessianAndRayMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_comp_line {η : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hη : ContDiffOn ℝ 2 η U) {y v : E} {t : ℝ} (ht : y + t • v ∈ U) :
    HasDerivAt (fun s : ℝ ↦ η (y + s • v)) (fderiv ℝ η (y + t • v) v) t :=
  ((hη.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const v).const_add y)

private lemma hasDerivAt_fderiv_comp_line {η : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hη : ContDiffOn ℝ 2 η U) {y v : E} {t : ℝ} (ht : y + t • v ∈ U) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ η (y + s • v) v)
      (fderiv ℝ (fderiv ℝ η) (y + t • v) v v) t := by
  simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
    ((((hη.contDiffAt (hU.mem_nhds ht)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const v).const_add y))

private lemma hasDerivAt_ray_slope {η : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hη : ContDiffOn ℝ 2 η U) {x y : E} (hseg : segment ℝ y x ⊆ U) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ η (y + t • (x - y)) (x - y) - fderiv ℝ η y (x - y))
      (fderiv ℝ (fderiv ℝ η) (y + s • (x - y)) (x - y) (x - y)) s :=
  (hasDerivAt_fderiv_comp_line hU hη (hseg (add_smul_sub_mem_segment hs))).sub_const _

private lemma hasDerivAt_taylorRemainder_ray {η : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hη : ContDiffOn ℝ 2 η U) {x y : E} (hseg : segment ℝ y x ⊆ U) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ taylorRemainder η (y + t • (x - y)) y)
      (fderiv ℝ η (y + s • (x - y)) (x - y) - fderiv ℝ η y (x - y)) s := by
  rw [show (fun t : ℝ ↦ taylorRemainder η (y + t • (x - y)) y) =
      fun t : ℝ ↦ η (y + t • (x - y)) - η y - t * fderiv ℝ η y (x - y) by
    ext t; simp [taylorRemainder_def, add_sub_cancel_left, map_smul, smul_eq_mul]]
  exact ((hasDerivAt_comp_line hU hη (hseg (add_smul_sub_mem_segment hs))).sub_const (η y)).sub
    (by simpa using (hasDerivAt_id s).mul_const (fderiv ℝ η y (x - y)))

/-- **Strict convexity from strictly positive-definite Hessian** on an open convex set `U`. -/
theorem strictConvexOn_of_hessian_pos {η : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hUconv : Convex ℝ U) (hη : ContDiffOn ℝ 2 η U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) z v v) :
    StrictConvexOn ℝ U η := by
  refine ⟨hUconv, fun y hy x hx hne a b ha hb hab ↦ ?_⟩
  let v : E := x - y; let D : Set ℝ := (fun t : ℝ ↦ y + t • v) ⁻¹' U
  have hD_conv : Convex ℝ D := by
    rw [show D = AffineMap.lineMap y x ⁻¹' U by
      ext t; simp only [D, Set.mem_preimage, v, AffineMap.lineMap_apply_module]
      exact iff_of_eq (congrArg (· ∈ U) (by module))]
    exact hUconv.affine_preimage _
  have hsc : StrictConvexOn ℝ D (fun t : ℝ ↦ η (y + t • v)) :=
    strictConvexOn_of_deriv2_pos' hD_conv
      (fun t ht ↦ (hasDerivAt_comp_line hU hη ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      have hev : deriv (fun s : ℝ ↦ η (y + s • v)) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ η (y + s • v) v := by
        filter_upwards [(hU.preimage (by fun_prop : Continuous fun s : ℝ ↦ y + s • v)).mem_nhds ht]
          with s hs using (hasDerivAt_comp_line hU hη hs).deriv
      change 0 < deriv (deriv (fun s : ℝ ↦ η (y + s • v))) t
      rw [hev.deriv_eq, (hasDerivAt_fderiv_comp_line hU hη ht).deriv]
      exact hpos _ ht v (sub_ne_zero.mpr hne.symm)
  simpa [smul_eq_mul, v, show y + b • (x - y) = a • y + b • x by
    rw [show a = 1 - b by linarith]; module] using
    hsc.2 (by simpa [D] using hy) (by simpa [D, v] using hx) zero_ne_one ha hb hab

/-- **Compact uniform Hessian coercivity**: on a finite-dimensional space `E`, a strictly
positive-definite `C²` Hessian on open `U ⊇ K₁` (`K₁` compact) is uniformly coercive on `K₁`. -/
theorem exists_hessian_coercive_on_compact [FiniteDimensional ℝ E] {η : E → ℝ} {U K₁ : Set E}
    (hU : IsOpen U) (hη : ContDiffOn ℝ 2 η U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) z v v)
    (hK₁ : IsCompact K₁) (hK₁U : K₁ ⊆ U) :
    ∃ c > 0, ∀ z ∈ K₁, ∀ v : E, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ η) z v v := by
  rcases K₁.eq_empty_or_nonempty with rfl | hK₁ne
  · exact ⟨1, one_pos, fun _ hz ↦ False.elim hz⟩
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact ⟨1, one_pos, fun _ _ v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  have hSne : (Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
  let Φ : E × E → ℝ := fun p ↦ fderiv ℝ (fderiv ℝ η) p.1 p.2 p.2
  have hΦ_cont : ContinuousOn Φ (K₁ ×ˢ Metric.sphere (0 : E) 1) := fun p hp ↦ by
    have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ η)) p.1 :=
      (((hη.contDiffAt (hU.mem_nhds (hK₁U hp.1))).fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    exact (isBoundedBilinearMap_apply.continuous.continuousAt.comp
      ((isBoundedBilinearMap_apply.continuous.continuousAt.comp
        ((hcont2.comp continuousAt_fst).prodMk continuousAt_snd)).prodMk
          continuousAt_snd)).continuousWithinAt
  obtain ⟨⟨z₀, u₀⟩, ⟨hz₀, hu₀⟩, hmin⟩ :=
    (hK₁.prod (isCompact_sphere 0 1)).exists_isMinOn (hK₁ne.prod hSne) hΦ_cont
  refine ⟨Φ (z₀, u₀), hpos z₀ (hK₁U hz₀) u₀ (fun h0 ↦ by simp [h0] at hu₀), fun z hz v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hle : Φ (z₀, u₀) ≤ (‖v‖ ^ 2)⁻¹ * fderiv ℝ (fderiv ℝ η) z v v := by
      have h : Φ (z₀, u₀) ≤ Φ (z, ‖v‖⁻¹ • v) :=
        hmin ⟨hz, by simp [norm_smul, inv_mul_cancel₀ hnv.ne']⟩
      rwa [show Φ (z, ‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * fderiv ℝ (fderiv ℝ η) z v v by
        simp only [Φ, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        field_simp [hnv.ne']] at h
    have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv
    exact (mul_le_mul_of_nonneg_right hle hnv2.le).trans_eq (by field_simp [hnv2.ne'])

/-- **Ray-monotonicity of the Bregman / Taylor remainder** under nonnegative directional Hessian. -/
theorem monotoneOn_taylorRemainder_ray {η : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hη : ContDiffOn ℝ 2 η U) {x y : E} (hseg : segment ℝ y x ⊆ U)
    (hnn : ∀ z ∈ segment ℝ y x, 0 ≤ fderiv ℝ (fderiv ℝ η) z (x - y) (x - y)) :
    MonotoneOn (fun s : ℝ ↦ taylorRemainder η (y + s • (x - y)) y) (Set.Icc 0 1) := by
  have hψ'_mono :
      MonotoneOn (fun s ↦ fderiv ℝ η (y + s • (x - y)) (x - y) - fderiv ℝ η y (x - y))
        (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hasDerivAt_ray_slope hU hη hseg hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hasDerivAt_ray_slope hU hη hseg
        (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hasDerivAt_ray_slope hU hη hseg (interior_subset hs)).deriv]
      exact hnn _ (add_smul_sub_mem_segment (interior_subset hs))
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun s hs ↦ (hasDerivAt_taylorRemainder_ray hU hη hseg hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_taylorRemainder_ray hU hη hseg
      (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  rw [(hasDerivAt_taylorRemainder_ray hU hη hseg (interior_subset hs)).deriv]
  simpa using hψ'_mono ⟨le_rfl, zero_le_one⟩ (interior_subset hs) (interior_subset hs).1

/-- Ray-monotonicity bound `taylorRemainder η (y + s • (x - y)) y ≤ taylorRemainder η x y`. -/
theorem taylorRemainder_ray_le {η : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hη : ContDiffOn ℝ 2 η U) {x y : E} (hseg : segment ℝ y x ⊆ U)
    (hnn : ∀ z ∈ segment ℝ y x, 0 ≤ fderiv ℝ (fderiv ℝ η) z (x - y) (x - y))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    taylorRemainder η (y + s • (x - y)) y ≤ taylorRemainder η x y := by
  simpa only [one_smul, add_sub_cancel] using
    monotoneOn_taylorRemainder_ray hU hη hseg hnn ⟨hs0, hs1⟩ ⟨zero_le_one, le_rfl⟩ hs1

/-- Ray-monotonicity of `taylorRemainder` for a `C²` potential with strictly positive-definite
Hessian on an open convex set `U`. -/
theorem taylorRemainder_ray_le_of_hessian_pos {η : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hUconv : Convex ℝ U) (hη : ContDiffOn ℝ 2 η U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) z v v)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    taylorRemainder η (y + s • (x - y)) y ≤ taylorRemainder η x y :=
  taylorRemainder_ray_le hU hη (hUconv.segment_subset hy hx) (fun z hz ↦ by
    by_cases hv : x - y = 0
    · rw [hv]; simp
    · exact (hpos z (hUconv.segment_subset hy hx hz) (x - y) hv).le) hs0 hs1

/-- Strict ray-monotonicity of `taylorRemainder` for `0 ≤ s < 1` and `x ≠ y`. -/
theorem taylorRemainder_ray_lt_of_hessian_pos {η : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hUconv : Convex ℝ U) (hη : ContDiffOn ℝ 2 η U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ η) z v v)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    taylorRemainder η (y + s • (x - y)) y < taylorRemainder η x y := by
  have hseg : segment ℝ y x ⊆ U := hUconv.segment_subset hy hx
  have hψ'_smono :
      StrictMonoOn (fun t ↦ fderiv ℝ η (y + t • (x - y)) (x - y) - fderiv ℝ η y (x - y))
        (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hasDerivAt_ray_slope hU hη hseg ht).continuousAt.continuousWithinAt)
      fun t ht ↦ by
      rw [(hasDerivAt_ray_slope hU hη hseg (interior_subset ht)).deriv]
      exact hpos _ (hseg (add_smul_sub_mem_segment (interior_subset ht))) (x - y)
        (sub_ne_zero.mpr hne)
  have hψ_smono : StrictMonoOn (fun t : ℝ ↦ taylorRemainder η (y + t • (x - y)) y)
      (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hasDerivAt_taylorRemainder_ray hU hη hseg ht).continuousAt.continuousWithinAt)
      fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_taylorRemainder_ray hU hη hseg ⟨ht.1.le, ht.2.le⟩).deriv]
      simpa using hψ'_smono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  simpa only [one_smul, add_sub_cancel] using hψ_smono ⟨hs0, hs1.le⟩ ⟨zero_le_one, le_rfl⟩ hs1

end StrictHessianAndRayMonotonicity

/-! ### Mazur compact convex hull separation and Young's `ε`-weighted absorption -/

section MazurAndYoung

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Mazur's theorem**: in a real Banach space, `closedConvexHull ℝ K` is compact if `K` is. -/
theorem isCompact_closedConvexHull_of_isCompact [CompleteSpace E] {K : Set E} (hK : IsCompact K) :
    IsCompact (closedConvexHull ℝ K) := by
  rw [closedConvexHull_eq_closure_convexHull]
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hK.totallyBounded.convexHull.closure, isClosed_closure.isComplete⟩

/-- **Mazur separation inside an open convex set**: if `K ⊆ U` is compact and `U` is open and
convex in a real normed space, then `closedConvexHull ℝ K ⊆ U`. -/
theorem closedConvexHull_subset_of_isCompact_of_isOpen_convex {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hUconv : Convex ℝ U) (hKU : K ⊆ U) :
    closedConvexHull ℝ K ⊆ U := by
  obtain ⟨δ, hδpos, hδsub⟩ := hK.exists_cthickening_subset_open hU hKU
  let W : Set E := {x : E | Metric.ball x δ ⊆ U}
  have hW_conv : Convex ℝ W := fun x hx y hy a b ha hb hab z hz ↦ by
    have hw : ‖z - (a • x + b • y)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [show z = a • (x + (z - (a • x + b • y))) + b • (y + (z - (a • x + b • y))) by
      rw [show a = 1 - b by linarith]; module]
    exact hUconv (hx (by simpa [Metric.mem_ball, dist_eq_norm] using hw))
      (hy (by simpa [Metric.mem_ball, dist_eq_norm] using hw)) ha hb hab
  have hW_closed : IsClosed W := closure_subset_iff_isClosed.mp fun x hx z hz ↦ by
    obtain ⟨y, hyW, hyx⟩ := Metric.mem_closure_iff.mp hx (δ - dist z x)
      (sub_pos.mpr (Metric.mem_ball.mp hz))
    exact hyW (Metric.mem_ball.mpr (by linarith [dist_triangle z x y]))
  exact (closedConvexHull_min (t := W) (fun x hx z hz ↦
    hδsub (Metric.mem_cthickening_of_dist_le z x δ K hx (Metric.mem_ball.mp hz).le))
    hW_conv hW_closed).trans fun _ hx ↦ hx (Metric.mem_ball_self hδpos)

/-- **Mazur compact convex hull separation**: for compact `K ⊆ U` with open convex `U` in a
complete normed space, `∃ K₁`, compact, closed, convex, with `K ⊆ K₁ ⊆ U`. -/
theorem exists_isCompact_isClosed_convex_between [CompleteSpace E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hUconv : Convex ℝ U) (hKU : K ⊆ U) :
    ∃ K₁ : Set E, IsCompact K₁ ∧ IsClosed K₁ ∧ Convex ℝ K₁ ∧ K ⊆ K₁ ∧ K₁ ⊆ U :=
  ⟨closedConvexHull ℝ K, isCompact_closedConvexHull_of_isCompact hK, isClosed_closedConvexHull,
    convex_closedConvexHull, subset_closedConvexHull,
    closedConvexHull_subset_of_isCompact_of_isOpen_convex hK hU hUconv hKU⟩

/-- **Mazur compact convex hull separation with positive closed thickening**. -/
theorem exists_compact_convex_and_cthickening_subset [CompleteSpace E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hUconv : Convex ℝ U) (hKU : K ⊆ U) :
    ∃ K₁ : Set E, IsCompact K₁ ∧ IsClosed K₁ ∧ Convex ℝ K₁ ∧ K ⊆ K₁ ∧ K₁ ⊆ U ∧
      ∃ δ > 0, Metric.cthickening δ K₁ ⊆ U ∧ Metric.cthickening δ K ⊆ U := by
  obtain ⟨K₁, h1, h2, h3, h4, h5⟩ := exists_isCompact_isClosed_convex_between hK hU hUconv hKU
  obtain ⟨δ, hδpos, hδsub⟩ := h1.exists_cthickening_subset_open hU h5
  exact ⟨K₁, h1, h2, h3, h4, h5, δ, hδpos, hδsub,
    (Metric.cthickening_subset_of_subset δ h4).trans hδsub⟩

/-- Sharp constant `((p - 1) / p) * (ε * p) ^ (-(p - 1)⁻¹)` in Young's `ε`-weighted absorption. -/
noncomputable def youngEpsilonConst (p ε : ℝ) : ℝ := (p - 1) / p * (ε * p) ^ (-(p - 1)⁻¹)

/-- Definitional unfolding of `Convex.youngEpsilonConst`. -/
theorem youngEpsilonConst_def (p ε : ℝ) :
    youngEpsilonConst p ε = (p - 1) / p * (ε * p) ^ (-(p - 1)⁻¹) := by rw [youngEpsilonConst]

/-- Positivity of `Convex.youngEpsilonConst` for `1 < p` and `0 < ε`. -/
theorem youngEpsilonConst_pos {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) : 0 < youngEpsilonConst p ε := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [youngEpsilonConst_def]
  exact mul_pos (div_pos (sub_pos.mpr hp) hp0) (Real.rpow_pos_of_pos (mul_pos hε hp0) _)

/-- **Young's `ε`-weighted power absorption inequality**: for `1 < p`, `0 < ε`, and `a, b ≥ 0`,
`a * b ≤ ε * a ^ p + youngEpsilonConst p ε * b ^ (p / (p - 1))`. -/
theorem mul_le_young_epsilon {p ε a b : ℝ} (hp : 1 < p) (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ ε * a ^ p + youngEpsilonConst p ε * b ^ (p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1); let c : ℝ := (ε * p) ^ p⁻¹
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos hε hp0) _
  have hconj : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simp only [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  have hterm1 : (c * a) ^ p / p = ε * a ^ p := by
    rw [Real.mul_rpow hc_pos.le ha, show c ^ p = ε * p by
      simp only [c]; rw [← Real.rpow_mul (mul_pos hε hp0).le, inv_mul_cancel₀ hp0.ne',
        Real.rpow_one]]
    field_simp [hp0.ne']
  have hterm2 : (c⁻¹ * b) ^ q / q = youngEpsilonConst p ε * b ^ q := by
    rw [Real.mul_rpow (inv_nonneg.mpr hc_pos.le) hb, show c⁻¹ ^ q = (ε * p) ^ (-(p - 1)⁻¹) by
      rw [show c⁻¹ = (ε * p) ^ (-p⁻¹) by simp only [c, ← Real.rpow_neg (mul_pos hε hp0).le],
        ← Real.rpow_mul (mul_pos hε hp0).le]; congr 1; simp only [q]; field_simp [hp0.ne', hp1.ne'],
      youngEpsilonConst_def]
    simp only [q]; field_simp [hp0.ne', hp1.ne']
  calc a * b = (c * a) * (c⁻¹ * b) := by field_simp [hc_pos.ne']
    _ ≤ (c * a) ^ p / p + (c⁻¹ * b) ^ q / q :=
        Real.young_inequality_of_nonneg (mul_nonneg hc_pos.le ha)
          (mul_nonneg (inv_nonneg.mpr hc_pos.le) hb) hconj
    _ = ε * a ^ p + youngEpsilonConst p ε * b ^ (p / (p - 1)) := by rw [hterm1, hterm2]

/-- Existential form of Young's `ε`-weighted power absorption inequality. -/
theorem exists_young_epsilon {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C > 0, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ ε * a ^ p + C * b ^ (p / (p - 1)) :=
  ⟨youngEpsilonConst p ε, youngEpsilonConst_pos hp hε, fun _ _ ↦ mul_le_young_epsilon hp hε⟩

end MazurAndYoung

/-! ### Coordinatewise separate convexity and Dacorogna's gradient growth bound -/

section SeparateConvexityAndDacorogna

/-- `W : (ι → ℝ) → ℝ` is *separately convex* if each coordinate slice is convex on `ℝ`. -/
def IsSeparatelyConvex {ι : Type*} [DecidableEq ι] (W : (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, ∀ i : ι, ConvexOn ℝ Set.univ (fun t : ℝ ↦ W (Function.update x i t))

@[simp, grind =] theorem isSeparatelyConvex_iff {ι : Type*} [DecidableEq ι] {W : (ι → ℝ) → ℝ} :
    IsSeparatelyConvex W ↔
      ∀ x : ι → ℝ, ∀ i : ι, ConvexOn ℝ Set.univ (fun t : ℝ ↦ W (Function.update x i t)) := by
  rw [IsSeparatelyConvex]

/-- Every globally convex function on `ι → ℝ` is separately convex. -/
theorem _root_.ConvexOn.isSeparatelyConvex {ι : Type*} [DecidableEq ι] {W : (ι → ℝ) → ℝ}
    (hW : ConvexOn ℝ Set.univ W) : IsSeparatelyConvex W := fun x i ↦
  ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
    have hupd : Function.update x i (a * s + b * t) =
        a • Function.update x i s + b • Function.update x i t := by
      ext j; by_cases hji : j = i
      · subst hji; simp [smul_eq_mul]
      · simp only [Function.update_of_ne hji, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
    simpa only [smul_eq_mul, hupd] using hW.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩

/-- Constant functions on `ι → ℝ` are separately convex. -/
theorem isSeparatelyConvex_const {ι : Type*} [DecidableEq ι] (c : ℝ) :
    IsSeparatelyConvex (fun _ : ι → ℝ ↦ c) := fun _ _ ↦ convexOn_const c convex_univ

/-- Sums of separately convex functions are separately convex. -/
theorem IsSeparatelyConvex.add {ι : Type*} [DecidableEq ι] {W₁ W₂ : (ι → ℝ) → ℝ}
    (h₁ : IsSeparatelyConvex W₁) (h₂ : IsSeparatelyConvex W₂) :
    IsSeparatelyConvex (fun x ↦ W₁ x + W₂ x) := fun x i ↦ (h₁ x i).add (h₂ x i)

/-- Nonnegative scalar multiples of separately convex functions are separately convex. -/
theorem IsSeparatelyConvex.const_mul {ι : Type*} [DecidableEq ι] {W : (ι → ℝ) → ℝ}
    (hW : IsSeparatelyConvex W) {c : ℝ} (hc : 0 ≤ c) :
    IsSeparatelyConvex (fun x ↦ c * W x) := fun x i ↦ (hW x i).smul hc

/-- Bridge from global convexity on `EuclideanSpace ℝ ι` to separate convexity on `ι → ℝ`. -/
theorem _root_.ConvexOn.isSeparatelyConvex_of_euclideanSpace {ι : Type*} [DecidableEq ι]
    {W : EuclideanSpace ℝ ι → ℝ} (hW : ConvexOn ℝ Set.univ W) :
    IsSeparatelyConvex (fun x : ι → ℝ ↦ W ((EuclideanSpace.equiv ι ℝ).symm x)) :=
  ConvexOn.isSeparatelyConvex ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    change W ((EuclideanSpace.equiv ι ℝ).symm (a • x + b • y)) ≤ _
    rw [map_add, map_smul, map_smul]; exact hW.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩

/-- Bridge from global convexity on `Matrix m n ℝ` to separate convexity on `m × n → ℝ`. -/
theorem _root_.ConvexOn.isSeparatelyConvex_of_matrix {m n : Type*} [DecidableEq m] [DecidableEq n]
    {W : Matrix m n ℝ → ℝ} (hW : ConvexOn ℝ Set.univ W) :
    IsSeparatelyConvex (fun x : m × n → ℝ ↦ W (Matrix.of (Function.curry x))) :=
  ConvexOn.isSeparatelyConvex ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    change W (Matrix.of (Function.curry (a • x + b • y))) ≤ _
    rw [show Matrix.of (Function.curry (a • x + b • y)) =
      a • Matrix.of (Function.curry x) + b • Matrix.of (Function.curry y) by
        ext i j; simp [Function.curry]]
    exact hW.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩

private lemma rpow_one_add_le {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    (1 + x) ^ r ≤ 2 ^ r * (1 + x ^ r) := by
  have h1 : 1 + x ≤ 2 * max (1 : ℝ) x := by
    rcases le_total (1 : ℝ) x with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
  refine (Real.rpow_le_rpow (by linarith) h1 hr).trans ?_
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left zero_le_one)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two r)
  rcases le_total (1 : ℝ) x with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h, Real.one_rpow]; linarith [Real.rpow_nonneg hx r]

private lemma abs_deriv_le_of_convexOn_univ_growth {g : ℝ → ℝ} {t₀ C p r : ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hd : DifferentiableAt ℝ g t₀)
    (hC : 0 ≤ C) (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hbd : ∀ s : ℝ, |s| ≤ 1 + r → |g (t₀ + s)| ≤ C * (1 + (2 * (1 + r)) ^ p)) :
    |deriv g t₀| ≤ 2 * C * (1 + 2 ^ p) * 2 ^ (p - 1) * (1 + r ^ (p - 1)) := by
  let M : ℝ := 1 + r
  have hM1 : 1 ≤ M := le_add_of_nonneg_right hr
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hplus := hbd M (by rw [abs_of_pos hM0])
  have hminus : |g (t₀ - M)| ≤ C * (1 + (2 * M) ^ p) := by
    simpa [sub_eq_add_neg] using hbd (-M) (by rw [abs_neg, abs_of_pos hM0])
  have hmid : |g t₀| ≤ C * (1 + (2 * M) ^ p) := by
    simpa using hbd 0 (by rw [abs_zero]; exact hM0.le)
  have hupper : deriv g t₀ ≤ (g (t₀ + M) - g t₀) / M := by
    simpa [slope_def_field, add_sub_cancel_left] using
      hg.deriv_le_slope (Set.mem_univ t₀) (Set.mem_univ (t₀ + M)) (lt_add_of_pos_right t₀ hM0) hd
  have hlower : (g t₀ - g (t₀ - M)) / M ≤ deriv g t₀ := by
    simpa [slope_def_field, sub_sub_cancel] using
      hg.slope_le_deriv (Set.mem_univ (t₀ - M)) (Set.mem_univ t₀) (sub_lt_self t₀ hM0) hd
  have h1Mp : (1 : ℝ) ≤ M ^ p := Real.one_le_rpow hM1 (zero_le_one.trans hp)
  have hbound : C * (1 + (2 * M) ^ p) ≤ C * (1 + 2 ^ p) * M ^ p := by
    rw [Real.mul_rpow zero_le_two hM0.le]; nlinarith [Real.rpow_nonneg zero_le_two p]
  have habs : |deriv g t₀| ≤ 2 * C * (1 + 2 ^ p) * M ^ (p - 1) := by
    refine (abs_le.mpr ⟨(show -(2 * (C * (1 + 2 ^ p) * M ^ p) / M) ≤ (g t₀ - g (t₀ - M)) / M by
      rw [← neg_div, div_le_div_iff_of_pos_right hM0]
      linarith [(le_abs_self (g (t₀ - M) - g t₀)).trans (abs_sub _ _)]).trans hlower,
      hupper.trans (by
        rw [div_le_div_iff_of_pos_right hM0]
        linarith [(le_abs_self (g (t₀ + M) - g t₀)).trans (abs_sub _ _)])⟩).trans_eq ?_
    rw [show 2 * (C * (1 + 2 ^ p) * M ^ p) / M = 2 * C * (1 + 2 ^ p) * (M ^ p / M) by ring,
      Real.rpow_sub hM0, Real.rpow_one]
  exact (habs.trans (mul_le_mul_of_nonneg_left
    (rpow_one_add_le (sub_nonneg.mpr hp) hr) (by positivity))).trans_eq (by ring)

/-- **Dacorogna's gradient growth bound (Proposition 2.32)**: if `W : (ι → ℝ) → ℝ` (`[Fintype ι]`)
is separately convex with `|W x| ≤ C * (1 + ‖x‖ ^ p)` (`1 ≤ p`, `0 ≤ C`), then wherever
differentiable, `‖fderiv ℝ W x‖ ≤ card ι * (2 * C * (1 + 2^p) * 2^(p-1)) * (1 + ‖x‖^(p-1))`. -/
theorem norm_fderiv_le_of_isSeparatelyConvex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : (ι → ℝ) → ℝ} (hW : IsSeparatelyConvex W) {C p : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hgrowth : ∀ x : ι → ℝ, |W x| ≤ C * (1 + ‖x‖ ^ p)) {x : ι → ℝ}
    (hd : DifferentiableAt ℝ W x) :
    ‖fderiv ℝ W x‖ ≤
      (Fintype.card ι : ℝ) * (2 * C * (1 + 2 ^ p) * 2 ^ (p - 1)) * (1 + ‖x‖ ^ (p - 1)) := by
  have hcoord : ∀ i : ι, |fderiv ℝ W x (Pi.single (M := fun _ : ι ↦ ℝ) i 1)| ≤
      2 * C * (1 + 2 ^ p) * 2 ^ (p - 1) * (1 + ‖x‖ ^ (p - 1)) := fun i ↦ by
    let e_i : ι → ℝ := Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ)
    let γ : ℝ → (ι → ℝ) := fun t ↦ Function.update x i t
    have hγ_deriv : HasDerivAt γ e_i (x i) := by
      rw [show γ = fun t ↦ x + (t - x i) • e_i by
        ext t j; by_cases hji : j = i
        · subst hji; simp [γ, e_i]
        · simp [γ, e_i, Function.update_of_ne hji, Pi.single_eq_of_ne hji]]
      simpa using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const e_i).const_add x
    have hcomp : HasDerivAt (fun t ↦ W (γ t)) (fderiv ℝ W x e_i) (x i) :=
      (by simpa [γ] using hd.hasFDerivAt : HasFDerivAt W (fderiv ℝ W x) (γ (x i))).comp_hasDerivAt
        (x i) hγ_deriv
    rw [show fderiv ℝ W x e_i = deriv (fun t ↦ W (γ t)) (x i) from hcomp.deriv.symm]
    refine abs_deriv_le_of_convexOn_univ_growth (hW x i) hcomp.differentiableAt hC hp
      (norm_nonneg x) fun s hs ↦ (hgrowth _).trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (Real.rpow_le_rpow (norm_nonneg _) ?_ (zero_le_one.trans hp)) 1) hC)
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j; by_cases hji : j = i
    · subst hji; simp only [γ, Function.update_self, Real.norm_eq_abs]
      linarith [abs_add_le (x j) s,
        show |x j| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j]
    · simp only [γ, Function.update_of_ne hji]; linarith [norm_le_pi_norm x j, norm_nonneg x]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc ‖fderiv ℝ W x v‖
      = |∑ i : ι, v i * fderiv ℝ W x (Pi.single (M := fun _ : ι ↦ ℝ) i 1)| := by
          conv_lhs => rw [show v = ∑ i : ι, v i • Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) by
            ext j; simp [Finset.sum_apply, Pi.single_apply]]
          simp [Real.norm_eq_abs, map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i : ι, |v i * fderiv ℝ W x (Pi.single (M := fun _ : ι ↦ ℝ) i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖v‖ * (2 * C * (1 + 2 ^ p) * 2 ^ (p - 1) * (1 + ‖x‖ ^ (p - 1))) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (hcoord i)
            (abs_nonneg _) (norm_nonneg v)
    _ = (Fintype.card ι : ℝ) * (2 * C * (1 + 2 ^ p) * 2 ^ (p - 1)) * (1 + ‖x‖ ^ (p - 1)) *
          ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Existential form of Dacorogna's Proposition 2.32 gradient growth bound on `ι → ℝ`. -/
theorem exists_norm_fderiv_le_of_isSeparatelyConvex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : (ι → ℝ) → ℝ} (hW : IsSeparatelyConvex W) {C p : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hgrowth : ∀ x : ι → ℝ, |W x| ≤ C * (1 + ‖x‖ ^ p)) :
    ∃ C' ≥ 0, ∀ x : ι → ℝ, DifferentiableAt ℝ W x → ‖fderiv ℝ W x‖ ≤ C' * (1 + ‖x‖ ^ (p - 1)) :=
  ⟨(Fintype.card ι : ℝ) * (2 * C * (1 + 2 ^ p) * 2 ^ (p - 1)), by positivity,
    fun _ hd ↦ norm_fderiv_le_of_isSeparatelyConvex hW hC hp hgrowth hd⟩

/-- **Dimension-independent gradient growth bound for globally convex functions** on any real
normed space `E`. -/
theorem norm_fderiv_le_of_convexOn_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → ℝ} (hW : ConvexOn ℝ Set.univ W) {C p : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hgrowth : ∀ x : E, |W x| ≤ C * (1 + ‖x‖ ^ p)) {x : E} (hd : DifferentiableAt ℝ W x) :
    ‖fderiv ℝ W x‖ ≤ 2 * C * (1 + 2 ^ p) * 2 ^ (p - 1) * (1 + ‖x‖ ^ (p - 1)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
    let g : ℝ → ℝ := fun t ↦ W (x + t • u)
    have hg_conv : ConvexOn ℝ Set.univ g :=
      ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
        simpa only [g, smul_eq_mul, show x + (a * s + b * t) • u = a • (x + s • u) + b • (x + t • u)
          by rw [show a = 1 - b by linarith]; module] using
          hW.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
    have hcomp : HasDerivAt g (fderiv ℝ W x u) 0 :=
      (by simpa using hd.hasFDerivAt : HasFDerivAt W (fderiv ℝ W x) (x + (0 : ℝ) • u)
        ).comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x)
    have hdu : |fderiv ℝ W x u| ≤ 2 * C * (1 + 2 ^ p) * 2 ^ (p - 1) * (1 + ‖x‖ ^ (p - 1)) := by
      rw [← hcomp.deriv]
      refine abs_deriv_le_of_convexOn_univ_growth hg_conv hcomp.differentiableAt hC hp
        (norm_nonneg x) fun s hs ↦ (hgrowth _).trans (mul_le_mul_of_nonneg_left (add_le_add_right
          (Real.rpow_le_rpow (norm_nonneg _) ?_ (zero_le_one.trans hp)) 1) hC)
      calc ‖x + (0 + s) • u‖ ≤ ‖x‖ + ‖s • u‖ := by simpa using norm_add_le x (s • u)
        _ = ‖x‖ + |s| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 2 * (1 + ‖x‖) := by rw [hu_norm, mul_one]; linarith
    rw [show ‖fderiv ℝ W x v‖ = |fderiv ℝ W x u| * ‖v‖ by
      conv_lhs => rw [show v = ‖v‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne'],
        map_smul, norm_smul, Real.norm_of_nonneg hnv.le, Real.norm_eq_abs, mul_comm]]
    exact mul_le_mul_of_nonneg_right hdu hnv.le

/-- Existential gradient growth bound for globally convex functions on any real normed space `E`. -/
theorem exists_norm_fderiv_le_of_convexOn_growth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : E → ℝ} (hW : ConvexOn ℝ Set.univ W) {C p : ℝ} (hC : 0 ≤ C)
    (hp : 1 ≤ p) (hgrowth : ∀ x : E, |W x| ≤ C * (1 + ‖x‖ ^ p)) :
    ∃ C' ≥ 0, ∀ x : E, DifferentiableAt ℝ W x → ‖fderiv ℝ W x‖ ≤ C' * (1 + ‖x‖ ^ (p - 1)) :=
  ⟨2 * C * (1 + 2 ^ p) * 2 ^ (p - 1), by positivity,
    fun _ hd ↦ norm_fderiv_le_of_convexOn_growth hW hC hp hgrowth hd⟩

private lemma one_add_rpow_opNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    1 + ‖L x‖ ^ r ≤ max 1 (‖L‖ ^ r) * (1 + ‖x‖ ^ r) := by
  have h1 : 1 ≤ max 1 (‖L‖ ^ r) := le_max_left _ _
  have h2 : ‖L x‖ ^ r ≤ max 1 (‖L‖ ^ r) * ‖x‖ ^ r :=
    (Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm x) hr).trans <| by
      rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) r)
  linarith

/-- **Dacorogna's Proposition 2.32 transported along any coordinate isomorphism**
`eLin : (ι → ℝ) ≃ₗ[ℝ] E`. -/
theorem exists_norm_fderiv_le_of_isSeparatelyConvex_equiv {ι E : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (eLin : (ι → ℝ) ≃ₗ[ℝ] E) {W : E → ℝ}
    (hW : IsSeparatelyConvex (fun x : ι → ℝ ↦ W (eLin x))) {C p : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hgrowth : ∀ x : E, |W x| ≤ C * (1 + ‖x‖ ^ p)) :
    ∃ C' ≥ 0, ∀ x : E, DifferentiableAt ℝ W x → ‖fderiv ℝ W x‖ ≤ C' * (1 + ‖x‖ ^ (p - 1)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : (ι → ℝ) ≃L[ℝ] E := eLin.toContinuousLinearEquiv
  obtain ⟨C₂, hC₂, hbd⟩ := exists_norm_fderiv_le_of_isSeparatelyConvex hW (by positivity) hp
    (C := C * max 1 (‖(e : (ι → ℝ) →L[ℝ] E)‖ ^ p)) fun x ↦ (hgrowth (e x)).trans <| by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (one_add_rpow_opNorm_le (e : (ι → ℝ) →L[ℝ] E) (zero_le_one.trans hp) x) hC
  let α : ℝ := max 1 (‖(e.symm : E →L[ℝ] (ι → ℝ))‖ ^ (p - 1))
  refine ⟨C₂ * α * ‖(e.symm : E →L[ℝ] (ι → ℝ))‖, by positivity, fun x hd ↦ ?_⟩
  have hWe : DifferentiableAt ℝ (W ∘ e) (e.symm x) :=
    (by simpa using hd : DifferentiableAt ℝ W (e (e.symm x))).comp (e.symm x)
      (e : (ι → ℝ) →L[ℝ] E).differentiableAt
  have hfW : fderiv ℝ W x = (fderiv ℝ (W ∘ e) (e.symm x)).comp (e.symm : E →L[ℝ] (ι → ℝ)) := by
    have hcomp := hWe.hasFDerivAt.comp x (e.symm : E →L[ℝ] (ι → ℝ)).hasFDerivAt
    rw [show (W ∘ e) ∘ e.symm = W by ext y; simp] at hcomp; exact hcomp.fderiv
  calc ‖fderiv ℝ W x‖
      ≤ ‖fderiv ℝ (W ∘ e) (e.symm x)‖ * ‖(e.symm : E →L[ℝ] (ι → ℝ))‖ := by
          rw [hfW]; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C₂ * (1 + ‖e.symm x‖ ^ (p - 1))) * ‖(e.symm : E →L[ℝ] (ι → ℝ))‖ :=
        mul_le_mul_of_nonneg_right (hbd (e.symm x) hWe) (norm_nonneg _)
    _ ≤ (C₂ * (α * (1 + ‖x‖ ^ (p - 1)))) * ‖(e.symm : E →L[ℝ] (ι → ℝ))‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (one_add_rpow_opNorm_le (e.symm : E →L[ℝ] (ι → ℝ)) (sub_nonneg.mpr hp) x) hC₂)
          (norm_nonneg _)
    _ = C₂ * α * ‖(e.symm : E →L[ℝ] (ι → ℝ))‖ * (1 + ‖x‖ ^ (p - 1)) := by ring

section MatrixDacorogna

open scoped Matrix.Norms.Frobenius

/-- **Dacorogna's Proposition 2.32 on finite matrix spaces (Frobenius norm)**: if
`W : Matrix m n ℝ → ℝ` is entrywise separately convex with `|W A| ≤ C * (1 + ‖A‖ ^ p)` (`1 ≤ p`),
then `∃ C' ≥ 0` with `|fderiv ℝ W A B| ≤ C' * (1 + ‖A‖ ^ (p - 1)) * ‖B‖` wherever differentiable. -/
theorem exists_abs_fderiv_le_of_isSeparatelyConvex_matrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {W : Matrix m n ℝ → ℝ}
    (hW : IsSeparatelyConvex (fun x : m × n → ℝ ↦ W (Matrix.of (Function.curry x))))
    {C p : ℝ} (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hgrowth : ∀ A : Matrix m n ℝ, |W A| ≤ C * (1 + ‖A‖ ^ p)) :
    ∃ C' ≥ 0, ∀ A B : Matrix m n ℝ, DifferentiableAt ℝ W A →
      |fderiv ℝ W A B| ≤ C' * (1 + ‖A‖ ^ (p - 1)) * ‖B‖ := by
  let mIso : EuclideanSpace ℝ (m × n) ≃ₗᵢ[ℝ] Matrix m n ℝ :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      invFun := fun A ↦ (EuclideanSpace.equiv (m × n) ℝ).symm fun p ↦ A p.1 p.2
      left_inv := fun _ ↦ by ext ⟨i, j⟩; rfl
      right_inv := fun _ ↦ by ext i j; rfl
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl
      norm_map' := fun v ↦ by
        rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, ← Real.sqrt_eq_rpow,
          ← Fintype.sum_prod_type']; simp }
  obtain ⟨C', hC', hbd⟩ := exists_norm_fderiv_le_of_isSeparatelyConvex_equiv
    (EuclideanSpace.equiv (m × n) ℝ).symm.toLinearEquiv hW hC hp
    (fun v ↦ by simpa [mIso.norm_map] using hgrowth (mIso v))
  refine ⟨C', hC', fun A B hd ↦ ?_⟩
  have hWe : DifferentiableAt ℝ (W ∘ mIso) (mIso.symm A) :=
    (by simpa using hd : DifferentiableAt ℝ W (mIso (mIso.symm A))).comp (mIso.symm A)
      mIso.toContinuousLinearEquiv.differentiableAt
  have hchain : fderiv ℝ (W ∘ mIso) (mIso.symm A) (mIso.symm B) = fderiv ℝ W A B := by
    have hcomp := (by simpa using hd.hasFDerivAt : HasFDerivAt W (fderiv ℝ W A)
      (mIso (mIso.symm A))).comp (mIso.symm A) mIso.toContinuousLinearEquiv.hasFDerivAt
    rw [hcomp.fderiv]; exact congrArg (fderiv ℝ W A) (mIso.apply_symm_apply B)
  rw [← hchain, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ (W ∘ mIso) (mIso.symm A) (mIso.symm B)‖
      ≤ ‖fderiv ℝ (W ∘ mIso) (mIso.symm A)‖ * ‖mIso.symm B‖ :=
        (fderiv ℝ (W ∘ mIso) (mIso.symm A)).le_opNorm _
    _ ≤ (C' * (1 + ‖mIso.symm A‖ ^ (p - 1))) * ‖mIso.symm B‖ :=
        mul_le_mul_of_nonneg_right (hbd (mIso.symm A) hWe) (norm_nonneg _)
    _ = C' * (1 + ‖A‖ ^ (p - 1)) * ‖B‖ := by simp [mIso.symm.norm_map]

end MatrixDacorogna

end SeparateConvexityAndDacorogna

/-! ### Schur-complement positive-definiteness criterion -/

section SchurComplement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Schur-complement positive-definiteness equivalence** on any real inner product space `E`. -/
theorem schur_quadratic_pos_iff (a : ℝ) (b : E) (Q : E →L[ℝ] E) :
    (0 < a ∧ ∀ v : E, v ≠ 0 → ⟪b, v⟫_ℝ ^ 2 < a * ⟪Q v, v⟫_ℝ) ↔
      ∀ (s : ℝ) (v : E), (s ≠ 0 ∨ v ≠ 0) →
        0 < a * s ^ 2 + 2 * s * ⟪b, v⟫_ℝ + ⟪Q v, v⟫_ℝ := by
  constructor
  · rintro ⟨ha, hS⟩ s v hsv
    by_cases hv : v = 0
    · subst hv; simp only [inner_zero_right, mul_zero, map_zero, add_zero]
      exact mul_pos ha (sq_pos_of_ne_zero (hsv.resolve_right (not_not.mpr rfl)))
    · refine pos_of_mul_pos_right ?_ ha.le
      rw [show a * (a * s ^ 2 + 2 * s * ⟪b, v⟫_ℝ + ⟪Q v, v⟫_ℝ) =
        (a * s + ⟪b, v⟫_ℝ) ^ 2 + (a * ⟪Q v, v⟫_ℝ - ⟪b, v⟫_ℝ ^ 2) by ring]
      linarith [sq_nonneg (a * s + ⟪b, v⟫_ℝ), hS v hv]
  · intro hpos
    have ha : 0 < a := by simpa using hpos 1 0 (Or.inl one_ne_zero)
    refine ⟨ha, fun v hv ↦ ?_⟩
    have hmul := mul_pos ha (hpos (-⟪b, v⟫_ℝ / a) v (Or.inr hv))
    rw [show a * (a * (-⟪b, v⟫_ℝ / a) ^ 2 + 2 * (-⟪b, v⟫_ℝ / a) * ⟪b, v⟫_ℝ + ⟪Q v, v⟫_ℝ) =
      a * ⟪Q v, v⟫_ℝ - ⟪b, v⟫_ℝ ^ 2 by field_simp [ha.ne']; ring] at hmul
    linarith

/-- **Schur-complement positive-definiteness criterion** on a nontrivial inner product space `E`. -/
theorem schur_quadratic_pos [Nontrivial E] {a : ℝ} {b : E} {Q : E →L[ℝ] E}
    (hQ : ∀ v : E, v ≠ 0 → 0 < ⟪Q v, v⟫_ℝ)
    (hS : ∀ v : E, v ≠ 0 → ⟪b, v⟫_ℝ ^ 2 < a * ⟪Q v, v⟫_ℝ)
    {s : ℝ} {v : E} (hsv : s ≠ 0 ∨ v ≠ 0) :
    0 < a * s ^ 2 + 2 * s * ⟪b, v⟫_ℝ + ⟪Q v, v⟫_ℝ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  exact (schur_quadratic_pos_iff a b Q).mp
    ⟨pos_of_mul_pos_left ((sq_nonneg ⟪b, v₀⟫_ℝ).trans_lt (hS v₀ hv₀)) (hQ v₀ hv₀).le, hS⟩ s v hsv

/-- **Cauchy–Schwarz Schur-complement positivity** from coercivity of `Q` and `‖b‖² < a * c`. -/
theorem schur_quadratic_pos_of_coercive {a c : ℝ} {b : E} {Q : E →L[ℝ] E}
    (ha : 0 < a) (hQ : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫_ℝ)
    (hbc : ‖b‖ ^ 2 < a * c) {s : ℝ} {v : E} (hsv : s ≠ 0 ∨ v ≠ 0) :
    0 < a * s ^ 2 + 2 * s * ⟪b, v⟫_ℝ + ⟪Q v, v⟫_ℝ := by
  refine (schur_quadratic_pos_iff a b Q).mp ⟨ha, fun w hw ↦ ?_⟩ s v hsv
  calc ⟪b, w⟫_ℝ ^ 2 = |⟪b, w⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖b‖ * ‖w‖) ^ 2 := sq_le_sq'
        (by linarith [abs_nonneg ⟪b, w⟫_ℝ, mul_nonneg (norm_nonneg b) (norm_nonneg w)])
        (abs_real_inner_le_norm b w)
    _ < a * (c * ‖w‖ ^ 2) := by
        rw [mul_pow, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hbc (sq_pos_of_pos (norm_pos_iff.mpr hw))
    _ ≤ a * ⟪Q w, w⟫_ℝ := mul_le_mul_of_nonneg_left (hQ w) ha.le

/-- **Quantitative coercivity under the Schur-complement condition**:
`∃ μ > 0, ∀ s v, μ * (s² + ‖v‖²) ≤ a * s² + 2 * s * ⟪b, v⟫ + ⟪Q v, v⟫`. -/
theorem exists_coercive_schur_quadratic {a c : ℝ} {b : E} {Q : E →L[ℝ] E}
    (ha : 0 < a) (hc : 0 < c) (hQ : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪Q v, v⟫_ℝ)
    (hbc : ‖b‖ ^ 2 < a * c) :
    ∃ μ > 0, ∀ (s : ℝ) (v : E),
      μ * (s ^ 2 + ‖v‖ ^ 2) ≤ a * s ^ 2 + 2 * s * ⟪b, v⟫_ℝ + ⟪Q v, v⟫_ℝ := by
  let θ : ℝ := (a * c - ‖b‖ ^ 2) / (2 * a * c)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hbc) (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [sq_nonneg ‖b‖])
  let a' : ℝ := (1 - θ) * a; let c' : ℝ := (1 - θ) * c
  have hdisc : ‖b‖ ^ 2 ≤ a' * c' := by
    have h1θ : 1 - θ = (a * c + ‖b‖ ^ 2) / (2 * a * c) := by
      simp only [θ]; field_simp [ha.ne', hc.ne']; ring
    rw [show a' * c' = (1 - θ) ^ 2 * (a * c) by simp only [a', c']; ring, h1θ,
      div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a * c - ‖b‖ ^ 2)]
  refine ⟨min (θ * a) (θ * c), lt_min (mul_pos hθ0 ha) (mul_pos hθ0 hc), fun s v ↦ ?_⟩
  have h2sv : -2 * |s| * (‖b‖ * ‖v‖) ≤ 2 * s * ⟪b, v⟫_ℝ := by
    have h1 : |2 * s * ⟪b, v⟫_ℝ| ≤ 2 * |s| * (‖b‖ * ‖v‖) := by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm b v) (by positivity)
    linarith [(abs_le.mp h1).1]
  have hrem : 0 ≤ a' * s ^ 2 - 2 * |s| * (‖b‖ * ‖v‖) + c' * ‖v‖ ^ 2 := by
    refine nonneg_of_mul_nonneg_right ?_ (mul_pos (sub_pos.mpr hθ1) ha)
    rw [show a' * (a' * s ^ 2 - 2 * |s| * (‖b‖ * ‖v‖) + c' * ‖v‖ ^ 2) =
      (a' * |s| - ‖b‖ * ‖v‖) ^ 2 + (a' * c' - ‖b‖ ^ 2) * ‖v‖ ^ 2 by rw [← sq_abs s]; ring]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg _))
  nlinarith [hQ v, mul_le_mul_of_nonneg_right (min_le_left (θ * a) (θ * c)) (sq_nonneg s),
    mul_le_mul_of_nonneg_right (min_le_right (θ * a) (θ * c)) (sq_nonneg ‖v‖),
    show a = θ * a + a' by simp only [a']; ring, show c = θ * c + c' by simp only [c']; ring]

/-- **Matrix Schur-complement positive-definiteness equivalence** for `Q : Matrix n n ℝ`. -/
theorem schur_matrix_quadratic_pos_iff {n : Type*} [Fintype n] (a : ℝ) (b : n → ℝ)
    (Q : Matrix n n ℝ) :
    (0 < a ∧ ∀ v : n → ℝ, v ≠ 0 → (dotProduct b v) ^ 2 < a * dotProduct v (Q.mulVec v)) ↔
      ∀ (s : ℝ) (v : n → ℝ), (s ≠ 0 ∨ v ≠ 0) →
        0 < a * s ^ 2 + 2 * s * dotProduct b v + dotProduct v (Q.mulVec v) := by
  let e : (n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm.toLinearEquiv
  let QE : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    (e.toLinearMap.comp (Q.mulVecLin.comp e.symm.toLinearMap)).toContinuousLinearMap
  have hinner_b : ∀ v : n → ℝ, ⟪e b, e v⟫_ℝ = dotProduct b v := fun v ↦ by
    simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hinner_Q : ∀ v : n → ℝ, ⟪QE (e v), e v⟫_ℝ = dotProduct v (Q.mulVec v) := fun v ↦ by
    change ⟪e (Q.mulVec (e.symm (e v))), e v⟫_ℝ = dotProduct v (Q.mulVec v)
    rw [e.symm_apply_apply]; simp [e, EuclideanSpace.inner_eq_star_dotProduct]
  simpa only [e.surjective.forall, hinner_b, hinner_Q, ne_eq, map_eq_zero_iff e e.injective] using
    schur_quadratic_pos_iff a (e b) QE

end SchurComplement

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Exact quadratic witness on any real inner product space `E`. -/
theorem taylorRemainder_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    taylorRemainder (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  have hnorm : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
    rw [show (fun z : E ↦ ‖z‖ ^ 2) = fun z : E ↦ ⟪z, z⟫_ℝ by
      ext z; exact (real_inner_self_eq_norm_sq z).symm]
    exact ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv
      (by ext v; simp [real_inner_comm, two_mul])
  have hf : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ y) y :=
    (hnorm.const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp)
  rw [hf.taylorRemainder_eq, innerSL_apply_apply, norm_sub_sq_real, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm y x]; ring

/-- The bilinear product `x ↦ x 0 * x 1` on `Fin 2 → ℝ` is separately convex. -/
theorem isSeparatelyConvex_prod_finTwo :
    IsSeparatelyConvex (fun x : Fin 2 → ℝ ↦ x 0 * x 1) := fun x i ↦ by
  fin_cases i <;> exact ⟨convex_univ, fun s _ t _ a b _ _ _ ↦ by
    simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]; linarith⟩

/-- The bilinear product `x ↦ x 0 * x 1` on `Fin 2 → ℝ` is not globally convex. -/
theorem not_convexOn_prod_finTwo :
    ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ x 0 * x 1) := fun hconv ↦ by
  have h := hconv.2 (Set.mem_univ (![1, -1] : Fin 2 → ℝ)) (Set.mem_univ ![-1, 1])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show ((1 / 2 : ℝ) • (![1, -1] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![-1, 1]) = 0 by
    ext i; fin_cases i <;> simp] at h
  norm_num at h

/-- The concave coordinate function `x ↦ -(x 0) ^ 2` on `Fin 2 → ℝ` is not separately convex. -/
theorem not_isSeparatelyConvex_neg_sq_finTwo :
    ¬ IsSeparatelyConvex (fun x : Fin 2 → ℝ ↦ -(x 0) ^ 2) := fun hsc ↦ by
  have h := (hsc 0 0).2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Function.update_self, smul_eq_mul] at h; norm_num at h

/-- Non-vacuity and strict separation witness for `Convex.IsSeparatelyConvex`. -/
theorem exists_isSeparatelyConvex_not_convexOn :
    ∃ W : (Fin 2 → ℝ) → ℝ, IsSeparatelyConvex W ∧ ¬ ConvexOn ℝ Set.univ W :=
  ⟨fun x ↦ x 0 * x 1, isSeparatelyConvex_prod_finTwo, not_convexOn_prod_finTwo⟩

/-- Non-tautology witness for `Convex.IsSeparatelyConvex`. -/
theorem exists_not_isSeparatelyConvex : ∃ W : (Fin 2 → ℝ) → ℝ, ¬ IsSeparatelyConvex W :=
  ⟨fun x ↦ -(x 0) ^ 2, not_isSeparatelyConvex_neg_sq_finTwo⟩

/-- Non-vacuity witness for Schur-complement positivity on any `[Nontrivial E]` real inner
product space. -/
theorem schur_quadratic_witness_nontrivial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (a : ℝ) (b : E) (Q : E →L[ℝ] E),
      (∀ v : E, v ≠ 0 → 0 < ⟪Q v, v⟫_ℝ) ∧
      (∀ v : E, v ≠ 0 → ⟪b, v⟫_ℝ ^ 2 < a * ⟪Q v, v⟫_ℝ) ∧
      (∀ (s : ℝ) (v : E), (s ≠ 0 ∨ v ≠ 0) → 0 < a * s ^ 2 + 2 * s * ⟪b, v⟫_ℝ + ⟪Q v, v⟫_ℝ) := by
  have hQ : ∀ v : E, v ≠ 0 → 0 < ⟪ContinuousLinearMap.id ℝ E v, v⟫_ℝ := fun v hv ↦ by
    simp [sq_pos_of_pos (norm_pos_iff.mpr hv)]
  have hS : ∀ v : E, v ≠ 0 → ⟪(0 : E), v⟫_ℝ ^ 2 < 2 * ⟪ContinuousLinearMap.id ℝ E v, v⟫_ℝ :=
    fun v hv ↦ by simp [mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hv))]
  exact ⟨2, 0, ContinuousLinearMap.id ℝ E, hQ, hS, fun _ _ hsv ↦ schur_quadratic_pos hQ hS hsv⟩

/-- Sharpness witness for strict Schur inequality on `[Nontrivial E]`: vanishes at `(-1, u)`. -/
theorem schur_quadratic_sharpness_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (a : ℝ) (b : E) (Q : E →L[ℝ] E) (s : ℝ) (v : E),
      0 < a ∧ (∀ w : E, w ≠ 0 → 0 < ⟪Q w, w⟫_ℝ) ∧ (s ≠ 0 ∨ v ≠ 0) ∧
      a * s ^ 2 + 2 * s * ⟪b, v⟫_ℝ + ⟪Q v, v⟫_ℝ = 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  refine ⟨1, ‖w‖⁻¹ • w, ContinuousLinearMap.id ℝ E, -1, ‖w‖⁻¹ • w, one_pos,
    fun z hz ↦ by simp [sq_pos_of_pos (norm_pos_iff.mpr hz)], Or.inl (by norm_num), ?_⟩
  simp [hu]; ring

/-- Sharpness witness for Young's `ε`-weighted absorption inequality at `p = 2, ε = 1 / 2`. -/
theorem young_epsilon_sharpness_two :
    youngEpsilonConst 2 (1 / 2) = 1 / 2 ∧
      (1 : ℝ) * 1 = (1 / 2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) +
        youngEpsilonConst 2 (1 / 2) * (1 : ℝ) ^ ((2 : ℝ) / (2 - 1)) := by
  have hc : youngEpsilonConst 2 (1 / 2) = 1 / 2 := by rw [youngEpsilonConst_def]; norm_num
  exact ⟨hc, by rw [hc]; norm_num⟩

end Witnesses

end Convex
