/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlow.GraphicalMCFGradient

import PaperLib.Geometry.MeanCurvatureBernstein.GraphJacobiOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Trace

/-!
# Flat-Gradient Simons Inequality for Graphical Mean Curvature Flow

This module proves the Simons-type parabolic differential inequality for `|A_w|²` at any space-time
point where the spatial gradient `∇ (w t₀) x₀ = 0`, together with general `graphHessianMatrix`
calculus lemmas used in the proof of the Ecker–Huisken (1991) interior curvature estimate.

## Main results

* `PaperLib.GeometricFlow.graphHessianMatrix_mul`, `graphHessianMatrix_sum`,
  `graphHessianMatrix_sub`, `graphHessianMatrix_const`: elementary Hessian calculus rules.
* `PaperLib.GeometricFlow.graphSecondFFNormSq_eq_expanded_sum`: explicit four-index expansion of
  `graphSecondFFNormSq u y`.
* `PaperLib.GeometricFlow.two_mul_graphSecondFFNormSq_mul_parabolicOp_le_at_grad_zero`: at a point
  `(t₀, x₀)` with `∇ (w t₀) x₀ = 0`,
  `2 |A_w|² L_w(|A_w|²) + |∇(|A_w|²)|²_{g⁻¹(∇ w)} ≤ 4 |A_w|⁶`.

## References

* K. Ecker and G. Huisken, *Interior estimates for hypersurfaces moving by mean curvature*,
  Invent. Math. **105** (1991), no. 3, 547–569, Section 3.
* G. Huisken, *Flow by mean curvature of convex surfaces into spheres*,
  J. Differential Geom. **20** (1984), no. 1, 237–266, Theorem 3.4.
* K. Ecker, *Regularity Theory for Mean Curvature Flow*, Progress in Nonlinear Differential
  Equations and Their Applications, vol. 57, Birkhäuser, 2004, Chapter 4.
-/

public section

namespace PaperLib.GeometricFlow

open Filter Function InnerProductSpace Matrix Metric Set TauCeti Topology TranslatingSoliton
open scoped ContDiff Gradient Matrix RealInnerProductSpace

private lemma contDiffAt_time_slice' {n : ℕ} {m : WithTop ℕ∞}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ m (Function.uncurry w) (t, x)) :
    ContDiffAt ℝ m (w t) x :=
  hw.comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- Product rule for the Hessian matrix of scalar functions on `ℝ^n`. -/
theorem graphHessianMatrix_mul {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (a b : Fin n) :
    graphHessianMatrix (fun y ↦ f y * g y) x a b =
      graphHessianMatrix f x a b * g x +
      fderiv ℝ f x (EuclideanSpace.single a 1) * fderiv ℝ g x (EuclideanSpace.single b 1) +
      fderiv ℝ f x (EuclideanSpace.single b 1) * fderiv ℝ g x (EuclideanSpace.single a 1) +
      f x * graphHessianMatrix g x a b := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (EuclideanSpace.single a 1)) =ᶠ[𝓝 x]
      fun y ↦ f y * fderiv ℝ g y (EuclideanSpace.single a 1) +
        g y * fderiv ℝ f y (EuclideanSpace.single a 1) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    have hfd := (hfy.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hgy.differentiableAt (by norm_num)).hasFDerivAt
    rw [hfd.fderiv]; simp [smul_eq_mul]
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hg_diff : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single a 1)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).differentiableAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  have hdg_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single a 1)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).differentiableAt.comp x
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  have hstep : graphHessianMatrix (fun y ↦ f y * g y) x a b =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (EuclideanSpace.single a 1)) x
        (EuclideanSpace.single b 1) := by
    rw [graphHessianMatrix_symm_apply (hf.mul hg) a b, graphHessianMatrix_apply]
    have h1 :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp x
        (((hf.mul hg).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt
    simpa [Function.comp_def] using
      (congrArg (fun L ↦ L (EuclideanSpace.single b 1)) h1.fderiv).symm
  have hf_step : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single a 1)) x
      (EuclideanSpace.single b 1) = graphHessianMatrix f x a b := by
    rw [graphHessianMatrix_symm_apply hf a b, graphHessianMatrix_apply]
    have h1 :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp x
        ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L ↦ L (EuclideanSpace.single b 1)) h1.fderiv
  have hg_step : fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single a 1)) x
      (EuclideanSpace.single b 1) = graphHessianMatrix g x a b := by
    rw [graphHessianMatrix_symm_apply hg a b, graphHessianMatrix_apply]
    have h1 :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp x
        ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L ↦ L (EuclideanSpace.single b 1)) h1.fderiv
  have hfd_sum := (hf_diff.hasFDerivAt.fun_mul hdg_diff.hasFDerivAt).fun_add
    (hg_diff.hasFDerivAt.fun_mul hdf_diff.hasFDerivAt)
  rw [hstep, hev.fderiv_eq, hfd_sum.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hf_step, hg_step]
  ring

/-- Finite-sum rule for the Hessian matrix of scalar functions on `ℝ^n`. -/
theorem graphHessianMatrix_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) (a b : Fin n) :
    graphHessianMatrix (fun y ↦ ∑ i ∈ s, f i y) x a b =
      ∑ i ∈ s, graphHessianMatrix (f i) x a b := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ ∑ i ∈ s, f i z) y
      (EuclideanSpace.single a 1)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i ∈ s, fderiv ℝ (f i) y (EuclideanSpace.single a 1) := by
    have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y :=
      s.eventually_all.mpr fun i hi ↦ (hf i hi).eventually (by simp)
    filter_upwards [hall] with y hy
    have hfd := HasFDerivAt.fun_sum fun i hi ↦
      ((hy i hi).differentiableAt (by norm_num)).hasFDerivAt
    rw [hfd.fderiv]; simp
  have hcd_sum : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, f i y) x := ContDiffAt.sum hf
  have hstep : graphHessianMatrix (fun y ↦ ∑ i ∈ s, f i y) x a b =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ∑ i ∈ s, f i z) y
        (EuclideanSpace.single a 1)) x (EuclideanSpace.single b 1) := by
    rw [graphHessianMatrix_symm_apply hcd_sum a b, graphHessianMatrix_apply]
    have h1 :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp x
        ((hcd_sum.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    simpa [Function.comp_def] using
      (congrArg (fun L ↦ L (EuclideanSpace.single b 1)) h1.fderiv).symm
  have hfi_diff (i : ι) (hi : i ∈ s) :
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (f i) y (EuclideanSpace.single a 1)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).differentiableAt.comp x
      (((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  have hfd_sum := HasFDerivAt.fun_sum fun i hi ↦ (hfi_diff i hi).hasFDerivAt
  rw [hstep, hev.fderiv_eq, hfd_sum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [graphHessianMatrix_symm_apply (hf i hi) a b, graphHessianMatrix_apply]
  have h1 :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp x
      (((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  simpa [Function.comp_def] using congrArg (fun L ↦ L (EuclideanSpace.single b 1)) h1.fderiv

/-- Difference rule for the Hessian matrix of scalar functions on `ℝ^n`. -/
theorem graphHessianMatrix_sub {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (a b : Fin n) :
    graphHessianMatrix (fun y ↦ f y - g y) x a b =
      graphHessianMatrix f x a b - graphHessianMatrix g x a b := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ f z - g z) y (EuclideanSpace.single a 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single a 1) -
        fderiv ℝ g y (EuclideanSpace.single a 1) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    have hfd := (hfy.differentiableAt (by norm_num)).hasFDerivAt.fun_sub
      (hgy.differentiableAt (by norm_num)).hasFDerivAt
    rw [hfd.fderiv]; simp
  have hstep (h : EuclideanSpace ℝ (Fin n) → ℝ) (hh : ContDiffAt ℝ 2 h x) :
      graphHessianMatrix h x a b =
        fderiv ℝ (fun y ↦ fderiv ℝ h y (EuclideanSpace.single a 1)) x
          (EuclideanSpace.single b 1) := by
    rw [graphHessianMatrix_symm_apply hh a b, graphHessianMatrix_apply]
    have h1 :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp x
        ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    simpa [Function.comp_def] using
      (congrArg (fun L ↦ L (EuclideanSpace.single b 1)) h1.fderiv).symm
  have hdf : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single a 1)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).differentiableAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  have hdg : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single a 1)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).differentiableAt.comp x
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  rw [hstep _ (hf.sub hg), hev.fderiv_eq, (hdf.hasFDerivAt.fun_sub hdg.hasFDerivAt).fderiv,
    sub_apply, hstep f hf, hstep g hg]

/-- The Hessian matrix of a constant function vanishes identically. -/
theorem graphHessianMatrix_const {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (a b : Fin n) :
    graphHessianMatrix (fun _ ↦ c) x a b = 0 := by
  rw [graphHessianMatrix_apply]
  have h0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 := by
    ext y v; simp
  rw [h0]; simp

private lemma graphHessianMatrix_fourth_symm {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 4 u x) (i a b : Fin n) :
    graphHessianMatrix (fun y ↦ graphHessianMatrix u y i i) x a b =
      graphHessianMatrix (fun y ↦ graphHessianMatrix u y a b) x i i := by
  have hstep_adj (p q r s : Fin n) :
      graphHessianMatrix (fun y ↦ graphHessianMatrix u y p q) x r s =
        graphHessianMatrix (fun y ↦ graphHessianMatrix u y p r) x q s := by
    have hfp : ContDiffAt ℝ 3 (fun y ↦ fderiv ℝ u y (EuclideanSpace.single p 1)) x :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single p (1 : ℝ))).contDiff.contDiffAt.comp x
        (hu.fderiv_right (m := 3) (by norm_num))
    have heq_fn (k l : Fin n) :
        (fun y ↦ fderiv ℝ (fun z ↦ graphHessianMatrix u z p k) y (EuclideanSpace.single l 1))
          =ᶠ[𝓝 x]
        (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single p 1))) y
          (EuclideanSpace.single l 1) (EuclideanSpace.single k 1)) := by
      filter_upwards [hu.eventually (by simp), hfp.eventually (by simp)] with y huy hfpy
      have hev_z : (fun z ↦ graphHessianMatrix u z p k) =ᶠ[𝓝 y]
          fun z ↦ fderiv ℝ (fun t ↦ fderiv ℝ u t (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single k 1) := by
        filter_upwards [huy.eventually (by simp)] with z huz
        have huz2 : ContDiffAt ℝ 2 u z := huz.of_le (by norm_num)
        rw [graphHessianMatrix_symm_apply huz2 p k, graphHessianMatrix_apply]
        have h1 :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).hasFDerivAt.comp z
            ((huz2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        simpa [Function.comp_def] using
          (congrArg (fun L ↦ L (EuclideanSpace.single k 1)) h1.fderiv).symm
      rw [hev_z.fderiv_eq]
      have hfpy2 : ContDiffAt ℝ 2 (fun z ↦ fderiv ℝ u z (EuclideanSpace.single p 1)) y :=
        hfpy.of_le (by norm_num)
      have h1 :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp y
          ((hfpy2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      simpa [Function.comp_def] using congrArg (fun L ↦ L (EuclideanSpace.single l 1)) h1.fderiv
    have hsym_ev :
        (fun y ↦ fderiv ℝ (fun z ↦ graphHessianMatrix u z p q) y (EuclideanSpace.single r 1))
          =ᶠ[𝓝 x]
        (fun y ↦ fderiv ℝ (fun z ↦ graphHessianMatrix u z p r) y
          (EuclideanSpace.single q 1)) := by
      filter_upwards [heq_fn q r, heq_fn r q, hfp.eventually (by simp)] with y h1 h2 hfpy
      have hfpy2 : ContDiffAt ℝ 2 (fun z ↦ fderiv ℝ u z (EuclideanSpace.single p 1)) y :=
        hfpy.of_le (by norm_num)
      rw [h1, h2]
      exact (hfpy2.isSymmSndFDerivAt (by simp)).eq _ _
    have hcd1 : ContDiffAt ℝ 2 (fun y ↦ graphHessianMatrix u y p q) x :=
      contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hu) p q
    have hcd2 : ContDiffAt ℝ 2 (fun y ↦ graphHessianMatrix u y p r) x :=
      contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hu) p r
    have hval (k l : Fin n) (hcd : ContDiffAt ℝ 2 (fun y ↦ graphHessianMatrix u y p k) x) :
        graphHessianMatrix (fun y ↦ graphHessianMatrix u y p k) x l s =
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ graphHessianMatrix u z p k) y
            (EuclideanSpace.single l 1)) x (EuclideanSpace.single s 1) := by
      rw [graphHessianMatrix_symm_apply hcd l s, graphHessianMatrix_apply]
      have h1 :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).hasFDerivAt.comp x
          ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      simpa [Function.comp_def] using
        (congrArg (fun L ↦ L (EuclideanSpace.single s 1)) h1.fderiv).symm
    rw [hval q r hcd1, hval r q hcd2, hsym_ev.fderiv_eq]
  have hsym12 (p q r s : Fin n) :
      graphHessianMatrix (fun y ↦ graphHessianMatrix u y p q) x r s =
        graphHessianMatrix (fun y ↦ graphHessianMatrix u y q p) x r s := by
    have hev : (fun y ↦ graphHessianMatrix u y p q) =ᶠ[𝓝 x]
        fun y ↦ graphHessianMatrix u y q p := by
      filter_upwards [hu.eventually (by simp)] with y huy
      exact graphHessianMatrix_symm_apply (huy.of_le (by norm_num)) p q
    rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
      (Filter.EventuallyEq.fderiv hev).fderiv_eq]
  have hsym34 (p q r s : Fin n) :
      graphHessianMatrix (fun y ↦ graphHessianMatrix u y p q) x r s =
        graphHessianMatrix (fun y ↦ graphHessianMatrix u y p q) x s r :=
    graphHessianMatrix_symm_apply
      (contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hu) p q) r s
  calc graphHessianMatrix (fun y ↦ graphHessianMatrix u y i i) x a b
      = graphHessianMatrix (fun y ↦ graphHessianMatrix u y i a) x i b := hstep_adj i i a b
    _ = graphHessianMatrix (fun y ↦ graphHessianMatrix u y a i) x i b := hsym12 i a i b
    _ = graphHessianMatrix (fun y ↦ graphHessianMatrix u y a i) x b i := hsym34 a i i b
    _ = graphHessianMatrix (fun y ↦ graphHessianMatrix u y a b) x i i := hstep_adj a i b i

private lemma hasDerivAt_hessian_eq_hessian_deriv {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 3 (Function.uncurry w) (t, x)) (a b : Fin n) :
    HasDerivAt (fun s ↦ graphHessianMatrix (w s) x a b)
      (graphHessianMatrix (fun y ↦ deriv (fun s ↦ w s y) t) x a b) t := by
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := Function.uncurry w
  let et : ℝ × EuclideanSpace ℝ (Fin n) := (1, 0)
  let ex : Fin n → ℝ × EuclideanSpace ℝ (Fin n) := fun k ↦ (0, EuclideanSpace.single k 1)
  have hF_d1 : ContDiffAt ℝ 2 (fderiv ℝ F) (t, x) := hw.fderiv_right (m := 2) (by norm_num)
  have hF_d2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ F)) (t, x) :=
    hF_d1.fderiv_right (m := 1) (by norm_num)
  have hdt_ev : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t, x),
      deriv (fun s ↦ w s p.2) p.1 = fderiv ℝ F p et := by
    filter_upwards [hw.eventually (by simp)] with ⟨s₀, y₀⟩ hp
    have h := ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp s₀
      ((hasFDerivAt_id (𝕜 := ℝ) s₀).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) y₀ s₀))).hasDerivAt
    exact h.deriv
  have hdx_ev (k : Fin n) : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t, x),
      fderiv ℝ (w p.1) p.2 (EuclideanSpace.single k 1) = fderiv ℝ F p (ex k) := by
    filter_upwards [hw.eventually (by simp)] with ⟨s₀, y₀⟩ hp
    have h := (hp.differentiableAt (by norm_num)).hasFDerivAt.comp y₀
      ((hasFDerivAt_const (𝕜 := ℝ) s₀ y₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀))
    have h' : HasFDerivAt (w s₀) _ y₀ := h
    rw [h'.fderiv]; rfl
  have hH_ev : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t, x),
      graphHessianMatrix (w p.1) p.2 a b = fderiv ℝ (fderiv ℝ F) p (ex b) (ex a) := by
    have h1 := (hw.eventually (by simp)).and (hdx_ev a).eventually_nhds
    filter_upwards [h1] with ⟨s₀, y₀⟩ ⟨hp, hda⟩
    have hwp2 : ContDiffAt ℝ 2 (w s₀) y₀ := (contDiffAt_time_slice' hp).of_le (by norm_num)
    have hslice : (fun z ↦ fderiv ℝ (w s₀) z (EuclideanSpace.single a 1)) =ᶠ[𝓝 y₀]
        fun z ↦ fderiv ℝ F (s₀, z) (ex a) := by
      have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (s₀, z)) y₀ :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.tendsto.eventually hda] with z hz
      exact hz
    have hstep : graphHessianMatrix (w s₀) y₀ a b =
        fderiv ℝ (fun z ↦ fderiv ℝ (w s₀) z (EuclideanSpace.single a 1)) y₀
          (EuclideanSpace.single b 1) := by
      rw [graphHessianMatrix_symm_apply hwp2 a b, graphHessianMatrix_apply]
      have hfd :=
        (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp y₀
          ((hwp2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      simpa [Function.comp_def] using
        (congrArg (fun L ↦ L (EuclideanSpace.single b 1)) hfd.fderiv).symm
    rw [hstep, hslice.fderiv_eq]
    have hfp_d1 : DifferentiableAt ℝ (fderiv ℝ F) (s₀, y₀) :=
      (hp.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    have hfd := ((ContinuousLinearMap.apply ℝ ℝ (ex a)).hasFDerivAt.comp y₀
      (hfp_d1.hasFDerivAt.comp y₀
        ((hasFDerivAt_const (𝕜 := ℝ) s₀ y₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀))))
    simpa [Function.comp_def] using congrArg (fun L ↦ L (EuclideanSpace.single b 1)) hfd.fderiv
  have hdt_H : HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ F) (s, x) (ex b) (ex a))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (t, x) et (ex b) (ex a)) t := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (ex a)).hasFDerivAt.comp (t, x)
      ((ContinuousLinearMap.apply ℝ _ (ex b)).hasFDerivAt.comp (t, x)
        (hF_d2.differentiableAt one_ne_zero).hasFDerivAt))
    have h2 := (h1.comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t))).hasDerivAt
    simpa [Function.comp_def, et] using h2
  have hdt_H' : HasDerivAt (fun s ↦ graphHessianMatrix (w s) x a b)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (t, x) et (ex b) (ex a)) t := by
    refine hdt_H.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun s : ℝ ↦ (s, x)) t := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.tendsto.eventually hH_ev] with s hs
    exact hs
  have hrhs_eq : graphHessianMatrix (fun y ↦ deriv (fun s ↦ w s y) t) x a b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (t, x) (ex b) (ex a) et := by
    have hev_x : (fun y ↦ deriv (fun s ↦ w s y) t) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ F (t, y) et := by
      have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (t, y)) x :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.tendsto.eventually hdt_ev] with y hy
      exact hy
    have hg_cd : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ F (t, y) et) x :=
      ((ContinuousLinearMap.apply ℝ ℝ et).contDiff.contDiffAt.comp (t, x) hF_d1).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    have hH_eq : graphHessianMatrix (fun y ↦ deriv (fun s ↦ w s y) t) x a b =
        graphHessianMatrix (fun y ↦ fderiv ℝ F (t, y) et) x a b := by
      rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
        (Filter.EventuallyEq.fderiv hev_x).fderiv_eq]
    rw [hH_eq]
    have hstep : graphHessianMatrix (fun y ↦ fderiv ℝ F (t, y) et) x a b =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ F (t, z) et) y
          (EuclideanSpace.single a 1)) x (EuclideanSpace.single b 1) := by
      rw [graphHessianMatrix_symm_apply hg_cd a b, graphHessianMatrix_apply]
      have hfd :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).hasFDerivAt.comp x
          ((hg_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      simpa [Function.comp_def] using
        (congrArg (fun L ↦ L (EuclideanSpace.single b 1)) hfd.fderiv).symm
    rw [hstep]
    have hda_ev :
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ F (t, z) et) y (EuclideanSpace.single a 1))
        =ᶠ[𝓝 x] fun y ↦ fderiv ℝ (fderiv ℝ F) (t, y) (ex a) et := by
      have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (t, y)) x :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.tendsto.eventually (hF_d1.eventually (by simp))] with y hy
      have hfd := ((ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp y
        ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y
          ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))))
      simpa [Function.comp_def, ex] using
        congrArg (fun L ↦ L (EuclideanSpace.single a 1)) hfd.fderiv
    rw [hda_ev.fderiv_eq]
    have hfd2 := ((ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ _ (ex a)).hasFDerivAt.comp x
        ((hF_d2.differentiableAt one_ne_zero).hasFDerivAt.comp x
          ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)))))
    simpa [Function.comp_def, ex] using
      congrArg (fun L ↦ L (EuclideanSpace.single b 1)) hfd2.fderiv
  have hsym1 : fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (t, x) (ex b) (ex a) et =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (t, x) (ex b) et (ex a) := by
    have hev : (fun p ↦ fderiv ℝ (fderiv ℝ F) p (ex a) et) =ᶠ[𝓝 (t, x)]
        fun p ↦ fderiv ℝ (fderiv ℝ F) p et (ex a) := by
      filter_upwards [hw.eventually (by simp)] with p hp
      have hp2 : ContDiffAt ℝ 2 F p := hp.of_le (by norm_num)
      exact (hp2.isSymmSndFDerivAt (by simp)).eq (ex a) et
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp (t, x)
      ((ContinuousLinearMap.apply ℝ _ (ex a)).hasFDerivAt.comp (t, x)
        (hF_d2.differentiableAt one_ne_zero).hasFDerivAt))
    have h2 := ((ContinuousLinearMap.apply ℝ ℝ (ex a)).hasFDerivAt.comp (t, x)
      ((ContinuousLinearMap.apply ℝ _ et).hasFDerivAt.comp (t, x)
        (hF_d2.differentiableAt one_ne_zero).hasFDerivAt))
    have heq := congrArg (fun L ↦ L (ex b)) (h1.fderiv.symm.trans (hev.fderiv_eq.trans h2.fderiv))
    simpa [Function.comp_def] using heq
  have hsym2 : fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (t, x) et (ex b) (ex a) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (t, x) (ex b) et (ex a) := by
    let g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ fderiv ℝ F p (ex a)
    have hg_cd : ContDiffAt ℝ 2 g (t, x) :=
      (ContinuousLinearMap.apply ℝ ℝ (ex a)).contDiff.contDiffAt.comp (t, x) hF_d1
    have hdg_ev : (fun p ↦ fderiv ℝ g p) =ᶠ[𝓝 (t, x)]
        fun p ↦ (ContinuousLinearMap.apply ℝ ℝ (ex a)).comp
          (fderiv ℝ (fderiv ℝ F) p) := by
      filter_upwards [hF_d1.eventually (by simp)] with p hp
      exact ((ContinuousLinearMap.apply ℝ ℝ (ex a)).hasFDerivAt.comp p
        (hp.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have hval (u v : ℝ × EuclideanSpace ℝ (Fin n)) :
        fderiv ℝ (fderiv ℝ g) (t, x) u v =
          fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (t, x) u v (ex a) := by
      let Lcomp := ContinuousLinearMap.compL ℝ (ℝ × EuclideanSpace ℝ (Fin n))
        (ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ℝ
        (ContinuousLinearMap.apply ℝ ℝ (ex a))
      have hfd := Lcomp.hasFDerivAt.comp (t, x)
        (hF_d2.differentiableAt one_ne_zero).hasFDerivAt
      rw [hdg_ev.fderiv_eq]
      have hfd' : fderiv ℝ (fun p ↦ Lcomp (fderiv ℝ (fderiv ℝ F) p)) (t, x) =
          Lcomp.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (t, x)) := hfd.fderiv
      exact congrArg (fun M ↦ M u v) hfd'
    rw [← hval et (ex b), ← hval (ex b) et]
    exact (hg_cd.isSymmSndFDerivAt (by simp)).eq et (ex b)
  rw [hrhs_eq, hsym1, ← hsym2]
  exact hdt_H'

private lemma contDiffAt_invV2 {n k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u x) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹) x := by
  have heq : (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹) =
      fun y ↦ (1 + ∑ l : Fin n, ((∇ u y) l) ^ 2)⁻¹ :=
    funext fun y ↦ by rw [EuclideanSpace.real_norm_sq_eq]
  rw [heq]
  refine (contDiffAt_const.add (ContDiffAt.sum fun l _ ↦
    (contDiffAt_grad_coord (k := k) hu l).pow 2)).inv ?_
  rw [← EuclideanSpace.real_norm_sq_eq]; positivity

private lemma contDiffAt_invGraphMetricMatrix_entry {n k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u x)
    (i j : Fin n) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x := by
  have heq : (fun y ↦ invGraphMetricMatrix (∇ u y) i j) =
      fun y ↦ (if i = j then (1 : ℝ) else 0) -
        ((∇ u y) i * (∇ u y) j) * (1 + ‖∇ u y‖ ^ 2)⁻¹ :=
    funext fun y ↦ by rw [invGraphMetricMatrix_apply, div_eq_mul_inv]
  rw [heq]
  exact contDiffAt_const.sub
    (((contDiffAt_grad_coord (k := k) hu i).mul (contDiffAt_grad_coord (k := k) hu j)).mul
      (contDiffAt_invV2 hu))

private lemma invV2_derivs_at_grad_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x) (hgrad0 : ∇ u x = 0) :
    fderiv ℝ (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹) x = 0 ∧
      ∀ a b : Fin n, graphHessianMatrix (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹) x a b =
        -2 * ∑ k : Fin n, graphHessianMatrix u x a k * graphHessianMatrix u x b k := by
  have hv2_cd : ContDiffAt ℝ 2 (fun y ↦ 1 + ‖∇ u y‖ ^ 2) x := by
    have heq : (fun y ↦ 1 + ‖∇ u y‖ ^ 2) = fun y ↦ 1 + ∑ k : Fin n, ((∇ u y) k) ^ 2 :=
      funext fun y ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    exact contDiffAt_const.add (ContDiffAt.sum fun k _ ↦
      (contDiffAt_grad_coord (k := 2) (by simpa using hu) k).pow 2)
  have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹) x :=
    contDiffAt_invV2 (k := 2) (by simpa using hu)
  have hv2_fderiv : fderiv ℝ (fun y ↦ 1 + ‖∇ u y‖ ^ 2) x = 0 := by
    have heq : (fun y ↦ 1 + ‖∇ u y‖ ^ 2) =
        fun y ↦ 1 + ∑ k : Fin n, (∇ u y) k * (∇ u y) k :=
      funext fun y ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ sq _
    rw [heq]
    have hfd := (HasFDerivAt.fun_sum (u := Finset.univ) fun (k : Fin n) _ ↦
      (((contDiffAt_grad_coord (k := 2) (by simpa using hu) k).differentiableAt
          (by norm_num)).hasFDerivAt.fun_mul
        ((contDiffAt_grad_coord (k := 2) (by simpa using hu) k).differentiableAt
          (by norm_num)).hasFDerivAt)).const_add 1
    rw [hfd.fderiv]; ext v; simp [hgrad0]
  have hprod_one :
      (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹ * (1 + ‖∇ u y‖ ^ 2)) = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ inv_mul_cancel₀ (by positivity)
  have hinv_fderiv : fderiv ℝ (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹) x = 0 := by
    have hfd := (hinv_cd.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hv2_cd.differentiableAt (by norm_num)).hasFDerivAt
    have h0 :
        fderiv ℝ (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹ * (1 + ‖∇ u y‖ ^ 2)) x = 0 := by
      rw [hprod_one]; simp
    rw [hfd.fderiv, hv2_fderiv, hgrad0] at h0
    simpa using h0
  refine ⟨hinv_fderiv, fun a b ↦ ?_⟩
  have hhess_prod := graphHessianMatrix_mul hinv_cd hv2_cd a b
  rw [hprod_one, graphHessianMatrix_const, hinv_fderiv, hv2_fderiv] at hhess_prod
  simp only [zero_apply, mul_zero, add_zero, hgrad0, norm_zero, zero_pow two_ne_zero, inv_one,
    mul_one, one_mul] at hhess_prod
  have hhess_v2 : graphHessianMatrix (fun y ↦ 1 + ‖∇ u y‖ ^ 2) x a b =
      2 * ∑ k : Fin n, graphHessianMatrix u x a k * graphHessianMatrix u x b k := by
    have heq : (fun y ↦ 1 + ‖∇ u y‖ ^ 2) =
        fun y ↦ 1 + ∑ k : Fin n, (∇ u y) k * (∇ u y) k :=
      funext fun y ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ sq _
    rw [heq]
    have hsum_cd (k : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) k * (∇ u y) k) x :=
      (contDiffAt_grad_coord (k := 2) (by simpa using hu) k).mul
        (contDiffAt_grad_coord (k := 2) (by simpa using hu) k)
    have hadd : graphHessianMatrix (fun y ↦ 1 + ∑ k : Fin n, (∇ u y) k * (∇ u y) k) x a b =
        graphHessianMatrix (fun y ↦ ∑ k : Fin n, (∇ u y) k * (∇ u y) k) x a b := by
      have h1 : (fun y ↦ 1 + ∑ k : Fin n, (∇ u y) k * (∇ u y) k) =
          fun y ↦ (∑ k : Fin n, (∇ u y) k * (∇ u y) k) - (-1) := by ext y; ring
      rw [h1, graphHessianMatrix_sub (ContDiffAt.sum fun k _ ↦ hsum_cd k) contDiffAt_const,
        graphHessianMatrix_const, sub_zero]
    rw [hadd, graphHessianMatrix_sum Finset.univ (fun k _ ↦ hsum_cd k) a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [graphHessianMatrix_mul (contDiffAt_grad_coord (k := 2) (by simpa using hu) k)
      (contDiffAt_grad_coord (k := 2) (by simpa using hu) k) a b]
    simp only [hgrad0, PiLp.zero_apply, mul_zero, zero_mul, zero_add, add_zero,
      fderiv_grad_coord_eq_graphHessianMatrix (hu.of_le (by norm_num))]
    ring
  linarith

private lemma invGraphMetric_derivs_at_grad_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x) (hgrad0 : ∇ u x = 0)
    (i j : Fin n) :
    fderiv ℝ (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x = 0 ∧
      ∀ a b : Fin n, graphHessianMatrix (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x a b =
        -(graphHessianMatrix u x a i * graphHessianMatrix u x b j +
          graphHessianMatrix u x b i * graphHessianMatrix u x a j) := by
  have heq : (fun y ↦ invGraphMetricMatrix (∇ u y) i j) =
      fun y ↦ (if i = j then (1 : ℝ) else 0) -
        ((∇ u y) i * (∇ u y) j) * (1 + ‖∇ u y‖ ^ 2)⁻¹ :=
    funext fun y ↦ by rw [invGraphMetricMatrix_apply, div_eq_mul_inv]
  have hgi : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) i) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) i
  have hgj : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) j) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) j
  have hinv : ContDiffAt ℝ 2 (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹) x :=
    contDiffAt_invV2 (k := 2) (by simpa using hu)
  have hq_fd : fderiv ℝ (fun y ↦ (∇ u y) i * (∇ u y) j) x = 0 := by
    have hfd := (hgi.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hgj.differentiableAt (by norm_num)).hasFDerivAt
    rw [hfd.fderiv]; ext v; simp [hgrad0]
  have hq_hess (a b : Fin n) :
      graphHessianMatrix (fun y ↦ (∇ u y) i * (∇ u y) j) x a b =
        graphHessianMatrix u x a i * graphHessianMatrix u x b j +
        graphHessianMatrix u x b i * graphHessianMatrix u x a j := by
    rw [graphHessianMatrix_mul hgi hgj a b]
    simp only [hgrad0, PiLp.zero_apply, mul_zero, zero_mul, zero_add, add_zero,
      fderiv_grad_coord_eq_graphHessianMatrix (hu.of_le (by norm_num))]
  have hinv_fd : fderiv ℝ (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹) x = 0 :=
    (invV2_derivs_at_grad_zero hu hgrad0).1
  rw [heq]
  constructor
  · have hfd := (hasFDerivAt_const (if i = j then (1 : ℝ) else 0) x).fun_sub
      ((((hgi.mul hgj).differentiableAt (by norm_num)).hasFDerivAt).fun_mul
        (hinv.differentiableAt (by norm_num)).hasFDerivAt)
    rw [hfd.fderiv]; ext v
    simp [hq_fd, hinv_fd, hgrad0]
  · intro a b
    rw [graphHessianMatrix_sub contDiffAt_const ((hgi.mul hgj).mul hinv) a b,
      graphHessianMatrix_const, graphHessianMatrix_mul (hgi.mul hgj) hinv a b,
      hq_fd, hinv_fd, hq_hess a b]
    simp [hgrad0]

/-- Explicit four-index expansion of `graphSecondFFNormSq u y`. -/
theorem graphSecondFFNormSq_eq_expanded_sum {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    graphSecondFFNormSq u y =
      (1 + ‖∇ u y‖ ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (invGraphMetricMatrix (∇ u y) i k * invGraphMetricMatrix (∇ u y) j l) *
            (graphHessianMatrix u y k j * graphHessianMatrix u y l i) := by
  rw [graphSecondFFNormSq_apply, inv_pow, sq_graphAreaElement]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Flat-gradient Simons parabolic inequality**: at any space-time point `(t₀, x₀)` where
`∇ (w t₀) x₀ = 0` and `w` satisfies the graphical mean curvature flow PDE on a spatial
neighborhood of `x₀` at time `t₀`,
`2 |A_w|² L_w(|A_w|²) + |∇(|A_w|²)|²_{g⁻¹(∇ w)} ≤ 4 |A_w|⁶`. -/
theorem two_mul_graphSecondFFNormSq_mul_parabolicOp_le_at_grad_zero {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 4 (Function.uncurry w) (t₀, x₀))
    (hpde : ∀ᶠ y in 𝓝 x₀,
      deriv (fun s ↦ w s y) t₀ = graphAreaElement (w t₀) y * graphMeanCurvature (w t₀) y)
    (hgrad0 : ∇ (w t₀) x₀ = 0) :
    2 * graphSecondFFNormSq (w t₀) x₀ *
        graphicalParabolicOp w (fun s y ↦ graphSecondFFNormSq (w s) y) t₀ x₀ +
      invMetricGradNormSq (∇ (w t₀) x₀) (∇ (graphSecondFFNormSq (w t₀)) x₀) ≤
      4 * graphSecondFFNormSq (w t₀) x₀ ^ 3 := by
  have hwt4 : ContDiffAt ℝ 4 (w t₀) x₀ := contDiffAt_time_slice' hw
  have hwt3 : ContDiffAt ℝ 3 (w t₀) x₀ := hwt4.of_le (by norm_num)
  have hwt2 : ContDiffAt ℝ 2 (w t₀) x₀ := hwt4.of_le (by norm_num)
  let H : Fin n → Fin n → ℝ := fun a b ↦ graphHessianMatrix (w t₀) x₀ a b
  let D3 : Fin n → Fin n → Fin n → ℝ := fun a b c ↦
    fderiv ℝ (fun y ↦ graphHessianMatrix (w t₀) y a b) x₀ (EuclideanSpace.single c 1)
  let D4 : Fin n → Fin n → Fin n → Fin n → ℝ := fun a b c d ↦
    graphHessianMatrix (fun y ↦ graphHessianMatrix (w t₀) y a b) x₀ c d
  have hH_sym : ∀ a b, H a b = H b a := fun a b ↦ graphHessianMatrix_symm_apply hwt2 a b
  have hD3_sym : ∀ a b c, D3 a b c = D3 b a c := fun a b c ↦ by
    have hev : (fun y ↦ graphHessianMatrix (w t₀) y a b) =ᶠ[𝓝 x₀]
        fun y ↦ graphHessianMatrix (w t₀) y b a := by
      filter_upwards [hwt2.eventually (by simp)] with y hy
      exact graphHessianMatrix_symm_apply hy a b
    exact congrArg
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single c 1))
      hev.fderiv_eq
  have hA2 : graphSecondFFNormSq (w t₀) x₀ = ∑ a : Fin n, ∑ b : Fin n, H a b ^ 2 :=
    graphSecondFFNormSq_at_grad_zero hwt2 hgrad0
  have hG0 (i j : Fin n) :
      invGraphMetricMatrix (∇ (w t₀) x₀) i j = if i = j then 1 else 0 := by
    rw [invGraphMetricMatrix_apply, hgrad0]; simp
  -- Step 1: Time derivative of `H_{ab}` at `(t₀, x₀)`.
  have hdt_H (a b : Fin n) : HasDerivAt (fun s ↦ graphHessianMatrix (w s) x₀ a b)
      ((∑ i : Fin n, D4 a b i i) -
        2 * ∑ i : Fin n, ∑ j : Fin n, H a i * H i j * H j b) t₀ := by
    have h1 := hasDerivAt_hessian_eq_hessian_deriv (hw.of_le (by norm_num)) a b
    have hev_pde : (fun y ↦ deriv (fun s ↦ w s y) t₀) =ᶠ[𝓝 x₀]
        fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t₀) y) i j * graphHessianMatrix (w t₀) y i j := by
      filter_upwards [hpde, hwt3.eventually (by simp)] with y hy hy3
      have hy2 : ContDiffAt ℝ 2 (w t₀) y := hy3.of_le (by norm_num)
      rw [hy, graphMeanCurvature_eq_sum hy2,
        mul_inv_cancel_left₀ (graphAreaElement_ne_zero (w t₀) y)]
      simp only [graphHessianMatrix_apply]
    have hrhs : graphHessianMatrix (fun y ↦ deriv (fun s ↦ w s y) t₀) x₀ a b =
        (∑ i : Fin n, D4 a b i i) -
          2 * ∑ i : Fin n, ∑ j : Fin n, H a i * H i j * H j b := by
      have hheq : graphHessianMatrix (fun y ↦ deriv (fun s ↦ w s y) t₀) x₀ a b =
          graphHessianMatrix (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
            invGraphMetricMatrix (∇ (w t₀) y) i j *
              graphHessianMatrix (w t₀) y i j) x₀ a b := by
        rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
          (Filter.EventuallyEq.fderiv hev_pde).fderiv_eq]
      rw [hheq]
      have hG_cd (i j : Fin n) :
          ContDiffAt ℝ 2 (fun y ↦ invGraphMetricMatrix (∇ (w t₀) y) i j) x₀ :=
        contDiffAt_invGraphMetricMatrix_entry (k := 2) (by simpa using hwt3) i j
      have hH_cd (i j : Fin n) :
          ContDiffAt ℝ 2 (fun y ↦ graphHessianMatrix (w t₀) y i j) x₀ :=
        contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hwt4) i j
      rw [graphHessianMatrix_sum Finset.univ
        (fun i _ ↦ ContDiffAt.sum fun j _ ↦ (hG_cd i j).mul (hH_cd i j)) a b]
      have hinner (i : Fin n) :
          graphHessianMatrix (fun y ↦ ∑ j : Fin n,
            invGraphMetricMatrix (∇ (w t₀) y) i j *
              graphHessianMatrix (w t₀) y i j) x₀ a b =
          D4 a b i i - ∑ j : Fin n, (H a i * H b j + H b i * H a j) * H i j := by
        rw [graphHessianMatrix_sum Finset.univ (fun j _ ↦ (hG_cd i j).mul (hH_cd i j)) a b]
        have hterm (j : Fin n) :
            graphHessianMatrix (fun y ↦
              invGraphMetricMatrix (∇ (w t₀) y) i j *
                graphHessianMatrix (w t₀) y i j) x₀ a b =
            (if i = j then D4 i i a b else 0) - (H a i * H b j + H b i * H a j) * H i j := by
          rw [graphHessianMatrix_mul (hG_cd i j) (hH_cd i j) a b,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i j).1,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i j).2 a b, hG0 i j]
          split_ifs with hij
          · subst hij; simp [H, D4]; ring
          · simp [H]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        dsimp only [D4]
        rw [graphHessianMatrix_fourth_symm hwt4 i a b]
      simp_rw [hinner, Finset.sum_sub_distrib]
      congr 1
      have hsplit : (∑ i : Fin n, ∑ j : Fin n, (H a i * H b j + H b i * H a j) * H i j) =
          (∑ i : Fin n, ∑ j : Fin n, H a i * H i j * H j b) +
          (∑ i : Fin n, ∑ j : Fin n, H a j * H j i * H i b) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hH_sym b j]; ring
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hH_sym b i, hH_sym i j]; ring
      rw [hsplit]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, H a j * H j i * H i b) =
          ∑ i : Fin n, ∑ j : Fin n, H a i * H i j * H j b := Finset.sum_comm
      rw [hswap]; ring
    rwa [hrhs] at h1
  -- Step 2: Time derivative of `|A_w|²` at `(t₀, x₀)`.
  have hdt_gk (k : Fin n) : DifferentiableAt ℝ (fun s ↦ (∇ (w s) x₀) k) t₀ := by
    have hev : (fun s ↦ (∇ (w s) x₀) k) =ᶠ[𝓝 t₀]
        fun s ↦ fderiv ℝ (Function.uncurry w) (s, x₀) (0, EuclideanSpace.single k 1) := by
      have hc : ContinuousAt (fun s : ℝ ↦ (s, x₀)) t₀ :=
        continuousAt_id.prodMk continuousAt_const
      filter_upwards [hc.tendsto.eventually (hw.eventually (by simp))] with s hs
      have h : HasFDerivAt (w s) _ x₀ := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp x₀
        ((hasFDerivAt_const (𝕜 := ℝ) s x₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) x₀))
      rw [gradient_euclidean_apply, h.fderiv]; rfl
    have hfd : DifferentiableAt ℝ
        (fun s ↦ fderiv ℝ (Function.uncurry w) (s, x₀)
          (0, EuclideanSpace.single k 1)) t₀ := by
      have h1 : DifferentiableAt ℝ
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            fderiv ℝ (Function.uncurry w) p (0, EuclideanSpace.single k 1)) (t₀, x₀) :=
        ((hw.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).clm_apply
          (differentiableAt_const (0, EuclideanSpace.single k (1 : ℝ)))
      have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x₀)) t₀ :=
        differentiableAt_id.prodMk (differentiableAt_const x₀)
      exact h1.comp t₀ h2
    exact hfd.congr_of_eventuallyEq hev
  have hdt_invV2 : HasDerivAt (fun s ↦ (1 + ‖∇ (w s) x₀‖ ^ 2)⁻¹) 0 t₀ := by
    have heq : (fun s ↦ (1 + ‖∇ (w s) x₀‖ ^ 2)⁻¹) =
        fun s ↦ (1 + ∑ k : Fin n, (∇ (w s) x₀) k * (∇ (w s) x₀) k)⁻¹ :=
      funext fun s ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]; congr 2
        exact Finset.sum_congr rfl fun k _ ↦ sq _
    rw [heq]
    have hsum : HasDerivAt
        (fun s ↦ 1 + ∑ k : Fin n, (∇ (w s) x₀) k * (∇ (w s) x₀) k) 0 t₀ := by
      have h := (HasDerivAt.fun_sum (u := Finset.univ) fun (k : Fin n) _ ↦
        (hdt_gk k).hasDerivAt.fun_mul (hdt_gk k).hasDerivAt).const_add 1
      convert h using 1; simp [hgrad0]
    have hinv := hsum.fun_inv (by
      have : (∑ k : Fin n, (∇ (w t₀) x₀) k * (∇ (w t₀) x₀) k) = 0 := by simp [hgrad0]
      rw [this]; norm_num)
    simpa using hinv
  have hdt_G (i j : Fin n) :
      HasDerivAt (fun s ↦ invGraphMetricMatrix (∇ (w s) x₀) i j) 0 t₀ := by
    have heq : (fun s ↦ invGraphMetricMatrix (∇ (w s) x₀) i j) =
        fun s ↦ (if i = j then (1 : ℝ) else 0) -
          ((∇ (w s) x₀) i * (∇ (w s) x₀) j) * (1 + ‖∇ (w s) x₀‖ ^ 2)⁻¹ :=
      funext fun s ↦ by rw [invGraphMetricMatrix_apply, div_eq_mul_inv]
    rw [heq]
    have hq : HasDerivAt (fun s ↦ (∇ (w s) x₀) i * (∇ (w s) x₀) j) 0 t₀ := by
      have h := (hdt_gk i).hasDerivAt.fun_mul (hdt_gk j).hasDerivAt
      convert h using 1; simp [hgrad0]
    have h := (hasDerivAt_const t₀ (if i = j then (1 : ℝ) else 0)).fun_sub
      (hq.fun_mul hdt_invV2)
    simpa [hgrad0] using h
  have hdt_A2 : deriv (fun s ↦ graphSecondFFNormSq (w s) x₀) t₀ =
      2 * (∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, H a b * D4 a b i i) -
      4 * ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        H a b * H a i * H i j * H j b := by
    have heq : (fun s ↦ graphSecondFFNormSq (w s) x₀) =
        fun s ↦ (1 + ‖∇ (w s) x₀‖ ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (invGraphMetricMatrix (∇ (w s) x₀) i k *
              invGraphMetricMatrix (∇ (w s) x₀) j l) *
              (graphHessianMatrix (w s) x₀ k j * graphHessianMatrix (w s) x₀ l i) :=
      funext fun s ↦ graphSecondFFNormSq_eq_expanded_sum (w s) x₀
    rw [heq]
    have hsum_d := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        ((hdt_G i k).fun_mul (hdt_G j l)).fun_mul ((hdt_H k j).fun_mul (hdt_H l i))
    have htot := hdt_invV2.fun_mul hsum_d
    rw [htot.deriv]
    simp only [zero_mul, zero_add, hgrad0, norm_zero, zero_pow two_ne_zero, add_zero, inv_one,
      one_mul, mul_zero]
    have hsimp : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        invGraphMetricMatrix 0 i k * invGraphMetricMatrix 0 j l *
          (((∑ m : Fin n, D4 k j m m) - 2 * ∑ m : Fin n, ∑ p : Fin n, H k m * H m p * H p j) *
              graphHessianMatrix (w t₀) x₀ l i +
            graphHessianMatrix (w t₀) x₀ k j *
              ((∑ m : Fin n, D4 l i m m) -
                2 * ∑ m : Fin n, ∑ p : Fin n, H l m * H m p * H p i))) =
        2 * (∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, H a b * D4 a b i i) -
        4 * ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          H a b * H a i * H i j * H j b := by
      have h0 (p q : Fin n) : invGraphMetricMatrix (0 : EuclideanSpace ℝ (Fin n)) p q =
          if p = q then 1 else 0 := by rw [invGraphMetricMatrix_apply]; simp
      simp only [h0, ite_mul, one_mul, zero_mul]
      have hred : ∀ i j : Fin n,
          (∑ k : Fin n, ∑ l : Fin n,
            (if i = k then if j = l then
              (((∑ m : Fin n, D4 k j m m) -
                  2 * ∑ m : Fin n, ∑ p : Fin n, H k m * H m p * H p j) *
                  graphHessianMatrix (w t₀) x₀ l i +
                graphHessianMatrix (w t₀) x₀ k j *
                  ((∑ m : Fin n, D4 l i m m) -
                    2 * ∑ m : Fin n, ∑ p : Fin n, H l m * H m p * H p i))
            else 0 else 0)) =
          2 * H i j * ((∑ m : Fin n, D4 i j m m) -
            2 * ∑ m : Fin n, ∑ p : Fin n, H i m * H m p * H p j) := fun i j ↦ by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        have hD4_sym : (∑ m : Fin n, D4 j i m m) = ∑ m : Fin n, D4 i j m m :=
          Finset.sum_congr rfl fun m _ ↦ by
            have hev : (fun y ↦ graphHessianMatrix (w t₀) y j i) =ᶠ[𝓝 x₀]
                fun y ↦ graphHessianMatrix (w t₀) y i j := by
              filter_upwards [hwt2.eventually (by simp)] with y hy
              exact graphHessianMatrix_symm_apply hy j i
            dsimp only [D4]
            rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
              (Filter.EventuallyEq.fderiv hev).fderiv_eq]
        have hH3_sym : (∑ m : Fin n, ∑ p : Fin n, H j m * H m p * H p i) =
            ∑ m : Fin n, ∑ p : Fin n, H i m * H m p * H p j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦ by
            rw [hH_sym j m, hH_sym m p, hH_sym p i]; ring
        change ((∑ m : Fin n, D4 i j m m) -
            2 * ∑ m : Fin n, ∑ p : Fin n, H i m * H m p * H p j) * H j i +
          H i j * ((∑ m : Fin n, D4 j i m m) -
            2 * ∑ m : Fin n, ∑ p : Fin n, H j m * H m p * H p i) = _
        rw [hH_sym j i, hD4_sym, hH3_sym]; ring
      simp_rw [hred, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
    exact hsimp
  -- Step 3: Spatial gradient of `|A_w|²` at `(t₀, x₀)`.
  have hgrad_A2 (c : Fin n) :
      (∇ (graphSecondFFNormSq (w t₀)) x₀) c =
        2 * ∑ a : Fin n, ∑ b : Fin n, H a b * D3 a b c := by
    rw [gradient_euclidean_apply]
    have heq : graphSecondFFNormSq (w t₀) =
        fun y ↦ (1 + ‖∇ (w t₀) y‖ ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (invGraphMetricMatrix (∇ (w t₀) y) i k *
              invGraphMetricMatrix (∇ (w t₀) y) j l) *
              (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i) :=
      funext fun y ↦ graphSecondFFNormSq_eq_expanded_sum (w t₀) y
    rw [heq]
    have hG_d (i j : Fin n) :
        HasFDerivAt (fun y ↦ invGraphMetricMatrix (∇ (w t₀) y) i j)
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x₀ := by
      have h := ((contDiffAt_invGraphMetricMatrix_entry (k := 2)
        (by simpa using hwt3) i j).differentiableAt (by norm_num)).hasFDerivAt
      rwa [(invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i j).1] at h
    have hH_d (i j : Fin n) :
        DifferentiableAt ℝ (fun y ↦ graphHessianMatrix (w t₀) y i j) x₀ :=
      (contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hwt4) i j).differentiableAt
        (by norm_num)
    have hinv_d :
        HasFDerivAt (fun y ↦ (1 + ‖∇ (w t₀) y‖ ^ 2)⁻¹)
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x₀ := by
      have h := (contDiffAt_invV2 (k := 2) (by simpa using hwt3)).differentiableAt (by norm_num)
      have h1 := h.hasFDerivAt
      rwa [(invV2_derivs_at_grad_zero hwt3 hgrad0).1] at h1
    have hsum_d := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        ((hG_d i k).fun_mul (hG_d j l)).fun_mul
          ((hH_d k j).hasFDerivAt.fun_mul (hH_d l i).hasFDerivAt)
    have htot := hinv_d.fun_mul hsum_d
    rw [htot.fderiv]
    simp only [add_apply, smul_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul, mul_zero, add_zero, hgrad0, norm_zero, zero_pow two_ne_zero, inv_one,
      one_mul]
    have h0 (p q : Fin n) : invGraphMetricMatrix (0 : EuclideanSpace ℝ (Fin n)) p q =
        if p = q then 1 else 0 := by rw [invGraphMetricMatrix_apply]; simp
    simp only [h0, ite_mul, one_mul, zero_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    change H a b * D3 b a c + H b a * D3 a b c = 2 * (H a b * D3 a b c)
    rw [hH_sym b a, hD3_sym b a c]; ring
  -- Step 4: Spatial Laplacian of `|A_w|²` at `(t₀, x₀)`.
  have hlap_A2 :
      (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t₀) x₀) i j *
          graphHessianMatrix (graphSecondFFNormSq (w t₀)) x₀ i j) =
      -2 * graphSecondFFNormSq (w t₀) x₀ ^ 2 -
      4 * (∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        H a b * H a i * H i j * H j b) +
      2 * (∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) +
      2 * (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, H a b * D4 a b c c) := by
    simp_rw [hG0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have heq : graphSecondFFNormSq (w t₀) =
        fun y ↦ (1 + ‖∇ (w t₀) y‖ ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (invGraphMetricMatrix (∇ (w t₀) y) i k *
              invGraphMetricMatrix (∇ (w t₀) y) j l) *
              (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i) :=
      funext fun y ↦ graphSecondFFNormSq_eq_expanded_sum (w t₀) y
    have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (1 + ‖∇ (w t₀) y‖ ^ 2)⁻¹) x₀ :=
      contDiffAt_invV2 (k := 2) (by simpa using hwt3)
    have hG_cd (i j : Fin n) :
        ContDiffAt ℝ 2 (fun y ↦ invGraphMetricMatrix (∇ (w t₀) y) i j) x₀ :=
      contDiffAt_invGraphMetricMatrix_entry (k := 2) (by simpa using hwt3) i j
    have hH_cd (i j : Fin n) :
        ContDiffAt ℝ 2 (fun y ↦ graphHessianMatrix (w t₀) y i j) x₀ :=
      contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hwt4) i j
    have hT_cd : ContDiffAt ℝ 2 (fun y ↦
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (invGraphMetricMatrix (∇ (w t₀) y) i k * invGraphMetricMatrix (∇ (w t₀) y) j l) *
            (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i)) x₀ :=
      ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
        ContDiffAt.sum fun l _ ↦ ((hG_cd i k).mul (hG_cd j l)).mul ((hH_cd k j).mul (hH_cd l i))
    have hT0 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (invGraphMetricMatrix (∇ (w t₀) x₀) i k *
          invGraphMetricMatrix (∇ (w t₀) x₀) j l) *
          (graphHessianMatrix (w t₀) x₀ k j * graphHessianMatrix (w t₀) x₀ l i)) =
        graphSecondFFNormSq (w t₀) x₀ := by
      have h := graphSecondFFNormSq_eq_expanded_sum (w t₀) x₀
      rw [hgrad0] at h; simpa [hgrad0] using h.symm
    have hdiag (c : Fin n) :
        graphHessianMatrix (graphSecondFFNormSq (w t₀)) x₀ c c =
          (-2 * ∑ m : Fin n, H c m ^ 2) * graphSecondFFNormSq (w t₀) x₀ -
          4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H c i * H c k * H k j * H j i) +
          2 * (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) +
          2 * (∑ a : Fin n, ∑ b : Fin n, H a b * D4 a b c c) := by
      conv_lhs => rw [heq]
      rw [graphHessianMatrix_mul hinv_cd hT_cd c c,
        (invV2_derivs_at_grad_zero hwt3 hgrad0).1,
        (invV2_derivs_at_grad_zero hwt3 hgrad0).2 c c, hT0]
      simp only [zero_apply, zero_mul, add_zero, hgrad0, norm_zero, zero_pow two_ne_zero, inv_one,
        one_mul]
      have hsq_m : (∑ m : Fin n, H c m * H c m) = ∑ m : Fin n, H c m ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ (sq _).symm
      rw [show (∑ m : Fin n, graphHessianMatrix (w t₀) x₀ c m *
          graphHessianMatrix (w t₀) x₀ c m) = ∑ m : Fin n, H c m ^ 2 from hsq_m]
      have hHT : graphHessianMatrix (fun y ↦
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (invGraphMetricMatrix (∇ (w t₀) y) i k *
              invGraphMetricMatrix (∇ (w t₀) y) j l) *
              (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i)) x₀ c c =
          -4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H c i * H c k * H k j * H j i) +
          2 * (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) +
          2 * (∑ a : Fin n, ∑ b : Fin n, H a b * D4 a b c c) := by
        rw [graphHessianMatrix_sum Finset.univ (fun i _ ↦
          ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦
            ((hG_cd i k).mul (hG_cd j l)).mul ((hH_cd k j).mul (hH_cd l i))) c c]
        have h1 (i : Fin n) : graphHessianMatrix (fun y ↦
            ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (invGraphMetricMatrix (∇ (w t₀) y) i k *
                invGraphMetricMatrix (∇ (w t₀) y) j l) *
                (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i)) x₀ c c =
            ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              graphHessianMatrix (fun y ↦
                (invGraphMetricMatrix (∇ (w t₀) y) i k *
                  invGraphMetricMatrix (∇ (w t₀) y) j l) *
                  (graphHessianMatrix (w t₀) y k j *
                    graphHessianMatrix (w t₀) y l i)) x₀ c c := by
          rw [graphHessianMatrix_sum Finset.univ (fun j _ ↦
            ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦
              ((hG_cd i k).mul (hG_cd j l)).mul ((hH_cd k j).mul (hH_cd l i))) c c]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [graphHessianMatrix_sum Finset.univ (fun k _ ↦
            ContDiffAt.sum fun l _ ↦
              ((hG_cd i k).mul (hG_cd j l)).mul ((hH_cd k j).mul (hH_cd l i))) c c]
          refine Finset.sum_congr rfl fun k _ ↦
            graphHessianMatrix_sum Finset.univ (fun l _ ↦
              ((hG_cd i k).mul (hG_cd j l)).mul ((hH_cd k j).mul (hH_cd l i))) c c
        simp_rw [h1]
        have hterm (i j k l : Fin n) :
            graphHessianMatrix (fun y ↦
              (invGraphMetricMatrix (∇ (w t₀) y) i k *
                invGraphMetricMatrix (∇ (w t₀) y) j l) *
                (graphHessianMatrix (w t₀) y k j * graphHessianMatrix (w t₀) y l i)) x₀ c c =
            ((-2 * H c i * H c k) * (if j = l then 1 else 0) +
              (if i = k then 1 else 0) * (-2 * H c j * H c l)) * (H k j * H l i) +
            ((if i = k then 1 else 0) * (if j = l then 1 else 0)) *
              (D4 k j c c * H l i + 2 * D3 k j c * D3 l i c + H k j * D4 l i c c) := by
          have hGG_fd : fderiv ℝ (fun y ↦
              invGraphMetricMatrix (∇ (w t₀) y) i k *
                invGraphMetricMatrix (∇ (w t₀) y) j l) x₀ = 0 := by
            have hfd := ((hG_cd i k).differentiableAt (by norm_num)).hasFDerivAt.fun_mul
              ((hG_cd j l).differentiableAt (by norm_num)).hasFDerivAt
            rw [hfd.fderiv, (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i k).1,
              (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 j l).1]
            ext v; simp
          rw [graphHessianMatrix_mul ((hG_cd i k).mul (hG_cd j l)) ((hH_cd k j).mul (hH_cd l i))
            c c, hGG_fd, graphHessianMatrix_mul (hG_cd i k) (hG_cd j l) c c,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i k).1,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 j l).1,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 i k).2 c c,
            (invGraphMetric_derivs_at_grad_zero hwt3 hgrad0 j l).2 c c,
            graphHessianMatrix_mul (hH_cd k j) (hH_cd l i) c c, hG0 i k, hG0 j l]
          simp only [zero_apply, zero_mul, mul_zero, add_zero]
          change ((-(H c i * H c k + H c i * H c k)) * (if j = l then 1 else 0) +
              (if i = k then 1 else 0) * (-(H c j * H c l + H c j * H c l))) * (H k j * H l i) +
            ((if i = k then 1 else 0) * (if j = l then 1 else 0)) *
              (D4 k j c c * H l i + D3 k j c * D3 l i c + D3 k j c * D3 l i c +
                H k j * D4 l i c c) = _
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hpart1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((-2 * H c i * H c k) * (if j = l then 1 else 0) +
              (if i = k then 1 else 0) * (-2 * H c j * H c l)) * (H k j * H l i)) =
            -4 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H c i * H c k * H k j * H j i := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          have ha : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              -2 * H c i * H c k * (if j = l then 1 else 0) * (H k j * H l i)) =
              -2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H c i * H c k * H k j * H j i := by
            simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ite_true]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          have hb : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (if i = k then 1 else 0) * (-2 * H c j * H c l) * (H k j * H l i)) =
              -2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H c i * H c k * H k j * H j i := by
            simp_rw [ite_mul, one_mul, zero_mul]
            have hred (i j : Fin n) : (∑ k : Fin n, ∑ l : Fin n,
                (if i = k then -2 * H c j * H c l * (H k j * H l i) else 0)) =
                ∑ l : Fin n, -2 * H c j * H c l * (H i j * H l i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ by simp
            simp_rw [hred]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by
              rw [hH_sym i j, hH_sym l i]; ring
          rw [ha, hb]; ring
        have hpart2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (if i = k then 1 else 0) * (if j = l then 1 else 0) *
              (D4 k j c c * H l i + 2 * D3 k j c * D3 l i c + H k j * D4 l i c c)) =
            2 * (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) +
            2 * (∑ a : Fin n, ∑ b : Fin n, H a b * D4 a b c c) := by
          have hred (a b : Fin n) : (∑ k : Fin n, ∑ l : Fin n,
              (if a = k then 1 else 0) * (if b = l then 1 else 0) *
                (D4 k b c c * H l a + 2 * D3 k b c * D3 l a c + H k b * D4 l a c c)) =
              2 * D3 a b c ^ 2 + 2 * (H a b * D4 a b c c) := by
            simp only [ite_mul, one_mul, zero_mul]
            rw [Finset.sum_comm]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            have hD4_sym : D4 b a c c = D4 a b c c := by
              have hev : (fun y ↦ graphHessianMatrix (w t₀) y b a) =ᶠ[𝓝 x₀]
                  fun y ↦ graphHessianMatrix (w t₀) y a b := by
                filter_upwards [hwt2.eventually (by simp)] with y hy
                exact graphHessianMatrix_symm_apply hy b a
              dsimp only [D4]
              rw [graphHessianMatrix_apply, graphHessianMatrix_apply,
                (Filter.EventuallyEq.fderiv hev).fderiv_eq]
            rw [hH_sym b a, hD3_sym b a c, hD4_sym]; ring
          have hstep : (∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (if a = k then 1 else 0) * (if b = l then 1 else 0) *
                (D4 k b c c * H l a + 2 * D3 k b c * D3 l a c + H k b * D4 l a c c)) =
              2 * (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) +
              2 * (∑ a : Fin n, ∑ b : Fin n, H a b * D4 a b c c) := by
            simp_rw [hred, Finset.sum_add_distrib, ← Finset.mul_sum]
          exact hstep
        rw [hpart1, hpart2]; ring
      rw [hHT]; ring
    simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA_term :
        (∑ c : Fin n, (-2 * ∑ m : Fin n, H c m ^ 2) * graphSecondFFNormSq (w t₀) x₀) =
        -2 * graphSecondFFNormSq (w t₀) x₀ ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← hA2]; ring
    have hH4_term : (∑ c : Fin n, 4 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        H c i * H c k * H k j * H j i) =
        4 * ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          H a b * H a i * H i j * H j b := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact Finset.sum_comm
    have hD3_term : (∑ c : Fin n, 2 * ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) =
        2 * ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    have hD4_term : (∑ c : Fin n, 2 * ∑ a : Fin n, ∑ b : Fin n, H a b * D4 a b c c) =
        2 * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, H a b * D4 a b c c := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    rw [hA_term, hH4_term, hD3_term, hD4_term]
  -- Step 5: Combine `L_w(|A|²)` and Cauchy–Schwarz on `|∇(|A|²)|²`.
  have hL_A2 : graphicalParabolicOp w (fun s y ↦ graphSecondFFNormSq (w s) y) t₀ x₀ =
      2 * graphSecondFFNormSq (w t₀) x₀ ^ 2 -
      2 * ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2 := by
    rw [graphicalParabolicOp_eq, hdt_A2, hlap_A2]; ring
  have hgrad_norm :
      invMetricGradNormSq (∇ (w t₀) x₀) (∇ (graphSecondFFNormSq (w t₀)) x₀) ≤
      4 * graphSecondFFNormSq (w t₀) x₀ *
        ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2 := by
    rw [invMetricGradNormSq_eq_norm_sq_sub, hgrad0, inner_zero_left, zero_pow two_ne_zero, zero_div,
      sub_zero, EuclideanSpace.real_norm_sq_eq]
    simp_rw [hgrad_A2]
    have hcs (c : Fin n) : (2 * ∑ a : Fin n, ∑ b : Fin n, H a b * D3 a b c) ^ 2 ≤
        4 * (∑ a : Fin n, ∑ b : Fin n, H a b ^ 2) *
          (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) := by
      have hsq : (∑ p : Fin n × Fin n, H p.1 p.2 * D3 p.1 p.2 c) ^ 2 ≤
          (∑ p : Fin n × Fin n, H p.1 p.2 ^ 2) * (∑ p : Fin n × Fin n, D3 p.1 p.2 c ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin n × Fin n ↦ H p.1 p.2) (fun p : Fin n × Fin n ↦ D3 p.1 p.2 c)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hsq
      nlinarith
    calc (∑ c : Fin n, (2 * ∑ a : Fin n, ∑ b : Fin n, H a b * D3 a b c) ^ 2)
        ≤ ∑ c : Fin n, 4 * (∑ a : Fin n, ∑ b : Fin n, H a b ^ 2) *
            (∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2) := Finset.sum_le_sum fun c _ ↦ hcs c
      _ = 4 * graphSecondFFNormSq (w t₀) x₀ *
            ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, D3 a b c ^ 2 := by
          rw [← Finset.mul_sum, ← hA2]
  rw [hL_A2]
  linarith

end PaperLib.GeometricFlow
