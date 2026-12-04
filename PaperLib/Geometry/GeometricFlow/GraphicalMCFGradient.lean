/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.TranslatingSoliton.Defs

import PaperLib.Geometry.MeanCurvatureBernstein.GraphJacobiOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Evans–Spruck Interior Gradient Estimate for Graphical Mean Curvature Flow

This module develops the graphical parabolic heat operator `L_w f = ∂_t f - ∑ g^{ij}(∇w) ∂ᵢ∂ⱼ f`,
the parabolic maximum principle on compact space-time cylinders `[a, b] × closedBall x₀ R`, the
exact parabolic evolution identities for `v_w² = 1 + ‖∇w‖²` and `v_w = √(1 + ‖∇w‖²)`, and a
complete proof of the Evans–Spruck interior gradient estimate for graphical mean curvature flow
under standard Lean axioms.

## Main definitions

* `PaperLib.GeometricFlow.invMetricGradNormSq`: squared inverse-metric norm
  `∑ i j, g^{ij}(p) ξᵢ ξⱼ = ‖ξ‖² - ⟪p, ξ⟫² / (1 + ‖p‖²)`.
* `PaperLib.GeometricFlow.graphicalParabolicOp`: graphical parabolic operator
  `L_w f(t, x) = ∂_t f(t, x) - ∑ i j, g^{ij}(∇w(t, x)) ∂ᵢ∂ⱼ f(t, x)`.

## Main results

* `PaperLib.GeometricFlow.invMetricGradNormSq_eq_norm_sq_sub`,
  `PaperLib.GeometricFlow.invMetricGradNormSq_nonneg`: explicit formula and nonnegativity.
* `PaperLib.GeometricFlow.graphicalParabolicOp_self_eq_zero`: `L_w w = 0` on graphical MCF.
* `PaperLib.GeometricFlow.graphicalParabolicOp_mul`,
  `PaperLib.GeometricFlow.graphicalParabolicOp_exp_sub_one`: Leibniz and exponential chain rules.
* `PaperLib.GeometricFlow.graphicalParabolicOp_nonneg_of_isMaxOn`: parabolic maximum principle on
  `[a, b] × closedBall x₀ R`.
* `PaperLib.GeometricFlow.graphicalParabolicOp_graphAreaElement_sq`,
  `PaperLib.GeometricFlow.graphicalParabolicOp_graphAreaElement`: exact parabolic evolution
  identities for `v_w²` and `v_w`.
* `PaperLib.GeometricFlow.evansSpruck_gradient_estimate`: Evans–Spruck interior gradient estimate
  for graphical mean curvature flow in arbitrary dimension `n`.

## References

* L. C. Evans and J. Spruck, *Motion of level sets by mean curvature. III*, J. Geom. Anal. **2**
  (1992), no. 2, 121–150, Corollary 5.3.
* K. Ecker and G. Huisken, *Interior estimates for hypersurfaces moving by mean curvature*,
  Invent. Math. **105** (1991), no. 3, 547–569, Theorem 2.3.
* K. Ecker, *Regularity Theory for Mean Curvature Flow*, Progress in Nonlinear Differential
  Equations and Their Applications, vol. 57, Birkhäuser, 2004, Chapter 4.
-/

public section

namespace PaperLib.GeometricFlow

open Filter Function InnerProductSpace Matrix Metric Set TauCeti Topology TranslatingSoliton
open scoped ContDiff Gradient Matrix RealInnerProductSpace

/-! ### 1. Inverse-metric gradient norm and graphical parabolic operator -/

/-- Squared inverse-metric norm `∑ i j, g^{ij}(p) ξᵢ ξⱼ` of `ξ ∈ ℝⁿ` with respect to
`g⁻¹(p) = I - (p ⊗ p) / (1 + ‖p‖²)`. -/
noncomputable def invMetricGradNormSq {n : ℕ} (p ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * (ξ i * ξ j)

/-- Graphical parabolic heat operator
`L_w f(t, x) = ∂_t f(t, x) - ∑ i j, g^{ij}(∇ w(t, x)) ∂ᵢ∂ⱼ f(t, x)`. -/
noncomputable def graphicalParabolicOp {n : ℕ}
    (w f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun s ↦ f s x) t -
    ∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (f t) x i j

/-- Explicit formula unfolding `graphicalParabolicOp`. -/
theorem graphicalParabolicOp_eq {n : ℕ}
    (w f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    graphicalParabolicOp w f t x =
      deriv (fun s ↦ f s x) t -
        ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (f t) x i j := by
  unfold graphicalParabolicOp; rfl

/-- Explicit formula `invMetricGradNormSq p ξ = ‖ξ‖² - ⟪p, ξ⟫² / (1 + ‖p‖²)`. -/
theorem invMetricGradNormSq_eq_norm_sq_sub {n : ℕ} (p ξ : EuclideanSpace ℝ (Fin n)) :
    invMetricGradNormSq p ξ = ‖ξ‖ ^ 2 - ⟪p, ξ⟫_ℝ ^ 2 / (1 + ‖p‖ ^ 2) := by
  unfold invMetricGradNormSq
  simp_rw [invGraphMetricMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : (∑ i : Fin n, ξ i * ξ i) = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (ξ i)).symm
  have h2 : (∑ i : Fin n, ∑ j : Fin n, p i * p j / (1 + ‖p‖ ^ 2) * (ξ i * ξ j)) =
      ⟪p, ξ⟫_ℝ ^ 2 / (1 + ‖p‖ ^ 2) := by
    have hinner : ⟪p, ξ⟫_ℝ = ∑ i : Fin n, p i * ξ i := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hinner, sq (∑ i : Fin n, p i * ξ i), Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]

/-- Nonnegativity of `invMetricGradNormSq p ξ`. -/
theorem invMetricGradNormSq_nonneg {n : ℕ} (p ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ invMetricGradNormSq p ξ := by
  rw [invMetricGradNormSq_eq_norm_sq_sub]
  have hcs : ⟪p, ξ⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖ξ‖ ^ 2 := by
    have h := abs_real_inner_le_norm p ξ
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs, mul_pow] at hsq
  have hden : 0 < 1 + ‖p‖ ^ 2 := by positivity
  rw [sub_nonneg, div_le_iff₀ hden]
  nlinarith [sq_nonneg ‖ξ‖]

/-- Every solution `w` of graphical mean curvature flow satisfies `L_w w(t, x) = 0`. -/
theorem graphicalParabolicOp_self_eq_zero {n : ℕ} {I : Set ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsGraphicalMCFOn I U w) {t : ℝ} (ht : t ∈ I) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) :
    graphicalParabolicOp w w t x = 0 := by
  rcases (isGraphicalMCFOn_iff.mp hw) with ⟨⟨I', U', hI', hU', hII', hUU', hcd⟩, hpde⟩
  have hcd_at : ContDiffAt ℝ 2 (w t) x := by
    have hslice : ContDiffOn ℝ (∞ : ℕ∞ω) (w t) U' := by
      have heq : w t = Function.uncurry w ∘ fun y ↦ (t, y) := rfl
      rw [heq]
      exact hcd.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨hII' ht, hy⟩
    exact (hslice.contDiffAt (hU'.mem_nhds (hUU' hx))).of_le (by simp)
  have hmc := graphMeanCurvature_eq_sum hcd_at
  have hp := hpde t ht x hx
  rw [hmc, mul_inv_cancel_left₀ (graphAreaElement_ne_zero (w t) x)] at hp
  unfold graphicalParabolicOp
  simp only [graphHessianMatrix_apply]
  linarith

/-! ### 2. Product rule, exponential chain rule, and parabolic maximum principle -/

private lemma hasFDerivAt_mul_graphHessian {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (i j : Fin n) :
    graphHessianMatrix (fun y ↦ f y * g y) x i j =
      g x * graphHessianMatrix f x i j + f x * graphHessianMatrix g x i j +
        (∇ f x) i * (∇ g x) j + (∇ f x) j * (∇ g x) i := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ g y * (∇ f y) j + f y * (∇ g y) j := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    have hfd := (hfy.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hgy.differentiableAt (by norm_num)).hasFDerivAt
    rw [hfd.fderiv]
    simp [gradient_euclidean_apply, smul_eq_mul, add_comm]
  have hfg : ContDiffAt ℝ 2 (fun y ↦ f y * g y) x := hf.mul hg
  have hlhs := hfg.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have h1 : HasFDerivAt (fun y ↦ g y * (∇ f y) j + f y * (∇ g y) j)
      ((g x • fderiv ℝ (fun y ↦ (∇ f y) j) x + (∇ f x) j • fderiv ℝ g x) +
       (f x • fderiv ℝ (fun y ↦ (∇ g y) j) x + (∇ g x) j • fderiv ℝ f x)) x := by
    have hgf := (hg.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      ((contDiffAt_grad_coord (k := 1) (by simpa using hf) j).differentiableAt
        one_ne_zero).hasFDerivAt
    have hfg' := (hf.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      ((contDiffAt_grad_coord (k := 1) (by simpa using hg) j).differentiableAt
        one_ne_zero).hasFDerivAt
    exact hgf.fun_add hfg'
  have hfd_eq : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (EuclideanSpace.single j 1)) x =
      fderiv ℝ (fun y ↦ g y * (∇ f y) j + f y * (∇ g y) j) x := hev.fderiv_eq
  have hval := congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hfd_eq
  rw [hlhs.fderiv, h1.fderiv] at hval
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul,
    ← graphHessianMatrix_apply, ← gradient_euclidean_apply,
    fderiv_grad_coord_eq_graphHessianMatrix hf,
    fderiv_grad_coord_eq_graphHessianMatrix hg] at hval
  linarith

/-- Product rule for `graphicalParabolicOp`. -/
theorem graphicalParabolicOp_mul {n : ℕ}
    (w f g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hft : DifferentiableAt ℝ (fun s ↦ f s x) t) (hgt : DifferentiableAt ℝ (fun s ↦ g s x) t)
    (hfx : ContDiffAt ℝ 2 (f t) x) (hgx : ContDiffAt ℝ 2 (g t) x) :
    graphicalParabolicOp w (fun s y ↦ f s y * g s y) t x =
      g t x * graphicalParabolicOp w f t x + f t x * graphicalParabolicOp w g t x -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t) x) i j * ((∇ (f t) x) i * (∇ (g t) x) j) := by
  unfold graphicalParabolicOp
  have hdt : deriv (fun s ↦ f s x * g s x) t =
      deriv (fun s ↦ f s x) t * g t x + f t x * deriv (fun s ↦ g s x) t :=
    (hft.hasDerivAt.mul hgt.hasDerivAt).deriv
  rw [hdt]
  have hhess : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ (w t) x) i j *
        graphHessianMatrix (fun y ↦ f t y * g t y) x i j) =
      g t x * (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (f t) x i j) +
      f t x * (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (g t) x i j) +
      2 * (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t) x) i j * ((∇ (f t) x) i * (∇ (g t) x) j)) := by
    simp_rw [hasFDerivAt_mul_graphHessian hfx hgx, mul_add, Finset.sum_add_distrib]
    have hsym : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t) x) i j * ((∇ (f t) x) j * (∇ (g t) x) i)) =
        ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t) x) i j * ((∇ (f t) x) i * (∇ (g t) x) j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hs : invGraphMetricMatrix (∇ (w t) x) j i = invGraphMetricMatrix (∇ (w t) x) i j :=
        (invGraphMetricMatrix_isSymm (∇ (w t) x)).apply i j
      rw [hs]
    have ha : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t) x) i j * (g t x * graphHessianMatrix (f t) x i j)) =
        g t x * ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (f t) x i j := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hb : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t) x) i j * (f t x * graphHessianMatrix (g t) x i j)) =
        f t x * ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (g t) x i j := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsym, ha, hb]; ring
  rw [hhess]; ring

/-- Exponential chain rule for `graphicalParabolicOp`. -/
theorem graphicalParabolicOp_exp_sub_one {n : ℕ}
    (w ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ) {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hψt : DifferentiableAt ℝ (fun s ↦ ψ s x) t) (hψx : ContDiffAt ℝ 2 (ψ t) x) :
    graphicalParabolicOp w (fun s y ↦ Real.exp (K * ψ s y) - 1) t x =
      K * Real.exp (K * ψ t x) *
        (graphicalParabolicOp w ψ t x - K * invMetricGradNormSq (∇ (w t) x) (∇ (ψ t) x)) := by
  unfold graphicalParabolicOp invMetricGradNormSq
  have hdt : deriv (fun s ↦ Real.exp (K * ψ s x) - 1) t =
      K * Real.exp (K * ψ t x) * deriv (fun s ↦ ψ s x) t := by
    have h1 := ((hψt.hasDerivAt.const_mul K).exp.sub_const 1).deriv
    linarith
  have hhess (i j : Fin n) :
      graphHessianMatrix (fun y ↦ Real.exp (K * ψ t y) - 1) x i j =
        K * Real.exp (K * ψ t x) *
          (graphHessianMatrix (ψ t) x i j + K * ((∇ (ψ t) x) i * (∇ (ψ t) x) j)) := by
    have hcd : ContDiffAt ℝ 2 (fun y ↦ Real.exp (K * ψ t y) - 1) x :=
      (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul hψx)).sub contDiffAt_const
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ Real.exp (K * ψ t z) - 1) y
          (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ K * Real.exp (K * ψ t y) * (∇ (ψ t) y) j := by
      filter_upwards [hψx.eventually (by simp)] with y hy
      have hfd := (((hy.differentiableAt (by norm_num)).hasFDerivAt.const_mul K).exp.sub_const 1)
      rw [hfd.fderiv]
      simp [gradient_euclidean_apply, smul_eq_mul]; ring
    have hlhs := hcd.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have hexp_fd : HasFDerivAt (fun y ↦ K * Real.exp (K * ψ t y))
        ((K * (Real.exp (K * ψ t x) * K)) • fderiv ℝ (ψ t) x) x := by
      have h1 := ((hψx.differentiableAt (by norm_num)).hasFDerivAt.const_mul K).exp.const_mul K
      refine h1.congr_fderiv ?_; ext v; simp [smul_eq_mul]; ring
    have hgj_fd := ((contDiffAt_grad_coord (k := 1) (by simpa using hψx) j).differentiableAt
      one_ne_zero).hasFDerivAt
    have hrhs := hexp_fd.fun_mul hgj_fd
    have hval := congrArg
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hev.fderiv_eq
    rw [hlhs.fderiv, hrhs.fderiv] at hval
    simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul,
      ← graphHessianMatrix_apply, ← gradient_euclidean_apply,
      fderiv_grad_coord_eq_graphHessianMatrix hψx] at hval
    linarith
  rw [hdt]
  simp_rw [hhess, mul_add]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n,
      (invGraphMetricMatrix (∇ (w t) x) i j *
          (K * Real.exp (K * ψ t x) * graphHessianMatrix (ψ t) x i j) +
        invGraphMetricMatrix (∇ (w t) x) i j *
          (K * Real.exp (K * ψ t x) * (K * ((∇ (ψ t) x) i * (∇ (ψ t) x) j))))) =
      K * Real.exp (K * ψ t x) *
        (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (ψ t) x i j) +
      K * Real.exp (K * ψ t x) * K *
        (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t) x) i j * ((∇ (ψ t) x) i * (∇ (ψ t) x) j)) := by
    simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]; ring

private lemma deriv_nonneg_of_isMaxOn_Icc {g : ℝ → ℝ} {a b t : ℝ} (ht_gt : a < t)
    (ht_le : t ≤ b) (hdiff : DifferentiableAt ℝ g t) (hmax : IsMaxOn g (Set.Icc a b) t) :
    0 ≤ deriv g t := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (fun s ↦ (g s - g t) / (s - t)) (𝓝[<] t) (𝓝 (deriv g t)) := by
    have h1 : Tendsto (fun s : ℝ ↦ s - t) (𝓝[<] t) (𝓝[<] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hsub : ContinuousAt (fun s : ℝ ↦ s - t) t := continuousAt_id.sub continuousAt_const
        simpa using hsub.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_neg.mpr hs
    exact (hdiff.hasDerivAt.tendsto_slope_zero_left.comp h1).congr fun s ↦ by
      simp only [Function.comp_def, smul_eq_mul, add_sub_cancel, inv_mul_eq_div]
  have hev : ∀ᶠ s in 𝓝[<] t, (g s - g t) / (s - t) < 0 := hlim.eventually (Iio_mem_nhds hlt)
  have hIoo : Set.Ioo a t ∈ 𝓝[<] t := Ioo_mem_nhdsLT ht_gt
  rcases (hev.and hIoo).exists with ⟨s, hneg, hs_gt, hs_lt⟩
  have hmem : s ∈ Set.Icc a b := ⟨hs_gt.le, hs_lt.le.trans ht_le⟩
  have hgle : g s ≤ g t := hmax hmem
  have hnonneg : 0 ≤ (g s - g t) / (s - t) :=
    div_nonneg_of_nonpos (sub_nonpos.mpr hgle) (sub_neg.mpr hs_lt).le
  linarith

private lemma second_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hmax : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hd_cd : ContDiffAt ℝ 1 (deriv g) 0 := by
    have heq : deriv g = fun s ↦ fderiv ℝ g s 1 := rfl
    rw [heq]
    exact (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hlim : Tendsto (fun s ↦ (deriv g s - deriv g 0) / s) (𝓝[>] 0) (𝓝 (deriv (deriv g) 0)) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using
      (hd_cd.differentiableAt one_ne_zero).hasDerivAt.tendsto_slope_zero_right
  have hev_pos : ∀ᶠ s in 𝓝[>] 0, 0 < deriv g s := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with s hs hs_pos
    rw [hd0, sub_zero] at hs
    exact (div_pos_iff_of_pos_right hs_pos).mp hs
  have hev_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g s := by
    filter_upwards [hg.eventually (by simp)] with s hs
    exact hs.differentiableAt (by norm_num)
  have hball := Metric.eventually_nhds_iff.mp (hmax.and hev_diff)
  rcases hball with ⟨ε₁, hε₁, hball₁⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  rcases hev_pos with ⟨ε₂, hε₂, hball₂⟩
  let δ : ℝ := min ε₁ ε₂ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt₁ : δ < ε₁ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left _ _)
  have hδ_lt₂ : δ < ε₂ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right _ _)
  have hcont : ContinuousOn g (Set.Icc 0 δ) := fun s hs ↦
    (hball₁ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])).2
      |>.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ) hcont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    exact hball₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]) hs.1
  have hgt : g 0 < g δ :=
    hmono (Set.left_mem_Icc.mpr hδ_pos.le) (Set.right_mem_Icc.mpr hδ_pos.le) hδ_pos
  have hle : g δ ≤ g 0 :=
    (hball₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt₁)).1
  linarith

private lemma fderiv_fderiv_self_nonpos_of_isLocalMax {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + s • v
  let g : ℝ → ℝ := f ∘ γ
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = x := by simp [γ]
  have hg_cd : ContDiffAt ℝ 2 g 0 := (hγ0.symm ▸ hf).comp 0 hγ_cd.contDiffAt
  have hg_max : IsLocalMax g 0 := by
    have hcont : ContinuousAt γ 0 := hγ_cd.continuous.continuousAt
    exact (hγ0.symm ▸ hmax).comp_of_tendsto hcont.tendsto
  have hγ_d : ∀ s : ℝ, HasDerivAt γ v s := fun s ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  have hdg_eq : deriv g =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ f (γ s) v := by
    have hcont : ContinuousAt γ 0 := hγ_cd.continuous.continuousAt
    have hev : ∀ᶠ y in 𝓝 (γ 0), ContDiffAt ℝ 2 f y := hγ0.symm ▸ hf.eventually (by simp)
    filter_upwards [hcont.tendsto.eventually hev] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)).deriv
  have hd2 : HasDerivAt (fun s ↦ fderiv ℝ f (γ s) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfd0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (γ 0) :=
      hγ0.symm ▸ hfd_diff.hasFDerivAt
    have h1 : HasDerivAt (fun s ↦ fderiv ℝ f (γ s)) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
      hfd0.comp_hasDerivAt 0 (hγ_d 0)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
  have hval : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
    rw [hdg_eq.deriv_eq, hd2.deriv]
  rw [← hval]
  exact second_deriv_nonpos_of_isLocalMax hg_cd hg_max

private lemma trace_sq_mul_hessian_eq_sum_quad {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (hS_symm : S.IsSymm)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, (S * S) i j * graphHessianMatrix f x i j) =
      ∑ k : Fin n, fderiv ℝ (fderiv ℝ f) x
        (WithLp.toLp 2 (fun i ↦ S k i)) (WithLp.toLp 2 (fun j ↦ S k j)) := by
  have hquad (k : Fin n) :
      fderiv ℝ (fderiv ℝ f) x
        (WithLp.toLp 2 (fun i ↦ S k i)) (WithLp.toLp 2 (fun j ↦ S k j)) =
      ∑ i : Fin n, ∑ j : Fin n, S k i * S k j * graphHessianMatrix f x i j := by
    have hv : (WithLp.toLp 2 (fun i ↦ S k i) : EuclideanSpace ℝ (Fin n)) =
        ∑ i : Fin n, S k i • EuclideanSpace.single i (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => arg 1; rw [hv, map_sum]
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv, map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, graphHessianMatrix_apply]
    ring
  simp_rw [hquad]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext i; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hS_symm.apply k i]

/-- **Parabolic maximum principle** on `[a, b] × closedBall x₀ R`: if `f` attains a maximum on
`[a, b] × closedBall x₀ R` at `(t*, x*)` with `t* ∈ (a, b]` and `x* ∈ ball x₀ R`, and `f` is
differentiable in time and `C²` in space at `(t*, x*)`, then `∇ (f t*) x* = 0` and
`0 ≤ graphicalParabolicOp w f t* x*`. -/
theorem graphicalParabolicOp_nonneg_of_isMaxOn {n : ℕ}
    (w f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) {a b R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (ht_gt : a < t) (ht_le : t ≤ b) (hx_ball : x ∈ Metric.ball x₀ R)
    (hft : DifferentiableAt ℝ (fun s ↦ f s x) t) (hfx : ContDiffAt ℝ 2 (f t) x)
    (hmax : IsMaxOn (Function.uncurry f) (Set.Icc a b ×ˢ Metric.closedBall x₀ R) (t, x)) :
    ∇ (f t) x = 0 ∧ 0 ≤ graphicalParabolicOp w f t x := by
  have hx_closed : x ∈ Metric.closedBall x₀ R := Metric.ball_subset_closedBall hx_ball
  have ht_Icc : t ∈ Set.Icc a b := ⟨ht_gt.le, ht_le⟩
  have hmax_pt : ∀ s y, s ∈ Set.Icc a b → y ∈ Metric.closedBall x₀ R → f s y ≤ f t x :=
    fun s y hs hy ↦ hmax (show (s, y) ∈ Set.Icc a b ×ˢ Metric.closedBall x₀ R from ⟨hs, hy⟩)
  have htime_max : IsMaxOn (fun s ↦ f s x) (Set.Icc a b) t := fun s hs ↦ hmax_pt s x hs hx_closed
  have hdt_nonneg : 0 ≤ deriv (fun s ↦ f s x) t :=
    deriv_nonneg_of_isMaxOn_Icc ht_gt ht_le hft htime_max
  have hspace_max : IsLocalMax (f t) x := by
    change ∀ᶠ y in 𝓝 x, f t y ≤ f t x
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
    exact hmax_pt t y ht_Icc (Metric.ball_subset_closedBall hy)
  have hgrad_zero : ∇ (f t) x = 0 := by
    have hfd0 : fderiv ℝ (f t) x = 0 := hspace_max.fderiv_eq_zero
    ext i
    rw [gradient_euclidean_apply, hfd0]
    simp
  have htrace_nonpos :
      (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (f t) x i j) ≤ 0 := by
    have hmul : invGraphMetricMatrix (∇ (w t) x) =
        sqrtInvGraphMetricMatrix (∇ (w t) x) * sqrtInvGraphMetricMatrix (∇ (w t) x) :=
      (sqrtInvGraphMetricMatrix_mul_self (∇ (w t) x)).symm
    have htr_eq := trace_sq_mul_hessian_eq_sum_quad
      (sqrtInvGraphMetricMatrix (∇ (w t) x)) (sqrtInvGraphMetricMatrix_isSymm (∇ (w t) x))
      (f t) x
    simp_rw [hmul]
    rw [htr_eq]
    exact Finset.sum_nonpos fun k _ ↦ fderiv_fderiv_self_nonpos_of_isLocalMax hfx hspace_max _
  constructor
  · exact hgrad_zero
  · change 0 ≤ deriv (fun s ↦ f s x) t - ∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (f t) x i j
    linarith

/-! ### 3. Parabolic evolution of the graphical area element -/

private lemma contDiffAt_time_slice {n : ℕ} {m : WithTop ℕ∞}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ m (Function.uncurry w) (t, x)) :
    ContDiffAt ℝ m (w t) x :=
  hw.comp x (contDiffAt_const.prodMk contDiffAt_id)

private lemma contDiffAt_space_slice {n : ℕ} {m : WithTop ℕ∞}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ m (Function.uncurry w) (t, x)) :
    ContDiffAt ℝ m (fun s ↦ w s x) t :=
  hw.comp t (contDiffAt_id.prodMk contDiffAt_const)

private lemma hasDerivAt_grad_coord_eq_fderiv_deriv {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 2 (Function.uncurry w) (t, x)) (k : Fin n) :
    HasDerivAt (fun s ↦ (∇ (w s) x) k)
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ w s y) t) x (EuclideanSpace.single k 1)) t := by
  let et : ℝ × EuclideanSpace ℝ (Fin n) := (1, 0)
  let ek : ℝ × EuclideanSpace ℝ (Fin n) := (0, EuclideanSpace.single k 1)
  have h1 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t, x),
      fderiv ℝ (Function.uncurry w) p ek = (∇ (w p.1) p.2) k := by
    filter_upwards [hw.eventually (by simp)] with p hp
    have hcomp0 := (hp.differentiableAt (by norm_num)).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    have hcomp : HasFDerivAt (w p.1) _ p.2 := hcomp0
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single k 1)) hcomp.fderiv
    simpa [gradient_euclidean_apply, ek] using hval.symm
  have h2 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t, x),
      fderiv ℝ (Function.uncurry w) p et = deriv (fun s ↦ w s p.2) p.1 := by
    filter_upwards [hw.eventually (by simp)] with p hp
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, p.2)) et p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hcomp := (hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 hpair
    exact hcomp.deriv.symm
  have hdt_k : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry w) (s, x) ek)
      (fderiv ℝ (fderiv ℝ (Function.uncurry w)) (t, x) et ek) t := by
    have hf1 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry w)) (t, x) :=
      (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry w) (s, x))
        (fderiv ℝ (fderiv ℝ (Function.uncurry w)) (t, x) et) t :=
      hf1.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact (ContinuousLinearMap.apply ℝ ℝ ek).hasFDerivAt.comp_hasDerivAt t hc
  have hdx_t : HasFDerivAt (fun y ↦ fderiv ℝ (Function.uncurry w) (t, y) et)
      (((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (t, x)).flip et).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) x := by
    have hf1 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry w)) (t, x) :=
      (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc : HasFDerivAt (fun y ↦ fderiv ℝ (Function.uncurry w) (t, y))
        ((fderiv ℝ (fderiv ℝ (Function.uncurry w)) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) x := by
      have h0 := hf1.hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
      refine h0.congr_fderiv ?_
      ext v u
      · rfl
      · rfl
    exact (ContinuousLinearMap.apply ℝ ℝ et).hasFDerivAt.comp x hc
  have hev_t : (fun s ↦ (∇ (w s) x) k) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (Function.uncurry w) (s, x) ek := by
    have hc : ContinuousAt (fun s : ℝ ↦ (s, x)) t := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.tendsto.eventually h1] with s hs
    exact hs.symm
  have hev_x : (fun y ↦ deriv (fun s ↦ w s y) t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (Function.uncurry w) (t, y) et := by
    have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (t, y)) x :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.tendsto.eventually h2] with y hy
    exact hy.symm
  have hsym : fderiv ℝ (fderiv ℝ (Function.uncurry w)) (t, x) et ek =
      fderiv ℝ (fderiv ℝ (Function.uncurry w)) (t, x) ek et :=
    (hw.isSymmSndFDerivAt (by simp)).eq et ek
  have hrhs_eq : fderiv ℝ (fun y ↦ deriv (fun s ↦ w s y) t) x (EuclideanSpace.single k 1) =
      fderiv ℝ (fderiv ℝ (Function.uncurry w)) (t, x) ek et := by
    rw [hev_x.fderiv_eq, hdx_t.fderiv]
    simp [ek]
  rw [hrhs_eq, ← hsym]
  exact hdt_k.congr_of_eventuallyEq hev_t

/-- **Parabolic evolution of `v_w² = 1 + ‖∇ w‖²`**: on a graphical mean curvature flow `w` that is
`C³` near `(t, x)` and satisfies the MCF PDE at time `t` on a spatial neighborhood of `x`,
`L_w(v_w²) = -2 v_w² |A_w|² - 6 |∇ v_w|²_{g⁻¹(∇ w)}`. -/
theorem graphicalParabolicOp_graphAreaElement_sq {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 3 (Function.uncurry w) (t, x))
    (hpde : ∀ᶠ y in 𝓝 x,
      deriv (fun s ↦ w s y) t = graphAreaElement (w t) y * graphMeanCurvature (w t) y) :
    graphicalParabolicOp w (fun s y ↦ graphAreaElement (w s) y ^ 2) t x =
      -2 * graphAreaElement (w t) x ^ 2 * graphSecondFFNormSq (w t) x -
        6 * invMetricGradNormSq (∇ (w t) x) (∇ (graphAreaElement (w t)) x) := by
  have hw2 : ContDiffAt ℝ 2 (Function.uncurry w) (t, x) := hw.of_le (by norm_num)
  have hwt3 : ContDiffAt ℝ 3 (w t) x := contDiffAt_time_slice hw
  have hwt2 : ContDiffAt ℝ 2 (w t) x := hwt3.of_le (by norm_num)
  have hev_pde : (fun y ↦ deriv (fun s ↦ w s y) t) =ᶠ[𝓝 x]
      fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t) y) i j * graphHessianMatrix (w t) y i j := by
    filter_upwards [hpde, hwt3.eventually (by simp)] with y hy hy3
    have hy2 : ContDiffAt ℝ 2 (w t) y := hy3.of_le (by norm_num)
    rw [hy, graphMeanCurvature_eq_sum hy2,
      mul_inv_cancel_left₀ (graphAreaElement_ne_zero (w t) y)]
    simp only [graphHessianMatrix_apply]
  have hg_diff (i j : Fin n) :
      DifferentiableAt ℝ (fun y ↦ invGraphMetricMatrix (∇ (w t) y) i j) x := by
    have hcd : ContDiffAt ℝ 1 (fun y ↦ invGraphMetricMatrix (∇ (w t) y) i j) x := by
      have heq : (fun y ↦ invGraphMetricMatrix (∇ (w t) y) i j) =
          fun y ↦ (if i = j then (1 : ℝ) else 0) -
            (∇ (w t) y) i * (∇ (w t) y) j / (1 + ∑ l : Fin n, ((∇ (w t) y) l) ^ 2) :=
        funext fun y ↦ by rw [invGraphMetricMatrix_apply, EuclideanSpace.real_norm_sq_eq]
      rw [heq]
      refine contDiffAt_const.sub
        (((contDiffAt_grad_coord (k := 1) (by simpa using hwt2) i).mul
          (contDiffAt_grad_coord (k := 1) (by simpa using hwt2) j)).div
          (contDiffAt_const.add (ContDiffAt.sum fun l _ ↦
            (contDiffAt_grad_coord (k := 1) (by simpa using hwt2) l).pow 2)) ?_)
      rw [← EuclideanSpace.real_norm_sq_eq]; positivity
    exact hcd.differentiableAt one_ne_zero
  have hH_diff (i j : Fin n) :
      DifferentiableAt ℝ (fun y ↦ graphHessianMatrix (w t) y i j) x :=
    (contDiffAt_graphHessianMatrix_entry (k := 1) (by simpa using hwt3) i j).differentiableAt
      one_ne_zero
  have hsum_fd : HasFDerivAt
      (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t) y) i j * graphHessianMatrix (w t) y i j)
      (∑ i : Fin n, ∑ j : Fin n,
        (invGraphMetricMatrix (∇ (w t) x) i j •
          fderiv ℝ (fun y ↦ graphHessianMatrix (w t) y i j) x +
         graphHessianMatrix (w t) x i j •
          fderiv ℝ (fun y ↦ invGraphMetricMatrix (∇ (w t) y) i j) x))
      x :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (hg_diff i j).hasFDerivAt.fun_mul (hH_diff i j).hasFDerivAt
  have hdt_gk (k : Fin n) :
      HasDerivAt (fun s ↦ (∇ (w s) x) k)
        ((∑ i : Fin n, ∑ j : Fin n,
            invGraphMetricMatrix (∇ (w t) x) i j *
              graphHessianMatrix (fun y ↦ (∇ (w t) y) k) x i j) +
         (∑ i : Fin n, ∑ j : Fin n,
            graphHessianMatrix (w t) x i j *
              fderiv ℝ (fun y ↦ invGraphMetricMatrix (∇ (w t) y) i j) x
                (EuclideanSpace.single k 1))) t := by
    have h1 := hasDerivAt_grad_coord_eq_fderiv_deriv hw2 k
    rw [hev_pde.fderiv_eq, hsum_fd.fderiv] at h1
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
      fderiv_graphHessianMatrix_eq_hessian_grad hwt3, Finset.sum_add_distrib] at h1
    exact h1
  let p := ∇ (w t) x
  let H := graphHessianMatrix (w t) x
  let v2 : ℝ := 1 + ‖p‖ ^ 2
  let q : Fin n → ℝ := fun j ↦ ∑ l : Fin n, p l * H l j
  have hsym (a b : Fin n) : H a b = H b a := graphHessianMatrix_symm_apply hwt2 a b
  have hdt_v2 : deriv (fun s ↦ graphAreaElement (w s) x ^ 2) t =
      2 * ∑ k : Fin n, p k *
        ((∑ i : Fin n, ∑ j : Fin n,
            invGraphMetricMatrix p i j * graphHessianMatrix (fun y ↦ (∇ (w t) y) k) x i j) +
         (∑ i : Fin n, ∑ j : Fin n,
            H i j * fderiv ℝ (fun y ↦ invGraphMetricMatrix (∇ (w t) y) i j) x
              (EuclideanSpace.single k 1))) := by
    have heq : (fun s ↦ graphAreaElement (w s) x ^ 2) =
        fun s ↦ 1 + ∑ k : Fin n, ((∇ (w s) x) k) ^ 2 :=
      funext fun s ↦ by rw [sq_graphAreaElement, EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    have hhd : HasDerivAt (fun s ↦ 1 + ∑ k : Fin n, ((∇ (w s) x) k) ^ 2)
        (∑ k : Fin n, 2 * p k *
          ((∑ i : Fin n, ∑ j : Fin n,
              invGraphMetricMatrix p i j * graphHessianMatrix (fun y ↦ (∇ (w t) y) k) x i j) +
           (∑ i : Fin n, ∑ j : Fin n,
              H i j * fderiv ℝ (fun y ↦ invGraphMetricMatrix (∇ (w t) y) i j) x
                (EuclideanSpace.single k 1)))) t := by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hdt_gk k).pow 2
      have hadd := hsum.const_add (1 : ℝ)
      refine hadd.congr_deriv ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.cast_ofNat]
      ring
    rw [hhd.deriv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hhess_v2 (i j : Fin n) :
      graphHessianMatrix (fun y ↦ graphAreaElement (w t) y ^ 2) x i j =
        2 * (∑ k : Fin n, p k * graphHessianMatrix (fun y ↦ (∇ (w t) y) k) x i j) +
          2 * (∑ k : Fin n, H i k * H j k) := by
    have heq : (fun y ↦ graphAreaElement (w t) y ^ 2) =
        fun y ↦ 1 + ∑ k : Fin n, ((∇ (w t) y) k) ^ 2 :=
      funext fun y ↦ by rw [sq_graphAreaElement, EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    have hgk_cd (k : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (∇ (w t) y) k) x :=
      contDiffAt_grad_coord (k := 2) (by simpa using hwt3) k
    have hcd_all : ContDiffAt ℝ 2 (fun y ↦ 1 + ∑ k : Fin n, ((∇ (w t) y) k) ^ 2) x :=
      contDiffAt_const.add (ContDiffAt.sum fun k _ ↦ (hgk_cd k).pow 2)
    have hev1 : (fun y ↦ fderiv ℝ (fun z ↦ 1 + ∑ k : Fin n, ((∇ (w t) z) k) ^ 2) y
          (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ ∑ k : Fin n, 2 * (∇ (w t) y) k * graphHessianMatrix (w t) y j k := by
      filter_upwards [hwt3.eventually (by simp)] with y hy3
      have hy2 : ContDiffAt ℝ 2 (w t) y := hy3.of_le (by norm_num)
      have hfd := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
        (((contDiffAt_grad_coord (k := 1) (by simpa using hy2) k).differentiableAt
          one_ne_zero).hasFDerivAt.pow 2)).const_add (1 : ℝ)
      rw [hfd.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        fderiv_grad_coord_eq_graphHessianMatrix hy2]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hlhs := hcd_all.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have hrhs : HasFDerivAt
        (fun y ↦ ∑ k : Fin n, 2 * (∇ (w t) y) k * graphHessianMatrix (w t) y j k)
        (∑ k : Fin n,
          ((2 * (∇ (w t) x) k) • fderiv ℝ (fun y ↦ graphHessianMatrix (w t) y j k) x +
           graphHessianMatrix (w t) x j k • ((2 : ℝ) • fderiv ℝ (fun y ↦ (∇ (w t) y) k) x))) x :=
      HasFDerivAt.fun_sum fun k _ ↦
        (((hgk_cd k).differentiableAt (by norm_num)).hasFDerivAt.const_mul 2).fun_mul
          (hH_diff j k).hasFDerivAt
    have hval := congrArg
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hev1.fderiv_eq
    rw [hlhs.fderiv, hrhs.fderiv] at hval
    simp only [ContinuousLinearMap.flip_apply, FunLike.coe_sum, Finset.sum_apply,
      add_apply, smul_apply, smul_eq_mul, ← graphHessianMatrix_apply,
      fderiv_grad_coord_eq_graphHessianMatrix hwt2,
      fderiv_graphHessianMatrix_eq_hessian_grad hwt3] at hval
    rw [hval, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have hB : (∑ k : Fin n, H j k * (2 * H i k)) = ∑ k : Fin n, 2 * (H i k * H j k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have hH_sym_grad (k : Fin n) :
        graphHessianMatrix (fun y ↦ (∇ (w t) y) i) x j k =
          graphHessianMatrix (fun y ↦ (∇ (w t) y) k) x i j := by
      rw [← fderiv_graphHessianMatrix_eq_hessian_grad hwt3 j k i]
      have hsym1 : (fun y ↦ graphHessianMatrix (w t) y j k) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ (fun z ↦ (∇ (w t) z) j) y (EuclideanSpace.single k 1) := by
        filter_upwards [hwt3.eventually (by simp)] with y hy
        rw [fderiv_grad_coord_eq_graphHessianMatrix (hy.of_le (by norm_num)) k j,
          graphHessianMatrix_symm_apply (hy.of_le (by norm_num)) k j]
      have hfd1 := ((hgk_cd j).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single k 1)).fderiv
      have h1 : fderiv ℝ (fun y ↦ graphHessianMatrix (w t) y j k) x (EuclideanSpace.single i 1) =
          graphHessianMatrix (fun y ↦ (∇ (w t) y) j) x i k := by
        rw [hsym1.fderiv_eq, hfd1]
        simp [ContinuousLinearMap.flip_apply, graphHessianMatrix_apply]
      rw [h1, graphHessianMatrix_symm_apply (hgk_cd j) i k]
      have hsym2 : (fun y ↦ graphHessianMatrix (w t) y i j) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ (fun z ↦ (∇ (w t) z) j) y (EuclideanSpace.single i 1) := by
        filter_upwards [hwt3.eventually (by simp)] with y hy
        rw [fderiv_grad_coord_eq_graphHessianMatrix (hy.of_le (by norm_num)) i j]
      have hfd2 := ((hgk_cd j).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)).fderiv
      rw [← fderiv_graphHessianMatrix_eq_hessian_grad hwt3 i j k, hsym2.fderiv_eq, hfd2]
      simp [ContinuousLinearMap.flip_apply, graphHessianMatrix_apply]
    have hC : (∑ k : Fin n, 2 * p k * graphHessianMatrix (fun y ↦ (∇ (w t) y) i) x j k) =
        ∑ k : Fin n, 2 * (p k * graphHessianMatrix (fun y ↦ (∇ (w t) y) k) x i j) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hH_sym_grad k]; ring
    rw [hB]
    change (∑ k : Fin n, 2 * p k * graphHessianMatrix (fun y ↦ (∇ (w t) y) i) x j k) + _ = _
    rw [hC]
  let α : ℝ := ∑ i : Fin n, p i * q i
  let β : ℝ := ∑ i : Fin n, q i ^ 2
  let γ : ℝ := ∑ i : Fin n, ∑ j : Fin n, H i j ^ 2
  have hq_norm : invMetricGradNormSq p (WithLp.toLp 2 q) = β - v2⁻¹ * α ^ 2 := by
    rw [invMetricGradNormSq_eq_norm_sq_sub]
    have hnq : ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))‖ ^ 2 = β := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have hipq : ⟪p, (WithLp.toLp 2 q : EuclideanSpace ℝ (Fin n))⟫_ℝ = α := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hnq, hipq, div_eq_mul_inv]; ring
  have hgrad_v (i : Fin n) :
      (∇ (graphAreaElement (w t)) x) i = (graphAreaElement (w t) x)⁻¹ * q i := by
    have hinv_f := fderiv_inv_graphAreaElement hwt2 i
    have hv_cd : ContDiffAt ℝ 1 (graphAreaElement (w t)) x :=
      contDiffAt_graphAreaElement (k := 1) (by simpa using hwt2)
    have hv_ne : graphAreaElement (w t) x ≠ 0 := graphAreaElement_ne_zero (w t) x
    have h1 := (hasDerivAt_inv hv_ne).comp_hasFDerivAt x
      (hv_cd.differentiableAt one_ne_zero).hasFDerivAt
    have h2 : fderiv ℝ (fun z ↦ (graphAreaElement (w t) z)⁻¹) x (EuclideanSpace.single i 1) =
        ((-(graphAreaElement (w t) x ^ 2)⁻¹) • fderiv ℝ (graphAreaElement (w t)) x)
          (EuclideanSpace.single i 1) :=
      congrArg (fun L ↦ L (EuclideanSpace.single i 1)) h1.fderiv
    rw [hinv_f] at h2
    simp only [smul_apply, smul_eq_mul, ← gradient_euclidean_apply] at h2
    have hmul := congrArg (fun z ↦ -(graphAreaElement (w t) x ^ 2) * z) h2
    have hlhs : -(graphAreaElement (w t) x ^ 2) *
        (-(graphAreaElement (w t) x)⁻¹ ^ 3 * ∑ l : Fin n, p l * H l i) =
        (graphAreaElement (w t) x)⁻¹ * q i := by
      change -(graphAreaElement (w t) x ^ 2) * (-(graphAreaElement (w t) x)⁻¹ ^ 3 * q i) = _
      field_simp [hv_ne]
    have hrhs : -(graphAreaElement (w t) x ^ 2) *
        (-((graphAreaElement (w t) x ^ 2)⁻¹ * (∇ (graphAreaElement (w t)) x) i)) =
        (∇ (graphAreaElement (w t)) x) i := by
      field_simp [hv_ne]
    linarith
  have hgrad_v_norm : invMetricGradNormSq p (∇ (graphAreaElement (w t)) x) =
      v2⁻¹ * (β - v2⁻¹ * α ^ 2) := by
    have hv2_eq : graphAreaElement (w t) x ^ 2 = v2 := sq_graphAreaElement (w t) x
    rw [← hq_norm]
    unfold invMetricGradNormSq
    simp_rw [hgrad_v]
    have hfac : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix p i j *
          ((graphAreaElement (w t) x)⁻¹ * q i * ((graphAreaElement (w t) x)⁻¹ * q j))) =
        (graphAreaElement (w t) x ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * (q i * q j) := by
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← inv_pow]
        ring
    rw [hfac, hv2_eq]
  have hdg_sum :
      (∑ k : Fin n, p k * ∑ i : Fin n, ∑ j : Fin n,
        H i j * fderiv ℝ (fun y ↦ invGraphMetricMatrix (∇ (w t) y) i j) x
          (EuclideanSpace.single k 1)) =
      -2 * v2⁻¹ * β + 2 * v2⁻¹ ^ 2 * α ^ 2 := by
    have hstep (k : Fin n) :
        p k * (∑ i : Fin n, ∑ j : Fin n,
          H i j * fderiv ℝ (fun y ↦ invGraphMetricMatrix (∇ (w t) y) i j) x
            (EuclideanSpace.single k 1)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (-(v2⁻¹ * (p k * H k i) * (p j * H j i)) -
           (v2⁻¹ * (p k * H k j) * (p i * H i j)) +
           2 * v2⁻¹ ^ 2 * (p k * q k) * (p i * (p j * H j i))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_invGraphMetricMatrix_entry hwt2]
      change p k * (H i j * (-v2⁻¹ * (H k i * p j + p i * H k j) +
          2 * v2⁻¹ ^ 2 * p i * p j * q k)) = _
      rw [hsym i j]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have ht1 : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        v2⁻¹ * (p k * H k i) * (p j * H j i)) = v2⁻¹ * β := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (∑ k : Fin n, ∑ j : Fin n, v2⁻¹ * (p k * H k i) * (p j * H j i)) =
          v2⁻¹ * ((∑ k : Fin n, p k * H k i) * (∑ j : Fin n, p j * H j i)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]; change v2⁻¹ * (q i * q i) = v2⁻¹ * q i ^ 2; ring
    have ht2 : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        v2⁻¹ * (p k * H k j) * (p i * H i j)) = v2⁻¹ * β := by
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      exact ht1
    have ht3 : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        2 * v2⁻¹ ^ 2 * (p k * q k) * (p i * (p j * H j i))) = 2 * v2⁻¹ ^ 2 * α ^ 2 := by
      have h1 : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          2 * v2⁻¹ ^ 2 * (p k * q k) * (p i * (p j * H j i))) =
          2 * v2⁻¹ ^ 2 * ((∑ k : Fin n, p k * q k) * (∑ i : Fin n, p i * q i)) := by
        conv_rhs => rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc (∑ j : Fin n, 2 * v2⁻¹ ^ 2 * (p k * q k) * (p i * (p j * H j i)))
            = (2 * v2⁻¹ ^ 2 * (p k * q k) * p i) * ∑ j : Fin n, p j * H j i := by
              conv_rhs => rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 2 * v2⁻¹ ^ 2 * (p k * q k * (p i * q i)) := by change _ * q i = _; ring
      rw [h1]; change 2 * v2⁻¹ ^ 2 * (α * α) = _; ring
    rw [ht1, ht2, ht3]; ring
  have hHH_sum :
      (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * ∑ k : Fin n, H i k * H j k) =
        γ - v2⁻¹ * β := by
    simp_rw [invGraphMetricMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have ha : (∑ i : Fin n, ∑ k : Fin n, H i k * H i k) = γ :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ (sq (H i k)).symm
    have hb : (∑ i : Fin n, ∑ j : Fin n,
        p i * p j / v2 * ∑ k : Fin n, H i k * H j k) = v2⁻¹ * β := by
      have hswap : (∑ i : Fin n, ∑ j : Fin n, p i * p j / v2 * ∑ k : Fin n, H i k * H j k) =
          ∑ k : Fin n, v2⁻¹ * ((∑ i : Fin n, p i * H i k) * (∑ j : Fin n, p j * H j k)) := by
        have h1 : (∑ i : Fin n, ∑ j : Fin n, p i * p j / v2 * ∑ k : Fin n, H i k * H j k) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, p i * p j / v2 * (H i k * H j k) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        rw [h1]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring
      rw [hswap, ← Finset.mul_sum]
      exact congrArg (v2⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ by change q k * q k = q k ^ 2; ring)
    rw [ha, hb]
  have hcancel :
      (∑ k : Fin n, p k * ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix p i j * graphHessianMatrix (fun y ↦ (∇ (w t) y) k) x i j) =
      ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix p i j *
          ∑ k : Fin n, p k * graphHessianMatrix (fun y ↦ (∇ (w t) y) k) x i j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  unfold graphicalParabolicOp
  rw [hdt_v2]
  simp_rw [mul_add, Finset.sum_add_distrib, hhess_v2, mul_add, Finset.sum_add_distrib]
  have h2a : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j *
        (2 * ∑ k : Fin n, p k * graphHessianMatrix (fun y ↦ (∇ (w t) y) k) x i j)) =
      2 * ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix p i j *
          ∑ k : Fin n, p k * graphHessianMatrix (fun y ↦ (∇ (w t) y) k) x i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2b : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j * (2 * ∑ k : Fin n, H i k * H j k)) =
      2 * (γ - v2⁻¹ * β) := by
    rw [← hHH_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2a, h2b, hcancel, hdg_sum, hgrad_v_norm, graphSecondFFNormSq_eq_expanded hwt2,
    sq_graphAreaElement]
  have hv2_ne : v2 ≠ 0 := by positivity
  change 2 * _ + 2 * (-2 * v2⁻¹ * β + 2 * v2⁻¹ ^ 2 * α ^ 2) - (2 * _ + 2 * (γ - v2⁻¹ * β)) =
    -2 * v2 * (v2⁻¹ * (γ - 2 * v2⁻¹ * β + v2⁻¹ ^ 2 * α ^ 2)) - 6 * (v2⁻¹ * (β - v2⁻¹ * α ^ 2))
  field_simp [hv2_ne]
  ring

/-- **Parabolic evolution of the area element `v_w = √(1 + ‖∇ w‖²)`**:
`L_w v_w = -v_w |A_w|² - 2 v_w⁻¹ |∇ v_w|²_{g⁻¹(∇ w)}`. -/
theorem graphicalParabolicOp_graphAreaElement {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 3 (Function.uncurry w) (t, x))
    (hpde : ∀ᶠ y in 𝓝 x,
      deriv (fun s ↦ w s y) t = graphAreaElement (w t) y * graphMeanCurvature (w t) y) :
    graphicalParabolicOp w (fun s y ↦ graphAreaElement (w s) y) t x =
      -graphAreaElement (w t) x * graphSecondFFNormSq (w t) x -
        2 * (graphAreaElement (w t) x)⁻¹ *
          invMetricGradNormSq (∇ (w t) x) (∇ (graphAreaElement (w t)) x) := by
  have hwt3 : ContDiffAt ℝ 3 (w t) x := contDiffAt_time_slice hw
  have hv_x : ContDiffAt ℝ 2 (graphAreaElement (w t)) x :=
    contDiffAt_graphAreaElement (k := 2) (by simpa using hwt3)
  have hv_t : DifferentiableAt ℝ (fun s ↦ graphAreaElement (w s) x) t := by
    have heq : (fun s ↦ graphAreaElement (w s) x) =
        fun s ↦ Real.sqrt (1 + ∑ k : Fin n, ((∇ (w s) x) k) ^ 2) :=
      funext fun s ↦ by rw [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    have hsum : DifferentiableAt ℝ (fun s ↦ 1 + ∑ k : Fin n, ((∇ (w s) x) k) ^ 2) t := by
      refine (DifferentiableAt.fun_sum fun k _ ↦ ?_).const_add 1
      have hk :=
        (hasDerivAt_grad_coord_eq_fderiv_deriv (hw.of_le (by norm_num)) k).differentiableAt
      exact hk.pow 2
    exact hsum.sqrt (by rw [← EuclideanSpace.real_norm_sq_eq]; positivity)
  have hmul := graphicalParabolicOp_mul w (fun s y ↦ graphAreaElement (w s) y)
    (fun s y ↦ graphAreaElement (w s) y) hv_t hv_t hv_x hv_x
  have hsq_eq : (fun s y ↦ graphAreaElement (w s) y * graphAreaElement (w s) y) =
      fun s y ↦ graphAreaElement (w s) y ^ 2 := by ext s y; rw [sq]
  rw [hsq_eq, graphicalParabolicOp_graphAreaElement_sq hw hpde] at hmul
  have hv_ne : graphAreaElement (w t) x ≠ 0 := graphAreaElement_ne_zero (w t) x
  change _ = _ - 2 * invMetricGradNormSq (∇ (w t) x) (∇ (graphAreaElement (w t)) x) at hmul
  have h2v : 2 * graphAreaElement (w t) x *
      graphicalParabolicOp w (fun s y ↦ graphAreaElement (w s) y) t x =
      -2 * graphAreaElement (w t) x ^ 2 * graphSecondFFNormSq (w t) x -
        4 * invMetricGradNormSq (∇ (w t) x) (∇ (graphAreaElement (w t)) x) := by linarith
  have hdiv := congrArg (fun z ↦ (2 * graphAreaElement (w t) x)⁻¹ * z) h2v
  field_simp [hv_ne] at hdiv ⊢
  linarith

/-! ### 4. Evans–Spruck interior gradient estimate -/

private lemma evansSpruck_psi_fderiv {n : ℕ} {x₀ y : EuclideanSpace ℝ (Fin n)} {R M c : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : DifferentiableAt ℝ u y) :
    HasFDerivAt (fun z ↦ 1 - (u z + M) / (4 * M) - ‖z - x₀‖ ^ 2 / R ^ 2 - c)
      ((-(4 * M)⁻¹) • fderiv ℝ u y - (2 / R ^ 2) • innerSL ℝ (y - x₀)) y := by
  have hnorm_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (y - x₀)) y := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖ ^ 2) =
        fun z ↦ ⟪z - x₀, z - x₀⟫_ℝ := funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀).inner ℝ
      ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀)
    refine h1.congr_fderiv ?_
    ext z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
      fderivInnerCLM_apply, innerSL_apply_apply, id_eq]
    rw [real_inner_comm]
    ring
  have h1 : HasFDerivAt (fun z ↦ 1 - (u z + M) * (4 * M)⁻¹)
      ((-(4 * M)⁻¹) • fderiv ℝ u y) y := by
    have h := ((hu.hasFDerivAt.add_const M).mul_const (4 * M)⁻¹).const_sub 1
    refine h.congr_fderiv ?_; ext z; simp
  have h2 : HasFDerivAt (fun z ↦ ‖z - x₀‖ ^ 2 * (R ^ 2)⁻¹)
      ((2 / R ^ 2) • innerSL ℝ (y - x₀)) y := by
    have h := hnorm_fd.mul_const (R ^ 2)⁻¹
    refine h.congr_fderiv ?_; ext z; simp [div_eq_mul_inv]; ring
  have heq : (fun z ↦ 1 - (u z + M) / (4 * M) - ‖z - x₀‖ ^ 2 / R ^ 2 - c) =
      fun z ↦ (1 - (u z + M) * (4 * M)⁻¹) - ‖z - x₀‖ ^ 2 * (R ^ 2)⁻¹ - c := by
    ext z; simp [div_eq_mul_inv]
  rw [heq]
  exact (h1.sub h2).sub_const c

private lemma evansSpruck_psi_parabolic_le {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ R T M : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t₁ : ℝ} {x₁ : EuclideanSpace ℝ (Fin n)}
    (hw₁_cd : ContDiffAt ℝ 3 (Function.uncurry w) (t₁, x₁))
    (hLw0 : graphicalParabolicOp w w t₁ x₁ = 0) :
    graphicalParabolicOp w
      (fun s y ↦ 1 - (w s y + M) / (4 * M) - ‖y - x₀‖ ^ 2 / R ^ 2 - (t₀ - s) / T) t₁ x₁ ≤
      2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹ := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦
    1 - (w s y + M) / (4 * M) - ‖y - x₀‖ ^ 2 / R ^ 2 - (t₀ - s) / T
  have hwt1_t : DifferentiableAt ℝ (fun s ↦ w s x₁) t₁ :=
    (contDiffAt_space_slice hw₁_cd).differentiableAt (by norm_num)
  have hwt1_x : ContDiffAt ℝ 2 (w t₁) x₁ :=
    (contDiffAt_time_slice hw₁_cd).of_le (by norm_num)
  have hnorm_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖ ^ 2) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - x₀‖ ^ 2) =
        fun z ↦ ⟪z - x₀, z - x₀⟫_ℝ :=
      funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  have hψ₁_x : ContDiffAt ℝ 2 (ψ t₁) x₁ :=
    ((contDiffAt_const.sub ((hwt1_x.add contDiffAt_const).div_const (4 * M))).sub
      (hnorm_cd.contDiffAt.div_const (R ^ 2))).sub contDiffAt_const
  have hdt_ψ :
      deriv (fun s ↦ ψ s x₁) t₁ = -(1 / (4 * M)) * deriv (fun s ↦ w s x₁) t₁ + T⁻¹ := by
    have hd1 : HasDerivAt (fun s ↦ 1 - (w s x₁ + M) / (4 * M))
        (-(deriv (fun s ↦ w s x₁) t₁ / (4 * M))) t₁ :=
      (((hwt1_t.hasDerivAt.add_const M).div_const (4 * M)).const_sub 1)
    have hd2 : HasDerivAt (fun s ↦ (t₀ - s) / T) (-1 / T) t₁ :=
      (((hasDerivAt_id t₁).const_sub t₀).div_const T)
    have hd3 : HasDerivAt (fun s ↦ ψ s x₁)
        (-(deriv (fun s ↦ w s x₁) t₁ / (4 * M)) - -1 / T) t₁ :=
      (hd1.sub_const (‖x₁ - x₀‖ ^ 2 / R ^ 2)).sub hd2
    rw [hd3.deriv]; ring
  have hhess_ψ (i j : Fin n) :
      graphHessianMatrix (ψ t₁) x₁ i j =
        -(1 / (4 * M)) * graphHessianMatrix (w t₁) x₁ i j -
          (if i = j then 2 * R⁻¹ ^ 2 else 0) := by
    have hev : (fun y ↦ fderiv ℝ (ψ t₁) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x₁]
        fun y ↦ -(1 / (4 * M)) * (∇ (w t₁) y) j - (2 / R ^ 2) * (y j - x₀ j) := by
      filter_upwards [hwt1_x.eventually (by simp)] with y hy
      have hfd := evansSpruck_psi_fderiv (x₀ := x₀) (R := R) (M := M) (c := (t₀ - t₁) / T)
        (hy.differentiableAt (by norm_num))
      change HasFDerivAt (ψ t₁) _ y at hfd
      rw [hfd.fderiv]
      simp [gradient_euclidean_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
        div_eq_mul_inv]
    have hlhs := hψ₁_x.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have hrhs : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          -(1 / (4 * M)) * (∇ (w t₁) y) j - (2 / R ^ 2) * (y j - x₀ j))
        ((-(1 / (4 * M))) • fderiv ℝ (fun y ↦ (∇ (w t₁) y) j) x₁ -
         (2 / R ^ 2) • EuclideanSpace.proj j) x₁ := by
      have h1 := ((contDiffAt_grad_coord (k := 1) (by simpa using hwt1_x) j).differentiableAt
        one_ne_zero).hasFDerivAt.const_mul (-(1 / (4 * M)))
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x₁) |>.sub_const
        (x₀ j)).const_mul (2 / R ^ 2)
      exact h1.sub h2
    have hval := congrArg
      (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hev.fderiv_eq
    rw [hlhs.fderiv, hrhs.fderiv] at hval
    simp only [ContinuousLinearMap.flip_apply, sub_apply, smul_apply, smul_eq_mul,
      ← graphHessianMatrix_apply, fderiv_grad_coord_eq_graphHessianMatrix hwt1_x] at hval
    have hproj_ij : (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.single i (1 : ℝ)) =
        if i = j then 1 else 0 := by
      change (EuclideanSpace.single i (1 : ℝ)) j = _
      simp [PiLp.single_apply, eq_comm]
    rw [hproj_ij] at hval
    rw [hval]
    by_cases hij : i = j
    · subst hij; simp [inv_pow, div_eq_mul_inv]
    · simp [hij]
  change graphicalParabolicOp w ψ t₁ x₁ ≤ _
  unfold graphicalParabolicOp at hLw0 ⊢
  rw [hdt_ψ]
  simp_rw [hhess_ψ, mul_sub, Finset.sum_sub_distrib]
  have hpart1 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ (w t₁) x₁) i j *
        (-(1 / (4 * M)) * graphHessianMatrix (w t₁) x₁ i j)) =
      -(1 / (4 * M)) * ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t₁) x₁) i j * graphHessianMatrix (w t₁) x₁ i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpart2 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ (w t₁) x₁) i j * (if i = j then 2 * R⁻¹ ^ 2 else 0)) ≤
      2 * (n : ℝ) * R⁻¹ ^ 2 := by
    have hsimp : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t₁) x₁) i j * (if i = j then 2 * R⁻¹ ^ 2 else 0)) =
        ∑ i : Fin n, invGraphMetricMatrix (∇ (w t₁) x₁) i i * (2 * R⁻¹ ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsimp, ← Finset.sum_mul]
    have htr : (∑ i : Fin n, invGraphMetricMatrix (∇ (w t₁) x₁) i i) ≤ (n : ℝ) := by
      calc (∑ i : Fin n, invGraphMetricMatrix (∇ (w t₁) x₁) i i)
          ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [invGraphMetricMatrix_apply]; simp only [ite_true]
            have : 0 ≤ (∇ (w t₁) x₁) i * (∇ (w t₁) x₁) i / (1 + ‖∇ (w t₁) x₁‖ ^ 2) := by
              rw [← sq]; positivity
            linarith
        _ = (n : ℝ) := by simp
    nlinarith [sq_nonneg R⁻¹]
  have hdt_eq : deriv (fun s ↦ w s x₁) t₁ =
      ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t₁) x₁) i j * graphHessianMatrix (w t₁) x₁ i j :=
    sub_eq_zero.mp hLw0
  rw [hpart1, hdt_eq]
  linarith

private lemma evansSpruck_psi_grad_lower {n : ℕ}
    {x₀ x₁ p : EuclideanSpace ℝ (Fin n)} {R M v : ℝ}
    (hR : 0 < R) (hM_pos : 0 < M) (hv_pos : 0 < v) (hv2 : v ^ 2 = 1 + ‖p‖ ^ 2)
    (hx_le_R : ‖x₁ - x₀‖ ≤ R) :
    (16 * M ^ 2)⁻¹ * (1 - v⁻¹ ^ 2) - (M * R * v)⁻¹ ≤
      invMetricGradNormSq p (-(4 * M)⁻¹ • p - (2 / R ^ 2) • (x₁ - x₀)) := by
  let a : EuclideanSpace ℝ (Fin n) := -(4 * M)⁻¹ • p
  let b : EuclideanSpace ℝ (Fin n) := -(2 / R ^ 2) • (x₁ - x₀)
  have hsum_ab : -(4 * M)⁻¹ • p - (2 / R ^ 2) • (x₁ - x₀) = a + b := by
    ext i; simp [a, b]; ring
  have hexpand : invMetricGradNormSq p (a + b) =
      invMetricGradNormSq p a + invMetricGradNormSq p b +
        2 * ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * (a i * b j) := by
    unfold invMetricGradNormSq
    have hterm (i j : Fin n) : invGraphMetricMatrix p i j * ((a + b) i * (a + b) j) =
        invGraphMetricMatrix p i j * (a i * a j) + invGraphMetricMatrix p i j * (b i * b j) +
        invGraphMetricMatrix p i j * (a i * b j) + invGraphMetricMatrix p i j * (b i * a j) := by
      simp only [PiLp.add_apply]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsym : (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * (b i * a j)) =
        ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * (a i * b j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [(invGraphMetricMatrix_isSymm p).apply i j]; ring
    rw [hsym]; ring
  have ha_val : invMetricGradNormSq p a = (16 * M ^ 2)⁻¹ * (1 - v⁻¹ ^ 2) := by
    rw [invMetricGradNormSq_eq_norm_sq_sub]
    have hna : ‖a‖ ^ 2 = (16 * M ^ 2)⁻¹ * ‖p‖ ^ 2 := by
      dsimp [a]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), mul_pow,
        inv_pow]; ring
    have hpa : ⟪p, a⟫_ℝ ^ 2 = (16 * M ^ 2)⁻¹ * ‖p‖ ^ 4 := by
      dsimp [a]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow, neg_sq, inv_pow]
      ring
    have hden : 1 + ‖p‖ ^ 2 ≠ 0 := by positivity
    rw [hna, hpa, inv_pow, hv2]; field_simp [hM_pos.ne', hden]; ring
  have hb_nn : 0 ≤ invMetricGradNormSq p b := invMetricGradNormSq_nonneg p b
  have hcross_ge : -(M * R * v)⁻¹ ≤
      2 * ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * (a i * b j) := by
    have hcross_eq : (2 * ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * (a i * b j)) =
        ⟪p, x₁ - x₀⟫_ℝ / (M * R ^ 2 * (1 + ‖p‖ ^ 2)) := by
      have hgp (j : Fin n) : (∑ i : Fin n, invGraphMetricMatrix p i j * p i) =
          p j / (1 + ‖p‖ ^ 2) := by
        simp_rw [invGraphMetricMatrix_apply, sub_mul, Finset.sum_sub_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hsum_p : (∑ i : Fin n, p i * p j / (1 + ‖p‖ ^ 2) * p i) =
            ‖p‖ ^ 2 * p j / (1 + ‖p‖ ^ 2) := by
          rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hden : 1 + ‖p‖ ^ 2 ≠ 0 := by positivity
        rw [hsum_p]; field_simp [hden]; ring
      have h1 : (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * (a i * b j)) =
          (2 * M * R ^ 2)⁻¹ * ∑ j : Fin n, (∑ i : Fin n, invGraphMetricMatrix p i j * p i) *
            (x₁ - x₀) j := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [a, b, PiLp.smul_apply, smul_eq_mul]; field_simp [hM_pos.ne', hR.ne']; ring
      rw [h1]
      simp_rw [hgp]
      have h2 : (∑ j : Fin n, p j / (1 + ‖p‖ ^ 2) * (x₁ - x₀) j) =
          ⟪p, x₁ - x₀⟫_ℝ / (1 + ‖p‖ ^ 2) := by
        rw [PiLp.inner_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]; ring
      rw [h2]
      have hden : 1 + ‖p‖ ^ 2 ≠ 0 := by positivity
      field_simp [hM_pos.ne', hR.ne', hden]
    rw [hcross_eq, ← hv2]
    have hp_le_v : ‖p‖ ≤ v := nonneg_le_nonneg_of_sq_le_sq hv_pos.le (by linarith)
    have hneg : -(v * R) ≤ ⟪p, x₁ - x₀⟫_ℝ := neg_le_of_abs_le
      ((abs_real_inner_le_norm p (x₁ - x₀)).trans
        (mul_le_mul hp_le_v hx_le_R (norm_nonneg _) hv_pos.le))
    have h1 := div_le_div_of_nonneg_right hneg (show (0 : ℝ) ≤ M * R ^ 2 * v ^ 2 by positivity)
    have h2 : -(v * R) / (M * R ^ 2 * v ^ 2) = -(M * R * v)⁻¹ := by
      field_simp [hM_pos.ne', hR.ne', hv_pos.ne']
    linarith
  rw [hsum_ab, hexpand, ha_val]; linarith

private lemma evansSpruck_v_bound_of_grad_ub {R M v : ℝ} (hR : 0 < R) (hM_pos : 0 < M)
    (hv_pos : 0 < v)
    (hle : (16 * M ^ 2)⁻¹ * (1 - v⁻¹ ^ 2) - (M * R * v)⁻¹ ≤ (128 * M ^ 2)⁻¹) :
    v ≤ 64 * (1 + M / R) := by
  by_contra hgt; push Not at hgt
  have hv_gt2 : 2 < v := by linarith [show (0 : ℝ) ≤ M / R by positivity]
  have hv_gt64 : 64 * M / R < v := by linarith [show 64 * M / R = 64 * (M / R) by ring]
  have hinv_sq : v⁻¹ ^ 2 < 1 / 4 := by
    have h1 : v⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity)]; norm_num; linarith
    have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    norm_num at h2; rwa [inv_pow]
  have hterm1 : 3 / (64 * M ^ 2) < (16 * M ^ 2)⁻¹ * (1 - v⁻¹ ^ 2) := by
    have h2 := mul_lt_mul_of_pos_left (show 3 / 4 < 1 - v⁻¹ ^ 2 by linarith)
      (show (0 : ℝ) < (16 * M ^ 2)⁻¹ by positivity)
    have h3 : (16 * M ^ 2)⁻¹ * (3 / 4) = 3 / (64 * M ^ 2) := by field_simp [hM_pos.ne']; ring
    linarith
  have hterm2 : (M * R * v)⁻¹ < 1 / (64 * M ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left hv_gt64 (mul_pos hM_pos hR)
    have hsimp : M * R * (64 * M / R) = 64 * M ^ 2 := by field_simp [hR.ne']
    rw [one_div]; exact inv_strictAnti₀ (by positivity) (by linarith)
  have hgap : (128 * M ^ 2)⁻¹ < 3 / (64 * M ^ 2) - 1 / (64 * M ^ 2) := by
    have hdiff : 3 / (64 * M ^ 2) - 1 / (64 * M ^ 2) = 2 / (64 * M ^ 2) := by ring
    rw [hdiff, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hM_pos]
  linarith

private lemma contDiffOn_graphAreaElement_uncurry {n : ℕ} {I' : Set ℝ}
    {U' : Set (EuclideanSpace ℝ (Fin n))} {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hI' : IsOpen I') (hU' : IsOpen U')
    (hw_cd : ContDiffOn ℝ (∞ : ℕ∞ω) (Function.uncurry w) (I' ×ˢ U')) :
    ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ graphAreaElement (w p.1) p.2) (I' ×ˢ U') := by
  have hf1 : ContDiffOn ℝ (∞ : ℕ∞ω) (fderiv ℝ (Function.uncurry w)) (I' ×ˢ U') :=
    hw_cd.fderiv_of_isOpen (hI'.prod hU') (by simp)
  have hgrad_k (k : Fin n) : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (∇ (w p.1) p.2) k) (I' ×ˢ U') := by
    have hcongr : Set.EqOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (∇ (w p.1) p.2) k)
        (fun p ↦ fderiv ℝ (Function.uncurry w) p (0, EuclideanSpace.single k 1))
        (I' ×ˢ U') := by
      intro p hp
      have hp_cd := hw_cd.contDiffAt ((hI'.prod hU').mem_nhds hp)
      have hcomp0 := (hp_cd.differentiableAt (by simp)).hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      have hcomp : HasFDerivAt (w p.1) _ p.2 := hcomp0
      have hval := congrArg (fun L ↦ L (EuclideanSpace.single k 1)) hcomp.fderiv
      simpa [gradient_euclidean_apply] using hval
    exact (hf1.clm_apply contDiffOn_const).congr hcongr
  have hden : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ 1 + ∑ k : Fin n, ((∇ (w p.1) p.2) k) ^ 2)
      (I' ×ˢ U') :=
    contDiffOn_const.add (ContDiffOn.sum fun k _ ↦ (hgrad_k k).pow 2)
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ graphAreaElement (w p.1) p.2) =
      fun p ↦ Real.sqrt (1 + ∑ k : Fin n, ((∇ (w p.1) p.2) k) ^ 2) :=
    funext fun p ↦ by simp [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq]
  rw [heq]
  exact hden.sqrt fun p _ ↦ by positivity

private lemma evansSpruck_Lf_nonneg_of_max {n : ℕ}
    (w f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) {t₁ : ℝ} {x₁ : EuclideanSpace ℝ (Fin n)}
    (hw₁_cd : ContDiffAt ℝ 3 (Function.uncurry w) (t₁, x₁))
    (hpde_nhds : ∀ᶠ y in 𝓝 x₁,
      deriv (fun s ↦ w s y) t₁ = graphAreaElement (w t₁) y * graphMeanCurvature (w t₁) y)
    (hf₁_t : DifferentiableAt ℝ (fun s ↦ f s x₁) t₁) (hf₁_x : ContDiffAt ℝ 2 (f t₁) x₁)
    (hf₁_pos : 0 < f t₁ x₁)
    (hgrad0 : ∇ (fun y ↦ f t₁ y * graphAreaElement (w t₁) y) x₁ = 0)
    (hLΦ_nn : 0 ≤ graphicalParabolicOp w (fun s y ↦ f s y * graphAreaElement (w s) y) t₁ x₁) :
    0 ≤ graphicalParabolicOp w f t₁ x₁ := by
  have hv₁_x : ContDiffAt ℝ 2 (graphAreaElement (w t₁)) x₁ :=
    contDiffAt_graphAreaElement (k := 2) (by simpa using contDiffAt_time_slice hw₁_cd)
  have hv₁_t : DifferentiableAt ℝ (fun s ↦ graphAreaElement (w s) x₁) t₁ := by
    have heq : (fun s ↦ graphAreaElement (w s) x₁) =
        fun s ↦ Real.sqrt (1 + ∑ k : Fin n, ((∇ (w s) x₁) k) ^ 2) :=
      funext fun s ↦ by simp [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    refine ((DifferentiableAt.fun_sum fun k _ ↦
      (hasDerivAt_grad_coord_eq_fderiv_deriv
        (hw₁_cd.of_le (by norm_num)) k).differentiableAt.pow 2).const_add
      1).sqrt (by simp only [Pi.pow_apply]; positivity)
  have hv_ne : graphAreaElement (w t₁) x₁ ≠ 0 := graphAreaElement_ne_zero (w t₁) x₁
  have hgrad_rel (i : Fin n) :
      (∇ (f t₁) x₁) i =
        -(f t₁ x₁ / graphAreaElement (w t₁) x₁) * (∇ (graphAreaElement (w t₁)) x₁) i := by
    have h0 : (∇ (fun y ↦ f t₁ y * graphAreaElement (w t₁) y) x₁) i = 0 := by rw [hgrad0]; simp
    have hfd := (hf₁_x.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hv₁_x.differentiableAt (by norm_num)).hasFDerivAt
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hfd.fderiv
    simp only [add_apply, smul_apply, smul_eq_mul, ← gradient_euclidean_apply] at hval
    rw [h0] at hval
    rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hv_ne]
    linarith
  have hcross :
      (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t₁) x₁) i j *
          ((∇ (f t₁) x₁) i * (∇ (graphAreaElement (w t₁)) x₁) j)) =
      -(f t₁ x₁ / graphAreaElement (w t₁) x₁) *
        invMetricGradNormSq (∇ (w t₁) x₁) (∇ (graphAreaElement (w t₁)) x₁) := by
    unfold invMetricGradNormSq
    simp_rw [hgrad_rel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hLΦ : graphicalParabolicOp w (fun s y ↦ f s y * graphAreaElement (w s) y) t₁ x₁ =
      graphAreaElement (w t₁) x₁ * graphicalParabolicOp w f t₁ x₁ -
        f t₁ x₁ * graphAreaElement (w t₁) x₁ * graphSecondFFNormSq (w t₁) x₁ := by
    rw [graphicalParabolicOp_mul w f (fun s y ↦ graphAreaElement (w s) y) hf₁_t hv₁_t hf₁_x hv₁_x,
      graphicalParabolicOp_graphAreaElement hw₁_cd hpde_nhds, hcross]
    field_simp [hv_ne]; ring
  have hA_nn : 0 ≤ graphSecondFFNormSq (w t₁) x₁ :=
    graphSecondFFNormSq_nonneg ((contDiffAt_time_slice hw₁_cd).of_le (by norm_num))
  have h1 : 0 ≤ graphAreaElement (w t₁) x₁ * graphicalParabolicOp w f t₁ x₁ := by
    rw [hLΦ] at hLΦ_nn
    have : 0 ≤ f t₁ x₁ * graphAreaElement (w t₁) x₁ * graphSecondFFNormSq (w t₁) x₁ :=
      mul_nonneg (mul_nonneg hf₁_pos.le (graphAreaElement_pos (w t₁) x₁).le) hA_nn
    linarith
  exact nonneg_of_mul_nonneg_right h1 (graphAreaElement_pos (w t₁) x₁)

private lemma evansSpruck_final_bound {K v₀ v₁ ψ₀ ψ₁ : ℝ} (hK : 0 < K)
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hψ₀ : 1 / 2 ≤ ψ₀) (hψ₁ : ψ₁ ≤ 1)
    (hmax : (Real.exp (K * ψ₀) - 1) * v₀ ≤ (Real.exp (K * ψ₁) - 1) * v₁) :
    v₀ ≤ 2 * Real.exp (K / 2) * v₁ := by
  have hf₁_le : Real.exp (K * ψ₁) - 1 ≤ Real.exp K - 1 := by
    linarith [Real.exp_le_exp.mpr (show K * ψ₁ ≤ K by nlinarith)]
  have hf0_ge : Real.exp (K / 2) - 1 ≤ Real.exp (K * ψ₀) - 1 := by
    linarith [Real.exp_le_exp.mpr (show K / 2 ≤ K * ψ₀ by nlinarith)]
  have h1 : (Real.exp (K / 2) - 1) * v₀ ≤ (Real.exp K - 1) * v₁ :=
    (mul_le_mul_of_nonneg_right hf0_ge hv₀.le).trans
      (hmax.trans (mul_le_mul_of_nonneg_right hf₁_le hv₁.le))
  have hfact : Real.exp K - 1 = (Real.exp (K / 2) - 1) * (Real.exp (K / 2) + 1) := by
    have hsq : Real.exp (K / 2) * Real.exp (K / 2) = Real.exp K := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  rw [hfact, mul_assoc] at h1
  have hden_pos : 0 < Real.exp (K / 2) - 1 := by rw [sub_pos, Real.one_lt_exp_iff]; positivity
  have h2 : v₀ ≤ (Real.exp (K / 2) + 1) * v₁ := le_of_mul_le_mul_left h1 hden_pos
  have h3 : Real.exp (K / 2) + 1 ≤ 2 * Real.exp (K / 2) := by
    linarith [Real.one_le_exp (show (0 : ℝ) ≤ K / 2 by positivity)]
  exact h2.trans (mul_le_mul_of_nonneg_right h3 hv₁.le)

private lemma evansSpruck_v_bound_at_max {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ R T M : ℝ} (hR : 0 < R) (hT : 0 < T) (hM_pos : 0 < M)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t₁ : ℝ} {x₁ : EuclideanSpace ℝ (Fin n)}
    (hw₁_cd : ContDiffAt ℝ 3 (Function.uncurry w) (t₁, x₁))
    (hLw0 : graphicalParabolicOp w w t₁ x₁ = 0)
    (hpde_nhds : ∀ᶠ y in 𝓝 x₁,
      deriv (fun s ↦ w s y) t₁ = graphAreaElement (w t₁) y * graphMeanCurvature (w t₁) y)
    (ht₁_gt : t₀ - T < t₁) (ht₁_le : t₁ ≤ t₀) (hx₁_ball : x₁ ∈ Metric.ball x₀ R)
    (hψ₁_pos : 0 < 1 - (w t₁ x₁ + M) / (4 * M) - ‖x₁ - x₀‖ ^ 2 / R ^ 2 - (t₀ - t₁) / T)
    (hmax₁ : IsMaxOn (Function.uncurry fun s y ↦
      (Real.exp (128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) *
        (1 - (w s y + M) / (4 * M) - ‖y - x₀‖ ^ 2 / R ^ 2 - (t₀ - s) / T)) - 1) *
        graphAreaElement (w s) y)
      (Set.Icc (t₀ - T) t₀ ×ˢ Metric.closedBall x₀ R) (t₁, x₁)) :
    graphAreaElement (w t₁) x₁ ≤ 64 * (1 + M / R) := by
  set K : ℝ := 128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹)
  have hK_pos : 0 < K := by positivity
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦
    1 - (w s y + M) / (4 * M) - ‖y - x₀‖ ^ 2 / R ^ 2 - (t₀ - s) / T
  let f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ Real.exp (K * ψ s y) - 1
  have hψ₁_t : DifferentiableAt ℝ (fun s ↦ ψ s x₁) t₁ := by
    have hwt : DifferentiableAt ℝ (fun s ↦ w s x₁) t₁ :=
      (contDiffAt_space_slice hw₁_cd).differentiableAt (by norm_num)
    exact ((((differentiableAt_const _).sub ((hwt.add_const M).div_const (4 * M))).sub
      (differentiableAt_const _)).sub
      (((differentiableAt_const t₀).sub differentiableAt_id).div_const T))
  have hψ₁_x : ContDiffAt ℝ 2 (ψ t₁) x₁ := by
    have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2) x₁ := by
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2) =
          fun y ↦ ⟪y - x₀, y - x₀⟫_ℝ := funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      exact (contDiffAt_id.sub contDiffAt_const).inner ℝ (contDiffAt_id.sub contDiffAt_const)
    exact (((contDiffAt_const.sub
      ((((contDiffAt_time_slice hw₁_cd).of_le (by norm_num)).add contDiffAt_const).div_const _)).sub
      (hnorm.div_const (R ^ 2))).sub contDiffAt_const)
  have hf₁_t : DifferentiableAt ℝ (fun s ↦ f s x₁) t₁ := ((hψ₁_t.const_mul K).exp).sub_const 1
  have hf₁_x : ContDiffAt ℝ 2 (f t₁) x₁ :=
    (Real.contDiff_exp.contDiffAt.comp x₁ (contDiffAt_const.mul hψ₁_x)).sub contDiffAt_const
  have hf₁_pos : 0 < f t₁ x₁ := by
    dsimp [f]; rw [sub_pos, Real.one_lt_exp_iff]; exact mul_pos hK_pos hψ₁_pos
  have hv₁_x : ContDiffAt ℝ 2 (graphAreaElement (w t₁)) x₁ :=
    contDiffAt_graphAreaElement (k := 2) (by simpa using contDiffAt_time_slice hw₁_cd)
  have hv₁_t : DifferentiableAt ℝ (fun s ↦ graphAreaElement (w s) x₁) t₁ := by
    have heq : (fun s ↦ graphAreaElement (w s) x₁) =
        fun s ↦ Real.sqrt (1 + ∑ k : Fin n, ((∇ (w s) x₁) k) ^ 2) :=
      funext fun s ↦ by simp [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    refine ((DifferentiableAt.fun_sum fun k _ ↦
      (hasDerivAt_grad_coord_eq_fderiv_deriv
        (hw₁_cd.of_le (by norm_num)) k).differentiableAt.pow 2).const_add
      1).sqrt (by simp only [Pi.pow_apply]; positivity)
  have hmax_res := graphicalParabolicOp_nonneg_of_isMaxOn w
    (fun s y ↦ f s y * graphAreaElement (w s) y) ht₁_gt ht₁_le hx₁_ball
    (hf₁_t.fun_mul hv₁_t) (hf₁_x.mul hv₁_x) hmax₁
  have hLf_nonneg : 0 ≤ graphicalParabolicOp w f t₁ x₁ :=
    evansSpruck_Lf_nonneg_of_max w f hw₁_cd hpde_nhds hf₁_t hf₁_x hf₁_pos hmax_res.1 hmax_res.2
  have hK_ineq : K * invMetricGradNormSq (∇ (w t₁) x₁) (∇ (ψ t₁) x₁) ≤
      graphicalParabolicOp w ψ t₁ x₁ := by
    have hexp := graphicalParabolicOp_exp_sub_one w ψ K hψ₁_t hψ₁_x
    rw [show graphicalParabolicOp w (fun s y ↦ Real.exp (K * ψ s y) - 1) t₁ x₁ =
      graphicalParabolicOp w f t₁ x₁ from rfl] at hexp
    rw [hexp] at hLf_nonneg
    linarith [nonneg_of_mul_nonneg_right hLf_nonneg (mul_pos hK_pos (Real.exp_pos _))]
  have hLψ_le : graphicalParabolicOp w ψ t₁ x₁ ≤ 2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹ :=
    evansSpruck_psi_parabolic_le hw₁_cd hLw0
  have hgradψ_ub : invMetricGradNormSq (∇ (w t₁) x₁) (∇ (ψ t₁) x₁) ≤ (128 * M ^ 2)⁻¹ := by
    have h1 : K * invMetricGradNormSq (∇ (w t₁) x₁) (∇ (ψ t₁) x₁) ≤
        2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹ := hK_ineq.trans hLψ_le
    have h2 : 0 < 2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹ := by positivity
    have h3 : (128 * M ^ 2) * invMetricGradNormSq (∇ (w t₁) x₁) (∇ (ψ t₁) x₁) ≤ 1 := by
      dsimp [K] at h1; nlinarith
    rw [← one_div, le_div_iff₀ (by positivity)]; linarith
  have hgradψ_eq : ∇ (ψ t₁) x₁ = -(4 * M)⁻¹ • ∇ (w t₁) x₁ - (2 / R ^ 2) • (x₁ - x₀) := by
    have hfd := evansSpruck_psi_fderiv (x₀ := x₀) (R := R) (M := M) (c := (t₀ - t₁) / T)
      ((contDiffAt_time_slice hw₁_cd).differentiableAt (by norm_num))
    ext i
    rw [gradient_euclidean_apply, show fderiv ℝ (ψ t₁) x₁ = _ from hfd.fderiv]
    simp [gradient_euclidean_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  refine evansSpruck_v_bound_of_grad_ub hR hM_pos (graphAreaElement_pos (w t₁) x₁) ?_
  have hlb := evansSpruck_psi_grad_lower hR hM_pos (graphAreaElement_pos (w t₁) x₁)
    (sq_graphAreaElement (w t₁) x₁)
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.ball_subset_closedBall hx₁_ball)
  rw [← hgradψ_eq] at hlb
  exact hlb.trans hgradψ_ub

/-- **Evans–Spruck Interior Gradient Estimate for Graphical Mean Curvature Flow**
(Evans & Spruck 1992, *J. Geom. Anal.* 2(2), 121–150, Cor. 5.3): proved unconditionally under
standard Lean axioms with explicit dimensional constant `C = 128 (n + 1)`. -/
theorem evansSpruck_gradient_estimate (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ R T M : ℝ),
        0 < R → 0 < T → 0 ≤ M →
        ∀ (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
          IsGraphicalMCFOn (Set.Icc (t₀ - T) t₀) (Metric.closedBall x₀ R) w →
          (∀ t ∈ Set.Icc (t₀ - T) t₀, ∀ x ∈ Metric.closedBall x₀ R, |w t x| ≤ M) →
          ‖∇ (w t₀) x₀‖ ≤
            C * (1 + M / R) * Real.exp (C * M ^ 2 * (R⁻¹ ^ 2 + T⁻¹)) := by
  refine ⟨128 * ((n : ℝ) + 1), by positivity, fun x₀ t₀ R T M hR hT hM w hmcf hbound ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [Subsingleton.elim (∇ (w t₀) x₀) 0, norm_zero]; positivity
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hev0 : w t₀ =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
      exact abs_nonpos_iff.mp
        (hbound t₀ ⟨by linarith, le_rfl⟩ y (Metric.ball_subset_closedBall hy))
    have hgrad0 : ∇ (w t₀) x₀ = 0 := by
      ext i; rw [gradient_euclidean_apply, hev0.fderiv_eq]; simp
    rw [hgrad0, norm_zero]; positivity
  rcases (isGraphicalMCFOn_iff.mp hmcf) with ⟨⟨I', U', hI', hU', hII', hUU', hw_cd⟩, hw_pde⟩
  have hK_pos : 0 < 128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) := by positivity
  have hψ_cont : ContinuousOn (Function.uncurry fun s y ↦
      1 - (w s y + M) / (4 * M) - ‖y - x₀‖ ^ 2 / R ^ 2 - (t₀ - s) / T)
      (Set.Icc (t₀ - T) t₀ ×ˢ Metric.closedBall x₀ R) :=
    (((continuousOn_const.sub (((hw_cd.continuousOn.mono (Set.prod_mono hII' hUU')).add
      continuousOn_const).div_const (4 * M))).sub
      ((((continuous_snd.sub continuous_const).norm.pow 2).continuousOn).div_const (R ^ 2))).sub
      ((continuousOn_const.sub continuous_fst.continuousOn).div_const T))
  have hΦ_cont : ContinuousOn (Function.uncurry fun s y ↦
      (Real.exp (128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) *
        (1 - (w s y + M) / (4 * M) - ‖y - x₀‖ ^ 2 / R ^ 2 - (t₀ - s) / T)) - 1) *
        graphAreaElement (w s) y)
      (Set.Icc (t₀ - T) t₀ ×ˢ Metric.closedBall x₀ R) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ_cont)).sub
      continuousOn_const).mul
      ((contDiffOn_graphAreaElement_uncurry hI' hU' hw_cd).continuousOn.mono
        (Set.prod_mono hII' hUU'))
  obtain ⟨⟨t₁, x₁⟩, hmem₁, hmax₁⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall x₀ R)).exists_isMaxOn
      ⟨(t₀, x₀), ⟨by linarith, le_rfl⟩, Metric.mem_closedBall_self hR.le⟩ hΦ_cont
  have hψ0_ge : (1 : ℝ) / 2 ≤
      1 - (w t₀ x₀ + M) / (4 * M) - ‖x₀ - x₀‖ ^ 2 / R ^ 2 - (t₀ - t₀) / T := by
    have hle : w t₀ x₀ ≤ M :=
      (abs_le.mp (hbound t₀ ⟨by linarith, le_rfl⟩ x₀ (Metric.mem_closedBall_self hR.le))).2
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, sub_self, zero_div, sub_zero, sub_zero]
    have hdiv : (w t₀ x₀ + M) / (4 * M) ≤ (2 * M) / (4 * M) := by gcongr; linarith
    have hhalf : (2 * M) / (4 * M) = 1 / 2 := by field_simp [hM_pos.ne']; ring
    linarith
  have hΦ₁_ge := hmax₁ ⟨⟨by linarith, le_rfl⟩, Metric.mem_closedBall_self hR.le⟩
  change (Real.exp (128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) *
      (1 - (w t₀ x₀ + M) / (4 * M) - ‖x₀ - x₀‖ ^ 2 / R ^ 2 - (t₀ - t₀) / T)) - 1) *
      graphAreaElement (w t₀) x₀ ≤
    (Real.exp (128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) *
      (1 - (w t₁ x₁ + M) / (4 * M) - ‖x₁ - x₀‖ ^ 2 / R ^ 2 - (t₀ - t₁) / T)) - 1) *
      graphAreaElement (w t₁) x₁ at hΦ₁_ge
  have hf₁_pos : 0 < Real.exp (128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) *
      (1 - (w t₁ x₁ + M) / (4 * M) - ‖x₁ - x₀‖ ^ 2 / R ^ 2 - (t₀ - t₁) / T)) - 1 := by
    have hf0 : 0 < Real.exp (128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) *
        (1 - (w t₀ x₀ + M) / (4 * M) - ‖x₀ - x₀‖ ^ 2 / R ^ 2 - (t₀ - t₀) / T)) - 1 := by
      rw [sub_pos, Real.one_lt_exp_iff]; nlinarith
    exact pos_of_mul_pos_left
      ((mul_pos hf0 (graphAreaElement_pos (w t₀) x₀)).trans_le hΦ₁_ge)
      (graphAreaElement_pos (w t₁) x₁).le
  have hψ₁_pos : 0 < 1 - (w t₁ x₁ + M) / (4 * M) - ‖x₁ - x₀‖ ^ 2 / R ^ 2 - (t₀ - t₁) / T :=
    pos_of_mul_pos_right (Real.one_lt_exp_iff.mp (by linarith)) hK_pos.le
  have hu₁_nonneg : 0 ≤ w t₁ x₁ + M := by
    have h1 := (abs_le.mp (hbound t₁ hmem₁.1 x₁ hmem₁.2)).1; linarith
  have ht₁_gt : t₀ - T < t₁ := by
    have ht₁_ge : t₀ - T ≤ t₁ := hmem₁.1.1
    rcases ht₁_ge.eq_or_lt with hEq | hlt
    · exfalso; rw [← hEq] at hψ₁_pos
      have hT1 : (t₀ - (t₀ - T)) / T = 1 := by field_simp [hT.ne']; ring
      rw [hT1] at hψ₁_pos
      have : 0 ≤ (w (t₀ - T) x₁ + M) / (4 * M) := div_nonneg (by rwa [hEq]) (by positivity)
      have : 0 ≤ ‖x₁ - x₀‖ ^ 2 / R ^ 2 := by positivity
      linarith
    · exact hlt
  have hx₁_ball : x₁ ∈ Metric.ball x₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖x₁ - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hmem₁.2
    rcases hle.eq_or_lt with hEq | hlt
    · exfalso; rw [hEq, div_self (sq_pos_of_pos hR).ne'] at hψ₁_pos
      have : 0 ≤ (w t₁ x₁ + M) / (4 * M) := by positivity
      have : 0 ≤ (t₀ - t₁) / T := div_nonneg (by linarith [hmem₁.1.2]) hT.le
      linarith
    · exact hlt
  have hw₁_cd : ContDiffAt ℝ 3 (Function.uncurry w) (t₁, x₁) :=
    (hw_cd.contDiffAt ((hI'.prod hU').mem_nhds ⟨hII' hmem₁.1, hUU' hmem₁.2⟩)).of_le (by simp)
  have hpde_nhds : ∀ᶠ y in 𝓝 x₁,
      deriv (fun s ↦ w s y) t₁ = graphAreaElement (w t₁) y * graphMeanCurvature (w t₁) y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx₁_ball] with y hy
    exact hw_pde t₁ hmem₁.1 y (Metric.ball_subset_closedBall hy)
  have hv₁_le : graphAreaElement (w t₁) x₁ ≤ 64 * (1 + M / R) :=
    evansSpruck_v_bound_at_max hR hT hM_pos hw₁_cd
      (graphicalParabolicOp_self_eq_zero hmcf hmem₁.1 hmem₁.2)
      hpde_nhds ht₁_gt hmem₁.1.2 hx₁_ball hψ₁_pos hmax₁
  have hψ₁_le1 : 1 - (w t₁ x₁ + M) / (4 * M) - ‖x₁ - x₀‖ ^ 2 / R ^ 2 - (t₀ - t₁) / T ≤ 1 := by
    have : 0 ≤ (w t₁ x₁ + M) / (4 * M) := by positivity
    have : 0 ≤ ‖x₁ - x₀‖ ^ 2 / R ^ 2 := by positivity
    have : 0 ≤ (t₀ - t₁) / T := div_nonneg (by linarith [hmem₁.1.2]) hT.le
    linarith
  have hv0_le := evansSpruck_final_bound hK_pos (graphAreaElement_pos (w t₀) x₀)
    (graphAreaElement_pos (w t₁) x₁) hψ0_ge hψ₁_le1 hΦ₁_ge
  have hgrad_le_v0 : ‖∇ (w t₀) x₀‖ ≤ graphAreaElement (w t₀) x₀ :=
    nonneg_le_nonneg_of_sq_le_sq (graphAreaElement_pos (w t₀) x₀).le
      (by rw [← sq, ← sq, sq_graphAreaElement (w t₀) x₀]; linarith)
  have hK2_le : 128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) / 2 ≤
      128 * ((n : ℝ) + 1) * M ^ 2 * (R⁻¹ ^ 2 + T⁻¹) := by
    have hinner : 2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹ ≤ 2 * ((n : ℝ) + 1) * (R⁻¹ ^ 2 + T⁻¹) := by
      have hR2 : 0 ≤ R⁻¹ ^ 2 := sq_nonneg _
      have hT1 : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
      nlinarith
    calc 128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) / 2
        = 64 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) := by ring
      _ ≤ 64 * M ^ 2 * (2 * ((n : ℝ) + 1) * (R⁻¹ ^ 2 + T⁻¹)) := by gcongr
      _ = 128 * ((n : ℝ) + 1) * M ^ 2 * (R⁻¹ ^ 2 + T⁻¹) := by ring
  have h128_le : (128 : ℝ) ≤ 128 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc ‖∇ (w t₀) x₀‖
      ≤ graphAreaElement (w t₀) x₀ := hgrad_le_v0
    _ ≤ 2 * Real.exp (128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) / 2) *
          graphAreaElement (w t₁) x₁ := hv0_le
    _ ≤ 2 * Real.exp (128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) / 2) *
          (64 * (1 + M / R)) := by gcongr
    _ = 128 * (1 + M / R) * Real.exp (128 * M ^ 2 * (2 * (n : ℝ) * R⁻¹ ^ 2 + T⁻¹) / 2) := by ring
    _ ≤ 128 * ((n : ℝ) + 1) * (1 + M / R) *
          Real.exp (128 * ((n : ℝ) + 1) * M ^ 2 * (R⁻¹ ^ 2 + T⁻¹)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h128_le (by positivity))
          (Real.exp_le_exp.mpr hK2_le) (Real.exp_pos _).le (by positivity)

end PaperLib.GeometricFlow
