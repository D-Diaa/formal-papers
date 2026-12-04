/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Hadamard.Comparison

import PaperLib.Geometry.Riemannian.HessianComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Two-Sided Hyperbolic Laws of Cosines and Sines on Hadamard Manifolds

Two-sided hyperbolic Laws of Cosines and right-triangle hyperbolic Laws of Sines on Hadamard
manifolds with upper (`K ≤ -κ₁²`), lower (`K ≥ -κ₂²`), or constant (`K ≡ -κ²`) sectional curvature
bounds, together with equality and strict-comparison witnesses on `ℍ²` and `ℝ²`, under standard
Lean axioms.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric PaperLib.Geometry.Riemannian Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Riemannian

/-! ### 1. Two-Sided Hyperbolic Law of Cosines and Right-Triangle Law of Sines -/

section HyperbolicTrigonometry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Scalar ODE comparison: `u 0 = 0`, `u' 0 = 0`, `u'' ≥ κ² u` on `[0, L]` implies `u L ≥ 0`. -/
private theorem nonneg_of_ode_ge_sq_mul {u : ℝ → ℝ} {κ L : ℝ}
    (hu : ContDiff ℝ 2 u) (hκ : 0 < κ) (hL : 0 ≤ L) (hu0 : u 0 = 0) (hd0 : deriv u 0 = 0)
    (hode : ∀ s ∈ Icc (0 : ℝ) L, κ ^ 2 * u s ≤ deriv (deriv u) s) : 0 ≤ u L := by
  let Φ : ℝ → ℝ := fun s ↦
    deriv u s * Real.sinh (κ * (L - s)) + κ * u s * Real.cosh (κ * (L - s))
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ
      ((deriv (deriv u) s - κ ^ 2 * u s) * Real.sinh (κ * (L - s))) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ κ * (L - r)) (-κ) s := by
      simpa using ((hasDerivAt_const s L).sub (hasDerivAt_id s)).const_mul κ
    have h1 := ((hu.differentiable_deriv_two s).hasDerivAt.mul
        ((Real.hasDerivAt_sinh (κ * (L - s))).comp s hlin)).add
      (((hu.differentiable two_ne_zero s).hasDerivAt.const_mul κ).mul
        ((Real.hasDerivAt_cosh (κ * (L - s))).comp s hlin))
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp only [Function.comp_def]; ring)
  have hle := monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
    (fun s _ ↦ (hΦ_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hΦ_deriv s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hΦ_deriv s).deriv]
      exact mul_nonneg (sub_nonneg.mpr (hode s (interior_subset hs)))
        (Real.sinh_nonneg_iff.mpr (mul_nonneg hκ.le (sub_nonneg.mpr (interior_subset hs).2))))
    (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL) hL
  dsimp only [Φ] at hle
  rw [hu0, hd0, zero_mul, mul_zero, zero_mul, add_zero, sub_self, mul_zero, Real.sinh_zero,
    Real.cosh_zero, mul_zero, zero_add, mul_one] at hle
  exact nonneg_of_mul_nonneg_right hle hκ

/-- Shared collinear case for the hyperbolic Law of Cosines. -/
private theorem cosh_mul_dist_eq_of_mem_range_geodesic (hK : HasNonposSectionalCurvature I M)
    (κ : ℝ) {p₁ p₂ p₃ : M} (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃)
    (hmem : p₁ ∈ Set.range (maximalGeodesic I M p₃ (hadamardDir hK p₃ p₂))) :
    Real.cosh (κ * dist p₁ p₂) =
      Real.cosh (κ * dist p₂ p₃) * Real.cosh (κ * dist p₁ p₃) -
        Real.sinh (κ * dist p₂ p₃) * Real.sinh (κ * dist p₁ p₃) *
          Real.cos (hadamardAngle hK p₃ p₁ p₂) := by
  obtain ⟨s₁, hs₁⟩ := hmem; set u := hadamardDir hK p₃ p₂
  have hu : ‖u‖ = 1 := norm_hadamardDir hK h23.symm
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hp₂_eq : p₂ = maximalGeodesic I M p₃ u (dist p₃ p₂) :=
    (maximalGeodesic_hadamardDir_dist hK p₃ p₂).symm
  have hs₁_ne : s₁ ≠ 0 := fun h0 ↦ by rw [h0, maximalGeodesic_zero] at hs₁; exact h13 hs₁.symm
  have hd23_pos : 0 < dist p₃ p₂ := dist_pos.mpr h23.symm
  have hd13 : dist p₁ p₃ = |s₁| := by
    rw [← hs₁, dist_comm, ← riemannianExp_smul, dist_riemannianExp_eq_norm hK, norm_smul,
      Real.norm_eq_abs, hu, mul_one]
  have hd12 : dist p₁ p₂ = |s₁ - dist p₃ p₂| :=
    calc dist p₁ p₂ = dist (maximalGeodesic I M p₃ u s₁) (maximalGeodesic I M p₃ u (dist p₃ p₂)) :=
          by rw [hs₁, ← hp₂_eq]
      _ = |s₁ - dist p₃ p₂| := isIsometricLine_maximalGeodesic_of_unit hK hu s₁ (dist p₃ p₂)
  rcases lt_or_gt_of_ne hs₁_ne with hneg | hpos
  · have hang : hadamardAngle hK p₃ p₁ p₂ = Real.pi := by
      rw [← hs₁, hp₂_eq]; exact hadamardAngle_maximalGeodesic_eq_pi hK hu0 hneg hd23_pos
    have hdist : dist p₁ p₂ = dist p₂ p₃ + dist p₁ p₃ := by
      rw [hd12, hd13, abs_of_neg hneg, dist_comm p₂ p₃, abs_of_neg (by linarith)]; ring
    rw [hang, Real.cos_pi, mul_neg_one, sub_neg_eq_add, hdist, mul_add, Real.cosh_add]
  · have hang : hadamardAngle hK p₃ p₁ p₂ = 0 := by
      rw [← hs₁, hp₂_eq]; exact hadamardAngle_maximalGeodesic_eq_zero hK hu0 hpos hd23_pos
    have hdist : dist p₁ p₂ = |dist p₂ p₃ - dist p₁ p₃| := by
      rw [hd12, hd13, abs_of_pos hpos, dist_comm p₂ p₃, abs_sub_comm]
    have hcosh_abs : Real.cosh (κ * |dist p₂ p₃ - dist p₁ p₃|) =
        Real.cosh (κ * (dist p₂ p₃ - dist p₁ p₃)) := by
      rcases le_total (dist p₁ p₃) (dist p₂ p₃) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [abs_of_nonpos (sub_nonpos.mpr h), mul_neg, Real.cosh_neg]
    rw [hang, Real.cos_zero, mul_one, hdist, hcosh_abs, mul_sub, Real.cosh_sub]

/-- Unified ODE comparison step for upper (`sgn = 1`) and lower (`sgn = -1`) hyperbolic cosines. -/
private theorem cosh_mul_dist_ode_comparison (hK : HasNonposSectionalCurvature I M)
    {κ : ℝ} (hκ : 0 < κ) {p₁ p₂ p₃ : M} (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃)
    (havoid : p₁ ∉ Set.range (maximalGeodesic I M p₃ (hadamardDir hK p₃ p₂))) (sgn : ℝ)
    (hhess_bound : ∀ t : ℝ,
      let c := maximalGeodesic I M p₃ (hadamardDir hK p₃ p₂)
      0 ≤ sgn * (hessian I (dist p₁) (c t) (curveVelocity I c t) (curveVelocity I c t) -
        κ * (Real.cosh (κ * dist p₁ (c t)) / Real.sinh (κ * dist p₁ (c t))) *
          (1 - ⟪curveVelocity I c t, mgradient I (dist p₁) (c t)⟫_ℝ ^ 2))) :
    0 ≤ sgn * (Real.cosh (κ * dist p₁ p₂) -
      (Real.cosh (κ * dist p₂ p₃) * Real.cosh (κ * dist p₁ p₃) -
        Real.sinh (κ * dist p₂ p₃) * Real.sinh (κ * dist p₁ p₃) *
          Real.cos (hadamardAngle hK p₃ p₁ p₂))) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set u := hadamardDir hK p₃ p₂; set c := maximalGeodesic I M p₃ u
  set l₁ := dist p₂ p₃; set l₂ := dist p₁ p₃; set α := hadamardAngle hK p₃ p₁ p₂
  let g : ℝ → ℝ := fun t ↦ Real.cosh (κ * dist p₁ (c t))
  let h : ℝ → ℝ := fun t ↦
    Real.cosh (κ * l₂) * Real.cosh (κ * t) - Real.sinh (κ * l₂) * Real.sinh (κ * t) * Real.cos α
  have hc0 : c 0 = p₃ := maximalGeodesic_zero p₃ u
  have hcl₁ : c l₁ = p₂ := by
    dsimp only [c, l₁]; rw [dist_comm]; exact maximalGeodesic_hadamardDir_dist hK p₃ p₂
  have hne : ∀ t : ℝ, c t ≠ p₁ := fun t hEq ↦ havoid ⟨t, hEq⟩
  have hdist_sm : ∀ t : ℝ, ContMDiffAt I 𝓘(ℝ) ∞ (dist p₁) (c t) := fun t ↦
    contMDiffAt_dist_hadamard hK (hne t)
  have hf_sm : ∀ t : ℝ, ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ Real.cosh (κ * dist p₁ x)) (c t) := fun t ↦
    ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt).comp
      (c t) (hdist_sm t)
  have hg_sm : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp fun t ↦
    (hf_sm t).comp t (isGeodesicCurve_maximalGeodesic p₃ u).contMDiff_infty.contMDiffAt
  have hd_ch : ∀ r : ℝ, HasDerivAt (fun s ↦ Real.cosh (κ * s)) (κ * Real.sinh (κ * r)) r := fun r ↦
    (((Real.hasDerivAt_cosh (κ * r)).comp r ((hasDerivAt_id r).const_mul κ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd_sh : ∀ r : ℝ, HasDerivAt (fun s ↦ Real.sinh (κ * s)) (κ * Real.cosh (κ * r)) r := fun r ↦
    (((Real.hasDerivAt_sinh (κ * r)).comp r ((hasDerivAt_id r).const_mul κ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hg_d1 : ∀ t : ℝ, deriv g t =
      κ * Real.sinh (κ * dist p₁ (c t)) * ⟪mgradient I (dist p₁) (c t), curveVelocity I c t⟫_ℝ :=
    fun t ↦ by
      have hd := ((Real.hasDerivAt_cosh (κ * dist p₁ (c t))).comp t
        ((hasDerivAt_comp_geodesic ((hdist_sm t).mdifferentiableAt (by simp))).const_mul κ)).deriv
      change deriv ((fun r ↦ Real.cosh (κ * r)) ∘ (dist p₁ ∘ c)) t = _
      ring_nf at hd ⊢; exact hd
  have hg_d2 : ∀ t : ℝ, deriv (deriv g) t =
      κ ^ 2 * Real.cosh (κ * dist p₁ (c t)) *
        ⟪curveVelocity I c t, mgradient I (dist p₁) (c t)⟫_ℝ ^ 2 +
      κ * Real.sinh (κ * dist p₁ (c t)) *
        hessian I (dist p₁) (c t) (curveVelocity I c t) (curveVelocity I c t) := fun t ↦ by
    have hcomp := hessian_comp (I := I) (h := fun r : ℝ ↦ Real.cosh (κ * r)) (f := dist p₁)
      (x := c t) ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).of_le
        (by exact le_top)).contDiffAt ((hdist_sm t).of_le (by simp))
      (curveVelocity I c t) (curveVelocity I c t)
    have hsec : deriv (deriv g) t = hessian I (fun x ↦ Real.cosh (κ * dist p₁ x)) (c t)
        (curveVelocity I c t) (curveVelocity I c t) :=
      deriv_deriv_comp_maximalGeodesic_eq_hessian ((hf_sm t).of_le (by simp))
    rw [hsec]; change hessian I ((fun r : ℝ ↦ Real.cosh (κ * r)) ∘ dist p₁) (c t) _ _ = _
    rw [hcomp, show deriv (fun s ↦ Real.cosh (κ * s)) = fun r ↦ κ * Real.sinh (κ * r) from
        funext fun r ↦ (hd_ch r).deriv,
      (((hd_sh (dist p₁ (c t))).const_mul κ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv, ← inner_mgradient, real_inner_comm]; ring
  have hh_sm : ContDiff ℝ ∞ h :=
    (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).sub
      ((contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))).mul
        contDiff_const)
  have hh_d1 : ∀ t : ℝ, deriv h t =
      κ * Real.cosh (κ * l₂) * Real.sinh (κ * t) -
        κ * Real.sinh (κ * l₂) * Real.cosh (κ * t) * Real.cos α := fun t ↦
    ((((hd_ch t).const_mul (Real.cosh (κ * l₂))).sub
      (((hd_sh t).const_mul (Real.sinh (κ * l₂))).mul_const (Real.cos α))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv.trans (by ring)
  have hh_d2 : ∀ t : ℝ, deriv (deriv h) t = κ ^ 2 * h t := fun t ↦ by
    rw [show deriv h = fun r ↦ κ * Real.cosh (κ * l₂) * Real.sinh (κ * r) -
      κ * Real.sinh (κ * l₂) * Real.cosh (κ * r) * Real.cos α from funext hh_d1]
    exact ((((hd_sh t).const_mul (κ * Real.cosh (κ * l₂))).sub
      (((hd_ch t).const_mul (κ * Real.sinh (κ * l₂))).mul_const (Real.cos α))
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv.trans
      (by dsimp only [h]; ring)
  have hinner0 : ⟪mgradient I (dist p₁) (c 0), curveVelocity I c 0⟫_ℝ = -Real.cos α := by
    rw [curveVelocity_maximalGeodesic_zero]
    have h : ∀ (q : M) (hq : p₃ = q),
        ⟪mgradient I (dist p₁) q, tangentSpaceCast I p₃ q u⟫_ℝ =
          ⟪mgradient I (dist p₁) p₃, u⟫_ℝ :=
      fun _ hq ↦ by subst hq; rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u)]
    rw [h _ hc0.symm, mgradient_dist_eq_neg_hadamardDir hK h13.symm, inner_neg_left,
      cos_hadamardAngle hK h13 h23]
  let w : ℝ → ℝ := fun t ↦ sgn * (g t - h t)
  have hw_d1 : ∀ t : ℝ, deriv w t = sgn * (deriv g t - deriv h t) := fun t ↦
    ((((hg_sm.differentiable (by simp) t).hasDerivAt.sub
      (hh_sm.differentiable (by simp) t).hasDerivAt).const_mul sgn).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
  have hw_nn : 0 ≤ w l₁ := by
    refine nonneg_of_ode_ge_sq_mul ((contDiff_const.mul (hg_sm.sub hh_sm)).of_le (by simp))
      hκ dist_nonneg (by simp [w, g, h, hc0, l₂])
      (by rw [hw_d1 0, hg_d1 0, hh_d1 0, hinner0, hc0]; simp [l₂]) fun s _ ↦ ?_
    rw [show deriv w = fun r ↦ sgn * (deriv g r - deriv h r) from funext hw_d1]
    have hd2 : deriv (fun r ↦ sgn * (deriv g r - deriv h r)) s =
        sgn * (deriv (deriv g) s - deriv (deriv h) s) :=
      (((((hg_sm.of_le (by simp)).differentiable_deriv_two s).hasDerivAt.sub
        ((hh_sm.of_le (by simp)).differentiable_deriv_two s).hasDerivAt).const_mul
          sgn).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
    rw [hd2, hg_d2 s, hh_d2 s]
    have hsh_pos : 0 < Real.sinh (κ * dist p₁ (c s)) :=
      Real.sinh_pos_iff.mpr (mul_pos hκ (dist_pos.mpr (hne s).symm))
    have hmul := mul_nonneg (mul_pos hκ hsh_pos).le (hhess_bound s)
    rw [show κ * Real.sinh (κ * dist p₁ (c s)) *
        (sgn * (hessian I (dist p₁) (c s) (curveVelocity I c s) (curveVelocity I c s) -
          κ * (Real.cosh (κ * dist p₁ (c s)) / Real.sinh (κ * dist p₁ (c s))) *
            (1 - ⟪curveVelocity I c s, mgradient I (dist p₁) (c s)⟫_ℝ ^ 2))) =
        sgn * (κ ^ 2 * Real.cosh (κ * dist p₁ (c s)) *
            ⟪curveVelocity I c s, mgradient I (dist p₁) (c s)⟫_ℝ ^ 2 +
          κ * Real.sinh (κ * dist p₁ (c s)) *
            hessian I (dist p₁) (c s) (curveVelocity I c s) (curveVelocity I c s) -
          κ ^ 2 * Real.cosh (κ * dist p₁ (c s))) by field_simp [hsh_pos.ne']; ring] at hmul
    dsimp only [w, g]; linarith
  dsimp only [w, g, h] at hw_nn; rw [hcl₁] at hw_nn
  simpa only [l₁, l₂, α, mul_comm (Real.cosh (κ * dist p₂ p₃)),
    mul_comm (Real.sinh (κ * dist p₂ p₃))] using hw_nn

/-- **Hyperbolic Law of Cosines (upper curvature bound `K ≤ -κ₁²`).** -/
theorem cosh_mul_dist_ge_of_hasSectionalCurvatureLe {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I M (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁) (p₁ p₂ p₃ : M) :
    let hK := hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁
    Real.cosh (κ₁ * dist p₁ p₂) ≥
      Real.cosh (κ₁ * dist p₂ p₃) * Real.cosh (κ₁ * dist p₁ p₃) -
        Real.sinh (κ₁ * dist p₂ p₃) * Real.sinh (κ₁ * dist p₁ p₃) *
          Real.cos (hadamardAngle hK p₃ p₁ p₂) := by
  intro hK
  rcases eq_or_ne p₂ p₃ with rfl | h23; · simp
  rcases eq_or_ne p₁ p₃ with rfl | h13; · simp [dist_comm]
  by_cases hmem : p₁ ∈ Set.range (maximalGeodesic I M p₃ (hadamardDir hK p₃ p₂))
  · exact (cosh_mul_dist_eq_of_mem_range_geodesic hK κ₁ h23 h13 hmem).ge
  · have h := cosh_mul_dist_ode_comparison hK hκ₁ h23 h13 hmem 1 fun t ↦ by
      have hhe := hessian_dist_ge_coth_of_hasSectionalCurvatureLe hK₁ hκ₁ (fun hEq ↦ hmem ⟨t, hEq⟩)
        (curveVelocity I (maximalGeodesic I M p₃ (hadamardDir hK p₃ p₂)) t)
      rw [norm_curveVelocity_maximalGeodesic, norm_hadamardDir hK h23.symm, one_pow] at hhe
      linarith
    linarith

/-- **Hyperbolic Law of Cosines (lower curvature bound `K ≥ -κ₂²`).** -/
theorem cosh_mul_dist_le_of_hasSectionalCurvatureGe (hK : HasNonposSectionalCurvature I M)
    {κ₂ : ℝ} (hK₂ : HasSectionalCurvatureGe I M (-(κ₂ ^ 2))) (hκ₂ : 0 < κ₂) (p₁ p₂ p₃ : M) :
    Real.cosh (κ₂ * dist p₁ p₂) ≤
      Real.cosh (κ₂ * dist p₂ p₃) * Real.cosh (κ₂ * dist p₁ p₃) -
        Real.sinh (κ₂ * dist p₂ p₃) * Real.sinh (κ₂ * dist p₁ p₃) *
          Real.cos (hadamardAngle hK p₃ p₁ p₂) := by
  rcases eq_or_ne p₂ p₃ with rfl | h23; · simp
  rcases eq_or_ne p₁ p₃ with rfl | h13; · simp [dist_comm]
  by_cases hmem : p₁ ∈ Set.range (maximalGeodesic I M p₃ (hadamardDir hK p₃ p₂))
  · exact (cosh_mul_dist_eq_of_mem_range_geodesic hK κ₂ h23 h13 hmem).le
  · have h := cosh_mul_dist_ode_comparison hK hκ₂ h23 h13 hmem (-1) fun t ↦ by
      have hhe := hessian_dist_le_coth_of_hasSectionalCurvatureGe hK hK₂ hκ₂
        (fun hEq ↦ hmem ⟨t, hEq⟩)
        (curveVelocity I (maximalGeodesic I M p₃ (hadamardDir hK p₃ p₂)) t)
      rw [norm_curveVelocity_maximalGeodesic, norm_hadamardDir hK h23.symm, one_pow] at hhe
      linarith
    linarith

/-- **Exact Hyperbolic Law of Cosines in constant negative curvature `-κ ^ 2`.** -/
theorem cosh_mul_dist_eq_of_hasConstantSectionalCurvature {κ : ℝ}
    (hconst : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-(κ ^ 2))) (hκ : 0 < κ) (p₁ p₂ p₃ : M) :
    let hK := hasSectionalCurvatureLe_neg_sq_imp_nonpos
      (hasSectionalCurvatureLe_of_hasConstantSectionalCurvature hconst)
    Real.cosh (κ * dist p₁ p₂) =
      Real.cosh (κ * dist p₂ p₃) * Real.cosh (κ * dist p₁ p₃) -
        Real.sinh (κ * dist p₂ p₃) * Real.sinh (κ * dist p₁ p₃) *
          Real.cos (hadamardAngle hK p₃ p₁ p₂) := by
  intro hK
  exact le_antisymm
    (cosh_mul_dist_le_of_hasSectionalCurvatureGe hK
      (hasSectionalCurvatureGe_of_hasConstantSectionalCurvature hconst) hκ p₁ p₂ p₃)
    (cosh_mul_dist_ge_of_hasSectionalCurvatureLe
      (hasSectionalCurvatureLe_of_hasConstantSectionalCurvature hconst) hκ p₁ p₂ p₃)

/-- **Right-triangle Hyperbolic Law of Sines (upper bound, `K ≤ -κ₁²`).** -/
theorem sin_hadamardAngle_le_sinh_div_sinh {κ₁ : ℝ}
    (hK₁ : HasSectionalCurvatureLe I M (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁)
    {p₁ p₂ p₃ : M} (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h31 : p₃ ≠ p₁)
    (hright : hadamardAngle (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) p₃ p₁ p₂ =
      Real.pi / 2) :
    Real.sin (hadamardAngle (hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁) p₁ p₂ p₃) ≤
      Real.sinh (κ₁ * dist p₂ p₃) / Real.sinh (κ₁ * dist p₁ p₂) := by
  set hK := hasSectionalCurvatureLe_neg_sq_imp_nonpos hK₁
  set C₁ := Real.cosh (κ₁ * dist p₂ p₃); set C₂ := Real.cosh (κ₁ * dist p₁ p₃)
  set C₃ := Real.cosh (κ₁ * dist p₁ p₂); set S₁ := Real.sinh (κ₁ * dist p₂ p₃)
  set S₂ := Real.sinh (κ₁ * dist p₁ p₃); set S₃ := Real.sinh (κ₁ * dist p₁ p₂)
  set α₁ := hadamardAngle hK p₁ p₂ p₃
  have hS₂ : 0 < S₂ := Real.sinh_pos_iff.mpr (mul_pos hκ₁ (dist_pos.mpr h31.symm))
  have hS₃ : 0 < S₃ := Real.sinh_pos_iff.mpr (mul_pos hκ₁ (dist_pos.mpr h12))
  have hC₁_sq : C₁ ^ 2 - S₁ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hC₂_sq : C₂ ^ 2 - S₂ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hC₃_sq : C₃ ^ 2 - S₃ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hC₃_ge : C₁ * C₂ ≤ C₃ := by
    have h := cosh_mul_dist_ge_of_hasSectionalCurvatureLe hK₁ hκ₁ p₁ p₂ p₃
    dsimp only at h; rwa [hright, Real.cos_pi_div_two, mul_zero, sub_zero] at h
  have hS23_cos : C₂ * C₃ - C₁ ≤ S₂ * S₃ * Real.cos α₁ := by
    have h := cosh_mul_dist_ge_of_hasSectionalCurvatureLe hK₁ hκ₁ p₂ p₃ p₁
    dsimp only at h; rw [dist_comm p₃ p₁, dist_comm p₂ p₁] at h; linarith
  have hnum_nn : 0 ≤ C₂ * C₃ - C₁ := by
    have hC₁_pos : 0 < C₁ := Real.cosh_pos _; have hC₂_pos : 0 < C₂ := Real.cosh_pos _
    nlinarith [mul_le_mul_of_nonneg_left hC₃_ge hC₂_pos.le]
  have hcos_sq : S₂ ^ 2 * (S₃ ^ 2 - S₁ ^ 2) ≤ (S₂ * S₃ * Real.cos α₁) ^ 2 := by
    have : (C₂ * C₃ - C₁) ^ 2 - S₂ ^ 2 * (S₃ ^ 2 - S₁ ^ 2) = (C₃ - C₁ * C₂) ^ 2 := by
      rw [show S₂ ^ 2 = C₂ ^ 2 - 1 by linarith, show S₃ ^ 2 - S₁ ^ 2 = C₃ ^ 2 - C₁ ^ 2 by linarith]
      ring
    nlinarith [sq_nonneg (C₃ - C₁ * C₂)]
  rw [mul_pow, mul_pow, show Real.cos α₁ ^ 2 = 1 - Real.sin α₁ ^ 2 by
    linarith [Real.sin_sq_add_cos_sq α₁]] at hcos_sq
  have hsin_sq := le_of_mul_le_mul_left (show S₂ ^ 2 * (S₃ ^ 2 * Real.sin α₁ ^ 2) ≤ S₂ ^ 2 * S₁ ^ 2
    by linarith) (sq_pos_of_pos hS₂)
  rw [le_div_iff₀ hS₃]
  nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (hadamardAngle_nonneg hK p₁ p₂ p₃)
    (hadamardAngle_le_pi hK p₁ p₂ p₃), Real.sinh_pos_iff.mpr (mul_pos hκ₁ (dist_pos.mpr h23)),
    show (S₃ * Real.sin α₁) ^ 2 = S₃ ^ 2 * Real.sin α₁ ^ 2 by ring]

/-- **Right-triangle Hyperbolic Law of Sines (lower bound, `K ≥ -κ₂²`).** -/
theorem sinh_div_sinh_le_sin_hadamardAngle (hK : HasNonposSectionalCurvature I M)
    {κ₂ : ℝ} (hK₂ : HasSectionalCurvatureGe I M (-(κ₂ ^ 2))) (hκ₂ : 0 < κ₂)
    {p₁ p₂ p₃ : M} (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h31 : p₃ ≠ p₁)
    (hright : hadamardAngle hK p₃ p₁ p₂ = Real.pi / 2) :
    Real.sinh (κ₂ * dist p₂ p₃) / Real.sinh (κ₂ * dist p₁ p₂) ≤
      Real.sin (hadamardAngle hK p₁ p₂ p₃) := by
  set l₁ := dist p₂ p₃; set l₂ := dist p₁ p₃; set l₃ := dist p₁ p₂
  set α₁ := hadamardAngle hK p₁ p₂ p₃
  have hl₁ : 0 < l₁ := dist_pos.mpr h23; have hl₃ : 0 < l₃ := dist_pos.mpr h12
  have hcos_nn : 0 ≤ Real.cos α₁ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hadamardAngle_nonneg hK p₁ p₂ p₃, Real.pi_pos],
      by linarith [hadamardAngle_sum_le_pi hK h12 h23 h31, hadamardAngle_nonneg hK p₂ p₃ p₁]⟩
  set u := hadamardDir hK p₁ p₃; have hu : ‖u‖ = 1 := norm_hadamardDir hK h31.symm
  have hcl₂ : maximalGeodesic I M p₁ u l₂ = p₃ := maximalGeodesic_hadamardDir_dist hK p₁ p₃
  have horth_l₂ : ⟪hadamardLog hK (maximalGeodesic I M p₁ u l₂) p₂,
      curveVelocity I (maximalGeodesic I M p₁ u) l₂⟫_ℝ = 0 := by
    have hinner_r : ⟪hadamardLog hK p₃ p₂, hadamardDir hK p₃ p₁⟫_ℝ = 0 := by
      have h1 : ⟪hadamardLog hK p₃ p₁, hadamardLog hK p₃ p₂⟫_ℝ = 0 := by
        rw [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
        rwa [hadamardAngle_def] at hright
      rw [← dist_smul_hadamardDir hK p₃ p₁, real_inner_smul_left] at h1
      rw [real_inner_comm]; exact (mul_eq_zero.mp h1).resolve_left (dist_ne_zero.mpr h31)
    have haux : ∀ (q : M) (hq : p₃ = q) (w : TangentSpace I q),
        hadamardDir hK p₃ p₁ = tangentSpaceCast I q p₃ (-w) →
        ⟪hadamardLog hK q p₂, w⟫_ℝ = 0 := fun _ hq w h ↦ by
      subst hq; rw [eq_of_heq (TauCeti.heq_tangentSpaceCast rfl (-w))] at h
      rwa [h, inner_neg_right, neg_eq_zero] at hinner_r
    exact haux _ hcl₂.symm _ (hadamardDir_neg_eq hK p₁ p₃)
  have hmin_c : ∀ t : ℝ, l₁ ≤ dist p₂ (maximalGeodesic I M p₁ u t) := fun t ↦ by
    have h := dist_geodesicFootProj_le hK p₂ p₁ hu t
    rwa [geodesicFootProj_def,
      ← (geodesicFootParam_eq_iff_inner_hadamardLog_eq_zero hK p₂ p₁ hu l₂).mpr horth_l₂,
      hcl₂] at h
  set A := Real.cosh (κ₂ * l₃); set B := Real.sinh (κ₂ * l₃) * Real.cos α₁
  have hA : 0 < A := Real.cosh_pos _
  have hB : 0 ≤ B := mul_nonneg (Real.sinh_pos_iff.mpr (mul_pos hκ₂ hl₃)).le hcos_nn
  set D := Real.sqrt (1 + Real.sinh (κ₂ * l₃) ^ 2 * Real.sin α₁ ^ 2)
  have hD_sq : D ^ 2 = A ^ 2 - B ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [A, B]
    nlinarith [Real.cosh_sq_sub_sinh_sq (κ₂ * l₃), Real.sin_sq_add_cos_sq α₁]
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  set r := (A + B) / D
  have hr_ge : 1 ≤ r := (one_le_div hD_pos).mpr (by nlinarith [hD_sq])
  have hr_inv : r⁻¹ = (A - B) / D := by
    dsimp only [r]; rw [inv_div]; field_simp [hD_pos.ne', (show A + B ≠ 0 by linarith)]; linarith
  set tstar := Real.log r / κ₂
  have ht_nn : 0 ≤ tstar := div_nonneg (Real.log_nonneg hr_ge) hκ₂.le
  have ht_eq : A * Real.cosh (κ₂ * tstar) - B * Real.sinh (κ₂ * tstar) = D := by
    dsimp only [tstar]
    rw [mul_div_cancel₀ _ hκ₂.ne', Real.cosh_eq, Real.sinh_eq, Real.exp_neg,
      Real.exp_log (zero_lt_one.trans_le hr_ge), hr_inv]
    dsimp only [r]; field_simp [hD_pos.ne']; linarith [hD_sq]
  have hcosh_le : Real.cosh (κ₂ * l₁) ≤ D := by
    rw [← ht_eq]
    have hmono : Real.cosh (κ₂ * l₁) ≤
        Real.cosh (κ₂ * dist p₂ (maximalGeodesic I M p₁ u tstar)) := by
      rw [Real.cosh_le_cosh, abs_of_pos (mul_pos hκ₂ hl₁),
        abs_of_nonneg (mul_nonneg hκ₂.le dist_nonneg)]
      exact mul_le_mul_of_nonneg_left (hmin_c tstar) hκ₂.le
    rcases ht_nn.eq_or_lt with h0 | ht_pos
    · rw [← h0, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero,
        Real.cosh_le_cosh, abs_of_pos (mul_pos hκ₂ hl₁), abs_of_pos (mul_pos hκ₂ hl₃)]
      have h0' := hmin_c 0; rw [maximalGeodesic_zero, dist_comm p₂ p₁] at h0'
      exact mul_le_mul_of_nonneg_left h0' hκ₂.le
    · have hcos2 := cosh_mul_dist_le_of_hasSectionalCurvatureGe hK hK₂ hκ₂ p₂
        (maximalGeodesic I M p₁ u tstar) p₁
      have hdc : dist (maximalGeodesic I M p₁ u tstar) p₁ = tstar := by
        rw [dist_comm, ← riemannianExp_smul, dist_riemannianExp_eq_norm hK, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht_pos, hu, mul_one]
      have hct_ne : maximalGeodesic I M p₁ u tstar ≠ p₁ := fun hEq ↦ by
        rw [hEq, dist_self] at hdc; linarith
      have hang_eq : hadamardAngle hK p₁ p₂ (maximalGeodesic I M p₁ u tstar) = α₁ := by
        rw [hadamardAngle_eq_angle_hadamardDir hK h12.symm hct_ne,
          hadamardDir_maximalGeodesic hK hu ht_pos,
          ← hadamardAngle_eq_angle_hadamardDir hK h12.symm h31]
      rw [hdc, dist_comm p₂ p₁, hang_eq] at hcos2; exact hmono.trans (by linarith)
  have hS₃_pos : 0 < Real.sinh (κ₂ * l₃) := Real.sinh_pos_iff.mpr (mul_pos hκ₂ hl₃)
  have hsq := pow_le_pow_left₀ (Real.cosh_pos _).le hcosh_le 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hsh_sq : Real.sinh (κ₂ * l₁) ^ 2 ≤ (Real.sinh (κ₂ * l₃) * Real.sin α₁) ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (κ₂ * l₁),
      show (Real.sinh (κ₂ * l₃) * Real.sin α₁) ^ 2 = Real.sinh (κ₂ * l₃) ^ 2 * Real.sin α₁ ^ 2 by
        ring]
  rw [div_le_iff₀ hS₃_pos]
  nlinarith [Real.sinh_pos_iff.mpr (mul_pos hκ₂ hl₁),
    mul_nonneg hS₃_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (hadamardAngle_nonneg hK p₁ p₂ p₃)
      (hadamardAngle_le_pi hK p₁ p₂ p₃))]

end HyperbolicTrigonometry

/-! ### 2. Hyperbolic and Euclidean Comparison Witnesses -/

section Witnesses

/-- **Positive witness on `ℍ²`:** `K = -1`, `CAT(0)`, exact hyperbolic Law of Cosines and Law of
Sines equalities, and strict angle defect `< π` on the unit right triangle at `(0, 1)`. -/
theorem hyperbolicPlane_comparison_witness :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let J := 𝓘(ℝ, WithLp 2 (E₁ × ℝ))
    let _ : MetricSpace (UpperHalfSpace E₁) :=
      MetricSpace.ofRiemannianMetric J (UpperHalfSpace E₁)
    let _ : CompleteSpace (UpperHalfSpace E₁) :=
      UpperHalfSpace.completeSpace_of_riemannianMetric
    let hK : HasNonposSectionalCurvature J (UpperHalfSpace E₁) :=
      hasNonposSectionalCurvature_upperHalfSpace
    let p₃ : UpperHalfSpace E₁ := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
    let v₀ : TangentSpace J p₃ := (tangentSpaceCastModel J p₃).symm (WithLp.toLp 2 (0, 1))
    let w₀ : TangentSpace J p₃ :=
      (tangentSpaceCastModel J p₃).symm (WithLp.toLp 2 (EuclideanSpace.single 0 1, 0))
    let p₁ := riemannianExp J (UpperHalfSpace E₁) p₃ v₀
    let p₂ := riemannianExp J (UpperHalfSpace E₁) p₃ w₀
    HasSectionalCurvatureLe J (UpperHalfSpace E₁) (-1) ∧
      HasSectionalCurvatureGe J (UpperHalfSpace E₁) (-1) ∧
      TauCeti.IsCATZeroSpace (UpperHalfSpace E₁) ∧
      Real.cosh (dist p₁ p₂) = Real.cosh 1 ^ 2 ∧
      Real.sin (hadamardAngle hK p₁ p₂ p₃) = Real.sinh 1 / Real.sinh (dist p₁ p₂) ∧
      hadamardAngle hK p₁ p₂ p₃ + hadamardAngle hK p₂ p₃ p₁ +
        hadamardAngle hK p₃ p₁ p₂ < Real.pi := by
  intro E₁ J instMS instCS hK p₃ v₀ w₀ p₁ p₂
  have hconst : (leviCivitaConnection J (UpperHalfSpace E₁)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) (-(1 ^ 2 : ℝ)) := by
    simpa only [one_pow] using UpperHalfSpace.hasConstantSectionalCurvature (E := E₁)
  have hle1' := hasSectionalCurvatureLe_of_hasConstantSectionalCurvature hconst
  have hge1' := hasSectionalCurvatureGe_of_hasConstantSectionalCurvature hconst
  have hp₃_h : UpperHalfSpace.height p₃ = 1 := UpperHalfSpace.height_mk _ _
  have hv₀ : ‖v₀‖ = 1 := by
    rw [UpperHalfSpace.norm_def, hp₃_h, div_one]
    change ‖WithLp.toLp 2 ((0 : E₁), (1 : ℝ))‖ = 1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp
  have hw₀ : ‖w₀‖ = 1 := by
    rw [UpperHalfSpace.norm_def, hp₃_h, div_one]
    change ‖WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), (0 : ℝ))‖ = 1
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]; simp
  have hd13 : dist p₁ p₃ = 1 := by rw [dist_comm, dist_riemannianExp_eq_norm hK, hv₀]
  have hd23 : dist p₂ p₃ = 1 := by rw [dist_comm, dist_riemannianExp_eq_norm hK, hw₀]
  have hright : hadamardAngle hK p₃ p₁ p₂ = Real.pi / 2 := by
    rw [hadamardAngle_def, hadamardLog_riemannianExp, hadamardLog_riemannianExp,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      UpperHalfSpace.inner_def, hp₃_h, one_pow, div_one]
    change ⟪WithLp.toLp 2 ((0 : E₁), (1 : ℝ)),
      WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), (0 : ℝ))⟫_ℝ = 0; simp
  have hcos_eq : Real.cosh (dist p₁ p₂) = Real.cosh 1 ^ 2 := by
    have h := cosh_mul_dist_eq_of_hasConstantSectionalCurvature hconst zero_lt_one p₁ p₂ p₃
    dsimp only at h
    rwa [one_mul, one_mul, one_mul, hd13, hd23, hright, Real.cos_pi_div_two, mul_zero, sub_zero,
      ← sq] at h
  have h31 : p₃ ≠ p₁ := fun h ↦ by rw [← h, dist_self] at hd13; exact zero_ne_one hd13
  have h23 : p₂ ≠ p₃ := fun h ↦ by rw [h, dist_self] at hd23; exact zero_ne_one hd23
  have hch1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    rw [h, dist_self, Real.cosh_zero] at hcos_eq; nlinarith [hch1]
  have hsin1 : Real.sin (hadamardAngle hK p₁ p₂ p₃) = Real.sinh 1 / Real.sinh (dist p₁ p₂) := by
    have hu := sin_hadamardAngle_le_sinh_div_sinh hle1' zero_lt_one h12 h23 h31 hright
    have hl := sinh_div_sinh_le_sin_hadamardAngle hK hge1' zero_lt_one h12 h23 h31 hright
    rw [one_mul, one_mul, hd23] at hu hl; exact le_antisymm hu hl
  have hsin2 : Real.sin (hadamardAngle hK p₂ p₃ p₁) = Real.sinh 1 / Real.sinh (dist p₁ p₂) := by
    have hr' : hadamardAngle hK p₃ p₂ p₁ = Real.pi / 2 := by rw [hadamardAngle_comm, hright]
    have hu := sin_hadamardAngle_le_sinh_div_sinh hle1' zero_lt_one h12.symm h31.symm h23.symm hr'
    have hl :=
      sinh_div_sinh_le_sin_hadamardAngle hK hge1' zero_lt_one h12.symm h31.symm h23.symm hr'
    rw [one_mul, one_mul, hd13, dist_comm p₂ p₁, hadamardAngle_comm hK p₂ p₁ p₃] at hu hl
    exact le_antisymm hu hl
  have hdefect : hadamardAngle hK p₁ p₂ p₃ + hadamardAngle hK p₂ p₃ p₁ +
      hadamardAngle hK p₃ p₁ p₂ < Real.pi := by
    have hsh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
    have hsh12 : 0 < Real.sinh (dist p₁ p₂) := Real.sinh_pos_iff.mpr (dist_pos.mpr h12)
    have hsh_sq : Real.sinh (dist p₁ p₂) ^ 2 = Real.sinh 1 ^ 2 * (Real.cosh 1 ^ 2 + 1) := by
      have h1 := Real.cosh_sq_sub_sinh_sq (dist p₁ p₂); rw [hcos_eq] at h1
      nlinarith [Real.cosh_sq_sub_sinh_sq 1]
    have hsin_lt : Real.sinh 1 / Real.sinh (dist p₁ p₂) < Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, div_lt_div_iff₀ hsh12 zero_lt_two]
      have hgt : 2 * Real.sinh 1 ^ 2 < Real.sinh (dist p₁ p₂) ^ 2 := by
        nlinarith [sq_pos_of_pos hsh1, show 1 < Real.cosh 1 ^ 2 by nlinarith]
      have hsq : (Real.sinh 1 * 2) ^ 2 < (Real.sqrt 2 * Real.sinh (dist p₁ p₂)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; linarith
      exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
    have lt_pi4 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / 2 → Real.sin θ < Real.sin (Real.pi / 4) →
        θ < Real.pi / 4 := fun θ h0 hle hlt ↦ by
      by_contra hge; push Not at hge
      have := Real.strictMonoOn_sin.monotoneOn
        (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
          Real.pi / 4 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
        ⟨by linarith [Real.pi_pos], hle⟩ hge
      linarith
    have hsum := hadamardAngle_sum_le_pi hK h12 h23 h31
    linarith [lt_pi4 _ (hadamardAngle_nonneg hK p₁ p₂ p₃)
      (by linarith [hadamardAngle_nonneg hK p₂ p₃ p₁]) (hsin1 ▸ hsin_lt),
      lt_pi4 _ (hadamardAngle_nonneg hK p₂ p₃ p₁)
      (by linarith [hadamardAngle_nonneg hK p₁ p₂ p₃]) (hsin2 ▸ hsin_lt)]
  exact ⟨by simpa only [one_pow] using hle1', by simpa only [one_pow] using hge1',
    isCATZeroSpace_of_hasNonposSectionalCurvature hK, hcos_eq, hsin1, hdefect⟩

/-- **Sharpness witness on `ℝ²`:** `ℝ²` satisfies `HasSectionalCurvatureGe _ _ (-1)`, so the lower
hyperbolic Law of Cosines `cosh(dist (3•e₀) (3•e₁)) ≤ cosh(3)²` holds, whereas the upper-curvature
hypothesis `HasSectionalCurvatureLe _ _ (-1)` fails and the inequality is strict (`cosh(3√2) <
cosh(3)²`). -/
theorem euclideanSpace_hyperbolicTrig_strict_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let I₂ := 𝓘(ℝ, E₂)
    let _ : SimplyConnectedSpace E₂ :=
      let _ : SimplyConnectedSpace (Set.univ : Set E₂) :=
        @SimplyConnectedSpace.ofContractible _ _
          ((convex_univ : Convex ℝ (Set.univ : Set E₂)).contractibleSpace ⟨0, trivial⟩)
      (Homeomorph.Set.univ E₂).symm.toHomotopyEquiv.simplyConnectedSpace
    let p₁ : E₂ := (3 : ℝ) • EuclideanSpace.single 0 1
    let p₂ : E₂ := (3 : ℝ) • EuclideanSpace.single 1 1
    HasSectionalCurvatureGe I₂ E₂ (-1) ∧
      ¬ HasSectionalCurvatureLe I₂ E₂ (-1) ∧
      Real.cosh (dist p₁ p₂) < Real.cosh (dist p₂ 0) * Real.cosh (dist p₁ 0) := by
  intro E₂ I₂ instSC p₁ p₂
  have he₀ : ‖(EuclideanSpace.single 0 1 : E₂)‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₁ : ‖(EuclideanSpace.single 1 1 : E₂)‖ = 1 := EuclideanSpace.orthonormal_single.1 1
  have he₀₁ : ⟪(EuclideanSpace.single 0 1 : E₂), EuclideanSpace.single 1 1⟫_ℝ = 0 :=
    EuclideanSpace.orthonormal_single.2 (by decide : (0 : Fin 2) ≠ 1)
  have hge1 : HasSectionalCurvatureGe I₂ E₂ (-1) :=
    (hasSectionalCurvatureGe_iff I₂ E₂ (-1)).mpr fun x u v _ ↦ by
      rw [sectionalCurvature_apply,
        curvatureTensor_leviCivitaConnection_model_space (F := E₂) x]; norm_num
  have hnot_le1 : ¬ HasSectionalCurvatureLe I₂ E₂ (-1) := fun hle ↦ by
    let u₀ : TangentSpace I₂ (0 : E₂) :=
      (NormedSpace.fromTangentSpace (0 : E₂)).symm (EuclideanSpace.single 0 1)
    let u₁ : TangentSpace I₂ (0 : E₂) :=
      (NormedSpace.fromTangentSpace (0 : E₂)).symm (EuclideanSpace.single 1 1)
    have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 1 := by
      rw [inner_tangentSpace_vectorSpace (F := E₂), ContinuousLinearEquiv.apply_symm_apply,
        real_inner_self_eq_norm_sq, he₀, one_pow]
    have hu₁_inner : ⟪u₁, u₁⟫_ℝ = 1 := by
      rw [inner_tangentSpace_vectorSpace (F := E₂), ContinuousLinearEquiv.apply_symm_apply,
        real_inner_self_eq_norm_sq, he₁, one_pow]
    have hu₀₁_inner : ⟪u₁, u₀⟫_ℝ = 0 := by
      rw [inner_tangentSpace_vectorSpace (F := E₂), ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply, real_inner_comm, he₀₁]
    have hli : LinearIndependent ℝ ![u₀, u₁] := by
      refine linearIndependent_fin2.mpr ⟨fun h0 ↦ ?_, fun a ha ↦ ?_⟩
      · change u₁ = 0 at h0; rw [h0, inner_zero_left] at hu₁_inner; exact zero_ne_one hu₁_inner
      · change a • u₁ = u₀ at ha
        have h1 := congrArg (fun w ↦ ⟪w, u₀⟫_ℝ) ha
        rw [real_inner_smul_left, hu₀₁_inner, mul_zero, hu₀_inner] at h1
        exact zero_ne_one h1
    have h := (hasSectionalCurvatureLe_iff I₂ E₂ (-1)).mp hle 0 u₀ u₁ hli
    rw [sectionalCurvature_apply,
      curvatureTensor_leviCivitaConnection_model_space (F := E₂) 0] at h
    norm_num at h
  have hd1 : dist p₁ 0 = 3 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one]
  have hd2 : dist p₂ 0 = 3 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num), he₁, mul_one]
  have hd12_lt5 : dist p₁ p₂ < 5 := by
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real,
      real_inner_smul_left, real_inner_smul_right, he₀₁, norm_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num), he₀, he₁]
    norm_num
  have hlt : Real.cosh (dist p₁ p₂) < Real.cosh 3 ^ 2 := by
    have hmono : Real.cosh (dist p₁ p₂) < Real.cosh 5 := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos (by positivity)]
      exact hd12_lt5
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have he6_gt : 2 * Real.exp 5 < Real.exp 6 := by
      rw [show (6 : ℝ) = 5 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 5]
    have hch : Real.cosh 5 < Real.cosh 3 ^ 2 := by
      have h2mul : Real.cosh 3 ^ 2 = (Real.cosh 6 + 1) / 2 := by
        have h6 := Real.cosh_two_mul 3
        rw [show (2 : ℝ) * 3 = 6 by norm_num] at h6; linarith [Real.cosh_sq_sub_sinh_sq 3]
      rw [h2mul, Real.cosh_eq 5, Real.cosh_eq 6]
      have h5inv : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have h6inv : 0 < Real.exp (-6) := Real.exp_pos (-6)
      linarith
    exact hmono.trans hch
  exact ⟨hge1, hnot_le1, by rwa [hd1, hd2, ← sq]⟩

end Witnesses

end Riemannian

end
