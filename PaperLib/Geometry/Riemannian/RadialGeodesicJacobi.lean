/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Compact
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
import TauCeti.Geometry.Manifold.Riemannian.Lichnerowicz.Equality
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Covering.Clopen

/-!
# Radial Geodesic ODEs, Jacobi Sine Growth, and Antipodal Focal Points for `Hess u = -u g`

Establishes the radial geodesic differential equations, gradient norm conservation, exact sine
growth of normal Jacobi fields along radial geodesics from a maximum, existence of a unique
antipodal focal point at distance `π`, and local affine rigidity of `C^2` isometric maps on
connected open sets.

## Main declarations

* `Riemannian.norm_sq_mgradient_add_sq_comp_geodesic`: conservation of
  `‖mgradient I u (γ t)‖ ^ 2 + u (γ t) ^ 2` along any geodesic `γ` when `Hess u = -u g`.
* `Riemannian.u_and_inner_mgradient_of_unit_geodesic`: exact trigonometric profile of `u` and
  its directional derivative along a unit-speed geodesic.
* `Riemannian.exists_globalMax_pos`,
  `Riemannian.u_and_mgradient_riemannianExp_smul_of_mgradient_eq_zero`: strict positivity of
  the global maximum on a closed connected manifold of dimension `≥ 2` and radial gradient formula
  `grad u(exp_{p₀}(t v)) = (-u(p₀) sin t) γ'(t)`.
* `Riemannian.norm_mfderiv_riemannianExp_eq_sin_mul`,
  `Riemannian.inner_mfderiv_riemannianExp_eq_sphere`: exact sine growth of normal Jacobi
  fields `‖d(exp_{p₀})_{t v}(t w)‖ = sin t * ‖w‖` (`t ∈ [0, π]`) and spherical pullback metric
  identity for `‖v‖ < π`.
* `Riemannian.exists_antipodal_focal_point_of_hessian_eq_neg_inner`: existence of a common
  antipodal focal point `q₀ = exp_{p₀}(π v)` for all unit vectors `v ∈ T_{p₀} M`.
* `Riemannian.eq_linearMap_add_of_fderiv_isometry_on_connected`: affine rigidity of `C^2`
  maps on connected open sets whose Fréchet derivative preserves inner products.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold
  RealInnerProductSpace TauCeti Topology

namespace Riemannian

/-! ### 1. Radial geodesic ODE and gradient identities for `Hess u = -u g` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem leviCivitaConnection_mgradient_eq_neg_smul
    {u : M → ℝ} (hhess : ∀ (x : M) (v w : TangentSpace I x),
      hessian I u x v w = -u x * inner ℝ v w)
    (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M (mgradient I u) x v = (-u x) • v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [← hessian_def, hhess x v w, real_inner_smul_left]

private theorem hasDerivAt_u_comp_geodesic
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    HasDerivAt (fun r ↦ u (γ r)) (inner ℝ (mgradient I u (γ t)) (curveVelocity I γ t)) t := by
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I 2 γ :=
    contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn
  have hd := hasDerivAt_comp_curve (hu.mdifferentiableAt (by simp))
    (hasMFDerivAt_curveVelocity ((hγ_sm.mdifferentiable (by simp)) t))
  rw [← inner_mgradient] at hd
  exact hd

private theorem alongCurve_mgradient_comp_geodesic
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ (fun r ↦ mgradient I u (γ r)) t =
      (-u (γ t)) • curveVelocity I γ t := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := by simpa only [one_add_one_eq_two] using ‹IsManifold I 2 M›
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I 2 γ :=
    contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn
  have hgrad_sm : ContMDiff I I.tangent 1 (T% (mgradient I u)) := by
    simpa only [one_add_one_eq_two] using contMDiff_mgradient (I := I) (n := 1) (hu.of_le (by simp))
  rw [alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I u)
      (hasMFDerivAt_curveVelocity ((hγ_sm.mdifferentiable (by simp)) t))
      (hgrad_sm.mdifferentiableAt (by simp)), leviCivitaConnection_mgradient_eq_neg_smul hhess]

private theorem hasDerivAt_inner_mgradient_curveVelocity
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    HasDerivAt (fun r ↦ inner ℝ (mgradient I u (γ r)) (curveVelocity I γ r))
      (-‖curveVelocity I γ t‖ ^ 2 * u (γ t)) t := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := by simpa only [one_add_one_eq_two] using ‹IsManifold I 2 M›
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I 2 γ :=
    contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn
  have hgrad_sm : ContMDiff I I.tangent 1 (T% (mgradient I u)) := by
    simpa only [one_add_one_eq_two] using contMDiff_mgradient (I := I) (n := 1) (hu.of_le (by simp))
  have hd := hm.hasDerivAt_inner_alongCurve ((hγ_sm.mdifferentiable (by simp)) t)
    (differentiableAt_sectionCoord γ (fun r ↦ mgradient I u (γ r))
      ((hgrad_sm.comp (hγ_sm.of_le (by simp))).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt _ _ (γ t)))
    (differentiableAt_sectionCoord_curveVelocity γ hγ_sm.contMDiffOn isOpen_univ (mem_univ _))
  have hacc : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 := by
    rw [← acceleration_def, ← accelerationWithin_univ]
    exact (isGeodesicCurveOn_univ.mpr hγ).accelerationWithin_eq_zero t (mem_univ t)
  rw [alongCurve_mgradient_comp_geodesic hu hhess hγ t, hacc, inner_zero_right,
    add_zero, real_inner_smul_left, real_inner_self_eq_norm_sq] at hd
  exact hd.congr_deriv (by ring)

/-- Conservation of `‖mgradient I u (γ t)‖ ^ 2 + u (γ t) ^ 2` along any geodesic `γ` when
`Hess u = -u g`. -/
theorem norm_sq_mgradient_add_sq_comp_geodesic
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    ‖mgradient I u (γ t)‖ ^ 2 + u (γ t) ^ 2 = ‖mgradient I u (γ 0)‖ ^ 2 + u (γ 0) ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := by simpa only [one_add_one_eq_two] using ‹IsManifold I 2 M›
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I 2 γ :=
    contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn
  have hgrad_sm : ContMDiff I I.tangent 1 (T% (mgradient I u)) := by
    simpa only [one_add_one_eq_two] using contMDiff_mgradient (I := I) (n := 1) (hu.of_le (by simp))
  have hcoord : ∀ r : ℝ, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun s ↦ mgradient I u (γ s)) (γ r)) r := fun r ↦
    differentiableAt_sectionCoord γ (fun s ↦ mgradient I u (γ s))
      ((hgrad_sm.comp (hγ_sm.of_le (by simp))).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt _ _ (γ r))
  refine convex_univ.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun r ↦ ‖mgradient I u (γ r)‖ ^ 2 + u (γ r) ^ 2) (fun r _ ↦ ?_) (fun r _ ↦ ?_)
    (mem_univ t) (mem_univ 0)
  · have h1 := hm.differentiableAt_inner ((hγ_sm.mdifferentiable (by simp)) r) (hcoord r) (hcoord r)
    simp only [real_inner_self_eq_norm_sq] at h1
    exact (h1.add
      ((hasDerivAt_u_comp_geodesic hu hγ r).differentiableAt.pow 2)).differentiableWithinAt
  · have h1 := hm.hasDerivAt_inner_alongCurve ((hγ_sm.mdifferentiable (by simp)) r)
      (hcoord r) (hcoord r)
    simp only [real_inner_self_eq_norm_sq] at h1
    rw [alongCurve_mgradient_comp_geodesic hu hhess hγ r, real_inner_smul_left,
      real_inner_smul_right,
      real_inner_comm (mgradient I u (γ r)) (curveVelocity I γ r)] at h1
    have h2 : HasDerivAt (fun r ↦ u (γ r) ^ 2)
        (2 * u (γ r) * ⟪mgradient I u (γ r), curveVelocity I γ r⟫) r :=
      ((hasDerivAt_u_comp_geodesic hu hγ r).pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat]; ring)
    have h0 : (-u (γ r) * ⟪mgradient I u (γ r), curveVelocity I γ r⟫ +
        -u (γ r) * ⟪mgradient I u (γ r), curveVelocity I γ r⟫) +
        2 * u (γ r) * ⟪mgradient I u (γ r), curveVelocity I γ r⟫ = 0 := by ring
    rw [fderivWithin_univ]
    change fderiv ℝ ((fun r ↦ ‖mgradient I u (γ r)‖ ^ 2) + fun r ↦ u (γ r) ^ 2) r = 0
    rw [((h1.add h2).congr_deriv h0).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_zero]

/-- Exact trigonometric profile of `u` and its directional derivative along a unit-speed
geodesic `γ` when `Hess u = -u g`. -/
theorem u_and_inner_mgradient_of_unit_geodesic
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1) (t : ℝ) :
    u (γ t) = u (γ 0) * Real.cos t +
      inner ℝ (mgradient I u (γ 0)) (curveVelocity I γ 0) * Real.sin t ∧
    inner ℝ (mgradient I u (γ t)) (curveVelocity I γ t) =
      -u (γ 0) * Real.sin t +
        inner ℝ (mgradient I u (γ 0)) (curveVelocity I γ 0) * Real.cos t := by
  set a₀ := u (γ 0); set b₀ := inner ℝ (mgradient I u (γ 0)) (curveVelocity I γ 0)
  set A : ℝ → ℝ := fun r ↦ u (γ r) - (a₀ * Real.cos r + b₀ * Real.sin r)
  set B : ℝ → ℝ := fun r ↦
    inner ℝ (mgradient I u (γ r)) (curveVelocity I γ r) - (-a₀ * Real.sin r + b₀ * Real.cos r)
  have hA : ∀ r : ℝ, HasDerivAt A (B r) r := fun r ↦
    ((hasDerivAt_u_comp_geodesic hu hγ r).sub (((Real.hasDerivAt_cos r).const_mul a₀).add
      ((Real.hasDerivAt_sin r).const_mul b₀))).congr_deriv (by dsimp only [B]; ring)
  have hB : ∀ r : ℝ, HasDerivAt B (-A r) r := fun r ↦ by
    have h1 := hasDerivAt_inner_mgradient_curveVelocity hu hhess hγ r
    rw [IsGeodesicCurve.norm_curveVelocity_eq hγ r 0, hspeed, one_pow, neg_one_mul] at h1
    exact (h1.sub (((Real.hasDerivAt_sin r).const_mul (-a₀)).add
      ((Real.hasDerivAt_cos r).const_mul b₀))).congr_deriv (by dsimp only [A]; ring)
  have hsum : A t ^ 2 + B t ^ 2 = 0 := by
    have hconst := convex_univ.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun s ↦ A s ^ 2 + B s ^ 2)
      (fun r _ ↦ (((hA r).differentiableAt.pow 2).add
        ((hB r).differentiableAt.pow 2)).differentiableWithinAt)
      (fun r _ ↦ by
        have hd0 : HasDerivAt (fun s ↦ A s ^ 2 + B s ^ 2) 0 r :=
          (((hA r).pow 2).add ((hB r).pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
        rw [fderivWithin_univ, hd0.hasFDerivAt.fderiv,
          ContinuousLinearMap.toSpanSingleton_zero]) (mem_univ t) (mem_univ 0)
    exact hconst.trans (by
      simp only [A, B, a₀, b₀, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero,
        zero_add, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (B t)])
    (sq_nonneg _))), sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg (A t)]) (sq_nonneg _)))⟩

/-- Time-reversal `r ↦ γ₀ (π - r)` of a complete geodesic `γ₀` is a geodesic curve starting at
`γ₀ π` with initial velocity `-curveVelocity I γ₀ π`. -/
theorem isGeodesicCurveOnFrom_comp_pi_sub
    {γ₀ : ℝ → M} (hγ₀ : IsGeodesicCurve I γ₀) :
    IsGeodesicCurveOnFrom I (fun r ↦ γ₀ (Real.pi - r)) univ
      (γ₀ Real.pi) (-curveVelocity I γ₀ Real.pi) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hγ₀_sm : ContMDiff 𝓘(ℝ, ℝ) I 2 γ₀ :=
    contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ₀).contMDiffOn
  have hvel : ∀ r : ℝ,
      curveVelocity I (fun x ↦ γ₀ (Real.pi - x)) r = (-1 : ℝ) • curveVelocity I γ₀ (Real.pi - r) :=
    fun r ↦ curveVelocity_comp (γ := γ₀) (φ := fun x : ℝ ↦ Real.pi - x) (c := -1) (t := r)
      (by simpa using (hasDerivAt_id r).const_sub Real.pi)
      ((hγ₀_sm.mdifferentiable (by simp)) (Real.pi - r))
  refine ⟨⟨uniqueDiffOn_univ, contMDiffOn_univ.mpr (hγ₀_sm.comp (contMDiff_iff_contDiff.mpr
    (by fun_prop : ContDiff ℝ 2 (fun r : ℝ ↦ Real.pi - r)))), fun r _ ↦ ?_⟩, mem_univ 0, ?_⟩
  · rw [accelerationWithin_univ, acceleration_def]
    have hcoord0 : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) γ₀ (curveVelocity I γ₀) (γ₀ (Real.pi - r))) (Real.pi - r) :=
      differentiableAt_sectionCoord_curveVelocity γ₀ hγ₀_sm.contMDiffOn isOpen_univ (mem_univ _)
    have hcomp_al := alongCurve_comp (leviCivitaConnection I M) γ₀ (curveVelocity I γ₀)
      (fun x : ℝ ↦ Real.pi - x) (t := r) (by fun_prop)
      (mdifferentiableAt_iff_differentiableAt.mp
        ((mdifferentiableAt_extChartAt (mem_chart_source H (γ₀ (Real.pi - r)))).comp (Real.pi - r)
          ((hγ₀_sm.mdifferentiable (by simp)) (Real.pi - r)))) hcoord0
    have hacc0 : alongCurve (leviCivitaConnection I M) γ₀ (curveVelocity I γ₀)
        (Real.pi - r) = 0 := by
      rw [← acceleration_def, ← accelerationWithin_univ]
      exact (isGeodesicCurveOn_univ.mpr hγ₀).accelerationWithin_eq_zero (Real.pi - r) (mem_univ _)
    rw [show deriv (fun x : ℝ ↦ Real.pi - x) r = -1 by simp, hacc0, smul_zero] at hcomp_al
    rw [funext hvel, alongCurve_const_smul (leviCivitaConnection I M) (fun x ↦ γ₀ (Real.pi - x))
      (fun x ↦ curveVelocity I γ₀ (Real.pi - x)) (-1) r]
    change (-1 : ℝ) • alongCurve (leviCivitaConnection I M) (γ₀ ∘ fun x ↦ Real.pi - x)
      (fun x ↦ curveVelocity I γ₀ (Real.pi - x)) r = 0
    rw [hcomp_al, smul_zero]
  · exact TotalSpace.ext (by simp)
      (heq_of_eq (by rw [curveVelocityWithin_univ, hvel 0, sub_zero, neg_one_smul]))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private theorem contMDiff_riemannianExp_univ (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
  rw [← contMDiffOn_univ, ← expDomain_eq_univ_of_compactSpace]; exact contMDiffOn_riemannianExp p

/-- Each radial ray `t ↦ riemannianExp I M p (t • v)` is a geodesic curve on a compact
boundaryless Riemannian manifold. -/
theorem isGeodesicCurve_riemannianExp_smul (p : M) (v : TangentSpace I p) :
    IsGeodesicCurve I (fun t : ℝ ↦ riemannianExp I M p (t • v)) := by
  rw [show (fun t : ℝ ↦ riemannianExp I M p (t • v)) = maximalGeodesic I M p v from
    funext fun t ↦ riemannianExp_smul p v t]
  exact isGeodesicCurveOn_univ.mp
    (isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) p v).isGeodesicCurveOn

/-- A nonconstant smooth solution `u` to `Hess u = -u g` on a closed connected Riemannian
manifold of dimension `≥ 2` attains a strictly positive global maximum `p₀` with
`mgradient I u p₀ = 0`. -/
theorem exists_globalMax_pos
    [ConnectedSpace M] (hdim : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hnc : ∃ x y : M, u x ≠ u y)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w) :
    ∃ p₀ : M, 0 < u p₀ ∧ mgradient I u p₀ = 0 := by
  have _ : Nonempty M := ‹ConnectedSpace M›.toNonempty
  obtain ⟨p₀, -, hmax⟩ := (isCompact_univ (X := M)).exists_isMaxOn Set.univ_nonempty
    hu.continuous.continuousOn
  have hgrad0 : mgradient I u p₀ = 0 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hmax0 : IsLocalMax (fun t : ℝ ↦ u (riemannianExp I M p₀ (t • v))) 0 :=
      Filter.Eventually.of_forall fun t ↦
        (hmax (mem_univ _)).trans_eq (by simp [riemannianExp_zero (I := I) (M := M) p₀])
    have hd := hasDerivAt_u_comp_geodesic hu (isGeodesicCurve_riemannianExp_smul p₀ v) 0
    rw [zero_smul, curveVelocity_riemannianExp_smul_zero] at hd
    rw [inner_zero_left]
    have hzero : ⟪mgradient I u (riemannianExp I M p₀ 0),
        (v : TangentSpace I (riemannianExp I M p₀ 0))⟫ = 0 := hmax0.hasDerivAt_eq_zero hd
    have htr : ∀ (q : M) (hq : q = p₀),
        ⟪mgradient I u q, (v : TangentSpace I q)⟫ = ⟪mgradient I u p₀, v⟫ := by rintro q rfl; rfl
    exact (htr _ (riemannianExp_zero (I := I) (M := M) p₀)).symm.trans hzero
  refine ⟨p₀, ?_, hgrad0⟩; by_contra! hle
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hΔ : ∀ x : M, laplaceBeltrami I u x = -(Module.finrank ℝ E : ℝ) * u x := fun x ↦ by
    rw [laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (hhess x)]; ring
  have hint0 : ∫ x, u x ∂riemannianVolume I M = 0 := by
    have hz := integral_laplaceBeltrami_eq_zero (hu.of_le (by simp))
      (HasCompactSupport.of_compactSpace u)
    simp_rw [hΔ, integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (by positivity))
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ neg_nonneg.mpr ((hmax (mem_univ x)).trans hle))
    (hu.continuous.neg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).1 (by rw [integral_neg, hint0, neg_zero])
  have hfun : (fun y : M ↦ -u y) = (0 : M → ℝ) :=
    Measure.eq_of_ae_eq hae hu.continuous.neg continuous_zero
  obtain ⟨x, y, hxy⟩ := hnc
  exact hxy ((neg_eq_zero.mp (congrFun hfun x)).trans (neg_eq_zero.mp (congrFun hfun y)).symm)

/-- Radial profile of `u` and `mgradient I u` along a unit-speed geodesic starting at a
critical point `p₀` (`mgradient I u p₀ = 0`). -/
theorem u_and_mgradient_riemannianExp_smul_of_mgradient_eq_zero
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {p₀ : M} (hgrad0 : mgradient I u p₀ = 0)
    {v : TangentSpace I p₀} (hv : ‖v‖ = 1) (t : ℝ) :
    u (riemannianExp I M p₀ (t • v)) = u p₀ * Real.cos t ∧
    mgradient I u (riemannianExp I M p₀ (t • v)) =
      (-u p₀ * Real.sin t) • curveVelocity I (fun r ↦ riemannianExp I M p₀ (r • v)) t := by
  set γ : ℝ → M := fun r ↦ riemannianExp I M p₀ (r • v)
  have hγ : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul p₀ v
  have hvel0 : curveVelocity I γ 0 = (v : TangentSpace I (γ 0)) :=
    curveVelocity_riemannianExp_smul_zero p₀ v
  have hγ0_eq : γ 0 = p₀ := by
    dsimp only [γ]; rw [zero_smul]; exact riemannianExp_zero (I := I) (M := M) p₀
  have h0_eq : ∀ (q : M) (hq : q = p₀),
      u q = u p₀ ∧ @norm (TangentSpace I q) _ (v : TangentSpace I q) = ‖v‖ ∧
      ⟪mgradient I u q, (v : TangentSpace I q)⟫ = ⟪mgradient I u p₀, v⟫ ∧
      @norm (TangentSpace I q) _ (mgradient I u q) = ‖mgradient I u p₀‖ := by
    rintro q rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hu0, hv0_norm, hinner0, hnorm0⟩ := h0_eq (γ 0) hγ0_eq
  have hspeed : ‖curveVelocity I γ 0‖ = 1 := by
    rw [hvel0]; exact hv0_norm.trans hv
  obtain ⟨hu_eq, hinner_eq⟩ := u_and_inner_mgradient_of_unit_geodesic hu hhess hγ hspeed t
  rw [hvel0, hu0, hinner0, hgrad0, inner_zero_left, zero_mul, add_zero] at hu_eq hinner_eq
  refine ⟨hu_eq, ?_⟩
  have hcons := norm_sq_mgradient_add_sq_comp_geodesic hu hhess hγ t
  rw [hu0, hnorm0, hgrad0, norm_zero, zero_pow two_ne_zero, zero_add, hu_eq] at hcons
  have hnorm_grad : ‖mgradient I u (γ t)‖ ^ 2 = (u p₀ * Real.sin t) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq t; linear_combination hcons - u p₀ ^ 2 * hsc
  have hdiff_sq :
      ‖mgradient I u (γ t) - (-u p₀ * Real.sin t) • curveVelocity I γ t‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_grad,
      hγ.norm_curveVelocity_eq t 0, hspeed, one_pow, real_inner_smul_right, hinner_eq]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-! ### 2. Radial Jacobi fields and the antipodal focal point -/

private theorem radial_jacobi_ode
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {p₀ : M} (hp₀ : 0 < u p₀) (hgrad0 : mgradient I u p₀ = 0)
    {v w : TangentSpace I p₀} (hv : ‖v‖ = 1) (hwv : inner ℝ w v = 0) (t : ℝ) :
    Real.sin t • alongCurve (leviCivitaConnection I M)
      (fun r ↦ riemannianExp I M p₀ (r • v))
      (fun r ↦ mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) (r • v) (r • w)) t =
    Real.cos t • mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) (t • v) (t • w) := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := by simpa only [one_add_one_eq_two] using ‹IsManifold I 2 M›
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let expM := riemannianExp I M p₀
  set F : ℝ → ℝ → M := fun q r ↦ expM (r • (v + q • w))
  have hF : ∀ q r : ℝ, F q r = expM (r • (v + q • w)) := fun _ _ ↦ rfl
  set γ : ℝ → M := fun r ↦ expM (r • v)
  set J : ∀ r : ℝ, TangentSpace I (γ r) :=
    fun r ↦ mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (r • v) (r • w)
  set η : ℝ → M := fun q ↦ F q t
  have hF_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) :=
    contMDiffOn_univ.mp fun z _ ↦ (contMDiffAt_radialVariation hF
      (by rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ _)).contMDiffWithinAt
  have hη_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ η :=
    hF_sm.comp (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := ∞) t))
  have hvel_η0 : curveVelocity I η 0 = J t := by
    simpa [variationField_apply, η, γ, J, expM] using variationField_radialVariation hF
      (by rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace,
        preimage_univ]; exact mem_univ t)
  have hgrad_sm : ContMDiff I I.tangent 1 (T% (mgradient I u)) := by
    simpa only [one_add_one_eq_two] using contMDiff_mgradient (I := I) (n := 1) (hu.of_le (by simp))
  have hlhs : alongCurve (leviCivitaConnection I M) η (fun q ↦ mgradient I u (η q)) 0 =
      (-u p₀ * Real.cos t) • J t := by
    rw [alongCurve_pullback (leviCivitaConnection I M) η (mgradient I u)
        (hasMFDerivAt_curveVelocity ((hη_sm.mdifferentiable (by simp)) 0))
        (hgrad_sm.mdifferentiableAt (by simp)),
      leviCivitaConnection_mgradient_eq_neg_smul hhess, hvel_η0, show η 0 = γ t by simp [η, F, γ],
      (u_and_mgradient_riemannianExp_smul_of_mgradient_eq_zero hu hhess hgrad0 hv t).1]
    ring_nf
  set rNorm : ℝ → ℝ := fun q ↦ Real.sqrt (1 + q ^ 2 * ‖w‖ ^ 2)
  have hr_pos : ∀ q : ℝ, 0 < rNorm q := fun q ↦ Real.sqrt_pos.mpr (by positivity)
  have hr_norm : ∀ q : ℝ, ‖v + q • w‖ = rNorm q := fun q ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, hv, one_pow, real_inner_smul_right,
      real_inner_comm w v, hwv, norm_smul, Real.norm_eq_abs]; congr 1; rw [mul_pow, sq_abs]; ring
  have hr_deriv : HasDerivAt rNorm 0 0 := by
    have h1 : HasDerivAt (fun q : ℝ ↦ 1 + q ^ 2 * ‖w‖ ^ 2) 0 0 := by
      convert (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (‖w‖ ^ 2)).const_add 1 using 1
      norm_num
    convert h1.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2 * ‖w‖ ^ 2) ≠ 0) using 1
    norm_num
  set α : ℝ → ℝ := fun q ↦ (-u p₀ * Real.sin (t * rNorm q)) / rNorm q
  have hα_deriv : HasDerivAt α 0 0 := by
    have htr : HasDerivAt (fun q ↦ t * rNorm q) 0 0 := by simpa using hr_deriv.const_mul t
    have hsin : HasDerivAt (fun q ↦ -u p₀ * Real.sin (t * rNorm q)) 0 0 := by
      convert ((Real.hasDerivAt_sin (t * rNorm 0)).comp (0 : ℝ) htr).const_mul (-u p₀) using 1
      · rfl
      · ring
    convert hsin.div hr_deriv (hr_pos 0).ne' using 1
    ring
  have hgrad_F : ∀ q : ℝ, mgradient I u (F q t) = α q • curveVelocity I (F q) t := fun q ↦ by
    set uq : TangentSpace I p₀ := (rNorm q)⁻¹ • (v + q • w)
    have huq : ‖uq‖ = 1 := by
      dsimp only [uq]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr_pos q),
        hr_norm q, inv_mul_cancel₀ (hr_pos q).ne']
    have hFq : F q = (fun s ↦ expM (s • uq)) ∘ (fun s ↦ s * rNorm q) := by
      funext s; dsimp only [F, Function.comp_apply, uq]
      rw [smul_smul, show s * rNorm q * (rNorm q)⁻¹ = s by field_simp [(hr_pos q).ne']]
    have hvel_Fq : curveVelocity I ((fun s ↦ expM (s • uq)) ∘ (fun s ↦ s * rNorm q)) t =
        rNorm q • curveVelocity I (fun s ↦ expM (s • uq)) (t * rNorm q) :=
      curveVelocity_comp (((hasDerivAt_id' t).mul_const (rNorm q)).congr_deriv (one_mul _))
        (((isGeodesicCurveOn_univ.mpr (isGeodesicCurve_riemannianExp_smul p₀ uq))
          |>.contMDiffOn.mdifferentiableOn (by norm_num) _ (mem_univ _)).mdifferentiableAt
          Filter.univ_mem)
    rw [hFq, hvel_Fq]
    dsimp only [expM, Function.comp_apply]
    have hstep := (u_and_mgradient_riemannianExp_smul_of_mgradient_eq_zero hu hhess hgrad0 huq
      (t * rNorm q)).2
    rw [hstep, ← mul_smul (α q) (rNorm q)]; congr 1
    dsimp only [α]; exact (div_mul_cancel₀ _ (hr_pos q).ne').symm
  have hcoord_vel : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) η (fun q ↦ curveVelocity I (F q) t) (η 0)) 0 :=
    (hF_sm.contMDiffAt.of_le (by simp)).differentiableAt_sectionCoord_curveVelocity_snd (f := F)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t))
  have hrhs : alongCurve (leviCivitaConnection I M) η (fun q ↦ mgradient I u (η q)) 0 =
      (-u p₀ * Real.sin t) • alongCurve (leviCivitaConnection I M) γ J t := by
    have hα0 : α 0 = -u p₀ * Real.sin t := by simp [α, rNorm]
    rw [alongCurve_congr (leviCivitaConnection I M) η _ (Eventually.of_forall hgrad_F),
      alongCurve_smul (leviCivitaConnection I M) η _ α hα_deriv.differentiableAt hcoord_vel,
      hα_deriv.deriv, zero_smul, zero_add, hα0]; congr 1
    have hcomm := alongCurve_curveVelocity_comm (leviCivitaConnection I M)
      ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
      (f := F) (u := 0) (v := t) (hF_sm.contMDiffAt.of_le (by simp))
    rw [radialVariation_zero hF] at hcomm
    simp only [← variationField_apply] at hcomm
    dsimp only [γ, J, expM]
    exact hcomm.symm.trans (alongCurve_congr (leviCivitaConnection I M)
      (fun r ↦ riemannianExp I M p₀ (r • v)) (fun r ↦ variationField I F r) (t := t)
      (Eventually.of_forall fun r ↦ variationField_radialVariation hF (by
        rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace,
          preimage_univ]; exact mem_univ r)))
  dsimp only [γ, J, expM] at hlhs hrhs ⊢
  have hres := hrhs.symm.trans hlhs
  rw [mul_smul (-u p₀), mul_smul (-u p₀)] at hres
  exact (inv_smul_smul₀ (neg_ne_zero.mpr hp₀.ne') _).symm.trans
    ((congrArg (fun z ↦ (-u p₀)⁻¹ • z) hres).trans
      (inv_smul_smul₀ (neg_ne_zero.mpr hp₀.ne') _))

/-- **Exact sine growth of normal Jacobi fields**: for a unit vector `v` and an orthogonal
vector `w` at a positive critical point `p₀` of a solution to `Hess u = -u g`, the normal Jacobi
field `J(t) = d(exp_{p₀})_{t v}(t w)` satisfies `‖J(t)‖ = sin t * ‖w‖` for all `t ∈ [0, π]`. -/
theorem norm_mfderiv_riemannianExp_eq_sin_mul
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {p₀ : M} (hp₀ : 0 < u p₀) (hgrad0 : mgradient I u p₀ = 0)
    {v w : TangentSpace I p₀} (hv : ‖v‖ = 1) (hwv : inner ℝ w v = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) Real.pi) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) (t • v) (t • w)‖ =
      Real.sin t * ‖w‖ := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := by simpa only [one_add_one_eq_two] using ‹IsManifold I 2 M›
  let expM := riemannianExp I M p₀
  set γ : ℝ → M := fun r ↦ expM (r • v)
  set J : ∀ r : ℝ, TangentSpace I (γ r) :=
    fun r ↦ mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (r • v) (r • w)
  have hJ_jac : IsJacobiFieldOn I γ J univ := by
    have h := isJacobiFieldOn_mfderiv_riemannianExp p₀ v w
    rwa [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace,
      preimage_univ] at h
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I 2 γ :=
    contMDiffOn_univ.mp (IsGeodesicCurveOn.contMDiffOn hJ_jac.isGeodesicCurveOn)
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hnorm_sq_diff : ∀ r : ℝ, HasDerivAt (fun s ↦ ‖J s‖ ^ 2)
      (2 * inner ℝ (alongCurve (leviCivitaConnection I M) γ J r) (J r)) r := fun r ↦ by
    have hcoord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ J (γ r)) r :=
      differentiableWithinAt_univ.mp (hJ_jac.differentiableWithinAt_sectionCoord (mem_univ r))
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm (J r), two_mul] using
      hm.hasDerivAt_inner_alongCurve ((hγ_sm.mdifferentiable (by simp)) r) hcoord hcoord
  have hconst_ioo : ∀ r ∈ Ioo (0 : ℝ) Real.pi, ∀ s ∈ Ioo (0 : ℝ) Real.pi,
      ‖J r‖ ^ 2 / Real.sin r ^ 2 = ‖J s‖ ^ 2 / Real.sin s ^ 2 := fun r hr s hs ↦
    (convex_Ioo (0 : ℝ) Real.pi).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun y ↦ ‖J y‖ ^ 2 / Real.sin y ^ 2)
      (fun x hx ↦ (((hnorm_sq_diff x).differentiableAt.div
        ((Real.hasDerivAt_sin x).differentiableAt.pow 2)
        (pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'))).differentiableWithinAt)
      (fun x hx ↦ by
        have hsin_ne : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
        have hsin_sq : HasDerivAt (fun y ↦ Real.sin y ^ 2) (2 * Real.sin x * Real.cos x) x := by
          convert ((Real.hasDerivAt_sin x).pow 2) using 1; simp only [Nat.cast_ofNat]; ring
        have hinner_ode := congrArg (fun z ↦ inner ℝ z (J x))
          (radial_jacobi_ode hu hhess hp₀ hgrad0 hv hwv x)
        simp only [real_inner_smul_left] at hinner_ode
        have hq0 : HasDerivAt (fun y ↦ ‖J y‖ ^ 2 / Real.sin y ^ 2) 0 x := by
          refine ((hnorm_sq_diff x).div hsin_sq (pow_ne_zero 2 hsin_ne)).congr_deriv ?_
          have htop : 2 * inner ℝ (alongCurve (leviCivitaConnection I M) γ J x) (J x) *
              Real.sin x ^ 2 - ‖J x‖ ^ 2 * (2 * Real.sin x * Real.cos x) = 0 := by
            calc _ = 2 * Real.sin x * (Real.sin x *
                  inner ℝ (alongCurve (leviCivitaConnection I M) γ J x) (J x) -
                  Real.cos x * inner ℝ (J x) (J x)) := by
                    rw [real_inner_self_eq_norm_sq]; ring
              _ = 0 := by dsimp only [J] at hinner_ode ⊢; rw [hinner_ode, sub_self, mul_zero]
          rw [htop, zero_div]
        rw [fderivWithin_of_isOpen isOpen_Ioo hx, hq0.hasFDerivAt.fderiv]; simp) hr hs
  have hlim : Tendsto (fun r : ℝ ↦ ‖J r‖ ^ 2 / Real.sin r ^ 2) (𝓝[>] 0) (𝓝 (‖w‖ ^ 2)) := by
    have hnorm_lim : Tendsto (fun r : ℝ ↦ ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (r • v) w‖)
        (𝓝[>] 0) (𝓝 ‖w‖) := by
      have h0 : ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM ((0 : ℝ) • v) w‖ = ‖w‖ := by
        rw [zero_smul]
        have h1 := mfderiv_riemannianExp_apply_zero (I := I) p₀ w
        have h2 : ∀ (q : M) (hq : q = p₀),
            @norm (TangentSpace I q) _ (w : TangentSpace I q) = ‖w‖ := by rintro q rfl; rfl
        exact (congrArg norm h1).trans (h2 _ (riemannianExp_zero p₀))
      rw [← h0]; exact (continuousAt_norm_angular_riemannianExp_zero p₀ v w).tendsto.mono_left
        nhdsWithin_le_nhds
    have hsin_lim : Tendsto (fun r : ℝ ↦ Real.sin r / r) (𝓝[>] 0) (𝓝 1) := by
      have hd' := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simp only [zero_add, Real.sin_zero, Real.cos_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
        at hd'
      exact hd'.mono_left (nhdsWithin_mono (0 : ℝ) fun _ (h : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt h)
    have hratio := (hnorm_lim.pow 2).div (hsin_lim.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
    rw [one_pow, div_one] at hratio
    refine hratio.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
    have hJr : ‖J r‖ = r * ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (r • v) w‖ := by
      have hmap := (mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (r • v)).map_smul r w
      change ‖(mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (r • v)) (r • w)‖ = _
      rw [show ‖(mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (r • v)) (r • w)‖ =
        ‖r • (mfderiv 𝓘(ℝ, TangentSpace I p₀) I expM (r • v)) w‖ from congrArg norm hmap,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    dsimp only [Pi.div_apply]; rw [hJr]; field_simp [hr.ne']
  have hsq_ioo : ∀ r ∈ Ioo (0 : ℝ) Real.pi, ‖J r‖ ^ 2 = (Real.sin r * ‖w‖) ^ 2 := by
    intro r hr
    have hev : (fun s : ℝ ↦ ‖J s‖ ^ 2 / Real.sin s ^ 2) =ᶠ[𝓝[>] 0]
        fun _ ↦ ‖J r‖ ^ 2 / Real.sin r ^ 2 :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun s hs ↦ hconst_ioo s hs r hr
    have hval := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
    exact ((div_eq_iff (pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2).ne')).mp
      hval.symm).trans (by ring)
  have hsq_icc : ‖J t‖ ^ 2 = (Real.sin t * ‖w‖) ^ 2 :=
    (isClosed_eq (continuous_iff_continuousAt.mpr fun r ↦ (hnorm_sq_diff r).continuousAt)
      (by fun_prop)).closure_subset_iff.mpr (fun r hr ↦ hsq_ioo r hr)
      (by rwa [closure_Ioo Real.pi_pos.ne])
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sin_nonneg_of_mem_Icc ht) (norm_nonneg w))).mp hsq_icc

/-- **Spherical pullback metric of `riemannianExp I M p₀`**: for `‖v‖ < π` at a positive
critical point `p₀` of a solution to `Hess u = -u g`, the pullback inner product along
`d(exp_{p₀})_v` matches that of the unit sphere (`curvatureSine (1 * ‖v‖ ^ 2) 1`). -/
theorem inner_mfderiv_riemannianExp_eq_sphere
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {p₀ : M} (hp₀ : 0 < u p₀) (hgrad0 : mgradient I u p₀ = 0)
    {v : TangentSpace I p₀} (hv : ‖v‖ < Real.pi) (w z : TangentSpace I p₀) :
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v w)
        (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v z) =
      inner ℝ ((ℝ ∙ v).starProjection w) ((ℝ ∙ v).starProjection z) +
        curvatureSine (1 * ‖v‖ ^ 2) 1 ^ 2 *
          inner ℝ (w - (ℝ ∙ v).starProjection w) (z - (ℝ ∙ v).starProjection z) := by
  classical
  have hv_dom : v ∈ expDomain I M p₀ := by rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ _
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [mfderiv_riemannianExp_apply_zero, Submodule.span_zero_singleton,
      Submodule.starProjection_bot, zero_apply, inner_self_eq_norm_sq_to_K, norm_zero,
      RCLike.ofReal_real_eq_id, id_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, curvatureSine_zero_left, one_pow, sub_zero, one_mul, zero_add]
    have htr : ∀ (q : M) (hq : q = p₀),
        @inner ℝ (TangentSpace I q) _ (w : TangentSpace I q) (z : TangentSpace I q) =
          inner ℝ w z := by rintro q rfl; rfl
    exact htr _ (riemannianExp_zero (I := I) (M := M) p₀)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set t : ℝ := ‖v‖; set u₀ : TangentSpace I p₀ := t⁻¹ • v
  have hu₀ : ‖u₀‖ = 1 := by
    dsimp only [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos,
      inv_mul_cancel₀ hnorm_pos.ne']
  let L : TangentSpace I p₀ →L[ℝ] TangentSpace I (riemannianExp I M p₀ v) :=
    mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v
  have horth_norm : ∀ y : TangentSpace I p₀, inner ℝ y v = 0 →
      ‖L y‖ ^ 2 = (Real.sin t / t) ^ 2 * ‖y‖ ^ 2 := by
    intro y hyv
    have hJ := norm_mfderiv_riemannianExp_eq_sin_mul hu hhess hp₀ hgrad0 hu₀
      (by dsimp only [u₀]; rw [real_inner_smul_right, hyv, mul_zero]) ⟨hnorm_pos.le, hv.le⟩
    have hJ' : ‖L (t • y)‖ = Real.sin t * ‖y‖ := by
      dsimp only [L, u₀, t] at hJ ⊢; rwa [smul_inv_smul₀ hnorm_pos.ne' v] at hJ
    rw [L.map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hnorm_pos] at hJ'
    have hLy_eq : ‖L y‖ = (Real.sin t / t) * ‖y‖ := by
      rw [div_mul_eq_mul_div, eq_div_iff hnorm_pos.ne', mul_comm]; exact hJ'
    rw [hLy_eq, mul_pow]
  have horth_inner : ∀ y₁ y₂ : TangentSpace I p₀, inner ℝ y₁ v = 0 → inner ℝ y₂ v = 0 →
      inner ℝ (L y₁) (L y₂) = (Real.sin t / t) ^ 2 * inner ℝ y₁ y₂ := by
    intro y₁ y₂ hy₁ hy₂
    have hp := horth_norm (y₁ + y₂) (by rw [inner_add_left, hy₁, hy₂, add_zero])
    rw [L.map_add, norm_add_sq_real, norm_add_sq_real, horth_norm y₁ hy₁, horth_norm y₂ hy₂] at hp
    nlinarith only [hp]
  set w_rad := (ℝ ∙ v).starProjection w; set z_rad := (ℝ ∙ v).starProjection z
  set w_orth := w - w_rad; set z_orth := z - z_rad
  have hw_orth : inner ℝ w_orth v = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_span_singleton_self v)
  have hz_orth : inner ℝ z_orth v = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_span_singleton_self v)
  have hw_rad_eq : w_rad = (inner ℝ v w / ‖v‖ ^ 2) • v := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (Submodule.starProjection_singleton (𝕜 := ℝ) (v := v) w)
  have hz_rad_eq : z_rad = (inner ℝ v z / ‖v‖ ^ 2) • v := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (Submodule.starProjection_singleton (𝕜 := ℝ) (v := v) z)
  have hrad : ∀ y : TangentSpace I p₀, inner ℝ (L v) (L y) = inner ℝ v y :=
    fun y ↦ inner_mfderiv_riemannianExp_radial hv_dom
  change inner ℝ (L w) (L z) =
    inner ℝ w_rad z_rad + curvatureSine (1 * ‖v‖ ^ 2) 1 ^ 2 * inner ℝ w_orth z_orth
  conv_lhs => rw [(add_sub_cancel w_rad w).symm, (add_sub_cancel z_rad z).symm]
  rw [L.map_add, L.map_add, inner_add_left, inner_add_right, inner_add_right,
    one_mul, curvatureSine_of_pos (sq_pos_of_pos hnorm_pos), Real.sqrt_sq hnorm_pos.le, mul_one]
  have h1 : inner ℝ (L w_rad) (L z_rad) = inner ℝ w_rad z_rad := by
    rw [hw_rad_eq, hz_rad_eq, L.map_smul, L.map_smul, real_inner_smul_left,
      real_inner_smul_right, hrad, real_inner_smul_left, real_inner_smul_right]
  have h2 : inner ℝ (L w_rad) (L z_orth) = 0 := by
    rw [hw_rad_eq, L.map_smul, real_inner_smul_left, hrad, real_inner_comm z_orth v,
      hz_orth, mul_zero]
  have h3 : inner ℝ (L w_orth) (L z_rad) = 0 := by
    rw [hz_rad_eq, L.map_smul, real_inner_smul_right, real_inner_comm (L v) (L w_orth),
      hrad, real_inner_comm w_orth v, hw_orth, mul_zero]
  rw [h1, h2, h3, horth_inner w_orth z_orth hw_orth hz_orth]; ring

/-- **Antipodal focal point**: on a closed Riemannian manifold of dimension `≥ 2`, all unit-speed
radial geodesics from a positive critical point `p₀` of a solution to `Hess u = -u g` focus at
a single antipodal point `q₀ = exp_{p₀}(π v)` at time `π`. -/
theorem exists_antipodal_focal_point_of_hessian_eq_neg_inner (hdim : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hhess : ∀ (x : M) (v w : TangentSpace I x), hessian I u x v w = -u x * inner ℝ v w)
    {p₀ : M} (hp₀ : 0 < u p₀) (hgrad0 : mgradient I u p₀ = 0) :
    ∃ q₀ : M, ∀ v : TangentSpace I p₀, ‖v‖ = 1 → riemannianExp I M p₀ (Real.pi • v) = q₀ := by
  classical
  have hfin_p₀ : Module.finrank ℝ (TangentSpace I p₀) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (I := I) p₀
  have hpos_p₀ : 0 < Module.finrank ℝ (TangentSpace I p₀) := by omega
  have inst_nt : Nontrivial (TangentSpace I p₀) := Module.nontrivial_of_finrank_pos hpos_p₀
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq (E := TangentSpace I p₀) zero_le_one
  let expM := riemannianExp I M p₀
  refine ⟨expM (Real.pi • v₀), fun v hv ↦ ?_⟩
  have hexp_sm := contMDiff_riemannianExp_univ (I := I) p₀
  have hcircle_eq : ∀ v₁ e : TangentSpace I p₀, ‖v₁‖ = 1 → ‖e‖ = 1 → inner ℝ e v₁ = 0 →
      ∀ θ : ℝ, expM (Real.pi • (Real.cos θ • v₁ + Real.sin θ • e)) = expM (Real.pi • v₁) := by
    intro v₁ e hv₁ he hev₁ θ
    set c : ℝ → TangentSpace I p₀ := fun s ↦ Real.cos s • v₁ + Real.sin s • e
    have hc_norm : ∀ s : ℝ, ‖c s‖ = 1 := fun s ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      dsimp only [c]; rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, hv₁, he, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm, hev₁]
      have hsc := Real.sin_sq_add_cos_sq s; nlinarith [sq_abs (Real.cos s), sq_abs (Real.sin s)])
    have hc_orth : ∀ s : ℝ, inner ℝ (-Real.sin s • v₁ + Real.cos s • e) (c s) = 0 := fun s ↦ by
      dsimp only [c]; simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hv₁, he, hev₁]
      rw [real_inner_comm e v₁, hev₁]; ring
    set η : ℝ → M := fun s ↦ expM (Real.pi • c s)
    have hη_sm : ContMDiff 𝓘(ℝ, ℝ) I 1 η := (hexp_sm.of_le (by simp)).comp
      (contMDiff_iff_contDiff.mpr (by fun_prop : ContDiff ℝ 1 (fun s : ℝ ↦ Real.pi • c s)))
    have hη_deriv : ∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ) I η s = 0 := fun s ↦ by
      ext
      have hd_arg : HasDerivAt (fun x : ℝ ↦ Real.pi • c x)
          (Real.pi • (-Real.sin s • v₁ + Real.cos s • e)) s :=
        ((((Real.hasDerivAt_cos s).smul_const v₁).add
          ((Real.hasDerivAt_sin s).smul_const e)).congr_deriv (by simp [neg_smul])).const_smul
          Real.pi
      have hmf := HasMFDerivAt.comp s ((hexp_sm.mdifferentiableAt (by simp)).hasMFDerivAt)
        (hasMFDerivAt_iff_hasFDerivAt.mpr hd_arg.hasFDerivAt)
      have hJ := norm_mfderiv_riemannianExp_eq_sin_mul hu hhess hp₀ hgrad0
        (hc_norm s) (hc_orth s) (right_mem_Icc.mpr Real.pi_pos.le)
      rw [Real.sin_pi, zero_mul, norm_eq_zero] at hJ
      change (mfderiv 𝓘(ℝ, ℝ) I (riemannianExp I M p₀ ∘ fun x ↦ Real.pi • c x) s) 1 = 0
      rw [hmf.mfderiv]
      change (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) (Real.pi • c s))
        ((1 : ℝ) • (Real.pi • (-Real.sin s • v₁ + Real.cos s • e))) = 0
      rw [one_smul, hJ]
    simpa only [η, c, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero] using
      (hη_sm.mdifferentiable one_ne_zero).apply_eq_of_mfderiv_eq_zero hη_deriv θ 0
  have hexists_orth : ∀ w : TangentSpace I p₀, ‖w‖ = 1 →
      ∃ e : TangentSpace I p₀, ‖e‖ = 1 ∧ inner ℝ e w = 0 := fun w hw ↦ by
    have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; exact zero_ne_one hw
    have hsum := (ℝ ∙ w).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hw_ne] at hsum
    have hpos_orth : 0 < Module.finrank ℝ (ℝ ∙ w)ᗮ := by omega
    have inst_orth : Nontrivial (ℝ ∙ w)ᗮ := Module.nontrivial_of_finrank_pos hpos_orth
    obtain ⟨⟨e, he_mem⟩, he_norm⟩ := exists_norm_eq (E := (ℝ ∙ w)ᗮ) zero_le_one
    exact ⟨e, he_norm, Submodule.mem_orthogonal_singleton_iff_inner_left.mp he_mem⟩
  change expM (Real.pi • v) = expM (Real.pi • v₀)
  set w_perp : TangentSpace I p₀ := v - inner ℝ v₀ v • v₀
  rcases eq_or_ne w_perp 0 with hw0 | hw_ne
  · have hv_eq : v = inner ℝ v₀ v • v₀ := sub_eq_zero.mp hw0
    have hsq : inner ℝ v₀ v ^ 2 = 1 := by
      have hn := congrArg (fun z ↦ ‖z‖ ^ 2) hv_eq
      rw [hv, norm_smul, Real.norm_eq_abs, hv₀, mul_one, sq_abs, one_pow] at hn; exact hn.symm
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · rw [hv_eq, h1, one_smul]
    · obtain ⟨e, he, hev₀⟩ := hexists_orth v₀ hv₀
      have hpi := hcircle_eq v₀ e hv₀ he hev₀ Real.pi
      rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero] at hpi
      rw [hv_eq, hm1, hpi]
  · have hwp_pos : 0 < ‖w_perp‖ := norm_pos_iff.mpr hw_ne
    set e : TangentSpace I p₀ := ‖w_perp‖⁻¹ • w_perp
    have he : ‖e‖ = 1 := by
      dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwp_pos,
        inv_mul_cancel₀ hwp_pos.ne']
    have hev₀ : inner ℝ e v₀ = 0 := by
      dsimp only [e, w_perp]; rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one, real_inner_comm v v₀, sub_self, mul_zero]
    have hsq : ‖w_perp‖ ^ 2 = 1 - inner ℝ v₀ v ^ 2 := by
      dsimp only [w_perp]; rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, hv₀, mul_one,
        sq_abs, real_inner_smul_right, real_inner_comm v v₀]; ring
    set c₀ : ℝ := inner ℝ v₀ v
    have hc₀_bounds : -1 ≤ c₀ ∧ c₀ ≤ 1 := ⟨by nlinarith [sq_nonneg ‖w_perp‖],
      by nlinarith [sq_nonneg ‖w_perp‖]⟩
    set θ : ℝ := Real.arccos c₀
    have hcosθ : Real.cos θ = c₀ := Real.cos_arccos hc₀_bounds.1 hc₀_bounds.2
    have hsinθ : Real.sin θ = ‖w_perp‖ := (sq_eq_sq₀
      (Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg c₀, Real.arccos_le_pi c₀⟩) hwp_pos.le).mp
      (by have hsc := Real.sin_sq_add_cos_sq θ; rw [hcosθ] at hsc; linarith)
    have hv_decomp : Real.cos θ • v₀ + Real.sin θ • e = v := by
      rw [hcosθ, hsinθ]; dsimp only [e, w_perp, c₀]
      rw [smul_smul, mul_inv_cancel₀ hwp_pos.ne', one_smul]; abel
    rw [← hv_decomp]; exact hcircle_eq v₀ e hv₀ he hev₀ θ

/-! ### 3. Local constant-derivative rigidity on connected open sets -/

private theorem isConst_of_fderiv_eq_zero_on_connected
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set F₁} (hU : IsOpen U) (hconn : IsConnected U)
    {g : F₁ → G} (hg : ∀ x ∈ U, DifferentiableAt ℝ g x) (hdg : ∀ x ∈ U, fderiv ℝ g x = 0)
    {x₀ : F₁} (hx₀ : x₀ ∈ U) {x : F₁} (hx : x ∈ U) : g x = g x₀ := by
  classical
  have hg_cont : Continuous (fun y : U ↦ g y.1) := continuous_iff_continuousAt.mpr fun y ↦
    (hg y.1 y.2).continuousAt.comp continuous_subtype_val.continuousAt
  have hop : IsOpen {y : U | g y.1 = g x₀} := by
    rw [isOpen_induced_iff]
    refine ⟨{x ∈ U | g x = g x₀}, isOpen_iff_mem_nhds.2 fun y ⟨hyU, hgy⟩ ↦ ?_, by ext; simp⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    filter_upwards [Metric.ball_mem_nhds y hr] with z hz
    refine ⟨hball hz, ((convex_ball y r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun w hw ↦ (hg w (hball hw)).differentiableWithinAt)
      (fun w hw ↦ ((hg w (hball hw)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hw)).trans (hdg w (hball hw)))
      hz (Metric.mem_ball_self hr)).trans hgy⟩
  have hconn_U : ConnectedSpace U := isConnected_iff_connectedSpace.mp hconn
  exact (eq_univ_iff_forall.mp (IsClopen.eq_univ
    ⟨isClosed_eq hg_cont continuous_const, hop⟩ ⟨⟨x₀, hx₀⟩, rfl⟩) ⟨x, hx⟩ : g x = g x₀)

/-- **Isometric affine rigidity on connected open sets**: a `C^2` map `f : F₁ → F₂` on a
connected open set `U ⊆ F₁` between finite-dimensional real inner product spaces of equal
dimension whose Fréchet derivative preserves the inner product everywhere on `U` agrees on `U`
with an affine linear isometry `x ↦ A x + b`. -/
theorem eq_linearMap_add_of_fderiv_isometry_on_connected
    {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (hfin : Module.finrank ℝ F₁ = Module.finrank ℝ F₂)
    {U : Set F₁} (hU : IsOpen U) (hconn : IsConnected U)
    {f : F₁ → F₂} (hf : ContDiffOn ℝ 2 f U)
    (hisom : ∀ x ∈ U, ∀ u v : F₁, inner ℝ (fderiv ℝ f x u) (fderiv ℝ f x v) = inner ℝ u v) :
    ∃ (A : F₁ →L[ℝ] F₂) (b : F₂),
      (∀ u v : F₁, inner ℝ (A u) (A v) = inner ℝ u v) ∧ ∀ x ∈ U, f x = A x + b := by
  classical
  have hf_at : ∀ x ∈ U, ContDiffAt ℝ 2 f x := fun x hx ↦ (hf x hx).contDiffAt (hU.mem_nhds hx)
  have hdf_at : ∀ x ∈ U, ContDiffAt ℝ 1 (fderiv ℝ f) x := fun x hx ↦
    (hf_at x hx).fderiv_right (by norm_num)
  have hdf2_zero : ∀ x ∈ U, fderiv ℝ (fderiv ℝ f) x = 0 := by
    intro x hx
    have hdiff_df : DifferentiableAt ℝ (fderiv ℝ f) x := (hdf_at x hx).differentiableAt one_ne_zero
    have hsymm : ∀ z u : F₁, fderiv ℝ (fderiv ℝ f) x z u = fderiv ℝ (fderiv ℝ f) x u z :=
      fun z u ↦ ((hf_at x hx).isSymmSndFDerivAt (by simp)).eq z u
    have hskew : ∀ z u v : F₁, inner ℝ (fderiv ℝ (fderiv ℝ f) x z u) (fderiv ℝ f x v) +
        inner ℝ (fderiv ℝ f x u) (fderiv ℝ (fderiv ℝ f) x z v) = 0 := by
      intro z u v
      have h1 : HasFDerivAt (fun y : F₁ ↦ fderiv ℝ f y u)
          ((fderiv ℝ (fderiv ℝ f) x).flip u) x :=
        (hdiff_df.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u x)).congr_fderiv
          (by ext w; simp [ContinuousLinearMap.flip_apply])
      have h2 : HasFDerivAt (fun y : F₁ ↦ fderiv ℝ f y v)
          ((fderiv ℝ (fderiv ℝ f) x).flip v) x :=
        (hdiff_df.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)).congr_fderiv
          (by ext w; simp [ContinuousLinearMap.flip_apply])
      have h0 : HasFDerivAt (fun y : F₁ ↦ inner ℝ (fderiv ℝ f y u) (fderiv ℝ f y v)) 0 x :=
        (hasFDerivAt_const (𝕜 := ℝ) (inner ℝ u v) x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hisom y hy u v)
      simpa [ContinuousLinearMap.flip_apply, add_comm] using
        DFunLike.congr_fun ((h1.inner ℝ h2).unique h0) z
    set B : F₁ → F₁ → F₁ → ℝ := fun z u v ↦
      inner ℝ (fderiv ℝ (fderiv ℝ f) x z u) (fderiv ℝ f x v)
    have hB_skew : ∀ z u v : F₁, B z u v = -B z v u := fun z u v ↦ by
      have h := hskew z u v
      rw [real_inner_comm ((fderiv ℝ (fderiv ℝ f) x z) v) ((fderiv ℝ f x) u)] at h
      exact eq_neg_of_add_eq_zero_left h
    have hB_symm : ∀ z u v : F₁, B z u v = B u z v := fun z u v ↦ by dsimp only [B]; rw [hsymm]
    have hB_zero : ∀ z u v : F₁, B z u v = 0 := fun z u v ↦ by
      linarith [hB_symm z u v, hB_skew u z v, hB_symm u v z, hB_skew v u z, hB_symm v z u,
        hB_skew z v u]
    have hinj : Injective (fderiv ℝ f x).toLinearMap := by
      rw [injective_iff_map_eq_zero]; intro u hu
      change (fderiv ℝ f x) u = 0 at hu
      have h := hisom x hx u u; rw [hu, inner_zero_left, real_inner_self_eq_norm_sq] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
    ext z u; refine ext_inner_right ℝ fun w ↦ ?_
    obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj w
    rw [zero_apply, zero_apply, inner_zero_left]
    exact hB_zero z u v
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty; set A : F₁ →L[ℝ] F₂ := fderiv ℝ f x₀
  have hdf_eq : ∀ x ∈ U, fderiv ℝ f x = A := fun x hx ↦
    isConst_of_fderiv_eq_zero_on_connected hU hconn
      (fun y hy ↦ (hdf_at y hy).differentiableAt one_ne_zero) hdf2_zero hx₀ hx
  have hdiff_eq : ∀ x ∈ U, f x - A x = f x₀ - A x₀ := fun x hx ↦
    isConst_of_fderiv_eq_zero_on_connected (G := F₂) hU hconn
      (fun y hy ↦ ((hf_at y hy).differentiableAt (by norm_num)).sub A.differentiableAt)
      (fun y hy ↦ by rw [fderiv_sub ((hf_at y hy).differentiableAt (by norm_num))
        A.differentiableAt, A.fderiv, hdf_eq y hy, sub_self]) hx₀ hx
  refine ⟨A, f x₀ - A x₀, hisom x₀ hx₀, fun x hx ↦ ?_⟩
  have h : f x - A x - (f x₀ - A x₀) = 0 := sub_eq_zero.mpr (hdiff_eq x hx)
  calc f x = (f x - A x - (f x₀ - A x₀)) + (A x + (f x₀ - A x₀)) := by abel
    _ = A x + (f x₀ - A x₀) := by rw [h, zero_add]

end Riemannian

end
