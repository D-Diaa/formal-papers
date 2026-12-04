/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import PaperLib.Geometry.Riemannian.SpaceForm
import PaperLib.Geometry.Riemannian.SphereLaplacian
import PaperLib.Geometry.Riemannian.SphericalRigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
import TauCeti.Geometry.Manifold.Riemannian.Lichnerowicz.Equality
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Sphere.Connected

/-!
# Obata's Sphere Rigidity Theorem and Lichnerowicz–Obata Rigidity

Formalizes Obata's sphere theorem (Obata 1962), the Lichnerowicz–Obata eigenvalue rigidity
theorem (Lichnerowicz 1958; Obata 1962), and the two-dimensional constant-scalar-curvature
eigenfunction sphere characterization (Bishop–Goldberg 1966) for closed connected boundaryless
smooth Riemannian manifolds.

Given a non-constant smooth function `f : M → ℝ` solving the Obata Hessian equation
`Hess f = -c f g` (`c > 0`) on a closed connected boundaryless smooth Riemannian `n`-manifold
(`n ≥ 2`), normalizing `f` at a global maximum `p` produces a smooth solution `u` with
`u(p) = 1` and `grad u(p) = 0`. Along every radial geodesic `γ(t) = exp_p(t v)`, `u(γ(t))`
solves the harmonic-oscillator equation and `grad u` is parallel-proportional to `γ'`.
Differentiating across a one-parameter radial geodesic variation yields the exact constant-curvature
Jacobi-field norm and exponential pullback metric on `Metric.ball 0 (π / √c)`, establishing a
local Riemannian isometry from the open normal ball of `Sⁿ(1 / √c)` onto `exp_p '' ball 0 (π / √c)`.
Since all unit-speed geodesics from `p` focus at a single antipodal point `q` at time `π / √c`
and close up at time `2π / √c`, the complement `M \ {q}` lies inside `exp_p '' ball 0 (π / √c)`
and is dense in `M`, forcing constant sectional curvature `c` everywhere and `dist p q ≥ π / √c`,
whence spherical diameter rigidity gives a global Riemannian isometry onto `Sⁿ(1 / √c)`.

## Main declarations

All public declarations live in `namespace RiemannianGeometry`:

* `exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq`:
  Obata's theorem — a closed connected boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`)
  admitting a non-constant smooth solution of `Hess f = -c f g` (`c > 0`) is globally smoothly
  isometric to the round `n`-sphere of radius `1 / √c`.
* `exists_riemannianIsometry_sphereRoundMetricOfRadius_of_ricci_ge_of_eigenfunction`:
  Lichnerowicz–Obata rigidity — under `Ric ≥ (n - 1) c g`, a non-constant smooth eigenfunction
  with `Δ f = -n c f` forces global smooth isometry onto the round `n`-sphere of radius `1 / √c`.
* `exists_sphereIsometry_of_finrank_eq_two_of_eigenfunction`:
  two-dimensional specialization — a closed connected smooth surface of constant positive scalar
  curvature `R > 0` admitting a non-constant smooth eigenfunction with `Δ f = -R f` is globally
  smoothly isometric to the round `2`-sphere of radius `1 / √(R / 2)`.
* `obata_unitSphere_witness`: concrete witness on the unit round sphere
  `S^(d + 1) ⊂ ℝ^(d + 2)` (`1 ≤ d`) realized by the first coordinate height function `x ↦ x 0`.

## References

* M. Obata, *Certain conditions for a Riemannian manifold to be isometric with a sphere*,
  J. Math. Soc. Japan 14 (1962), 333–340.
* A. Lichnerowicz, *Géométrie des groupes de transformations*, Dunod, Paris, 1958.
* R. L. Bishop and S. I. Goldberg, *A characterization of the Euclidean sphere*,
  Bull. Amer. Math. Soc. 72 (1966), 122–124.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold Topology
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

namespace RiemannianGeometry

/-! ### 1. Geodesic ODEs for solutions of the Obata Hessian equation -/

section GeodesicODE

/-- Uniqueness for the scalar harmonic oscillator `h'' = -k² h` with `h(0) = 1`, `h'(0) = 0`. -/
private theorem eq_cos_of_second_deriv {h h' : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (h0 : h 0 = 1) (h'0 : h' 0 = 0)
    (hd1 : ∀ t, HasDerivAt h (h' t) t)
    (hd2 : ∀ t, HasDerivAt h' (-(k ^ 2) * h t) t) (t : ℝ) :
    h t = Real.cos (k * t) := by
  let E : ℝ → ℝ := fun r ↦
    (h r - Real.cos (k * r)) ^ 2 + (k ^ 2)⁻¹ * (h' r + k * Real.sin (k * r)) ^ 2
  have hEderiv : ∀ r, HasDerivAt E 0 r := fun r ↦ by
    have hmul : HasDerivAt (fun x ↦ k * x) k r := by
      simpa [mul_one] using (hasDerivAt_id r).const_mul k
    have hcos : HasDerivAt (fun x ↦ Real.cos (k * x)) (-Real.sin (k * r) * k) r := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (k * r)).comp r hmul
    have hsin0 : HasDerivAt (fun x ↦ Real.sin (k * x)) (Real.cos (k * r) * k) r := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (k * r)).comp r hmul
    have hsin : HasDerivAt (fun x ↦ k * Real.sin (k * x)) (k * (Real.cos (k * r) * k)) r :=
      hsin0.const_mul k
    have hsum := (((hd1 r).fun_sub hcos).fun_pow 2).fun_add
      ((((hd2 r).fun_add hsin).fun_pow 2).const_mul (k ^ 2)⁻¹)
    convert hsum using 1
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk.ne'
    field_simp [hk2]
    ring
  have hEt : E t = 0 :=
    (is_const_of_deriv_eq_zero (fun r ↦ (hEderiv r).differentiableAt)
      (fun r ↦ (hEderiv r).deriv) t 0).trans (by simp [E, h0, h'0])
  have hsq : (h t - Real.cos (k * t)) ^ 2 = 0 := by
    have h2 : 0 ≤ (k ^ 2)⁻¹ * (h' t + k * Real.sin (k * t)) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
    nlinarith [sq_nonneg (h t - Real.cos (k * t))]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- From `Hess u = -c u g`, the Levi-Civita covariant derivative of `grad u` is `-c u · id`. -/
private theorem leviCivitaConnection_mgradient_eq {c : ℝ} {u : M → ℝ}
    (hHess : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = -c * u x * inner ℝ a b)
    (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M (mgradient I u) x v = (-c * u x) • v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [← hessian_def, hHess x v w, real_inner_smul_left]

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Along any radial geodesic `γ(t) = exp_p(t • a)` from a point `p` with `u(p) = 1` and
`grad u(p) = 0`, a smooth solution of `Hess u = -c u g` (`c > 0`) satisfies
`u(exp_p(t • a)) = cos(√c ‖a‖ t)`. -/
private theorem eval_riemannianExp_smul_eq_cos {c : ℝ} (hc : 0 < c) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hHess : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = -c * u x * inner ℝ a b)
    {p : M} (hup : u p = 1) (hgradp : mgradient I u p = 0)
    (a : TangentSpace I p) (t : ℝ) :
    u (riemannianExp I M p (t • a)) = Real.cos (Real.sqrt c * ‖a‖ * t) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hup]
  let γ : ℝ → M := fun r ↦ riemannianExp I M p (r • a)
  have hγ_eq : γ = maximalGeodesic I M p a := funext (riemannianExp_smul p a)
  have hγ_geo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) p a
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    hγ_eq.symm ▸ contMDiffOn_univ.mp hγ_geo.isGeodesicCurveOn.contMDiffOn_infty
  have hγ_md : ∀ r, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r := fun r ↦ hγ_smooth.mdifferentiableAt (by simp)
  have hgrad_md : ∀ x, MDiffAt (T% (mgradient I u)) x :=
    mdifferentiable_mgradient (I := I) (hu.of_le (by simp))
  have hspeed : ∀ r, ‖curveVelocity I γ r‖ = ‖a‖ := fun r ↦ by
    rw [hγ_eq, ← curveVelocityWithin_univ,
      hγ_geo.isGeodesicCurveOn.norm_curveVelocityWithin_eq isPreconnected_univ (mem_univ r)
        (mem_univ 0)]
    exact congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hγ_geo.initial_eq
  have hacc : ∀ r, alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) r = 0 := fun r ↦ by
    rw [← acceleration_def, hγ_eq]
    exact acceleration_maximalGeodesic_eq_zero (by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p]
      exact mem_univ r)
  let h : ℝ → ℝ := u ∘ γ
  let h' : ℝ → ℝ := fun r ↦ inner ℝ (mgradient I u (γ r)) (curveVelocity I γ r)
  have hd1 : ∀ r, HasDerivAt h (h' r) r := fun r ↦ by
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve (hu.mdifferentiableAt (by simp))
      (hasMFDerivAt_curveVelocity (hγ_md r))
    rwa [← inner_mgradient] at hd
  have hd2 : ∀ r, HasDerivAt h' (-((Real.sqrt c * ‖a‖) ^ 2) * h r) r := fun r ↦ by
    have hV := differentiableAt_sectionCoord γ (fun s ↦ mgradient I u (γ s))
      ((hgrad_md (γ r)).comp r (hγ_md r))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r))
    have hW := differentiableAt_sectionCoord_curveVelocity γ
      (hγ_smooth.contMDiffOn.of_le (by simp)) isOpen_univ (mem_univ r)
    have hinner := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
      (hγ_md r) hV hW
    rw [alongCurve_pullback _ γ (mgradient I u) (hasMFDerivAt_curveVelocity (hγ_md r))
        (hgrad_md (γ r)), leviCivitaConnection_mgradient_eq hHess, hacc r, inner_zero_right,
      add_zero, real_inner_smul_left, real_inner_self_eq_norm_sq, hspeed r] at hinner
    convert hinner using 1
    rw [mul_pow, Real.sq_sqrt hc.le]
    dsimp only [h, Function.comp_apply]
    ring
  have hh'0 : h' 0 = 0 := by
    have hγ0 : γ 0 = p := by simp [γ]
    have h0 : ∀ (x : M) (hx : x = p) (v : TangentSpace I x),
        inner ℝ (mgradient I u x) v = 0 := by
      rintro x rfl v; rw [hgradp, inner_zero_left]
    exact h0 (γ 0) hγ0 _
  exact eq_cos_of_second_deriv (mul_pos (Real.sqrt_pos.mpr hc) (norm_pos_iff.mpr ha))
    (by simp [h, γ, hup]) hh'0 hd1 hd2 t

/-- Along any non-constant radial geodesic `γ(t) = exp_p(t • a)` (`a ≠ 0`) from a point `p` with
`u(p) = 1` and `grad u(p) = 0`, a smooth solution of `Hess u = -c u g` (`c > 0`) satisfies
`grad u(exp_p(t • a)) = -(√c sin(√c ‖a‖ t) / ‖a‖) • γ'(t)`. -/
private theorem mgradient_riemannianExp_smul_eq {c : ℝ} (hc : 0 < c) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hHess : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = -c * u x * inner ℝ a b)
    {p : M} (hup : u p = 1) (hgradp : mgradient I u p = 0)
    {a : TangentSpace I p} (ha : a ≠ 0) (t : ℝ) :
    mgradient I u (riemannianExp I M p (t • a)) =
      -(Real.sqrt c * Real.sin (Real.sqrt c * ‖a‖ * t) / ‖a‖) •
        curveVelocity I (fun r ↦ riemannianExp I M p (r • a)) t := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let γ : ℝ → M := fun r ↦ riemannianExp I M p (r • a)
  have hγ_eq : γ = maximalGeodesic I M p a := funext (riemannianExp_smul p a)
  have hγ_geo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) p a
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    hγ_eq.symm ▸ contMDiffOn_univ.mp hγ_geo.isGeodesicCurveOn.contMDiffOn_infty
  have hγ_md : ∀ r, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r := fun r ↦ hγ_smooth.mdifferentiableAt (by simp)
  have hgrad_md : ∀ x, MDiffAt (T% (mgradient I u)) x :=
    mdifferentiable_mgradient (I := I) (hu.of_le (by simp))
  have hacc : ∀ r, alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) r = 0 := fun r ↦ by
    rw [← acceleration_def, hγ_eq]
    exact acceleration_maximalGeodesic_eq_zero (by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p]
      exact mem_univ r)
  let coeff : ℝ → ℝ := fun r ↦ Real.sqrt c * Real.sin (Real.sqrt c * ‖a‖ * r) / ‖a‖
  have hcoeff_deriv : ∀ r, HasDerivAt coeff (c * Real.cos (Real.sqrt c * ‖a‖ * r)) r := fun r ↦ by
    have hmul : HasDerivAt (fun x ↦ Real.sqrt c * ‖a‖ * x) (Real.sqrt c * ‖a‖) r := by
      simpa [mul_one] using (hasDerivAt_id r).const_mul (Real.sqrt c * ‖a‖)
    have hsin : HasDerivAt (fun x ↦ Real.sin (Real.sqrt c * ‖a‖ * x))
        (Real.cos (Real.sqrt c * ‖a‖ * r) * (Real.sqrt c * ‖a‖)) r := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (Real.sqrt c * ‖a‖ * r)).comp r hmul
    have h1 := (hsin.const_mul (Real.sqrt c)).div_const ‖a‖
    convert h1 using 1
    have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    field_simp [hna]
    rw [Real.sq_sqrt hc.le]
  let Z : ∀ r, TangentSpace I (γ r) := fun r ↦ mgradient I u (γ r) + coeff r • curveVelocity I γ r
  have hV_diff : ∀ r,
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun s ↦ mgradient I u (γ s)) (γ r)) r :=
    fun r ↦ differentiableAt_sectionCoord γ (fun s ↦ mgradient I u (γ s))
      ((hgrad_md (γ r)).comp r (hγ_md r))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r))
  have hvel_diff : ∀ r,
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ r)) r :=
    fun r ↦ differentiableAt_sectionCoord_curveVelocity γ
      (hγ_smooth.contMDiffOn.of_le (by simp)) isOpen_univ (mem_univ r)
  have hS_diff : ∀ r, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun s ↦ coeff s • curveVelocity I γ s) (γ r)) r := fun r ↦ by
    have hsc : sectionCoord ℝ (F := E) γ (fun s ↦ coeff s • curveVelocity I γ s) (γ r) =
        fun s ↦ coeff s • sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ r) s := by
      ext s; simp only [sectionCoord_apply, map_smul]
    rw [hsc]
    exact (hcoeff_deriv r).differentiableAt.smul (hvel_diff r)
  have hZ_diff : ∀ r, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ Z (γ r)) r := fun r ↦ by
    have hsc : sectionCoord ℝ (F := E) γ Z (γ r) =
        fun s ↦ sectionCoord ℝ (F := E) γ (fun s' ↦ mgradient I u (γ s')) (γ r) s +
          sectionCoord ℝ (F := E) γ (fun s' ↦ coeff s' • curveVelocity I γ s') (γ r) s := by
      ext s; simp only [sectionCoord_apply, Z, map_add]
    rw [hsc]
    exact (hV_diff r).add (hS_diff r)
  have hZ_par : ∀ r, alongCurve (leviCivitaConnection I M) γ Z r = 0 := fun r ↦ by
    rw [alongCurve_add (leviCivitaConnection I M) γ (fun s ↦ mgradient I u (γ s))
        (fun s ↦ coeff s • curveVelocity I γ s) (hV_diff r) (hS_diff r),
      alongCurve_pullback _ γ (mgradient I u) (hasMFDerivAt_curveVelocity (hγ_md r))
        (hgrad_md (γ r)),
      leviCivitaConnection_mgradient_eq hHess,
      eval_riemannianExp_smul_eq_cos hc hu hHess hup hgradp a r,
      alongCurve_smul (leviCivitaConnection I M) γ (curveVelocity I γ) coeff
        (hcoeff_deriv r).differentiableAt (hvel_diff r),
      (hcoeff_deriv r).deriv, hacc r, smul_zero, add_zero, ← add_smul]
    simp
  have hZ0 : Z 0 = 0 := by
    have hγ0 : γ 0 = p := by simp [γ]
    have h0 : ∀ (x : M) (hx : x = p) (v : TangentSpace I x),
        mgradient I u x + coeff 0 • v = 0 := by
      rintro x rfl v
      dsimp only [coeff]
      rw [hgradp, mul_zero, Real.sin_zero, mul_zero, zero_div, zero_smul, add_zero]
    exact h0 (γ 0) hγ0 _
  have hZt : Z t = 0 :=
    (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurve_eq_zero
      (W := fun r ↦ (0 : TangentSpace I (γ r))) isPreconnected_univ
      (fun r _ ↦ hγ_md r) (fun r _ ↦ hZ_diff r)
      (fun r _ ↦ by
        have hsc : sectionCoord ℝ (F := E) γ (fun r ↦ (0 : TangentSpace I (γ r))) (γ r) =
            fun _ ↦ 0 := by
          ext s; simp only [sectionCoord_apply, map_zero]
        rw [hsc]; exact differentiableAt_const 0)
      (fun r _ ↦ hZ_par r)
      (fun r _ ↦ alongCurve_zero (leviCivitaConnection I M) γ r)
      (mem_univ 0) (mem_univ t) hZ0
  simpa only [Z, neg_smul, eq_neg_iff_add_eq_zero] using hZt

end GeodesicODE

/-! ### 2. Exact Jacobi field norm and exponential pullback metric -/

section JacobiMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- First-order ODE `sin(√c t) • D_t J(t) = (√c cos(√c t)) • J(t)` for the radial Jacobi field
`J = variationField I F` of `F(q, r) = exp_p(r • (v + q • w))` when `‖v‖ = 1` and `⟪v, w⟫ = 0`. -/
private theorem sin_smul_alongCurve_variationField_eq {c : ℝ} (hc : 0 < c) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hHess : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = -c * u x * inner ℝ a b)
    {p : M} (hup : u p = 1) (hgradp : mgradient I u p = 0)
    {v w : TangentSpace I p} (hv : ‖v‖ = 1) (hvw : inner ℝ v w = 0) (t : ℝ) :
    let F : ℝ → ℝ → M := fun q r ↦ riemannianExp I M p (r • (v + q • w))
    Real.sin (Real.sqrt c * t) •
        alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) t =
      (Real.sqrt c * Real.cos (Real.sqrt c * t)) • variationField I F t := by
  intro F
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hF : ∀ q r : ℝ, F q r = riemannianExp I M p (r • (v + q • w)) := fun _ _ ↦ rfl
  have hexp : ∀ z : TangentSpace I p, z ∈ expDomain I M p := fun z ↦ by
    rw [expDomain_eq_univ_of_compactSpace p]; exact mem_univ z
  have hF_smooth : ∀ q r, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (q, r) :=
    fun q r ↦ contMDiffAt_radialVariation hF (hexp _)
  have hs_sq : ∀ q : ℝ, ‖v + q • w‖ ^ 2 = 1 + q ^ 2 * ‖w‖ ^ 2 := fun q ↦ by
    rw [norm_add_sq_real, hv, one_pow, real_inner_smul_right, hvw, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hs_ne : ∀ q : ℝ, v + q • w ≠ 0 := fun q h ↦ by
    have hsq := hs_sq q
    rw [h, norm_zero, zero_pow two_ne_zero] at hsq
    nlinarith [sq_nonneg (q * ‖w‖)]
  let s : ℝ → ℝ := fun q ↦ ‖v + q • w‖
  have hs_eq : s = fun q ↦ Real.sqrt (1 + q ^ 2 * ‖w‖ ^ 2) := funext fun q ↦ by
    dsimp only [s]; rw [← Real.sqrt_sq (norm_nonneg (v + q • w)), hs_sq q]
  have hs0 : s 0 = 1 := by simp [s, hv]
  have hs_deriv : HasDerivAt s 0 0 := by
    rw [hs_eq]
    have hpoly : HasDerivAt (fun q : ℝ ↦ 1 + q ^ 2 * ‖w‖ ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w‖ ^ 2)).const_add 1
    simpa using hpoly.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2 * ‖w‖ ^ 2) ≠ 0)
  let φ : ℝ → ℝ := fun q ↦ -(Real.sqrt c * Real.sin (Real.sqrt c * s q * t) / s q)
  have hφ0 : φ 0 = -(Real.sqrt c * Real.sin (Real.sqrt c * t)) := by simp [φ, hs0]
  have hφ_deriv : HasDerivAt φ 0 0 := by
    have hinner : HasDerivAt (fun q ↦ Real.sqrt c * s q * t) 0 0 := by
      simpa using (hs_deriv.const_mul (Real.sqrt c)).mul_const t
    have hsin : HasDerivAt (fun q ↦ Real.sin (Real.sqrt c * s q * t)) 0 0 := by
      simpa only [Function.comp_def, mul_zero] using
        (Real.hasDerivAt_sin (Real.sqrt c * s 0 * t)).comp 0 hinner
    have hnum : HasDerivAt (fun q ↦ Real.sqrt c * Real.sin (Real.sqrt c * s q * t)) 0 0 := by
      simpa only [mul_zero] using hsin.const_mul (Real.sqrt c)
    have hdiv := (hnum.fun_div hs_deriv (by rw [hs0]; norm_num)).fun_neg
    simpa only [φ, zero_mul, mul_zero, sub_self, zero_div, neg_zero] using hdiv
  have hgrad_eq : (fun q ↦ mgradient I u (F q t)) = fun q ↦ φ q • curveVelocity I (F q) t :=
    funext fun q ↦ mgradient_riemannianExp_smul_eq hc hu hHess hup hgradp (hs_ne q) t
  have hF_t : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun q ↦ F q t) 0 := by
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ ↦ (q, t)) 0 :=
      (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffAt
    exact ((hF_smooth 0 t).comp 0 hpair).mdifferentiableAt (by simp)
  have hgrad_md : MDiffAt (T% (mgradient I u)) (F 0 t) :=
    mdifferentiable_mgradient (I := I) (hu.of_le (by simp)) (F 0 t)
  have hvel_diff :=
    ((hF_smooth 0 t).of_le (by simp)).differentiableAt_sectionCoord_curveVelocity_snd
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t))
  have hlhs : alongCurve (leviCivitaConnection I M) (fun q ↦ F q t)
      (fun q ↦ mgradient I u (F q t)) 0 =
      (-c * Real.cos (Real.sqrt c * t)) • variationField I F t := by
    rw [alongCurve_pullback _ (fun q ↦ F q t) (mgradient I u)
      (hasMFDerivAt_curveVelocity hF_t) hgrad_md,
      leviCivitaConnection_mgradient_eq hHess]
    have hu_val : u (F 0 t) = Real.cos (Real.sqrt c * t) := by
      simpa only [F, zero_smul, add_zero, hv, mul_one] using
        eval_riemannianExp_smul_eq_cos hc hu hHess hup hgradp v t
    rw [hu_val, ← variationField_apply]
  have hrhs : alongCurve (leviCivitaConnection I M) (fun q ↦ F q t)
      (fun q ↦ φ q • curveVelocity I (F q) t) 0 =
      -(Real.sqrt c * Real.sin (Real.sqrt c * t)) •
        alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) t := by
    rw [alongCurve_smul (leviCivitaConnection I M) (fun q ↦ F q t)
      (fun q ↦ curveVelocity I (F q) t) φ hφ_deriv.differentiableAt hvel_diff,
      hφ_deriv.deriv, zero_smul, zero_add, hφ0,
      ← alongCurve_curveVelocity_comm (leviCivitaConnection I M)
        ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
        ((hF_smooth 0 t).of_le (by simp)),
      ← variationField_def]
  have hboth : (-c * Real.cos (Real.sqrt c * t)) • variationField I F t =
      -(Real.sqrt c * Real.sin (Real.sqrt c * t)) •
        alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) t := by
    rw [← hlhs, hgrad_eq, hrhs]
  have hsqrt_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hscaled := congrArg (fun x ↦ (-(Real.sqrt c)⁻¹) • x) hboth
  simp only [smul_smul] at hscaled
  have hL : -(Real.sqrt c)⁻¹ * (-c * Real.cos (Real.sqrt c * t)) =
      Real.sqrt c * Real.cos (Real.sqrt c * t) := by
    field_simp [hsqrt_ne]; rw [Real.sq_sqrt hc.le]
  have hR : -(Real.sqrt c)⁻¹ * -(Real.sqrt c * Real.sin (Real.sqrt c * t)) =
      Real.sin (Real.sqrt c * t) := by field_simp [hsqrt_ne]
  rw [hL, hR] at hscaled
  exact hscaled.symm

/-- Exact angular norm of `d(exp_p)_{t v}(w)` on `(0, π / √c]` when `‖v‖ = 1` and `⟪v, w⟫ = 0`:
`‖d(exp_p)_{t v}(w)‖² = curvatureSine (c * t²) 1 ^ 2 * ‖w‖²`, and `d(exp_p)_{(π / √c) v}(w) = 0`. -/
private theorem norm_sq_mfderiv_riemannianExp_of_unit_ortho {c : ℝ} (hc : 0 < c) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hHess : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = -c * u x * inner ℝ a b)
    {p : M} (hup : u p = 1) (hgradp : mgradient I u p = 0)
    {v w : TangentSpace I p} (hv : ‖v‖ = 1) (hvw : inner ℝ v w = 0) :
    (∀ t ∈ Ioo (0 : ℝ) (Real.pi / Real.sqrt c),
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ ^ 2 =
        curvatureSine (c * t ^ 2) 1 ^ 2 * ‖w‖ ^ 2) ∧
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((Real.pi / Real.sqrt c) • v) w = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let R := Real.pi / Real.sqrt c
  have hR_pos : 0 < R := div_pos Real.pi_pos hsqrt_pos
  let F : ℝ → ℝ → M := fun q r ↦ riemannianExp I M p (r • (v + q • w))
  have hF : ∀ q r : ℝ, F q r = riemannianExp I M p (r • (v + q • w)) := fun _ _ ↦ rfl
  have hexp : ∀ z : TangentSpace I p, z ∈ expDomain I M p := fun z ↦ by
    rw [expDomain_eq_univ_of_compactSpace p]; exact mem_univ z
  let J : ∀ r, TangentSpace I (F 0 r) := variationField I F
  have hγ_md : ∀ r, MDifferentiableAt 𝓘(ℝ, ℝ) I (F 0) r := fun r ↦ by
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ ↦ ((0 : ℝ), s)) r :=
      (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffAt
    exact ((contMDiffAt_radialVariation hF (hexp _)).comp r hpair).mdifferentiableAt (by simp)
  have hJ_diff : ∀ r, DifferentiableAt ℝ (sectionCoord ℝ (F := E) (F 0) J (F 0 r)) r := fun r ↦ by
    dsimp only [J]
    rw [variationField_def]
    exact ((contMDiffAt_radialVariation hF (hexp _)).of_le
      (by simp : (2 : ℕ∞ω) ≤ ∞)).differentiableAt_sectionCoord_curveVelocity_fst
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 r))
  have hinner_J : ∀ r : ℝ, inner ℝ (J r) (J r) =
      r ^ 2 * inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) w)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) w) := fun r ↦ by
    have hpt : F 0 r = riemannianExp I M p (r • v) := by simp [F]
    have hval : J r = mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w) :=
      variationField_radialVariation hF (by
        rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p]
        exact mem_univ r)
    have htr : ∀ (x : M) (hx : x = riemannianExp I M p (r • v))
        (a : TangentSpace I x) (b : TangentSpace I (riemannianExp I M p (r • v))),
        (a : E) = (b : E) → inner ℝ a a = inner ℝ b b := by
      rintro x rfl a b hab; rw [hab]
    rw [htr (F 0 r) hpt (J r)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w)) hval]
    let Lr : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
    change inner ℝ (Lr (r • w)) (Lr (r • w)) = r ^ 2 * inner ℝ (Lr w) (Lr w)
    rw [Lr.map_smul r w, real_inner_smul_left, real_inner_smul_right]; ring
  have hnorm_deriv : ∀ r, HasDerivAt (fun s ↦ inner ℝ (J s) (J s))
      (2 * inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) J r) (J r)) r := fun r ↦ by
    have h := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
      (hγ_md r) (hJ_diff r) (hJ_diff r)
    convert h using 1
    rw [real_inner_comm (J r), two_mul]
  let Q : ℝ → ℝ := fun r ↦ inner ℝ (J r) (J r) / Real.sin (Real.sqrt c * r) ^ 2
  have hsin_pos : ∀ r ∈ Ioo 0 R, 0 < Real.sin (Real.sqrt c * r) := fun r hr ↦
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hsqrt_pos hr.1) ((lt_div_iff₀' hsqrt_pos).mp hr.2)
  have hQ_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt Q 0 r := fun r hr ↦ by
    have hsp : Real.sin (Real.sqrt c * r) ≠ 0 := (hsin_pos r hr).ne'
    have hden : HasDerivAt (fun s ↦ Real.sin (Real.sqrt c * s) ^ 2)
        (2 * Real.sin (Real.sqrt c * r) * (Real.cos (Real.sqrt c * r) * Real.sqrt c)) r := by
      have hmul : HasDerivAt (fun s ↦ Real.sqrt c * s) (Real.sqrt c) r := by
        simpa [mul_one] using (hasDerivAt_id r).const_mul (Real.sqrt c)
      have hsin : HasDerivAt (fun s ↦ Real.sin (Real.sqrt c * s))
          (Real.cos (Real.sqrt c * r) * Real.sqrt c) r := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (Real.sqrt c * r)).comp r hmul
      convert hsin.fun_pow 2 using 1
      norm_num
    have hquot := (hnorm_deriv r).fun_div hden (pow_ne_zero 2 hsp)
    have hode : Real.sin (Real.sqrt c * r) • alongCurve (leviCivitaConnection I M) (F 0) J r =
        (Real.sqrt c * Real.cos (Real.sqrt c * r)) • J r :=
      sin_smul_alongCurve_variationField_eq hc hu hHess hup hgradp hv hvw r
    have hinner_ode : Real.sin (Real.sqrt c * r) *
        inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) J r) (J r) =
        Real.sqrt c * Real.cos (Real.sqrt c * r) * inner ℝ (J r) (J r) := by
      simpa only [real_inner_smul_left] using congrArg (fun x ↦ inner ℝ x (J r)) hode
    convert hquot using 1
    have hnum : (2 * inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) J r) (J r)) *
        Real.sin (Real.sqrt c * r) ^ 2 -
        inner ℝ (J r) (J r) *
          (2 * Real.sin (Real.sqrt c * r) * (Real.cos (Real.sqrt c * r) * Real.sqrt c)) = 0 := by
      calc _ = 2 * Real.sin (Real.sqrt c * r) *
              (Real.sin (Real.sqrt c * r) *
                inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) J r) (J r) -
                Real.sqrt c * Real.cos (Real.sqrt c * r) * inner ℝ (J r) (J r)) := by ring
        _ = 0 := by rw [hinner_ode, sub_self, mul_zero]
    rw [hnum, zero_div]
  have hQ_const : ∀ t₁ ∈ Ioo 0 R, ∀ t₂ ∈ Ioo 0 R, Q t₁ = Q t₂ := fun t₁ ht₁ t₂ ht₂ ↦
    (convex_Ioo 0 R).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hQ_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioo hr, (hQ_deriv r hr).hasFDerivAt.fderiv]; ext; simp)
      ht₁ ht₂
  have hlim_inv : Tendsto (fun r : ℝ ↦ (r / Real.sin (Real.sqrt c * r)) ^ 2) (𝓝[>] 0)
      (𝓝 ((Real.sqrt c)⁻¹ ^ 2)) := by
    have hmul : HasDerivAt (fun r : ℝ ↦ Real.sqrt c * r) (Real.sqrt c) 0 := by
      simpa [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt c)
    have hd : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.sqrt c * r)) (Real.sqrt c) 0 := by
      simpa only [Function.comp_def, mul_zero, Real.cos_zero, one_mul] using
        (Real.hasDerivAt_sin (Real.sqrt c * 0)).comp 0 hmul
    have hratio : Tendsto (fun r : ℝ ↦ Real.sin (Real.sqrt c * r) / r) (𝓝[>] 0)
        (𝓝 (Real.sqrt c)) := by
      simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero_right
    exact ((hratio.inv₀ hsqrt_pos.ne').pow 2).congr fun r ↦ by rw [inv_div]
  have hcont_inner : Continuous (fun r : ℝ ↦
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) w)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) w)) := by
    have hcd := (contDiffOn_inner_angular_riemannianExp (I := I) p w).continuousOn
    rw [expDomain_eq_univ_of_compactSpace p, continuousOn_univ] at hcd
    exact hcd.comp (continuous_id.smul continuous_const)
  have hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 (‖w‖ ^ 2 / c)) := by
    have hval0 : inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) w)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) w) = ‖w‖ ^ 2 := by
      rw [zero_smul, mfderiv_riemannianExp_apply_zero, riemannianExp_zero,
        real_inner_self_eq_norm_sq]
    have hprod :=
      hlim_inv.mul (hval0 ▸ hcont_inner.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [show (Real.sqrt c)⁻¹ ^ 2 * ‖w‖ ^ 2 = ‖w‖ ^ 2 / c by
      rw [inv_pow, Real.sq_sqrt hc.le, div_eq_inv_mul]] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
    dsimp only [Q]
    rw [hinner_J r]; ring
  have hmain : ∀ t ∈ Ioo 0 R,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ ^ 2 =
        curvatureSine (c * t ^ 2) 1 ^ 2 * ‖w‖ ^ 2 := fun t ht ↦ by
    have hQt : Q t = ‖w‖ ^ 2 / c := tendsto_nhds_unique
      (tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr; exact hQ_const t ht r hr))
      hQ_lim
    have hJsq : t ^ 2 * ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ ^ 2 =
        Real.sin (Real.sqrt c * t) ^ 2 * (‖w‖ ^ 2 / c) := by
      have h1 : inner ℝ (J t) (J t) = Real.sin (Real.sqrt c * t) ^ 2 * (‖w‖ ^ 2 / c) :=
        ((div_eq_iff (pow_ne_zero 2 (hsin_pos t ht).ne')).mp hQt).trans (mul_comm _ _)
      have h2 := hinner_J t
      rw [real_inner_self_eq_norm_sq] at h1
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
      linarith
    have hcs : curvatureSine (c * t ^ 2) 1 = Real.sin (Real.sqrt c * t) / (Real.sqrt c * t) := by
      rw [curvatureSine_of_pos (mul_pos hc (pow_pos ht.1 2)), mul_one,
        Real.sqrt_mul hc.le, Real.sqrt_sq ht.1.le]
    rw [hcs, div_pow, mul_pow, Real.sq_sqrt hc.le]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.1.ne'
    have hc_ne : c ≠ 0 := hc.ne'
    apply mul_left_cancel₀ ht2
    calc t ^ 2 * ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w‖ ^ 2
        = Real.sin (Real.sqrt c * t) ^ 2 * (‖w‖ ^ 2 / c) := hJsq
      _ = t ^ 2 * (Real.sin (Real.sqrt c * t) ^ 2 / (c * t ^ 2) * ‖w‖ ^ 2) := by
          field_simp [ht.1.ne', ht2, hc_ne]
  refine ⟨hmain, ?_⟩
  have hlim_zero : Tendsto (fun r : ℝ ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) w‖ ^ 2) (𝓝[<] R) (𝓝 0) := by
    have hden : Real.sqrt c * R ≠ 0 := (mul_pos hsqrt_pos hR_pos).ne'
    have hrhs_cont : ContinuousAt (fun r : ℝ ↦
        (Real.sin (Real.sqrt c * r) / (Real.sqrt c * r)) ^ 2 * ‖w‖ ^ 2) R := by
      fun_prop (disch := assumption)
    have hrhs_val : (Real.sin (Real.sqrt c * R) / (Real.sqrt c * R)) ^ 2 * ‖w‖ ^ 2 = 0 := by
      rw [mul_div_cancel₀ Real.pi hsqrt_pos.ne', Real.sin_pi, zero_div, zero_pow two_ne_zero,
        zero_mul]
    rw [← hrhs_val]
    refine (hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hR_pos] with r hr
    rw [hmain r hr, curvatureSine_of_pos (mul_pos hc (pow_pos hr.1 2)), mul_one,
      Real.sqrt_mul hc.le, Real.sqrt_sq hr.1.le]
  have hcont_norm : ContinuousAt (fun r : ℝ ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) w‖ ^ 2) R := by
    simpa only [real_inner_self_eq_norm_sq] using hcont_inner.continuousAt
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (tendsto_nhds_unique (hcont_norm.tendsto.mono_left nhdsWithin_le_nhds) hlim_zero))

/-- On `Metric.ball 0 (π / √c)`, the pullback of the Riemannian metric by `exp_p` agrees with the
constant-curvature-`c` model formula for every pair of tangent vectors. -/
private theorem inner_mfderiv_riemannianExp_eq_model {c : ℝ} (hc : 0 < c) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hHess : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = -c * u x * inner ℝ a b)
    {p : M} (hup : u p = 1) (hgradp : mgradient I u p = 0)
    {z : TangentSpace I p} (hz : ‖z‖ < Real.pi / Real.sqrt c)
    (w₁ w₂ : TangentSpace I p) :
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₁)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₂) =
      inner ℝ ((ℝ ∙ z).starProjection w₁) ((ℝ ∙ z).starProjection w₂) +
        curvatureSine (c * ‖z‖ ^ 2) 1 ^ 2 *
          inner ℝ (w₁ - (ℝ ∙ z).starProjection w₁) (w₂ - (ℝ ∙ z).starProjection w₂) := by
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p z) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z
  have hexp : z ∈ expDomain I M p := by
    rw [expDomain_eq_univ_of_compactSpace p]; exact mem_univ z
  have hnorm_orth : ∀ w : TangentSpace I p, inner ℝ w z = 0 →
      ‖L w‖ ^ 2 = curvatureSine (c * ‖z‖ ^ 2) 1 ^ 2 * ‖w‖ ^ 2 := fun w hw ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · have hpt : riemannianExp I M p 0 = p := riemannianExp_zero p
      have hval : (L w : E) = (w : E) := mfderiv_riemannianExp_apply_zero p w
      have htr : ∀ (x : M) (hx : x = p) (a : TangentSpace I x) (b : TangentSpace I p),
          (a : E) = (b : E) → ‖a‖ ^ 2 = ‖b‖ ^ 2 := by
        rintro x rfl a b hab; rw [hab]
      rw [htr _ hpt (L w) w hval]; simp
    · set t := ‖z‖
      have hv : ‖t⁻¹ • z‖ = 1 := norm_smul_inv_norm hz0
      have htv : t • (t⁻¹ • z) = z := smul_inv_smul₀ (norm_pos_iff.mpr hz0).ne' z
      have hvw : inner ℝ (t⁻¹ • z) w = 0 := by
        rw [real_inner_smul_left, real_inner_comm, hw, mul_zero]
      have h := (norm_sq_mfderiv_riemannianExp_of_unit_ortho hc hu hHess hup hgradp hv hvw).1
        t ⟨norm_pos_iff.mpr hz0, hz⟩
      rwa [htv] at h
  have hang : ∀ a b : TangentSpace I p, inner ℝ a z = 0 → inner ℝ b z = 0 →
      inner ℝ (L a) (L b) = curvatureSine (c * ‖z‖ ^ 2) 1 ^ 2 * inner ℝ a b := fun a b ha hb ↦ by
    have hpolar := hnorm_orth (a + b) (by rw [inner_add_left, ha, hb, add_zero])
    rw [L.map_add, norm_add_sq_real, norm_add_sq_real, hnorm_orth a ha, hnorm_orth b hb] at hpolar
    nlinarith only [hpolar]
  have hn (a : TangentSpace I p) : inner ℝ (a - (ℝ ∙ z).starProjection a) z = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_span_singleton_self z)
  have hp (a : TangentSpace I p) : (ℝ ∙ z).starProjection a = (inner ℝ z a / ‖z‖ ^ 2) • z := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (Submodule.starProjection_singleton (𝕜 := ℝ) (v := z) a)
  have hrad (a : TangentSpace I p) : inner ℝ (L z) (L a) = inner ℝ z a :=
    inner_mfderiv_riemannianExp_radial hexp
  have hcross : ∀ a b : TangentSpace I p,
      inner ℝ (L ((ℝ ∙ z).starProjection a)) (L (b - (ℝ ∙ z).starProjection b)) = 0 := fun a b ↦ by
    rw [hp a, L.map_smul, real_inner_smul_left, hrad,
      real_inner_comm (b - (ℝ ∙ z).starProjection b) z, hn b, mul_zero]
  have hradp : inner ℝ (L ((ℝ ∙ z).starProjection w₁)) (L ((ℝ ∙ z).starProjection w₂)) =
      inner ℝ ((ℝ ∙ z).starProjection w₁) ((ℝ ∙ z).starProjection w₂) := by
    rw [hp w₁, hp w₂, L.map_smul, L.map_smul, real_inner_smul_left, real_inner_smul_right,
      hrad, real_inner_smul_left, real_inner_smul_right]
  change inner ℝ (L w₁) (L w₂) = _
  conv_lhs =>
    rw [← add_sub_cancel ((ℝ ∙ z).starProjection w₁) w₁,
      ← add_sub_cancel ((ℝ ∙ z).starProjection w₂) w₂]
  rw [L.map_add, L.map_add, inner_add_left, inner_add_right, inner_add_right, hradp,
    hcross w₁ w₂, real_inner_comm (L ((ℝ ∙ z).starProjection w₂))
      (L (w₁ - (ℝ ∙ z).starProjection w₁)), hcross w₂ w₁,
    hang _ _ (hn w₁) (hn w₂), add_zero, zero_add]

end JacobiMetric

/-! ### 3. Antipodal collapse, curvature transfer, and normalization -/

section CurvatureAndAntipode

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A smooth curve `σ : ℝ → M` whose velocity vanishes everywhere is constant. -/
private theorem constant_of_mfderiv_eq_zero {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ)
    (hzero : ∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ) I σ s 1 = 0) (s : ℝ) : σ s = σ 0 := by
  let S : Set ℝ := {r : ℝ | σ r = σ 0}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    let e := extChartAt I (σ r)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (hσ.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (σ r)))
    refine Filter.mem_of_superset (Metric.ball_mem_nhds r hε) fun t ht ↦ ?_
    have hdiff : ∀ x ∈ Metric.ball r ε, HasDerivAt (e ∘ σ) 0 x := fun x hx ↦ by
      have hmd_e : MDifferentiableAt I 𝓘(ℝ, E) e (σ x) :=
        mdifferentiableAt_extChartAt (by rw [← extChartAt_source (I := I)]; exact hball hx)
      have hd := TauCeti.Manifold.hasDerivAt_comp_curve hmd_e
        (hasMFDerivAt_curveVelocity (hσ.mdifferentiableAt (by simp)))
      have hz : curveVelocity I σ x = 0 := by rw [curveVelocity_apply]; exact hzero x
      rwa [hz, map_zero] at hd
    have heq : (e ∘ σ) t = (e ∘ σ) r :=
      (convex_ball r ε).is_const_of_fderivWithin_eq_zero
        (fun x hx ↦ (hdiff x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hx, (hdiff x hx).hasFDerivAt.fderiv]
          ext; simp)
        ht (Metric.mem_ball_self hε)
    have h1 := congrArg e.symm heq
    rw [Function.comp_apply, Function.comp_apply, e.left_inv (hball ht),
      e.left_inv (hball (Metric.mem_ball_self hε))] at h1
    exact h1.trans hr
  have hS_univ : S = univ :=
    IsClopen.eq_univ ⟨isClosed_eq hσ.continuous continuous_const, hS_open⟩ ⟨0, rfl⟩
  change s ∈ S
  rw [hS_univ]
  exact mem_univ s

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- In dimension `n ≥ 2`, all unit-speed geodesics leaving `p` meet at a single antipodal point
at distance `π / √c`. -/
private theorem riemannianExp_pi_div_sqrt_eq_const (hn : 2 ≤ Module.finrank ℝ E)
    {c : ℝ} (hc : 0 < c) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hHess : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = -c * u x * inner ℝ a b)
    {p : M} (hup : u p = 1) (hgradp : mgradient I u p = 0)
    {v₁ v₂ : TangentSpace I p} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    riemannianExp I M p ((Real.pi / Real.sqrt c) • v₁) =
      riemannianExp I M p ((Real.pi / Real.sqrt c) • v₂) := by
  have hexp : ∀ z : TangentSpace I p, z ∈ expDomain I M p := fun z ↦ by
    rw [expDomain_eq_univ_of_compactSpace p]; exact mem_univ z
  have hpair : ∃ (e : TangentSpace I p) (θ : ℝ),
      ‖e‖ = 1 ∧ inner ℝ v₁ e = 0 ∧ v₂ = Real.cos θ • v₁ + Real.sin θ • e := by
    let w := v₂ - inner ℝ v₁ v₂ • v₁
    have hw_orth : inner ℝ v₁ w = 0 := by
      dsimp only [w]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv₁, one_pow,
        mul_one, sub_self]
    by_cases hw0 : w = 0
    · have hdim_orth : 0 < Module.finrank ℝ (ℝ ∙ v₁)ᗮ := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₁)
        have hspan : Module.finrank ℝ (ℝ ∙ v₁) = 1 :=
          finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hv₁]; norm_num))
        have hT : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
          TauCeti.finrank_tangentSpace p
        omega
      have hne_bot : (ℝ ∙ v₁)ᗮ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim_orth; omega
      obtain ⟨e₀, he₀_mem, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      let e := ‖e₀‖⁻¹ • e₀
      have he_norm : ‖e‖ = 1 := norm_smul_inv_norm he₀_ne
      have he_orth : inner ℝ v₁ e = 0 := by
        rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp he₀_mem,
          mul_zero]
      have hv₂_eq : v₂ = inner ℝ v₁ v₂ • v₁ := sub_eq_zero.mp hw0
      have hsq : inner ℝ v₁ v₂ ^ 2 = 1 := by
        have h1 := congrArg (fun x ↦ ‖x‖ ^ 2) hv₂_eq
        rw [hv₂, one_pow, norm_smul, hv₁, mul_one, Real.norm_eq_abs, sq_abs] at h1
        exact h1.symm
      rcases sq_eq_one_iff.mp hsq with hpos | hneg
      · refine ⟨e, 0, he_norm, he_orth, ?_⟩
        rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, hv₂_eq, hpos, one_smul]
      · refine ⟨e, Real.pi, he_norm, he_orth, ?_⟩
        rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, hv₂_eq, hneg]
    · let e := ‖w‖⁻¹ • w
      have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hw0
      have he_orth : inner ℝ v₁ e = 0 := by rw [real_inner_smul_right, hw_orth, mul_zero]
      let θ := Real.arccos (inner ℝ v₁ v₂)
      have habs : |inner ℝ v₁ v₂| ≤ 1 := by
        simpa only [hv₁, hv₂, mul_one] using abs_real_inner_le_norm v₁ v₂
      have hcos : Real.cos θ = inner ℝ v₁ v₂ :=
        Real.cos_arccos (neg_le_of_abs_le habs) (le_of_abs_le habs)
      have hsin_nonneg : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
      have hw_sq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
        have h1 : ‖w‖ ^ 2 = 1 - inner ℝ v₁ v₂ ^ 2 := by
          dsimp only [w]
          rw [norm_sub_sq_real, hv₂, one_pow, norm_smul, hv₁, mul_one, Real.norm_eq_abs, sq_abs,
            real_inner_smul_right, real_inner_comm v₂ v₁]; ring
        rw [h1, ← hcos, Real.sin_sq]
      have hsin_eq : Real.sin θ = ‖w‖ := by
        rw [← Real.sqrt_sq hsin_nonneg, ← hw_sq, Real.sqrt_sq (norm_nonneg w)]
      refine ⟨e, θ, he_norm, he_orth, ?_⟩
      rw [hcos, hsin_eq, smul_inv_smul₀ (norm_ne_zero_iff.mpr hw0)]
      dsimp only [w]; abel
  obtain ⟨e, θ, he_norm, he_orth, hv₂_eq⟩ := hpair
  let R := Real.pi / Real.sqrt c
  let α : ℝ → TangentSpace I p := fun s ↦ Real.cos (θ * s) • v₁ + Real.sin (θ * s) • e
  let σ : ℝ → M := fun s ↦ riemannianExp I M p (R • α s)
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := fun s ↦
    (contMDiffAt_riemannianExp (hexp (R • α s))).comp s
      (contMDiff_iff_contDiff.mpr (by dsimp only [α]; fun_prop)).contMDiffAt
  have hα_norm : ∀ s, ‖α s‖ = 1 := fun s ↦ by
    have hsq : ‖α s‖ ^ 2 = 1 := by
      dsimp only [α]
      rw [norm_add_sq_real, norm_smul, norm_smul, hv₁, he_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, he_orth, mul_zero, mul_zero, mul_zero,
        add_zero, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (α s)]
  have hσ_zero : ∀ s, mfderiv 𝓘(ℝ, ℝ) I σ s 1 = 0 := fun s ↦ by
    set α' := (-(θ * Real.sin (θ * s))) • v₁ + (θ * Real.cos (θ * s)) • e
    have hmul : HasDerivAt (fun r ↦ θ * r) θ s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul θ
    have h1 : HasDerivAt (fun r ↦ Real.cos (θ * r)) (-(θ * Real.sin (θ * s))) s := by
      have hc1 : HasDerivAt (fun r ↦ Real.cos (θ * r)) (-Real.sin (θ * s) * θ) s := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_cos (θ * s)).comp s hmul
      convert hc1 using 1; ring
    have h2 : HasDerivAt (fun r ↦ Real.sin (θ * r)) (θ * Real.cos (θ * s)) s := by
      have hs1 : HasDerivAt (fun r ↦ Real.sin (θ * r)) (Real.cos (θ * s) * θ) s := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (θ * s)).comp s hmul
      convert hs1 using 1; ring
    have hRα : HasDerivAt (fun r ↦ R • α r) (R • α') s :=
      ((h1.smul_const v₁).fun_add (h2.smul_const e)).const_smul R
    have hmd1 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (R • α s) :=
      (contMDiffAt_riemannianExp (hexp (R • α s))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply s hmd1 hRα.differentiableAt.mdifferentiableAt
      (1 : TangentSpace 𝓘(ℝ, ℝ) s)
    change mfderiv 𝓘(ℝ, ℝ) I (riemannianExp I M p ∘ fun r ↦ R • α r) s
      (1 : TangentSpace 𝓘(ℝ, ℝ) s) = 0
    refine hcomp.trans ?_
    have hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun r ↦ R • α r) s
        (1 : TangentSpace 𝓘(ℝ, ℝ) s) = R • α' := by
      rw [mfderiv_eq_fderiv, hRα.hasFDerivAt.fderiv]
      exact one_smul ℝ (R • α')
    let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (R • α s)) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (R • α s)
    have happly : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (R • α s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun r ↦ R • α r) s
          (1 : TangentSpace 𝓘(ℝ, ℝ) s)) = L (R • α') :=
      congrArg (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (R • α s)) hv
    rw [happly, L.map_smul]
    have horth : inner ℝ (α s) α' = 0 := by
      dsimp only [α, α']
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv₁, he_norm,
        he_orth, real_inner_comm v₁ e, he_orth]
      ring
    have hzero_α' : L α' = 0 :=
      (norm_sq_mfderiv_riemannianExp_of_unit_ortho hc hu hHess hup hgradp (hα_norm s) horth).2
    rw [hzero_α', smul_zero]
  simpa only [σ, α, mul_one, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
    add_zero, ← hv₂_eq] using (constant_of_mfderiv_eq_zero hσ_smooth hσ_zero 1).symm

/-- Pulling back the model sphere's normal ball via `exp_p ∘ L ∘ log_{p_S}` gives a local
Riemannian isometry onto `exp_p '' Metric.ball 0 (π / √c)`, transferring constant sectional
curvature `c` to every point in that image. -/
private theorem hasSectionalCurvatureAt_of_exp_metric_eq_model
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    {p : M} {pS : N} {c : ℝ}
    (hK_N : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (hU_N : IsNormalDomain J N pS (Metric.ball 0 (Real.pi / Real.sqrt c)))
    (hmetric : ∀ z : TangentSpace I p, ‖z‖ < Real.pi / Real.sqrt c →
      ∀ w₁ w₂ : TangentSpace I p,
        inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₁)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w₂) =
          inner ℝ ((ℝ ∙ z).starProjection w₁) ((ℝ ∙ z).starProjection w₂) +
            curvatureSine (c * ‖z‖ ^ 2) 1 ^ 2 *
              inner ℝ (w₁ - (ℝ ∙ z).starProjection w₁) (w₂ - (ℝ ∙ z).starProjection w₂))
    {x : M} (hx : x ∈ riemannianExp I M p '' Metric.ball 0 (Real.pi / Real.sqrt c)) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x c := by
  let R := Real.pi / Real.sqrt c
  let U : TopologicalSpace.Opens N := ⟨riemannianExp J N pS '' Metric.ball 0 R, hU_N.isOpen_image⟩
  have hfin : Module.finrank ℝ (TangentSpace J pS) = Module.finrank ℝ (TangentSpace I p) := by
    rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, hdim]
  let L : TangentSpace J pS ≃ₗᵢ[ℝ] TangentSpace I p :=
    (stdOrthonormalBasis ℝ (TangentSpace J pS)).repr.trans
      (((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hfin.symm)).repr.symm)
  let logS : N → TangentSpace J pS := riemannianLog J N pS (Metric.ball 0 R)
  let Φ : U → M := fun y ↦ riemannianExp I M p (L (logS y.1))
  have hexpM : ∀ z : TangentSpace I p, z ∈ expDomain I M p := fun z ↦ by
    rw [expDomain_eq_univ_of_compactSpace p]; exact mem_univ z
  have hΦ_smooth : ContMDiff J I ∞ Φ := fun y ↦
    (contMDiffAt_riemannianExp (hexpM _)).comp y
      (L.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp y
        ((hU_N.contMDiffOn_riemannianLog.contMDiffAt (hU_N.isOpen_image.mem_nhds y.2)).comp y
          (contMDiff_subtype_val y)))
  have hΦ_inner : ∀ (y : U) (u₁ u₂ : TangentSpace J y),
      inner ℝ (mfderiv J I Φ y u₁) (mfderiv J I Φ y u₂) = inner ℝ u₁ u₂ := fun y u₁ u₂ ↦ by
    set zS : TangentSpace J pS := logS y.1
    have hzS_mem : zS ∈ Metric.ball (0 : TangentSpace J pS) R := riemannianLog_mem y.2
    have hy_eq : riemannianExp J N pS zS = y.1 := riemannianExp_riemannianLog y.2
    have hmd_val : MDifferentiableAt J J (Subtype.val : U → N) y :=
      (contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp)
    have hmd_log : MDifferentiableAt J 𝓘(ℝ, TangentSpace J pS) logS y.1 :=
      hU_N.mdifferentiableAt_riemannianLog y.2
    have hmd_L : MDifferentiableAt 𝓘(ℝ, TangentSpace J pS) 𝓘(ℝ, TangentSpace I p) L zS :=
      (L.toContinuousLinearEquiv.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    have hmd_exp : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (L zS) :=
      (contMDiffAt_riemannianExp (hexpM _)).mdifferentiableAt (by simp)
    have hmf : ∀ u : TangentSpace J y, mfderiv J I Φ y u =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (L zS)
          (L (mfderiv J 𝓘(ℝ, TangentSpace J pS) logS y.1
            (mfderiv J J (Subtype.val : U → N) y u) : TangentSpace J pS)) := fun u ↦ by
      have h1 := mfderiv_comp_apply y (hmd_exp.comp zS hmd_L) (hmd_log.comp y hmd_val) u
      have h2 := mfderiv_comp_apply zS hmd_exp hmd_L
        (mfderiv J 𝓘(ℝ, TangentSpace J pS) (logS ∘ Subtype.val) y u)
      have h3 := mfderiv_comp_apply y hmd_log hmd_val u
      have hL : mfderiv 𝓘(ℝ, TangentSpace J pS) 𝓘(ℝ, TangentSpace I p) L zS
          (mfderiv J 𝓘(ℝ, TangentSpace J pS) logS y.1
            (mfderiv J J (Subtype.val : U → N) y u)) =
          L (mfderiv J 𝓘(ℝ, TangentSpace J pS) logS y.1
            (mfderiv J J (Subtype.val : U → N) y u) : TangentSpace J pS) := by
        change mfderiv 𝓘(ℝ, TangentSpace J pS) 𝓘(ℝ, TangentSpace I p)
          (L.toContinuousLinearMap : TangentSpace J pS → TangentSpace I p) zS _ = _
        rw [mfderiv_eq_fderiv, L.toContinuousLinearMap.fderiv]; rfl
      refine (h1.trans h2).trans ?_
      rw [h3]
      exact congrArg (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (L zS)) hL
    let w₁ : TangentSpace J pS :=
      mfderiv J 𝓘(ℝ, TangentSpace J pS) logS y.1 (mfderiv J J (Subtype.val : U → N) y u₁)
    let w₂ : TangentSpace J pS :=
      mfderiv J 𝓘(ℝ, TangentSpace J pS) logS y.1 (mfderiv J J (Subtype.val : U → N) y u₂)
    have hmf1 : mfderiv J I Φ y u₁ =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (L zS) (L w₁) := hmf u₁
    have hmf2 : mfderiv J I Φ y u₂ =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (L zS) (L w₂) := hmf u₂
    rw [hmf1, hmf2, hmetric (L zS) (by rw [L.norm_map]; exact mem_ball_zero_iff.mp hzS_mem)]
    have hproj : ∀ w : TangentSpace J pS,
        (ℝ ∙ L zS).starProjection (L w) = L ((ℝ ∙ zS).starProjection w) := fun w ↦ by
      have hp1 : (ℝ ∙ L zS).starProjection (L w) = (inner ℝ (L zS) (L w) / ‖L zS‖ ^ 2) • L zS := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          (Submodule.starProjection_singleton (𝕜 := ℝ) (v := L zS) (L w))
      have hp2 : (ℝ ∙ zS).starProjection w = (inner ℝ zS w / ‖zS‖ ^ 2) • zS := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          (Submodule.starProjection_singleton (𝕜 := ℝ) (v := zS) w)
      rw [hp1, hp2, L.inner_map_map, L.norm_map, L.map_smul]
    rw [hproj w₁, hproj w₂, ← L.map_sub, ← L.map_sub, L.inner_map_map, L.inner_map_map, L.norm_map,
      ← inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (hU_N.subset_expDomain hzS_mem)
        (fun t _ ↦ hK_N.hasSectionalCurvatureAt _) w₁ w₂]
    have hinner_N : inner ℝ
        (mfderiv 𝓘(ℝ, TangentSpace J pS) J (riemannianExp J N pS) zS w₁)
        (mfderiv 𝓘(ℝ, TangentSpace J pS) J (riemannianExp J N pS) zS w₂) =
        inner ℝ (mfderiv J J (Subtype.val : U → N) y u₁)
          (mfderiv J J (Subtype.val : U → N) y u₂) := by
      have hinv := hU_N.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hzS_mem
      have htr : ∀ (q : N) (hq : riemannianExp J N pS zS = q)
          (a₁ a₂ : TangentSpace J q),
          inner ℝ
            (mfderiv 𝓘(ℝ, TangentSpace J pS) J (riemannianExp J N pS) zS
              (mfderiv J 𝓘(ℝ, TangentSpace J pS) logS q a₁))
            (mfderiv 𝓘(ℝ, TangentSpace J pS) J (riemannianExp J N pS) zS
              (mfderiv J 𝓘(ℝ, TangentSpace J pS) logS q a₂)) =
            inner ℝ a₁ a₂ := by
        rintro q rfl a₁ a₂
        have h1 : mfderiv 𝓘(ℝ, TangentSpace J pS) J (riemannianExp J N pS) zS
            (mfderiv J 𝓘(ℝ, TangentSpace J pS) logS (riemannianExp J N pS zS) a₁) = a₁ :=
          DFunLike.congr_fun hinv a₁
        have h2 : mfderiv 𝓘(ℝ, TangentSpace J pS) J (riemannianExp J N pS) zS
            (mfderiv J 𝓘(ℝ, TangentSpace J pS) logS (riemannianExp J N pS zS) a₂) = a₂ :=
          DFunLike.congr_fun hinv a₂
        rw [h1, h2]
      exact htr y.1 hy_eq
        (mfderiv J J (Subtype.val : U → N) y u₁) (mfderiv J J (Subtype.val : U → N) y u₂)
    rw [hinner_N, inner_tangentSpace_open U y u₁ u₂, mfderiv_subtype_val (I := J) y]
    rfl
  have hΦ_isom : IsLocalRiemannianIsometry J I Φ :=
    { contMDiff := hΦ_smooth
      isInvertible_mfderiv := fun y ↦ by
        have hinj : Injective (mfderiv J I Φ y) := fun a b hab ↦ by
          have hsub : inner ℝ (a - b) (a - b) = 0 := by
            rw [← hΦ_inner y (a - b) (a - b), map_sub, hab, sub_self, inner_zero_left]
          exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hsub)
        have hfin_y : Module.finrank ℝ (TangentSpace J y) =
            Module.finrank ℝ (TangentSpace I (Φ y)) := by
          rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, hdim]
        let e : TangentSpace J y ≃ₗ[ℝ] TangentSpace I (Φ y) :=
          LinearEquiv.ofBijective _ ⟨hinj,
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_y).mp hinj⟩
        exact ⟨e.toContinuousLinearEquiv, by ext v; rfl⟩
      inner_mfderiv := hΦ_inner }
  have hval_isom : IsLocalRiemannianIsometry J J (Subtype.val : U → N) :=
    { contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun y ↦ ⟨tangentSpaceOpenEquiv (I := J) y,
        (mfderiv_subtype_val (I := J) y).symm⟩
      inner_mfderiv := fun y v w ↦ by
        rw [mfderiv_subtype_val (I := J) y, inner_tangentSpace_open U y v w]; rfl }
  obtain ⟨z, hz, rfl⟩ := hx
  have hzS : L.symm z ∈ Metric.ball (0 : TangentSpace J pS) R := by
    rw [mem_ball_zero_iff, L.symm.norm_map]; exact mem_ball_zero_iff.mp hz
  let y : U := ⟨riemannianExp J N pS (L.symm z), mem_image_of_mem _ hzS⟩
  have hΦy : Φ y = riemannianExp I M p z := by
    dsimp only [Φ, logS, y]; rw [hU_N.riemannianLog_riemannianExp hzS, L.apply_symm_apply]
  rw [← hΦy, CovariantDerivative.hasSectionalCurvatureAt_iff]
  intro u₁ u₂ hli
  obtain ⟨eΦ, heΦ⟩ := hΦ_isom.exists_linearIsometryEquiv_eq_mfderiv y
  set a₁ := eΦ.symm u₁
  set a₂ := eΦ.symm u₂
  have hu₁ : mfderiv J I Φ y a₁ = u₁ := by rw [← heΦ, eΦ.apply_symm_apply]
  have hu₂ : mfderiv J I Φ y a₂ = u₂ := by rw [← heΦ, eΦ.apply_symm_apply]
  rw [← hu₁, ← hu₂, hΦ_isom.sectionalCurvature_mfderiv y a₁ a₂,
    ← hval_isom.sectionalCurvature_mfderiv y a₁ a₂]
  have hli_a : LinearIndependent ℝ ![a₁, a₂] := by
    have hcomp : eΦ.symm.toLinearMap ∘ ![u₁, u₂] = ![a₁, a₂] := by ext i; fin_cases i <;> rfl
    rw [← hcomp]
    exact hli.map' eΦ.symm.toLinearMap (LinearEquiv.ker eΦ.symm.toLinearEquiv)
  obtain ⟨eV, heV⟩ := hval_isom.exists_linearIsometryEquiv_eq_mfderiv y
  have hli_v : LinearIndependent ℝ ![mfderiv J J (Subtype.val : U → N) y a₁,
      mfderiv J J (Subtype.val : U → N) y a₂] := by
    have hcomp : eV.toLinearMap ∘ ![a₁, a₂] =
        ![mfderiv J J (Subtype.val : U → N) y a₁, mfderiv J J (Subtype.val : U → N) y a₂] := by
      ext i; fin_cases i <;> exact heV _
    rw [← hcomp]
    exact hli_a.map' eV.toLinearMap (LinearEquiv.ker eV.toLinearEquiv)
  exact (hK_N.hasSectionalCurvatureAt y.1).sectionalCurvature_eq _ _ hli_v

omit [I.Boundaryless] [CompactSpace M] in
/-- Constant sectional curvature `c` on a dense subset extends by continuity to all of `M`. -/
private theorem hasSectionalCurvatureAt_of_dense {S : Set M} (hS : Dense S) {c : ℝ}
    (hK : ∀ x ∈ S, (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x c) (x : M) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x c := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [CovariantDerivative.hasSectionalCurvatureAt_iff]
  intro u v huv
  obtain ⟨U, hU, hUx⟩ :=
    FiberBundle.exists_contMDiff_section_eq (V := fun y : M ↦ TangentSpace I y) I E ∞ u
  obtain ⟨V, hV, hVx⟩ :=
    FiberBundle.exists_contMDiff_section_eq (V := fun y : M ↦ TangentSpace I y) I E ∞ v
  have hK_cont : ContinuousAt
      (fun y : M ↦ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y (U y) (V y)) x :=
    ((leviCivitaConnection I M).contMDiffAt_sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (n := (⊤ : ℕ∞))
      ((hU x).of_le (by simp)) ((hV x).of_le (by simp))
      (by simpa [hUx, hVx] using huv)).continuousAt
  let G : M → ℝ := fun y ↦
    inner ℝ (U y) (U y) * inner ℝ (V y) (V y) - inner ℝ (U y) (V y) ^ 2
  have huu : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (U y) (U y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      (hU x) (hU x)
  have hvv : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (V y) (V y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      (hV x) (hV x)
  have huv' : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (U y) (V y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      (hU x) (hV x)
  have hG_cont : ContinuousAt G x :=
    (huu.continuousAt.mul hvv.continuousAt).sub (huv'.continuousAt.pow 2)
  have hGx : G x ≠ 0 := by
    dsimp only [G]; rw [hUx, hVx, ← Matrix.real_det_gram_fin_two]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr huv
  have _ : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hS x)
  have hev : ∀ᶠ y in 𝓝[S] x,
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) y (U y) (V y) = c := by
    filter_upwards [nhdsWithin_le_nhds (hG_cont.eventually_ne hGx), self_mem_nhdsWithin] with
      y hyG hyS
    exact (hK y hyS).sectionalCurvature_eq (U y) (V y)
      ((Matrix.det_gram_ne_zero_iff_linearIndependent).mp
        (by rw [Matrix.real_det_gram_fin_two]; exact hyG))
  have hval := tendsto_nhds_unique (hK_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  rwa [hUx, hVx] at hval

/-- Every non-constant smooth solution `f` of `Hess f = -c f g` (`c > 0`) on a closed connected
manifold attains a strictly positive maximum `f(p) > 0`, so `u = f / f(p)` satisfies `u(p) = 1`,
`grad u(p) = 0`, and `Hess u = -c u g`. -/
private theorem exists_normalized_max_of_hessian_eq [ConnectedSpace M]
    (hn : 0 < Module.finrank ℝ E) {c : ℝ} (hc : 0 < c)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hnc : ∃ x y : M, f x ≠ f y)
    (hHess : ∀ (x : M) (a b : TangentSpace I x), hessian I f x a b = -c * f x * inner ℝ a b) :
    ∃ (p : M) (u : M → ℝ),
      ContMDiff I 𝓘(ℝ) ∞ u ∧ u p = 1 ∧ mgradient I u p = 0 ∧
        ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = -c * u x * inner ℝ a b := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hlap : ∀ x : M, laplaceBeltrami I f x = -(Module.finrank ℝ E : ℝ) * c * f x := fun x ↦ by
    rw [laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (hHess x)]; ring
  have hint_f : ∫ x, f x ∂riemannianVolume I M = 0 := by
    have h1 : (-(Module.finrank ℝ E : ℝ) * c) * ∫ x, f x ∂riemannianVolume I M = 0 := by
      rw [← integral_const_mul]
      simpa only [hlap, mul_assoc] using
        integral_laplaceBeltrami_eq_zero (hf.of_le (by simp)) (.of_compactSpace _)
    have hcoeff : -(Module.finrank ℝ E : ℝ) * c ≠ 0 := by
      have hn' : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hn
      nlinarith
    exact (mul_eq_zero.mp h1).resolve_left hcoeff
  have hex_pos : ∃ x₀ : M, 0 < f x₀ := by
    by_contra hle
    push Not at hle
    have hneg_cont : Continuous (fun x ↦ -f x) := hf.continuous.neg
    have hae : (fun x ↦ -f x) =ᵐ[riemannianVolume I M] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ neg_nonneg.mpr (hle x))
        (hneg_cont.integrable_of_hasCompactSupport (.of_compactSpace _))).mp
        (by rw [integral_neg, hint_f, neg_zero])
    have heq : (fun x ↦ -f x) = 0 :=
      MeasureTheory.Measure.eq_of_ae_eq hae hneg_cont continuous_const
    obtain ⟨x, y, hxy⟩ := hnc
    have hx : f x = 0 := neg_eq_zero.mp (congrFun heq x)
    have hy : f y = 0 := neg_eq_zero.mp (congrFun heq y)
    exact hxy (hx.trans hy.symm)
  obtain ⟨p, -, hpmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.continuousOn
  obtain ⟨x₀, hx₀⟩ := hex_pos
  have hfp_pos : 0 < f p := lt_of_lt_of_le hx₀ (hpmax (mem_univ x₀))
  let u : M → ℝ := fun x ↦ (f p)⁻¹ * f x
  have hmax_u : IsLocalMax u p := Filter.Eventually.of_forall fun x ↦
    mul_le_mul_of_nonneg_left (hpmax (mem_univ x)) (inv_nonneg.mpr hfp_pos.le)
  refine ⟨p, u, contMDiff_const.mul hf, inv_mul_cancel₀ hfp_pos.ne',
    mgradient_eq_zero_iff.mpr (mem_criticalPoints.mp (hmax_u.mem_criticalPoints (I := I))),
    fun x a b ↦ ?_⟩
  change hessian I ((f p)⁻¹ • f) x a b = _
  rw [hessian_smul I (f p)⁻¹ (hf.of_le (by simp)) x a b, hHess x a b]
  dsimp only [u]; ring

end CurvatureAndAntipode

/-! ### 4. Obata's theorem, Lichnerowicz–Obata rigidity, and round-sphere witness -/

section MainTheorems

/-- **Obata's sphere theorem (Obata 1962).** If a closed, connected, boundaryless smooth
Riemannian `n`-manifold (`n ≥ 2`) admits a non-constant smooth function `f : M → ℝ` solving
`Hess f = -c f g` with `c > 0`, then `(M, g)` is globally smoothly isometric to the round
`n`-sphere of radius `1 / √c`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : 0 < c) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hnc : ∃ x y : M, f x ≠ f y)
    (hHess : ∀ (x : M) (u v : TangentSpace I x),
      hessian I f x u v = -c * f x * inner ℝ u v) :
    Nonempty (RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
        (1 / Real.sqrt c) (one_div_pos.mpr (Real.sqrt_pos.mpr hc))))) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have _ : Nontrivial M := by
    obtain ⟨x, y, hxy⟩ := hnc; exact ⟨⟨x, y, fun h ↦ hxy (congrArg f h)⟩⟩
  have hn_pos : 0 < Module.finrank ℝ E := by omega
  obtain ⟨p, u, hu, hup, hgradp, hHess_u⟩ :=
    exists_normalized_max_of_hessian_eq hn_pos hc hf hnc hHess
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let R := Real.pi / Real.sqrt c
  have hR_pos : 0 < R := div_pos Real.pi_pos hsqrt_pos
  have hTnt : Nontrivial (TangentSpace I p) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [TauCeti.finrank_tangentSpace]; exact hn_pos)
  obtain ⟨v₀', hv₀'⟩ := exists_ne (0 : TangentSpace I p)
  let v₀ : TangentSpace I p := ‖v₀'‖⁻¹ • v₀'
  have hv₀ : ‖v₀‖ = 1 := norm_smul_inv_norm hv₀'
  let q : M := riemannianExp I M p (R • v₀)
  have hq_all : ∀ v : TangentSpace I p, ‖v‖ = 1 → riemannianExp I M p (R • v) = q :=
    fun v hv ↦ (riemannianExp_pi_div_sqrt_eq_const hn hc hu hHess_u hup hgradp hv₀ hv).symm
  have huq : u q = -1 := by
    dsimp only [q]
    rw [eval_riemannianExp_smul_eq_cos hc hu hHess_u hup hgradp v₀ R, hv₀, mul_one,
      mul_div_cancel₀ Real.pi hsqrt_pos.ne', Real.cos_pi]
  have hgradq : mgradient I u q = 0 := by
    dsimp only [q]
    rw [mgradient_riemannianExp_smul_eq hc hu hHess_u hup hgradp
        (norm_ne_zero_iff.mp (by rw [hv₀]; norm_num)) R,
      hv₀, mul_one, div_one, mul_div_cancel₀ Real.pi hsqrt_pos.ne', Real.sin_pi, mul_zero,
      neg_zero, zero_smul]
  let u' : M → ℝ := fun x ↦ -u x
  have hu' : ContMDiff I 𝓘(ℝ) ∞ u' := hu.neg
  have hu'q : u' q = 1 := by simp [u', huq]
  have hgrad'q : mgradient I u' q = 0 := by
    have h1 : u' = (-1 : ℝ) • u := funext fun x ↦ by simp [u']
    rw [h1, mgradient_smul, Pi.smul_apply, hgradq, smul_zero]
  have hHess_u' : ∀ (x : M) (a b : TangentSpace I x),
      hessian I u' x a b = -c * u' x * inner ℝ a b := fun x a b ↦ by
    have h1 : u' = (-1 : ℝ) • u := funext fun x ↦ by simp [u']
    rw [h1, hessian_smul I (-1) (hu.of_le (by simp)) x a b, hHess_u x a b]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hperiod : ∀ v : TangentSpace I p, ‖v‖ = 1 →
      riemannianExp I M p ((2 * R) • v) = p := fun v hv ↦ by
    have hmem : ∀ r : ℝ, r ∈ geodesicInterval I M p v := fun r ↦ by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p]
      exact mem_univ r
    have hγR : maximalGeodesic I M p v R = q := by
      rw [← riemannianExp_smul p v R]; exact hq_all v hv
    set wR := curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) R
    have hwR_norm : ‖wR‖ = 1 := by rw [norm_curveVelocityWithin_maximalGeodesic (hmem R), hv]
    have h2R : maximalGeodesic I M p v (2 * R) =
        riemannianExp I M (maximalGeodesic I M p v R) (R • wR) := by
      rw [two_mul, maximalGeodesic_add (hmem R) (hmem (R + R)), riemannianExp_smul]
    have h0R : p = riemannianExp I M (maximalGeodesic I M p v R) (R • (-wR)) :=
      calc p = maximalGeodesic I M p v (R + -R) := by rw [add_neg_cancel, maximalGeodesic_zero]
        _ = maximalGeodesic I M (maximalGeodesic I M p v R) wR (-R) :=
          maximalGeodesic_add (hmem R) (hmem (R + -R))
        _ = riemannianExp I M (maximalGeodesic I M p v R) ((-R) • wR) :=
          (riemannianExp_smul _ _ _).symm
        _ = riemannianExp I M (maximalGeodesic I M p v R) (R • (-wR)) := by
          rw [neg_smul, smul_neg]
    have hstep : riemannianExp I M (maximalGeodesic I M p v R) (R • wR) =
        riemannianExp I M (maximalGeodesic I M p v R) (R • (-wR)) := by
      have hq_step : ∀ (x : M) (hx : x = q) (w : TangentSpace I x), ‖w‖ = 1 →
          riemannianExp I M x (R • w) = riemannianExp I M x (R • (-w)) := by
        rintro x rfl w hw
        exact riemannianExp_pi_div_sqrt_eq_const hn hc hu' hHess_u' hu'q hgrad'q hw
          (by rw [norm_neg, hw])
      exact hq_step _ hγR wR hwR_norm
    rw [riemannianExp_smul p v (2 * R), h2R, hstep, ← h0R]
  have hsub_ball : ({q}ᶜ : Set M) ⊆ riemannianExp I M p '' Metric.ball 0 R := by
    intro x hxq
    obtain ⟨w, hwx, hwnorm⟩ := exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_compactSpace (I := I) p) x
    have hlt : dist p x < R := by
      by_contra hge
      push Not at hge
      rcases hge.eq_or_lt with heq | hgt
      · let v := R⁻¹ • w
        have hv : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hwnorm, ← heq,
            inv_mul_cancel₀ hR_pos.ne']
        exact hxq (mem_singleton_iff.mpr
          (by rw [← hwx, ← smul_inv_smul₀ hR_pos.ne' w, hq_all v hv]))
      · set L := dist p x
        have hL_pos : 0 < L := hR_pos.trans hgt
        let v := L⁻¹ • w
        have hv : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), hwnorm,
            inv_mul_cancel₀ hL_pos.ne']
        have hmem : ∀ r : ℝ, r ∈ geodesicInterval I M p v := fun r ↦ by
          rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p]
          exact mem_univ r
        have hγ_geo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) p v
        have hdist_le : ∀ a b : ℝ, a ≤ b →
            dist (maximalGeodesic I M p v a) (maximalGeodesic I M p v b) ≤ b - a :=
          fun a b hab ↦ by
            have hed : riemannianEDist I (maximalGeodesic I M p v a)
                (maximalGeodesic I M p v b) ≤ ENNReal.ofReal (b - a) := by
              refine (riemannianEDist_le_pathELength
                ((hγ_geo.isGeodesicCurveOn.contMDiffOn.mono (subset_univ _)).of_le (by simp))
                rfl rfl hab).trans_eq ?_
              rw [pathELength_maximalGeodesic (hmem a) (hmem b), ← ofReal_norm, hv,
                ENNReal.ofReal_one, one_mul]
            rw [← IsRiemannianManifold.out (I := I), edist_dist] at hed
            exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).mp hed
        have hγ2R : maximalGeodesic I M p v (2 * R) = p := by
          rw [← riemannianExp_smul, hperiod v hv]
        have hγL : maximalGeodesic I M p v L = x := by
          rw [← riemannianExp_smul, smul_inv_smul₀ hL_pos.ne' w, hwx]
        rcases le_or_gt L (2 * R) with hle2R | hgt2R
        · have hle := hdist_le L (2 * R) hle2R; rw [hγL, hγ2R, dist_comm] at hle; linarith
        · have hle := hdist_le (2 * R) L hgt2R.le; rw [hγ2R, hγL] at hle; linarith
    exact ⟨w, mem_ball_zero_iff.mpr (hwnorm.trans_lt hlt), hwx⟩
  have hK_compl : ∀ x ∈ ({q}ᶜ : Set M),
      (leviCivitaConnection I M).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection I) x c := fun x hx ↦ by
    let d := Module.finrank ℝ E - 1
    have hd1 : d + 1 = Module.finrank ℝ E := Nat.sub_add_cancel (by omega)
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let gS := TauCeti.sphereModelMetric d hc
    let _ : RiemannianBundle (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) y) := ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
          TangentSpace (𝓡 (d + 1)) y) := Bundle.instIsContMDiffRiemannianBundle gS
    let pS : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    exact hasSectionalCurvatureAt_of_exp_metric_eq_model
      (J := 𝓡 (d + 1)) (N := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
      (by rw [finrank_euclideanSpace_fin, hd1])
      (TauCeti.hasConstantSectionalCurvature_sphereModel d hc)
      (TauCeti.isNormalDomain_ball_sphereModel d hc hR_pos le_rfl pS)
      (fun z hz w₁ w₂ ↦ inner_mfderiv_riemannianExp_eq_model hc hu hHess_u hup hgradp hz w₁ w₂)
      (hsub_ball hx)
  have hdense : Dense ({q}ᶜ : Set M) := by
    rw [dense_iff_closure_eq]
    by_contra hne
    have hnot : q ∉ closure ({q}ᶜ : Set M) := fun hq ↦ hne (Set.eq_univ_of_forall fun x ↦ by
      rcases eq_or_ne x q with rfl | hxq
      · exact hq
      · exact subset_closure hxq)
    have hopen : IsOpen ({q} : Set M) := by
      have heq : ({q} : Set M) = (closure ({q}ᶜ : Set M))ᶜ := by
        ext x; constructor
        · rintro rfl; exact hnot
        · intro hx; by_contra hxq; exact hx (subset_closure hxq)
      rw [heq]; exact isClosed_closure.isOpen_compl
    have huniv : ({q} : Set M) = univ := IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩ ⟨q, rfl⟩
    obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial M)
    exact hab ((mem_singleton_iff.mp (huniv ▸ mem_univ a)).trans
      (mem_singleton_iff.mp (huniv ▸ mem_univ b)).symm)
  have hK_all := hasSectionalCurvatureAt_of_dense hdense hK_compl
  have hdist_ge : Real.pi / Real.sqrt c ≤ dist p q := by
    obtain ⟨w, hwq, hwnorm⟩ := exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_compactSpace (I := I) p) q
    have hcos : Real.cos (Real.sqrt c * dist p q) = -1 := by
      have h1 := eval_riemannianExp_smul_eq_cos hc hu hHess_u hup hgradp w 1
      rw [one_smul, hwq, huq, mul_one, hwnorm] at h1; exact h1.symm
    by_contra hlt
    push Not at hlt
    have hθ_lt : Real.sqrt c * dist p q < Real.pi := (lt_div_iff₀' hsqrt_pos).mp hlt
    have hgt : Real.cos Real.pi < Real.cos (Real.sqrt c * dist p q) :=
      Real.strictAntiOn_cos ⟨mul_nonneg hsqrt_pos.le dist_nonneg, hθ_lt.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt
    rw [Real.cos_pi, hcos] at hgt
    exact lt_irrefl _ hgt
  exact TauCeti.Manifold.exists_riemannianIsometry_sphereRoundMetricOfRadius_of_dist_ge
    hn hc hK_all ⟨p, q, hdist_ge⟩

/-- **Lichnerowicz–Obata sphere rigidity theorem (Lichnerowicz 1958; Obata 1962).**
If a closed, connected, boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) satisfies
`Ric ≥ (n - 1) c g` (`c > 0`) and admits a non-constant smooth eigenfunction of the
Laplace–Beltrami operator with `Δ f = -n c f`, then `(M, g)` is globally smoothly isometric
to the round `n`-sphere of radius `1 / √c`. -/
theorem exists_riemannianIsometry_sphereRoundMetricOfRadius_of_ricci_ge_of_eigenfunction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : 0 < c) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hnc : ∃ x y : M, f x ≠ f y)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * c * ‖v‖ ^ 2 ≤
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v)
    (heig : ∀ x : M, laplaceBeltrami I f x = -(Module.finrank ℝ E : ℝ) * c * f x) :
    Nonempty (RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) (n := Module.finrank ℝ E)
        (1 / Real.sqrt c) (one_div_pos.mpr (Real.sqrt_pos.mpr hc))))) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  exact exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq hn hc hf hnc
    (TauCeti.Manifold.hessian_eq_neg_mul_inner_of_laplaceBeltrami_eq_neg_mul hf heig hRic)

/-- **Two-dimensional constant-scalar-curvature eigenfunction rigidity (Bishop–Goldberg 1966).**
If a closed, connected, boundaryless smooth Riemannian surface (`dim M = 2`) has constant positive
scalar curvature `R > 0` and admits a non-constant smooth eigenfunction with `Δ f = -R f`, then
`(M, g)` is globally smoothly isometric to the round `2`-sphere of radius `1 / √(R / 2)`. -/
theorem exists_sphereIsometry_of_finrank_eq_two_of_eigenfunction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 2) {R : ℝ} (hR : 0 < R) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hnc : ∃ x y : M, f x ≠ f y)
    (hScal : ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = R)
    (heig : ∀ x : M, laplaceBeltrami I f x = -R * f x) :
    Nonempty (RiemannianIsometry I (𝓡 2) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (1 / Real.sqrt (R / 2)) (one_div_pos.mpr (Real.sqrt_pos.mpr (half_pos hR)))))) := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * (R / 2) * ‖v‖ ^ 2 ≤
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v := fun x v ↦ by
    have hx : Module.finrank ℝ (TangentSpace I x) = 2 := by
      rw [TauCeti.finrank_tangentSpace, hdim]
    have hsec := (leviCivitaConnection I M).hasSectionalCurvatureAt_scalarCurvature_div_two
      (isMetricCompatible_leviCivitaConnection I) hx
    rw [hScal x] at hsec
    have happ := LinearMap.congr_fun
      (LinearMap.congr_fun (hsec.ricciTensor_eq (torsion_leviCivitaConnection_eq_zero I)) v) v
    simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply,
      real_inner_self_eq_norm_sq, hx] at happ
    rw [happ, hdim]
  have hres := exists_riemannianIsometry_sphereRoundMetricOfRadius_of_ricci_ge_of_eigenfunction
    hdim.ge (half_pos hR) hf hnc hRic (fun x ↦ by rw [heig x, hdim]; ring)
  have hcast : ∀ {n : ℕ} (hn : n = 2),
      Nonempty (RiemannianIsometry I (𝓡 n) M
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
          (1 / Real.sqrt (R / 2)) (one_div_pos.mpr (Real.sqrt_pos.mpr (half_pos hR)))))) →
      Nonempty (RiemannianIsometry I (𝓡 2) M
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
          (1 / Real.sqrt (R / 2)) (one_div_pos.mpr (Real.sqrt_pos.mpr (half_pos hR)))))) := by
    rintro n rfl h; exact h
  exact hcast hdim hres

/-- **Concrete unit-sphere witness for Obata's theorem.** On the round unit sphere
`S^(d + 1) ⊂ ℝ^(d + 2)` (`1 ≤ d`), the coordinate height function `f(x) = x 0` is smooth,
non-constant, and satisfies the Obata Hessian equation `Hess f = -1 · f · g`, jointly inhabiting
all hypotheses of `exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq` at `c = 1`. -/
theorem obata_unitSphere_witness (d : ℕ) (hd : 1 ≤ d) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ := fun x ↦ x.1 0
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) ∧
    ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ f ∧
    (∃ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1, f x ≠ f y) ∧
    (∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
      (u v : TangentSpace (𝓡 (d + 1)) x),
      hessian (𝓡 (d + 1)) f x u v = -1 * f x * inner ℝ u v) ∧
    Nonempty (RiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / Real.sqrt 1) (one_div_pos.mpr (Real.sqrt_pos.mpr one_pos))))) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  let F : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (d + 2))
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ := fun x ↦ x.1 0
  have hf_eq : f = F ∘ (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → _) :=
    rfl
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hf_smooth : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ f :=
    hf_eq ▸ F.contDiff.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)
  have hnc : ∃ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1, f x ≠ f y :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨-(EuclideanSpace.single 0 1), by simp⟩, by
      simp [f]; norm_num⟩
  have hHess : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
      (u v : TangentSpace (𝓡 (d + 1)) x),
      hessian (𝓡 (d + 1)) f x u v = -1 * f x * inner ℝ u v := fun x u v ↦ by
    rw [hf_eq, TauCeti.hessian_comp_coe_sphere (F.contDiff (n := 2)).contDiffAt u v]
    have hDF : fderiv ℝ (F : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) = fun _ ↦ F := by
      ext y z; exact congrArg (fun L ↦ L z) F.fderiv
    rw [hDF, fderiv_const_apply]
    simp only [zero_apply, zero_sub, Function.comp_apply]
    ring
  have hisom := exists_riemannianIsometry_sphereRoundMetricOfRadius_of_hessian_eq
    (I := 𝓡 (d + 1)) hdim one_pos hf_smooth hnc hHess
  have hcast : ∀ {n : ℕ} (hn : n = d + 1),
      Nonempty (RiemannianIsometry (𝓡 (d + 1)) (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
          (1 / Real.sqrt 1) (one_div_pos.mpr (Real.sqrt_pos.mpr one_pos))))) →
      Nonempty (RiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
        (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
          (1 / Real.sqrt 1) (one_div_pos.mpr (Real.sqrt_pos.mpr one_pos))))) := by
    rintro n rfl h; exact h
  exact ⟨hdim, hf_smooth, hnc, hHess, hcast finrank_euclideanSpace_fin hisom⟩

end MainTheorems

end RiemannianGeometry

end
