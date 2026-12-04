/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.SphereVolume
public import PaperLib.Geometry.Riemannian.WarpedBallCalculus
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Analysis.Sobolev.SharpSobolev.SphereSubcriticalRigidity
import PaperLib.Geometry.Riemannian.IsometryLaplacian
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature, Boundary Second Fundamental Form, and Boundary Sphere Isometry of Warped Balls

This module under standard Lean axioms establishes the interior curvature formulas and boundary
Riemannian geometry
of the smooth radially warped closed balls `WarpedClosedBall n hρ` built in
`PaperLib.Geometry.Riemannian.WarpedClosedBall` and
`PaperLib.Geometry.Riemannian.WarpedBallCalculus`:

1. **O'Neill Ricci and radial sectional curvature (`n ≥ 1`)**:
   Transfers the O'Neill Ricci quadratic form and radial sectional curvature from
   `WarpedIntervalSphere` via `isLocalRiemannianIsometry_warpedBallPolarMap` away from the origin,
   proves necessity (`Ric ≥ 0 → ρ'' ≤ 0` on `[0, R]`) and global sufficiency (extending across the
   origin `warpedClosedBallOrigin` by continuity of `ricciTensor`), verifies `Ric ≥ 0` for the
   non-Euclidean cubic warped-ball family `ρ(r) = r - c * r ^ 3`, and establishes
   `sectionalCurvature x ∂_r X = -ρ''(r) / ρ(r)` for nonzero `X ⊥ ∂_r`.
2. **Umbilic boundary second fundamental form**:
   Computes `boundarySecondFundamentalForm hx v w = (ρ'(R) / ρ(R)) ⟪v, w⟫` on tangential vectors
   via the global smooth normal extension `-(ρ(R))⁻¹ • ∇w`, characterizes `IsConvexBoundary` and
   `II ≥ 1` (`1 ≤ n`), computes the boundary trace `n * (ρ'(R) / ρ(R))`, and deduces the geometric
   GHW Hessian bound under `Ric ≥ 0` and `II ≥ 1`.
3. **Boundary Riemannian isometry `∂M ≃ S^n(ρ(R))`**:
   Constructs `warpedBoundarySphereDiffeomorph`, `warpedClosedBallBoundaryMetric` (via
   `ContMDiffRiemannianMetric.restrictBoundaryTangentSpace`), and `RiemannianIsometry` equivalences
   with `WithMetric (sphereRoundMetricOfRadius (ρ R) _)`, transferring boundary integrals, total
   boundary volume `ρ(R)^n |S^n|`, boundary gradient norms, and boundary Laplacians.

## Main declarations

* `TauCeti.Manifold.ricciTensor_warpedClosedBall_self`,
  `TauCeti.Manifold.ricciTensor_warpedClosedBall_radial`,
  `TauCeti.Manifold.deriv_deriv_nonpos_of_ricciTensor_nonneg`,
  `TauCeti.Manifold.ricciTensor_warpedClosedBall_nonneg_of_conc`,
  `TauCeti.Manifold.ricciTensor_cubicWarpedBall_nonneg`,
  `TauCeti.Manifold.sectionalCurvature_warpedClosedBall_radial`,
  `TauCeti.Manifold.sectionalCurvature_warpedClosedBall_radial_nonneg`.
* `TauCeti.Manifold.boundarySecondFundamentalForm_warpedClosedBall_of_tangent`,
  `TauCeti.Manifold.boundarySecondFundamentalForm_warpedClosedBall`,
  `TauCeti.Manifold.sum_boundarySecondFundamentalForm_warpedClosedBall_orth`,
  `TauCeti.Manifold.isConvexBoundary_warpedClosedBall_iff`,
  `TauCeti.Manifold.boundarySecondFundamentalForm_warpedClosedBall_ge_one_iff`,
  `TauCeti.Manifold.hessian_warpedGHWWeight_le_neg_norm_sq_of_ricci_boundary`.
* `TauCeti.Manifold.warpedBoundarySphereDiffeomorph`,
  `TauCeti.Manifold.warpedClosedBallBoundaryMetric`,
  `TauCeti.Manifold.warpedBoundarySphereIsometry`,
  `TauCeti.Manifold.warpedBoundaryWithMetricSphereIsometry`,
  `TauCeti.Manifold.integral_boundary_warpedClosedBall_eq_sphere`,
  `TauCeti.Manifold.riemannianTotalVolume_boundary_warpedClosedBall_eq`,
  `TauCeti.Manifold.riemannianTotalVolume_boundary_warpedClosedBall_eq_roundSphereVolume`,
  `TauCeti.Manifold.norm_sq_mgradient_boundary_warpedClosedBall_eq`,
  `TauCeti.Manifold.laplaceBeltrami_boundary_warpedClosedBall_eq`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

local notation "ESp " n:arg => EuclideanSpace ℝ (Fin (n + 1))

private lemma isLocalRiemannianIsometry_ofWithMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g → M) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ⟨WithMetric.contMDiff_ofWithMetric, fun q ↦ by
      rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
    fun q a b ↦ (WithMetric.inner_def q a b).symm⟩

private lemma sectionalCurvature_warpedProd_withMetric_hv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (g : ContMDiffRiemannianMetric (I.prod J) ∞ (E × F)
      (fun q : M × N ↦ TangentSpace (I.prod J) q))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hg : ∀ q v w, g.inner q v w =
      inner ℝ (tangentSpaceProdEquiv q v).1 (tangentSpaceProdEquiv q w).1 +
        φ q.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv q v).2 (tangentSpaceProdEquiv q w).2)
    (p : WithMetric g) {U V : TangentSpace (I.prod J) p}
    {u : TangentSpace I p.ofWithMetric.1} {v : TangentSpace J p.ofWithMetric.2} (hv : v ≠ 0)
    (hU : mfderiv (I.prod J) (I.prod J) WithMetric.ofWithMetric p U =
      (tangentSpaceProdEquiv p.ofWithMetric).symm (u, 0))
    (hV : mfderiv (I.prod J) (I.prod J) WithMetric.ofWithMetric p V =
      (tangentSpaceProdEquiv p.ofWithMetric).symm (0, v)) :
    let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
    (leviCivitaConnection (I.prod J) (WithMetric g)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod J)) p U V =
      -hessian I φ p.ofWithMetric.1 u u / (φ p.ofWithMetric.1 * ‖u‖ ^ 2) := by
  dsimp only
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  let _ : RiemannianBundle (fun q : M × N ↦ TangentSpace (I.prod J) q) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
      (fun q : M × N ↦ TangentSpace (I.prod J) q) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hiso := isLocalRiemannianIsometry_ofWithMetric g
  have hwarp : IsWarpedProduct I J N φ := ⟨hg⟩
  rw [← hiso.sectionalCurvature_mfderiv p U V, hU, hV]
  exact hwarp.sectionalCurvature_horizontal_vertical hφ p.ofWithMetric u v hv

/-! ### Section 1: O'Neill Ricci and Radial Sectional Curvature -/

section Curvature

private lemma norm_sq_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {c : ℝ} (hu : ‖u‖ = 1) (hv : v = c • u) : ‖v‖ ^ 2 = c ^ 2 := by
  rw [hv, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_of_inner_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x : E} {y : F} (h : inner ℝ x x = inner ℝ y y) : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]

private lemma ricci_warped_alg {ρ : ℝ → ℝ} {mR r₀ r₁ n0 n1 n2 nv vr : ℝ}
    (hr : r₀ = r₁) (hn0 : n0 = nv) (hn1 : n1 = vr ^ 2) (hns : n0 = n1 + n2) :
    -mR * (deriv (deriv ρ) r₀ / ρ r₀) * n1 +
        ((mR - 1) * (1 - deriv ρ r₀ ^ 2) / ρ r₀ ^ 2 - deriv (deriv ρ) r₀ / ρ r₀) * n2 =
      -mR * (deriv (deriv ρ) r₁ / ρ r₁) * vr ^ 2 +
        ((mR - 1) * (1 - deriv ρ r₁ ^ 2) / ρ r₁ ^ 2 - deriv (deriv ρ) r₁ / ρ r₁) *
          (nv - vr ^ 2) := by
  rw [← hr, ← hn0, ← hn1, hns]; ring

/-- **Full O'Neill Ricci quadratic form** on `WarpedClosedBall n hρ` away from the origin:
for every `x` with `warpedClosedBallVal n hρ x ≠ 0` and every `v ∈ T_x M`, `Ric(v, v)` splits
into radial eigenvalue `-n ρ''(r) / ρ(r)` and spherical eigenvalue
`((n - 1)(1 - ρ'(r)²) / ρ(r)² - ρ''(r) / ρ(r))`. -/
theorem ricciTensor_warpedClosedBall_self {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).ricciTensor x v v =
      -(n : ℝ) *
          (deriv (deriv ρ) (warpedClosedBallRadius n hρ x) / ρ (warpedClosedBallRadius n hρ x)) *
          inner ℝ v (warpedClosedBallRadialUnit n hρ x) ^ 2 +
        (((n : ℝ) - 1) * (1 - deriv ρ (warpedClosedBallRadius n hρ x) ^ 2) /
            ρ (warpedClosedBallRadius n hρ x) ^ 2 -
          deriv (deriv ρ) (warpedClosedBallRadius n hρ x) / ρ (warpedClosedBallRadius n hρ x)) *
          (‖v‖ ^ 2 - inner ℝ v (warpedClosedBallRadialUnit n hρ x) ^ 2) := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = warpedClosedBallRadius n hρ x / 2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact half_pos (warpedClosedBallRadius_pos_of_ne_zero hx0)
  have : Fact (a < R) := ⟨by rw [ha_def]; linarith [warpedClosedBallRadius_le hρ x]⟩
  obtain ⟨p, hp_eq, hcoord, u, hu_norm, _, hu_eq⟩ :=
    exists_warpedBallPolarMap_preimage hx0 ha (by rw [ha_def]; linarith)
  clear ha_def
  subst hp_eq
  have hiso := isLocalRiemannianIsometry_warpedBallPolarMap a ha n hρ
  obtain ⟨V, rfl⟩ := hiso.mfderiv_surjective p v
  exact (hiso.ricciTensor_mfderiv p V V).trans
    ((ricciTensor_warpedIntervalSphere_self p V).trans
      (ricci_warped_alg hcoord (norm_sq_eq_of_inner_eq (hiso.inner_mfderiv p V V))
        (norm_sq_smul_unit hu_norm (inner_polar_fst_eq_radial p u hu_norm hu_eq V))
        (norm_sq_warpedIntervalSphere_eq p V)))

/-- **O'Neill radial Ricci curvature formula** away from the origin:
`Ric(∂_r, ∂_r) = -n * (ρ''(r) / ρ(r))`. -/
theorem ricciTensor_warpedClosedBall_radial {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) :
    (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).ricciTensor x
        (warpedClosedBallRadialUnit n hρ x) (warpedClosedBallRadialUnit n hρ x) =
      -(n : ℝ) *
        (deriv (deriv ρ) (warpedClosedBallRadius n hρ x) / ρ (warpedClosedBallRadius n hρ x)) := by
  rw [ricciTensor_warpedClosedBall_self hρ hx0, real_inner_self_eq_norm_sq,
    norm_warpedClosedBallRadialUnit hρ hx0]
  ring

/-- **Necessity of radial concavity under `Ric ≥ 0`**: if `1 ≤ n` and `Ric ≥ 0` on
`WarpedClosedBall n hρ`, then `deriv (deriv ρ) r ≤ 0` for all `r ∈ [0, R]`. -/
theorem deriv_deriv_nonpos_of_ricciTensor_nonneg {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (hn : 1 ≤ n)
    (hRic : ∀ (x : WarpedClosedBall n hρ) (v : TangentSpace (𝓡∂ (n + 1)) x),
      0 ≤ (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).ricciTensor x v v)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    deriv (deriv ρ) r ≤ 0 := by
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · have h0 := hρ.iteratedDeriv_two_mul_zero 1
    rw [Nat.mul_one, iteratedDeriv_succ, iteratedDeriv_one] at h0
    exact h0.le
  · let e₀ : ESp n := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let x : WarpedClosedBall n hρ := WithMetric.toWithMetric (warpedClosedBallMetric n hρ)
      ⟨(r / R) • e₀, by
        rw [mem_closedBall_zero_iff, norm_smul, he₀, mul_one,
          Real.norm_of_nonneg (div_nonneg hr_pos.le hρ.radius_pos.le)]
        exact (div_le_one hρ.radius_pos).mpr hr.2⟩
    have hx0 : warpedClosedBallVal n hρ x ≠ 0 := by
      intro h0
      have hn0 := congrArg norm h0
      rw [warpedClosedBallVal_toWithMetric, norm_smul, he₀, mul_one, norm_zero,
        Real.norm_of_nonneg (div_nonneg hr_pos.le hρ.radius_pos.le)] at hn0
      exact (div_pos hr_pos hρ.radius_pos).ne' hn0
    have hrad : warpedClosedBallRadius n hρ x = r := by
      rw [warpedClosedBallRadius_toWithMetric, norm_smul, he₀, mul_one,
        Real.norm_of_nonneg (div_nonneg hr_pos.le hρ.radius_pos.le),
        mul_div_cancel₀ _ hρ.radius_pos.ne']
    have hric := hRic x (warpedClosedBallRadialUnit n hρ x)
    rw [ricciTensor_warpedClosedBall_radial hρ hx0, hrad] at hric
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hρ_pos : 0 < ρ r := hρ.rho_pos_of_pos ⟨hr_pos, hr.2⟩
    have hdiv_nonpos : deriv (deriv ρ) r / ρ r ≤ 0 := by nlinarith
    exact (div_nonpos_iff.mp hdiv_nonpos).resolve_left (fun h ↦ not_lt_of_ge h.2 hρ_pos) |>.1

/-- **Global sufficiency for `Ric ≥ 0` on `WarpedClosedBall n hρ`**: if `1 ≤ n`,
`deriv (deriv ρ) r ≤ 0` on `(0, R]`, and `0 ≤ deriv ρ R`, then `Ric ≥ 0` everywhere on
`WarpedClosedBall n hρ` (including the pole `x = 0`). -/
theorem ricciTensor_warpedClosedBall_nonneg_of_conc {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (hn : 1 ≤ n)
    (hconc : ∀ r ∈ Ioc 0 R, deriv (deriv ρ) r ≤ 0) (hbdry : 0 ≤ deriv ρ R)
    (x : WarpedClosedBall n hρ) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    0 ≤ (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).ricciTensor x v v := by
  have hne : ∀ (y : WarpedClosedBall n hρ), warpedClosedBallVal n hρ y ≠ 0 →
      ∀ (w : TangentSpace (𝓡∂ (n + 1)) y),
        0 ≤ (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).ricciTensor y w w := by
    intro y hy0 w
    rw [ricciTensor_warpedClosedBall_self hρ hy0 w]
    let r := warpedClosedBallRadius n hρ y
    have hr_mem : r ∈ Ioc 0 R :=
      ⟨warpedClosedBallRadius_pos_of_ne_zero hy0, warpedClosedBallRadius_le hρ y⟩
    have hr_cc : r ∈ Icc 0 R := ⟨hr_mem.1.le, hr_mem.2⟩
    have hρ_pos : 0 < ρ r := hρ.rho_pos_of_pos hr_mem
    have hd_le1 : deriv ρ r ≤ 1 := hρ.deriv_le_one hconc hr_cc
    have hd_ge0 : 0 ≤ deriv ρ r := hbdry.trans (hρ.deriv_boundary_le_deriv hconc hr_cc)
    have h1_sub : 0 ≤ 1 - deriv ρ r ^ 2 := by nlinarith
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast Nat.sub_le_sub_right hn 1
    have hdd : deriv (deriv ρ) r / ρ r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hconc r hr_mem) hρ_pos.le
    have hcs : inner ℝ w (warpedClosedBallRadialUnit n hρ y) ^ 2 ≤ ‖w‖ ^ 2 := by
      have h := real_inner_mul_inner_self_le w (warpedClosedBallRadialUnit n hρ y)
      rw [← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        norm_warpedClosedBallRadialUnit hρ hy0, one_pow, mul_one] at h
      exact h
    have ht1 : 0 ≤ -(n : ℝ) * (deriv (deriv ρ) r / ρ r) *
        inner ℝ w (warpedClosedBallRadialUnit n hρ y) ^ 2 :=
      mul_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _)
    have ht2 : 0 ≤ (((n : ℝ) - 1) * (1 - deriv ρ r ^ 2) / ρ r ^ 2 - deriv (deriv ρ) r / ρ r) *
        (‖w‖ ^ 2 - inner ℝ w (warpedClosedBallRadialUnit n hρ y) ^ 2) :=
      mul_nonneg (by linarith [div_nonneg (mul_nonneg hn1 h1_sub) (sq_nonneg (ρ r))])
        (sub_nonneg.mpr hcs)
    exact add_nonneg ht1 ht2
  rcases eq_or_ne (warpedClosedBallVal n hρ x) 0 with hx0 | hx0
  · obtain rfl := warpedClosedBallVal_eq_zero_iff.mp hx0
    obtain ⟨σ, hσ, hσ0⟩ :=
      exists_contMDiff_section_eq (𝓡∂ (n + 1)) (ESp n) ∞
        (V := TangentSpace (𝓡∂ (n + 1))) v
    obtain ⟨y, hy_ne, hy_lim⟩ := exists_tendsto_origin_ne_zero n hρ
    have hcont : ContinuousAt
        (fun z ↦ (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).ricciTensor z
          (σ z) (σ z))
        (warpedClosedBallOrigin n hρ) :=
      ((leviCivitaConnection (𝓡∂ (n + 1))
        (WarpedClosedBall n hρ)).contMDiffAt_ricciTensor_apply
          hσ.contMDiffAt hσ.contMDiffAt).continuousAt
    rw [← hσ0]
    exact ge_of_tendsto' (hcont.tendsto.comp hy_lim) fun k ↦ hne (y k) (hy_ne k) (σ (y k))
  · exact hne x hx0 v

/-- **Non-Euclidean `Ric ≥ 0` witness**: the cubic warped-ball metric `ρ(r) = r - c * r ^ 3`
satisfies `Ric ≥ 0` globally on `WarpedClosedBall n hρ` whenever `R > 0`, `c ≥ 0`, `1 ≤ n`, and
`c * R ^ 2 < 1 / (3 * n)`. -/
theorem ricciTensor_cubicWarpedBall_nonneg {R c : ℝ} {n : ℕ} (hR : 0 < R) (hc : 0 ≤ c)
    (hn : 1 ≤ n) (hc_ric : c * R ^ 2 < 1 / (3 * (n : ℝ))) :
    let hρ := isSmoothWarpedBallProfile_cubic hR hc (lt_of_lt_of_le hc_ric
      (div_le_one_of_le₀ (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) (by positivity)))
    ∀ (x : WarpedClosedBall n hρ) (v : TangentSpace (𝓡∂ (n + 1)) x),
      0 ≤ (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).ricciTensor x v v := by
  intro hρ x v
  have hcond := cubicWarpedBallProfile_ricci_cond hR hc hn hc_ric
  have hderivR : 0 ≤ deriv (fun r : ℝ ↦ r - c * r ^ 3) R := by
    have hd : HasDerivAt (fun r : ℝ ↦ r - c * r ^ 3) (1 - c * ((3 : ℕ) * R ^ (3 - 1))) R :=
      (hasDerivAt_id R).sub ((hasDerivAt_pow 3 R).const_mul c)
    rw [hd.deriv]; norm_num
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hcR3 : c * R ^ 2 < 1 / 3 :=
      lt_of_lt_of_le hc_ric (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
    nlinarith
  exact ricciTensor_warpedClosedBall_nonneg_of_conc hρ hn hcond.1 hderivR x v

private lemma hessian_comp_flatIccCoord_unit {a b : ℝ} [Fact (a < b)] {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (x : WithMetric (flatIccMetric a b))
    {u : TangentSpace (𝓡∂ 1) x} (hu : ‖u‖ = 1) :
    hessian (𝓡∂ 1) (h ∘ flatIccCoord a b) x u u =
      deriv (deriv h) (flatIccCoord a b x) := by
  let _ : IsContMDiffRiemannianBundle (𝓡∂ 1) 1 (EuclideanSpace ℝ (Fin 1))
      (fun y : WithMetric (flatIccMetric a b) ↦ TangentSpace (𝓡∂ 1) y) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have h1d : Module.finrank ℝ (TangentSpace (𝓡∂ 1) x) = 1 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  let eb := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ 1) x)
  have hb : ∀ i, eb i = inner ℝ u (eb i) • u := fun i ↦ by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu0).mp h1d (eb i)
    have hi : inner ℝ u (eb i) = c := by
      rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    exact hc.symm.trans (congrArg (· • u) hi.symm)
  have hlap := (laplaceBeltrami_eq_sum_hessian (𝓡∂ 1) (h ∘ flatIccCoord a b) x eb).symm.trans
    (laplaceBeltrami_comp_flatIccCoord hh)
  have ht : ∀ i, hessian (𝓡∂ 1) (h ∘ flatIccCoord a b) x (eb i) (eb i) =
      (inner ℝ u (eb i) * inner ℝ (eb i) u) *
        hessian (𝓡∂ 1) (h ∘ flatIccCoord a b) x u u := fun i ↦ by
    conv_lhs => rw [hb i]
    rw [hessian_def, map_smul, real_inner_smul_left, real_inner_smul_right, ← hessian_def,
      real_inner_comm (eb i) u]
    ring
  simp only [ht, ← Finset.sum_mul] at hlap
  rw [eb.sum_inner_mul_inner, real_inner_self_eq_norm_sq, hu, one_pow, one_mul] at hlap
  exact hlap

private lemma sec_radial_alg {ρ : ℝ → ℝ} {r₀ r₁ h nu : ℝ}
    (hh : h = deriv (deriv ρ) r₀) (hnu : nu = 1) (hr : r₁ = r₀) :
    -h / (ρ r₀ * nu ^ 2) = -deriv (deriv ρ) r₁ / ρ r₁ := by
  rw [hh, hnu, hr, one_pow, mul_one]

/-- **Radial sectional curvature** on `WarpedClosedBall n hρ` away from the origin: for any
nonzero tangent vector `X` orthogonal to `∂_r`, `K(∂_r, X) = -ρ''(r) / ρ(r)`. -/
theorem sectionalCurvature_warpedClosedBall_radial {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx0 : warpedClosedBallVal n hρ x ≠ 0) {X : TangentSpace (𝓡∂ (n + 1)) x}
    (hX0 : X ≠ 0) (horth : inner ℝ X (warpedClosedBallRadialUnit n hρ x) = 0) :
    (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) x
        (warpedClosedBallRadialUnit n hρ x) X =
      -deriv (deriv ρ) (warpedClosedBallRadius n hρ x) / ρ (warpedClosedBallRadius n hρ x) := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = warpedClosedBallRadius n hρ x / 2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact half_pos (warpedClosedBallRadius_pos_of_ne_zero hx0)
  have : Fact (a < R) := ⟨by rw [ha_def]; linarith [warpedClosedBallRadius_le hρ x]⟩
  obtain ⟨p, hp_eq, _, u, hu_norm, _, hu_eq⟩ :=
    exists_warpedBallPolarMap_preimage hx0 ha (by rw [ha_def]; linarith)
  clear ha_def
  subst hp_eq
  have hiso := isLocalRiemannianIsometry_warpedBallPolarMap a ha n hρ
  obtain ⟨V, hV⟩ := hiso.mfderiv_surjective p X
  have horthV : inner ℝ
      (mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) (warpedBallPolarMap a ha n hρ) p V)
      (warpedClosedBallRadialUnit n hρ (warpedBallPolarMap a ha n hρ p)) = 0 :=
    (congrArg (fun w ↦ inner ℝ w _) hV).trans horth
  have hV1 : (warpedTangentEquiv p V).1 = 0 :=
    (inner_polar_fst_eq_radial p u hu_norm hu_eq V).trans
      ((congrArg (· • u) horthV).trans (zero_smul ℝ u))
  let v := (warpedTangentEquiv p V).2
  have hV_eq : V = (warpedTangentEquiv p).symm (0, v) :=
    (warpedTangentEquiv p).injective
      ((show warpedTangentEquiv p V = (0, v) from Prod.ext hV1 rfl).trans
        ((warpedTangentEquiv p).apply_symm_apply (0, v)).symm)
  have hv0 : v ≠ 0 := fun hv ↦ by
    have h0_eq : (0 : TangentSpace (𝓡∂ 1) p.ofWithMetric.1 × TangentSpace (𝓡 n) p.ofWithMetric.2) =
        (0, v) := Prod.ext rfl hv.symm
    have hV0 : V = 0 :=
      hV_eq.trans ((congrArg (warpedTangentEquiv p).symm h0_eq.symm).trans
        (map_zero (warpedTangentEquiv p).symm))
    exact hX0 (hV.symm.trans ((congrArg _ hV0).trans (map_zero _)))
  let _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : Metric.sphere (0 : ESp n) 1 ↦ TangentSpace (𝓡 n) y) :=
    IsContMDiffRiemannianBundle.of_le le_top
  let _ : T2Space (WithMetric (flatIccMetric a R)) :=
    (WithMetric.homeomorph (flatIccMetric a R)).symm.t2Space
  let _ : T2Space (WithMetric
      (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha))) :=
    (WithMetric.homeomorph _).symm.t2Space
  let secM := (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).sectionalCurvature
    (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) (warpedBallPolarMap a ha n hρ p)
  refine (congrArg₂ secM hu_eq.symm (hV.symm.trans (congrArg _ hV_eq))).trans ?_
  refine (hiso.sectionalCurvature_mfderiv p _ _).trans ?_
  exact (sectionalCurvature_warpedProd_withMetric_hv
      (warpedIntervalSphereMetric a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha))
      (hρ.contDiff.contMDiff.comp (contMDiff_flatIccCoord (a := a) (b := R) (k := ∞)))
      (warpedIntervalSphereMetric_inner a R n ρ hρ.contDiff (hρ.rho_pos_on_Icc ha))
      p hv0 (warpedTangentEquiv_symm_apply p u 0) (warpedTangentEquiv_symm_apply p 0 v)).trans
    (sec_radial_alg (hessian_comp_flatIccCoord_unit (hρ.contDiff.of_le (by simp))
      p.ofWithMetric.1 hu_norm) hu_norm (warpedClosedBallRadius_warpedBallPolarMap p))

/-- Under `Ric ≥ 0` (`1 ≤ n`), every radial sectional curvature `K(∂_r, X)` (`X ≠ 0`, `X ⊥ ∂_r`)
away from the origin is nonnegative. -/
theorem sectionalCurvature_warpedClosedBall_radial_nonneg {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (hn : 1 ≤ n)
    (hRic : ∀ (y : WarpedClosedBall n hρ) (v : TangentSpace (𝓡∂ (n + 1)) y),
      0 ≤ (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).ricciTensor y v v)
    {x : WarpedClosedBall n hρ} (hx0 : warpedClosedBallVal n hρ x ≠ 0)
    {X : TangentSpace (𝓡∂ (n + 1)) x} (hX0 : X ≠ 0)
    (horth : inner ℝ X (warpedClosedBallRadialUnit n hρ x) = 0) :
    0 ≤ (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1))) x
      (warpedClosedBallRadialUnit n hρ x) X := by
  rw [sectionalCurvature_warpedClosedBall_radial hρ hx0 hX0 horth]
  have hdd := deriv_deriv_nonpos_of_ricciTensor_nonneg hρ hn hRic
    (warpedClosedBallRadius_mem_Icc hρ x)
  have hρ_pos := hρ.rho_pos_of_pos
    ⟨warpedClosedBallRadius_pos_of_ne_zero hx0, warpedClosedBallRadius_le hρ x⟩
  exact div_nonneg (neg_nonneg.mpr hdd) hρ_pos.le

end Curvature

/-! ### Section 2: Umbilic Boundary Second Fundamental Form -/

section BoundarySecondFundamentalForm

/-- **Umbilic boundary second fundamental form** on `∂(WarpedClosedBall n hρ)`: on tangential
vectors `v, w ∈ T_x(∂M)` (`⟪v, ν⟫ = 0`, `⟪w, ν⟫ = 0`),
`boundarySecondFundamentalForm hx v w = (deriv ρ R / ρ R) * ⟪v, w⟫`. -/
theorem boundarySecondFundamentalForm_warpedClosedBall_of_tangent {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))
    {v w : TangentSpace (𝓡∂ (n + 1)) x}
    (hv : inner ℝ v (unitOutwardNormal hx) = 0)
    (hw : inner ℝ w (unitOutwardNormal hx) = 0) :
    boundarySecondFundamentalForm hx v w = (deriv ρ R / ρ R) * inner ℝ v w := by
  have hρR_pos : 0 < ρ R := hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩
  let G := mgradient (𝓡∂ (n + 1)) (warpedConformalWeight n hρ)
  let N : (y : WarpedClosedBall n hρ) → TangentSpace (𝓡∂ (n + 1)) y := -(ρ R)⁻¹ • G
  have hG_md : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent (T% G) x :=
    ((contMDiff_mgradient (n := 1)
      ((contMDiff_warpedConformalWeight n hρ).of_le (by simp))) x).mdifferentiableAt one_ne_zero
  have hN_md : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent (T% N) x :=
    mdifferentiableAt_const.smul_section hG_md
  have hN_bd : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ),
      N y = unitOutwardNormal hy :=
    Eventually.of_forall fun y hy ↦ by
      change -(ρ R)⁻¹ • G y = unitOutwardNormal hy
      dsimp only [G]
      rw [mgradient_warpedConformalWeight_boundary hρ hy, smul_smul,
        neg_mul_neg, inv_mul_cancel₀ hρR_pos.ne', one_smul]
  rw [boundarySecondFundamentalForm_eq_inner_normal_deriv hx hN_md hN_bd hv hw]
  have hsmul := (leviCivitaConnection (𝓡∂ (n + 1))
    (WarpedClosedBall n hρ)).isCovariantDerivativeOnUniv.smul_const (-(ρ R)⁻¹) hG_md
  rw [DFunLike.congr_fun hsmul v, smul_apply, real_inner_smul_left,
    ← hessian_def, hessian_warpedConformalWeight, warpedRadialDeriv_of_mem_boundary hρ hx]
  field_simp [hρR_pos.ne']

/-- Full formula for `boundarySecondFundamentalForm` on arbitrary ambient tangent vectors
`v, w ∈ T_x(WarpedClosedBall n hρ)` at `x ∈ ∂M`. -/
theorem boundarySecondFundamentalForm_warpedClosedBall {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    boundarySecondFundamentalForm hx v w =
      (deriv ρ R / ρ R) *
        (inner ℝ v w - inner ℝ v (unitOutwardNormal hx) * inner ℝ w (unitOutwardNormal hx)) := by
  let ν := unitOutwardNormal hx
  let vT := v - inner ℝ v ν • ν
  let wT := w - inner ℝ w ν • ν
  have hv_norm : ‖ν‖ = 1 := norm_unitOutwardNormal hx
  have hvT : inner ℝ vT ν = 0 := by
    dsimp only [vT]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hv_norm, one_pow, mul_one, sub_self]
  have hwT : inner ℝ wT ν = 0 := by
    dsimp only [wT]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hv_norm, one_pow, mul_one, sub_self]
  have hv_eq : v = vT + inner ℝ v ν • ν := by dsimp only [vT]; abel
  have hw_eq : w = wT + inner ℝ w ν • ν := by dsimp only [wT]; abel
  conv_lhs =>
    rw [hv_eq, hw_eq]
    dsimp only [ν]
  simp only [boundarySecondFundamentalForm_add_left, boundarySecondFundamentalForm_add_right,
    boundarySecondFundamentalForm_smul_left, boundarySecondFundamentalForm_smul_right,
    boundarySecondFundamentalForm_unitOutwardNormal_left,
    boundarySecondFundamentalForm_unitOutwardNormal_right,
    mul_zero, add_zero,
    boundarySecondFundamentalForm_warpedClosedBall_of_tangent hρ hx hvT hwT]
  congr 1
  dsimp only [vT, wT, ν]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
    real_inner_comm (unitOutwardNormal hx) w]
  ring

private lemma finrank_unitOutwardNormal_orth {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    Module.finrank ℝ ((ℝ ∙ unitOutwardNormal hx)ᗮ) = n := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ unitOutwardNormal hx)
  have hν_ne : unitOutwardNormal hx ≠ 0 := by
    intro h0; have := norm_unitOutwardNormal hx; rw [h0, norm_zero] at this; norm_num at this
  rw [finrank_span_singleton hν_ne, TauCeti.finrank_tangentSpace,
    finrank_euclideanSpace_fin] at hsum
  omega

/-- Trace of `boundarySecondFundamentalForm` over any orthonormal basis of `T_x(∂M) = (ℝ ∙ ν)ᗮ`
equals the boundary mean curvature `n * (deriv ρ R / ρ R)`. -/
theorem sum_boundarySecondFundamentalForm_warpedClosedBall_orth {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) {x : WarpedClosedBall n hρ}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ ((ℝ ∙ unitOutwardNormal hx)ᗮ)) :
    (∑ i, boundarySecondFundamentalForm hx (b i : TangentSpace (𝓡∂ (n + 1)) x) (b i)) =
      (n : ℝ) * (deriv ρ R / ρ R) := by
  have hcard : Fintype.card ι = n := by
    rw [← Module.finrank_eq_card_basis b.toBasis, finrank_unitOutwardNormal_orth hρ hx]
  have hterm : ∀ i,
      boundarySecondFundamentalForm hx (b i : TangentSpace (𝓡∂ (n + 1)) x) (b i) =
        deriv ρ R / ρ R := fun i ↦ by
    have horth : inner ℝ (b i : TangentSpace (𝓡∂ (n + 1)) x) (unitOutwardNormal hx) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2
    rw [boundarySecondFundamentalForm_warpedClosedBall_of_tangent hρ hx horth horth,
      ← Submodule.coe_inner, b.inner_eq_one, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

/-- For `1 ≤ n`, `WarpedClosedBall n hρ` has convex boundary (`II ≥ 0`) iff `0 ≤ deriv ρ R`. -/
theorem isConvexBoundary_warpedClosedBall_iff {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (hn : 1 ≤ n) :
    IsConvexBoundary n (WarpedClosedBall n hρ) ↔ 0 ≤ deriv ρ R := by
  have hρR_pos : 0 < ρ R := hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩
  rw [isConvexBoundary_iff]
  refine ⟨fun hconv ↦ ?_, fun h0 x hx v ↦ ?_⟩
  · obtain ⟨x, hx⟩ := boundary_warpedClosedBall_nonempty n hρ
    have hnt : Nontrivial ((ℝ ∙ unitOutwardNormal hx)ᗮ) :=
      Module.nontrivial_of_finrank_pos (R := ℝ)
        (by rw [finrank_unitOutwardNormal_orth hρ hx]; omega)
    obtain ⟨v, hv0⟩ := exists_ne (0 : (ℝ ∙ unitOutwardNormal hx)ᗮ)
    have horth : inner ℝ (v : TangentSpace (𝓡∂ (n + 1)) x) (unitOutwardNormal hx) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2
    have hge := hconv x hx v
    rw [boundarySecondFundamentalForm_warpedClosedBall_of_tangent hρ hx horth horth,
      real_inner_self_eq_norm_sq] at hge
    have hv_pos : 0 < ‖(v : TangentSpace (𝓡∂ (n + 1)) x)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (Submodule.coe_eq_zero.not.mpr hv0))
    have hdiv : 0 ≤ deriv ρ R / ρ R := nonneg_of_mul_nonneg_left hge hv_pos
    exact (div_nonneg_iff.mp hdiv).resolve_right (fun h ↦ not_lt_of_ge h.2 hρR_pos) |>.1
  · rw [boundarySecondFundamentalForm_warpedClosedBall hρ hx, real_inner_self_eq_norm_sq]
    have hcs := real_inner_mul_inner_self_le v (unitOutwardNormal hx)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_unitOutwardNormal hx, one_pow, mul_one] at hcs
    exact mul_nonneg (div_nonneg h0 hρR_pos.le) (by linarith)

/-- For `1 ≤ n`, the principal curvature lower bound `II ≥ 1` on tangential vectors holds iff
`1 ≤ deriv ρ R / ρ R`. -/
theorem boundarySecondFundamentalForm_warpedClosedBall_ge_one_iff {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (hn : 1 ≤ n) :
    (∀ (x : WarpedClosedBall n hρ) (hx : x ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))
        (v : TangentSpace (𝓡∂ (n + 1)) x),
        inner ℝ v (unitOutwardNormal hx) = 0 → ‖v‖ ^ 2 ≤ boundarySecondFundamentalForm hx v v) ↔
      1 ≤ deriv ρ R / ρ R := by
  refine ⟨fun hge ↦ ?_, fun h1 x hx v hv ↦ ?_⟩
  · obtain ⟨x, hx⟩ := boundary_warpedClosedBall_nonempty n hρ
    have hnt : Nontrivial ((ℝ ∙ unitOutwardNormal hx)ᗮ) :=
      Module.nontrivial_of_finrank_pos (R := ℝ)
        (by rw [finrank_unitOutwardNormal_orth hρ hx]; omega)
    obtain ⟨v, hv0⟩ := exists_ne (0 : (ℝ ∙ unitOutwardNormal hx)ᗮ)
    have horth : inner ℝ (v : TangentSpace (𝓡∂ (n + 1)) x) (unitOutwardNormal hx) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2
    have h := hge x hx v horth
    rw [boundarySecondFundamentalForm_warpedClosedBall_of_tangent hρ hx horth horth,
      real_inner_self_eq_norm_sq] at h
    have hv_pos : 0 < ‖(v : TangentSpace (𝓡∂ (n + 1)) x)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (Submodule.coe_eq_zero.not.mpr hv0))
    nlinarith
  · rw [boundarySecondFundamentalForm_warpedClosedBall_of_tangent hρ hx hv hv,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v‖]

/-- Geometric form of `hessian_warpedGHWWeight_le_neg_norm_sq` under `Ric ≥ 0` and `II ≥ 1`
(`1 ≤ n`). -/
theorem hessian_warpedGHWWeight_le_neg_norm_sq_of_ricci_boundary {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (hn : 1 ≤ n)
    (hRic : ∀ (y : WarpedClosedBall n hρ) (v : TangentSpace (𝓡∂ (n + 1)) y),
      0 ≤ (leviCivitaConnection (𝓡∂ (n + 1)) (WarpedClosedBall n hρ)).ricciTensor y v v)
    (hII : ∀ (y : WarpedClosedBall n hρ) (hy : y ∈ (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))
        (v : TangentSpace (𝓡∂ (n + 1)) y),
        inner ℝ v (unitOutwardNormal hy) = 0 → ‖v‖ ^ 2 ≤ boundarySecondFundamentalForm hy v v)
    {x : WarpedClosedBall n hρ} (hx0 : warpedClosedBallVal n hρ x ≠ 0)
    (X : TangentSpace (𝓡∂ (n + 1)) x) :
    hessian (𝓡∂ (n + 1)) (warpedGHWWeight n hρ) x X X ≤ -‖X‖ ^ 2 :=
  hessian_warpedGHWWeight_le_neg_norm_sq hρ
    (fun r hr ↦ deriv_deriv_nonpos_of_ricciTensor_nonneg hρ hn hRic (r := r) ⟨hr.1.le, hr.2⟩)
    ((boundarySecondFundamentalForm_warpedClosedBall_ge_one_iff hρ hn).mp hII) hx0 X

end BoundarySecondFundamentalForm

/-! ### Section 3: Boundary Sphere Isometry `∂M ≃ S^n(ρ(R))` -/

section BoundarySphereIsometry

/-- Concrete `C^∞`-manifold instance on `∂(WarpedClosedBall n hρ)`. -/
instance instIsManifoldBoundaryWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    IsManifold (𝓡 n) ∞ ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :=
  TauCeti.isManifold_boundary (n := n) (k := ∞) (WarpedClosedBall n hρ)

/-- Concrete `C¹`-manifold instance on `∂(WarpedClosedBall n hρ)`. -/
instance instIsManifoldOneBoundaryWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :=
  IsManifold.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

/-- Concrete `C²`-manifold instance on `∂(WarpedClosedBall n hρ)`. -/
instance instIsManifoldTwoBoundaryWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    IsManifold (𝓡 n) 2 ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :=
  IsManifold.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)

private local instance instIsManifoldTopSuccWarpedClosedBall {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    {hρ : IsSmoothWarpedBallProfile R ρ} :
    IsManifold (𝓡∂ (n + 1)) (∞ + 1) (WarpedClosedBall n hρ) := by
  simpa using (inferInstance : IsManifold (𝓡∂ (n + 1)) ∞ (WarpedClosedBall n hρ))

/-- Canonical `C^∞` diffeomorphism `∂(WarpedClosedBall n hρ) ≃ₘ^∞ S^n` preserving the ambient
Euclidean point `warpedClosedBallVal`. -/
def warpedBoundarySphereDiffeomorph (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : ESp n) 1 where
  toEquiv :=
    { toFun := fun x ↦
        ⟨warpedClosedBallVal n hρ x.1,
          mem_sphere_zero_iff_norm.mpr ((mem_boundary_warpedClosedBall_iff hρ x.1).mp x.2)⟩
      invFun := fun θ ↦
        ⟨WithMetric.toWithMetric (warpedClosedBallMetric n hρ)
            ⟨θ.1, sphere_subset_closedBall θ.2⟩,
          (mem_boundary_warpedClosedBall_iff hρ _).mpr
            (by rw [warpedClosedBallVal_toWithMetric]; exact norm_eq_of_mem_sphere θ)⟩
      left_inv := fun x ↦ Subtype.ext (warpedClosedBallVal_injective n hρ
        (by rw [warpedClosedBallVal_toWithMetric]))
      right_inv := fun θ ↦ Subtype.ext (warpedClosedBallVal_toWithMetric n hρ _) }
  contMDiff_toFun := by
    apply ContMDiff.codRestrict_sphere
    exact (contMDiff_warpedClosedBallVal n hρ (k := ∞)).comp
      (TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞)
        (WarpedClosedBall n hρ)).contMDiff
  contMDiff_invFun :=
    (TauCeti.contMDiff_iff_comp_subtypeVal_boundary (n := n) (k := ∞)).mpr
      (WithMetric.contMDiff_toWithMetric.comp
        ((contMDiff_iff_comp_subtypeVal_closedBall (n := n + 1)).mpr contMDiff_coe_sphere))

/-- `warpedBoundarySphereDiffeomorph` preserves the ambient point in `ℝ^{n+1}`. -/
@[simp]
theorem warpedBoundarySphereDiffeomorph_apply_coe {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    (warpedBoundarySphereDiffeomorph n hρ x : ESp n) = warpedClosedBallVal n hρ x.1 := by
  rw [warpedBoundarySphereDiffeomorph]; rfl

/-- Inverse evaluation of `warpedBoundarySphereDiffeomorph` under `warpedClosedBallVal`. -/
@[simp]
theorem warpedClosedBallVal_warpedBoundarySphereDiffeomorph_symm {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) (θ : Metric.sphere (0 : ESp n) 1) :
    warpedClosedBallVal n hρ ((warpedBoundarySphereDiffeomorph n hρ).symm θ).1 = θ.1 := by
  rw [warpedBoundarySphereDiffeomorph]
  exact warpedClosedBallVal_toWithMetric n hρ ⟨θ.1, sphere_subset_closedBall θ.2⟩

/-- Compactness instance on `∂(WarpedClosedBall n hρ)` transferred from `S^n`. -/
instance instCompactSpaceBoundaryWarpedClosedBall (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    CompactSpace ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :=
  (warpedBoundarySphereDiffeomorph n hρ).toHomeomorph.symm.compactSpace

private lemma boundary_inner_alg {φ ψ : ℝ → ℝ} {R ρR nrm ox oy iv1 iv2 sp : ℝ}
    (hnrm : nrm = 1) (hiv : iv1 = iv2) (hox : ox = 0) (hoy : oy = 0)
    (hsp : sp = ρR ^ 2 * iv2) (hρ : ρR = R * φ (R ^ 2)) :
    R ^ 2 * (φ (R ^ 2 * nrm ^ 2) ^ 2 * iv1 + R ^ 2 * ψ (R ^ 2 * nrm ^ 2) * ox * oy) = sp := by
  rw [hnrm, one_pow, mul_one, hiv, hox, hoy, hsp, hρ]; ring

private lemma inner_mfderiv_warpedBoundarySphereDiffeomorph {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))
    (u v : TangentSpace (𝓡 n) x) :
    inner ℝ
        (mfderiv (𝓡 n) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
          x u)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
          x v) =
      (sphereRoundMetricOfRadius (E := ESp n) (n := n) (ρ R)
        (hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩)).inner
        (warpedBoundarySphereDiffeomorph n hρ x)
        (mfderiv (𝓡 n) (𝓡 n) (warpedBoundarySphereDiffeomorph n hρ) x u)
        (mfderiv (𝓡 n) (𝓡 n) (warpedBoundarySphereDiffeomorph n hρ) x v) := by
  let Φ := warpedBoundarySphereDiffeomorph n hρ
  have hinc_md : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ) x :=
    ((TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞)
      (WarpedClosedBall n hρ)).contMDiff.mdifferentiable (by simp)) x
  have hval_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ESp n) (warpedClosedBallVal n hρ) x.1 :=
    (contMDiff_warpedClosedBallVal n hρ (k := 1)).mdifferentiable one_ne_zero x.1
  have hΦ_md : MDifferentiableAt (𝓡 n) (𝓡 n) Φ x := (Φ.contMDiff.mdifferentiable (by simp)) x
  have hcoe_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ESp n)
      ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) (Φ x) :=
    (contMDiff_coe_sphere (E := ESp n) (n := n) (m := 1) (Φ x)).mdifferentiableAt one_ne_zero
  have hcomp_eq : ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) ∘ Φ =
      warpedClosedBallVal n hρ ∘ Subtype.val :=
    funext (warpedBoundarySphereDiffeomorph_apply_coe hρ)
  have hmv : ∀ w : TangentSpace (𝓡 n) x,
      mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x.1
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val x w) =
      mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : ESp n) 1 → ESp n) (Φ x)
        (mfderiv (𝓡 n) (𝓡 n) Φ x w) := fun w ↦ by
    rw [← mvfderiv_comp_apply x hval_md hinc_md, ← hcomp_eq,
      mvfderiv_comp_apply x hcoe_md hΦ_md]
  have hx_norm : ‖warpedClosedBallVal n hρ x.1‖ = 1 :=
    (mem_boundary_warpedClosedBall_iff hρ x.1).mp x.2
  have horth : ∀ w : TangentSpace (𝓡 n) x,
      inner ℝ (warpedClosedBallVal n hρ x.1)
        (mvfderiv (𝓡∂ (n + 1)) (warpedClosedBallVal n hρ) x.1
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val x w)) = 0 := fun w ↦ by
    rw [hmv w, ← warpedBoundarySphereDiffeomorph_apply_coe hρ x]
    exact inner_coe_mvfderiv_subtypeVal_sphere (Φ x) _
  exact (inner_warpedClosedBall_eq hρ x.1 _ _).trans
    (boundary_inner_alg hx_norm
      (congrArg₂ (inner ℝ) (hmv u) (hmv v)) (horth u) (horth v)
      ((sphereRoundMetricOfRadius_inner _ _ _ _).trans
        (congrArg (ρ R ^ 2 * ·) (inner_tangentSpace_sphere _ _ _)))
      (hρ.eq_mul_phi R))

/-- Canonical induced smooth Riemannian metric on `∂(WarpedClosedBall n hρ)` via
`Bundle.ContMDiffRiemannianMetric.restrictBoundaryTangentSpace`. -/
def warpedClosedBallBoundaryMetric (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x) :=
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := ESp n)
    (V := fun x : WarpedClosedBall n hρ ↦ TangentSpace (𝓡∂ (n + 1)) x)
  gM.restrictBoundaryTangentSpace

/-- Pointwise inner-product formula for `warpedClosedBallBoundaryMetric`. -/
@[simp]
theorem warpedClosedBallBoundaryMetric_inner (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))
    (u v : TangentSpace (𝓡 n) x) :
    (warpedClosedBallBoundaryMetric n hρ).inner x u v =
      inner ℝ
        (mfderiv (𝓡 n) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
          x u)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
          x v) := by
  rw [warpedClosedBallBoundaryMetric,
    ContMDiffRiemannianMetric.restrictBoundaryTangentSpace_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

/-- **Parametric `RiemannianIsometry` between `∂(WarpedClosedBall n hρ)` and `S^n(ρ(R))`** for any
installed `RiemannianBundle` instance on `∂(WarpedClosedBall n hρ)` inducing the ambient metric. -/
def warpedBoundarySphereIsometry (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    [RiemannianBundle
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    (h_ind : ∀ (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) (u v : TangentSpace (𝓡 n) x),
      inner ℝ u v =
        inner ℝ
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x u)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x v)) :
    RiemannianIsometry (𝓡 n) (𝓡 n)
      ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))
      (WithMetric (sphereRoundMetricOfRadius (E := ESp n) (n := n) (ρ R)
        (hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩))) where
  toDiffeomorph :=
    (warpedBoundarySphereDiffeomorph n hρ).trans
      (WithMetric.diffeomorph (sphereRoundMetricOfRadius (E := ESp n) (n := n) (ρ R)
        (hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩)) ∞).symm
  inner_mfderiv' x u v := by
    let gS := sphereRoundMetricOfRadius (E := ESp n) (n := n) (ρ R)
      (hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩)
    let Φ := warpedBoundarySphereDiffeomorph n hρ
    let d := (WithMetric.diffeomorph gS ∞).symm
    have hΦ_md : MDifferentiableAt (𝓡 n) (𝓡 n) Φ x := (Φ.contMDiff.mdifferentiable (by simp)) x
    rw [WithMetric.inner_def]
    have hd_coe : ⇑d = WithMetric.toWithMetric gS := WithMetric.coe_diffeomorph_symm ∞
    have hd_pt : (Φ.trans d) x = WithMetric.toWithMetric gS (Φ x) := by
      simp [d]
    have hcomp : ⇑(Φ.trans d) = WithMetric.toWithMetric gS ∘ ⇑Φ := by
      rw [Diffeomorph.coe_trans, hd_coe]
    have hm : ∀ w : TangentSpace (𝓡 n) x,
        mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric ((Φ.trans d) x)
          (mfderiv (𝓡 n) (𝓡 n) (Φ.trans d) x w) = mfderiv (𝓡 n) (𝓡 n) Φ x w := fun w ↦ by
      rw [hd_pt, hcomp,
        mfderiv_comp_apply x (WithMetric.hasMFDerivAt_toWithMetric (Φ x)).mdifferentiableAt hΦ_md,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have hbase : ((Φ.trans d) x).ofWithMetric = Φ x := by
      rw [hd_pt, WithMetric.ofWithMetric_toWithMetric]
    let fS : Metric.sphere (0 : ESp n) 1 → EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) → ℝ := fun q a b ↦ gS.inner q a b
    change fS ((Φ.trans d) x).ofWithMetric
        (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric ((Φ.trans d) x)
          (mfderiv (𝓡 n) (𝓡 n) (Φ.trans d) x u))
        (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric ((Φ.trans d) x)
          (mfderiv (𝓡 n) (𝓡 n) (Φ.trans d) x v)) = inner ℝ u v
    rw [hm u, hm v, hbase, h_ind x u v]
    exact (inner_mfderiv_warpedBoundarySphereDiffeomorph hρ x u v).symm

/-- Pointwise evaluation of `warpedBoundarySphereIsometry`. -/
@[simp]
theorem warpedBoundarySphereIsometry_apply {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    [RiemannianBundle
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    (h_ind : ∀ (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) (u v : TangentSpace (𝓡 n) x),
      inner ℝ u v =
        inner ℝ
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x u)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x v))
    (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    (warpedBoundarySphereIsometry n hρ h_ind x).ofWithMetric =
      warpedBoundarySphereDiffeomorph n hρ x := by
  change (((warpedBoundarySphereDiffeomorph n hρ).trans
    (WithMetric.diffeomorph _ ∞).symm) x).ofWithMetric = _
  simp

/-- Canonical `WithMetric`-packaged `RiemannianIsometry` between
`WithMetric (warpedClosedBallBoundaryMetric n hρ)` and `S^n(ρ(R))`. -/
def warpedBoundaryWithMetricSphereIsometry (n : ℕ) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ) :
    RiemannianIsometry (𝓡 n) (𝓡 n)
      (WithMetric (warpedClosedBallBoundaryMetric n hρ))
      (WithMetric (sphereRoundMetricOfRadius (E := ESp n) (n := n) (ρ R)
        (hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩))) :=
  let _ : RiemannianBundle
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x) :=
    ⟨(warpedClosedBallBoundaryMetric n hρ).toRiemannianMetric⟩
  have h_ind : ∀ (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) (u v : TangentSpace (𝓡 n) x),
      inner ℝ u v =
        inner ℝ (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val x u)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val x v) :=
    fun x u v ↦ warpedClosedBallBoundaryMetric_inner n hρ x u v
  let d₀ : RiemannianIsometry (𝓡 n) (𝓡 n)
      (WithMetric (warpedClosedBallBoundaryMetric n hρ))
      ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :=
    { toDiffeomorph := WithMetric.diffeomorph (warpedClosedBallBoundaryMetric n hρ) ∞
      inner_mfderiv' := fun x u v ↦ by
        rw [WithMetric.inner_def, WithMetric.coe_diffeomorph]
        rfl }
  d₀.trans (warpedBoundarySphereIsometry n hρ h_ind)

/-- **Boundary integral transfer to `S^n`**: for any function `f` on `∂(WarpedClosedBall n hρ)`,
`∫_{∂M} f dA = ρ(R)^n * ∫_{S^n} f(Φ⁻¹(θ)) dV_{S^n}`. -/
theorem integral_boundary_warpedClosedBall_eq_sphere {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    [MeasurableSpace ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))]
    [BorelSpace ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))]
    [RiemannianBundle
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    (h_ind : ∀ (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) (u v : TangentSpace (𝓡 n) x),
      inner ℝ u v =
        inner ℝ
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x u)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x v))
    (f : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → ℝ) :
    ∫ x, f x ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) =
      ρ R ^ n *
        ∫ θ : Metric.sphere (0 : ESp n) 1, f ((warpedBoundarySphereDiffeomorph n hρ).symm θ)
          ∂riemannianVolume (𝓡 n) (Metric.sphere (0 : ESp n) 1) := by
  have hρR_pos : 0 < ρ R := hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩
  let Ψ := warpedBoundarySphereIsometry n hρ h_ind
  have hmp := Ψ.measurePreserving_riemannianVolume
  let g_fn : WithMetric (sphereRoundMetricOfRadius (E := ESp n) (n := n) (ρ R) hρR_pos) → ℝ :=
    fun y ↦ f ((warpedBoundarySphereDiffeomorph n hρ).symm y.ofWithMetric)
  have h1 : ∫ x, f x ∂riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) =
      ∫ y, g_fn y ∂riemannianVolume (𝓡 n)
        (WithMetric (sphereRoundMetricOfRadius (E := ESp n) (n := n) (ρ R) hρR_pos)) := by
    rw [← hmp.integral_comp Ψ.toDiffeomorph.toHomeomorph.measurableEmbedding g_fn]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g_fn, Ψ]
    rw [warpedBoundarySphereIsometry_apply, Diffeomorph.symm_apply_apply]
  rw [h1]
  have hres := TauCeti.Yamabe.integral_sphereRoundMetricOfRadius (E := ESp n) (m := n) hρR_pos
    (fun θ ↦ f ((warpedBoundarySphereDiffeomorph n hρ).symm θ))
  simpa only [g_fn, Function.comp_apply] using hres

/-- **Total boundary volume** of `∂(WarpedClosedBall n hρ)` equals `ρ(R)^n` times the unit round
sphere volume `riemannianTotalVolume (𝓡 n) (Metric.sphere (0 : ESp n) 1)`. -/
theorem riemannianTotalVolume_boundary_warpedClosedBall_eq {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    [MeasurableSpace ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))]
    [BorelSpace ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))]
    [RiemannianBundle
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    (h_ind : ∀ (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) (u v : TangentSpace (𝓡 n) x),
      inner ℝ u v =
        inner ℝ
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x u)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x v)) :
    riemannianTotalVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) =
      ρ R ^ n * riemannianTotalVolume (𝓡 n) (Metric.sphere (0 : ESp n) 1) := by
  simpa only [integral_const, smul_eq_mul, mul_one, ← riemannianTotalVolume_def] using
    integral_boundary_warpedClosedBall_eq_sphere hρ h_ind fun _ ↦ (1 : ℝ)

/-- For `0 < n`, the total boundary volume of `∂(WarpedClosedBall n hρ)` equals
`ρ(R)^n * TauCeti.roundSphereVolume n`. -/
theorem riemannianTotalVolume_boundary_warpedClosedBall_eq_roundSphereVolume {n : ℕ} (hn : 0 < n)
    {R : ℝ} {ρ : ℝ → ℝ} (hρ : IsSmoothWarpedBallProfile R ρ)
    [MeasurableSpace ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))]
    [BorelSpace ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ))]
    [RiemannianBundle
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    (h_ind : ∀ (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) (u v : TangentSpace (𝓡 n) x),
      inner ℝ u v =
        inner ℝ
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x u)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x v)) :
    riemannianTotalVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) =
      ρ R ^ n * TauCeti.roundSphereVolume n := by
  rw [riemannianTotalVolume_boundary_warpedClosedBall_eq hρ h_ind,
    TauCeti.riemannianTotalVolume_sphere hn]

/-- **Boundary gradient squared-norm scaling** under `warpedBoundarySphereDiffeomorph`:
`‖∇_{∂M} f(x)‖² = (ρ(R)²)⁻¹ * ‖∇_{S^n} (f ∘ Φ⁻¹)(Φ(x))‖²`. -/
theorem norm_sq_mgradient_boundary_warpedClosedBall_eq {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    [RiemannianBundle
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    (h_ind : ∀ (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) (u v : TangentSpace (𝓡 n) x),
      inner ℝ u v =
        inner ℝ
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x u)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x v))
    {f : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → ℝ}
    {x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) :
    ‖mgradient (𝓡 n) f x‖ ^ 2 =
      (ρ R ^ 2)⁻¹ *
        ‖mgradient (𝓡 n) (f ∘ (warpedBoundarySphereDiffeomorph n hρ).symm)
          (warpedBoundarySphereDiffeomorph n hρ x)‖ ^ 2 := by
  have hρR_pos : 0 < ρ R := hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩
  let Φ := warpedBoundarySphereDiffeomorph n hρ
  let gS := sphereRoundMetricOfRadius (E := ESp n) (n := n) (ρ R) hρR_pos
  let Ψ := warpedBoundarySphereIsometry n hρ h_ind
  let h : Metric.sphere (0 : ESp n) 1 → ℝ := f ∘ Φ.symm
  have hh_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ) h (Φ x) := by
    have hx_eq : Φ.symm (Φ x) = x := Φ.symm_apply_apply x
    exact (hx_eq ▸ hf).comp (Φ x) ((Φ.symm.contMDiff.mdifferentiable (by simp)) (Φ x))
  have hf_comp : f = (h ∘ WithMetric.ofWithMetric) ∘ Ψ := by
    funext z
    dsimp only [Function.comp_apply, h, Ψ, Φ]
    rw [warpedBoundarySphereIsometry_apply, Diffeomorph.symm_apply_apply]
  have hΨx : (Ψ x).ofWithMetric = Φ x := warpedBoundarySphereIsometry_apply hρ h_ind x
  have hh_of_md : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (h ∘ WithMetric.ofWithMetric) (Ψ x) :=
    (hΨx.symm ▸ hh_md).comp (Ψ x) (WithMetric.hasMFDerivAt_ofWithMetric (Ψ x)).mdifferentiableAt
  have hnorm_lhs : ‖mgradient (𝓡 n) f x‖ ^ 2 =
      ‖mgradient (𝓡 n) (h ∘ WithMetric.ofWithMetric) (Ψ x)‖ ^ 2 := by
    conv_lhs => rw [hf_comp]
    rw [← Ψ.norm_mfderiv x, Ψ.isLocalRiemannianIsometry.mfderiv_mgradient_comp hh_of_md]
  have hscale := TauCeti.Yamabe.norm_sq_mgradient_sphereRoundMetricOfRadius
    (E := ESp n) (m := n) hρR_pos (h ∘ WithMetric.ofWithMetric) (Φ x)
  dsimp only at hscale
  have hΨ_eq : WithMetric.toWithMetric gS (Φ x) = Ψ x :=
    (congrArg (WithMetric.toWithMetric gS) hΨx).symm.trans
      (WithMetric.toWithMetric_ofWithMetric gS (Ψ x))
  have hcomp_h : (h ∘ WithMetric.ofWithMetric) ∘ WithMetric.toWithMetric gS = h :=
    funext fun _ ↦ rfl
  rw [hΨ_eq, hcomp_h] at hscale
  exact hnorm_lhs.trans hscale

private lemma laplaceBeltrami_withMetric_eq_on {n : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) 2 N]
    (g : ContMDiffRiemannianMetric (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun q : N ↦ TangentSpace (𝓡 n) q))
    {h : N → ℝ} (hh : ContMDiff (𝓡 n) 𝓘(ℝ) 2 h) (p : N) :
    (let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (fun z : WithMetric g ↦ TangentSpace (𝓡 n) z) := IsContMDiffRiemannianBundle.of_le le_rfl;
      laplaceBeltrami (𝓡 n) (h ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g p)) =
    (let _ : RiemannianBundle (fun q : N ↦ TangentSpace (𝓡 n) q) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (fun q : N ↦ TangentSpace (𝓡 n) q) := IsContMDiffRiemannianBundle.of_le le_rfl;
      laplaceBeltrami (𝓡 n) h p) := by
  let _ : IsManifold (𝓡 n) 1 N := IsManifold.of_le (n := 2) (by norm_num)
  let _ : RiemannianBundle (fun q : N ↦ TangentSpace (𝓡 n) q) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
    (fun q : N ↦ TangentSpace (𝓡 n) q) := IsContMDiffRiemannianBundle.of_le le_rfl
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
    (fun z : WithMetric g ↦ TangentSpace (𝓡 n) z) := IsContMDiffRiemannianBundle.of_le le_rfl
  have hiso : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric : WithMetric g → N) :=
    ⟨WithMetric.contMDiff_ofWithMetric, fun y ↦ by
      rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
      fun y a b ↦ (WithMetric.inner_def y a b).symm⟩
  exact hiso.laplaceBeltrami_comp (x := WithMetric.toWithMetric g p) (hh p)

private lemma laplaceBeltrami_diffeomorph_const_smul_inner {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y)]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y)]
    (Φ : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) {c : ℝ} (hc : 0 < c)
    (h_inner : ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      inner ℝ u v = c * inner ℝ (mfderiv (𝓡 n) (𝓡 n) Φ x u) (mfderiv (𝓡 n) (𝓡 n) Φ x v))
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (x : M) :
    let _ : IsManifold (𝓡 n) 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold (𝓡 n) 2 N := IsManifold.of_le (n := ∞) (by simp)
    laplaceBeltrami (𝓡 n) f x = c⁻¹ * laplaceBeltrami (𝓡 n) (f ∘ Φ.symm) (Φ x) := by
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 n) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 n) 1 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 n) 2 N := IsManifold.of_le (n := ∞) (by simp)
  let gN := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓡 n) (n := 1)
    (F := EuclideanSpace ℝ (Fin n)) (V := fun y : N ↦ TangentSpace (𝓡 n) y)
  let g_c := gN.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  let h : N → ℝ := f ∘ Φ.symm
  have hh : ContMDiff (𝓡 n) 𝓘(ℝ) 2 h := hf.comp (Φ.symm.contMDiff.of_le (by simp))
  have hf_eq : f = (h ∘ WithMetric.ofWithMetric) ∘
      (Φ.trans (WithMetric.diffeomorph g_c ∞).symm) := by
    funext z; simp [h]
  let hiso1 : RiemannianIsometry (𝓡 n) (𝓡 n) M (WithMetric g_c) :=
    { toDiffeomorph := Φ.trans (WithMetric.diffeomorph g_c ∞).symm
      inner_mfderiv' := fun z u v ↦ by
        let d := (WithMetric.diffeomorph g_c ∞).symm
        have hd_coe : ⇑d = WithMetric.toWithMetric g_c := WithMetric.coe_diffeomorph_symm ∞
        have hd_pt : (Φ.trans d) z = WithMetric.toWithMetric g_c (Φ z) := by simp [d]
        have hcomp : ⇑(Φ.trans d) = WithMetric.toWithMetric g_c ∘ ⇑Φ := by
          rw [Diffeomorph.coe_trans, hd_coe]
        have hm : ∀ w : TangentSpace (𝓡 n) z,
            mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric ((Φ.trans d) z)
              (mfderiv (𝓡 n) (𝓡 n) (Φ.trans d) z w) =
            mfderiv (𝓡 n) (𝓡 n) Φ z w := fun w ↦ by
          rw [hd_pt, hcomp, mfderiv_comp_apply z
              (WithMetric.hasMFDerivAt_toWithMetric (Φ z)).mdifferentiableAt
              ((Φ.contMDiff.mdifferentiable (by simp)) z),
            WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
        have hbase : ((Φ.trans d) z).ofWithMetric = Φ z := by
          rw [hd_pt, WithMetric.ofWithMetric_toWithMetric]
        rw [WithMetric.inner_def]
        let fN : N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
          fun q a b ↦ g_c.inner q a b
        change fN ((Φ.trans d) z).ofWithMetric
            (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric ((Φ.trans d) z)
              (mfderiv (𝓡 n) (𝓡 n) (Φ.trans d) z u))
            (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric ((Φ.trans d) z)
              (mfderiv (𝓡 n) (𝓡 n) (Φ.trans d) z v)) = inner ℝ u v
        rw [hm u, hm v, hbase]
        dsimp only [fN]
        rw [ContMDiffRiemannianMetric.rescale_inner,
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner, h_inner z u v]
        rfl }
  have h1 : laplaceBeltrami (𝓡 n) f x =
      (let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
          (fun z : WithMetric g_c ↦ TangentSpace (𝓡 n) z) :=
        IsContMDiffRiemannianBundle.of_le le_rfl;
        laplaceBeltrami (𝓡 n) (h ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric g_c (Φ x))) := by
    let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun z : WithMetric g_c ↦ TangentSpace (𝓡 n) z) := IsContMDiffRiemannianBundle.of_le le_rfl
    have hx_pt : hiso1 x = WithMetric.toWithMetric g_c (Φ x) := by
      change (Φ.trans (WithMetric.diffeomorph g_c ∞).symm) x = WithMetric.toWithMetric g_c (Φ x)
      rw [Diffeomorph.coe_trans, Function.comp_apply, WithMetric.coe_diffeomorph_symm]
    conv_lhs => rw [show f = (h ∘ WithMetric.ofWithMetric) ∘ ⇑hiso1 from hf_eq]
    rw [hiso1.laplaceBeltrami_comp
      ((hh.comp (WithMetric.contMDiff_ofWithMetric (k := 2))) (hiso1 x)), hx_pt]
  have h2 := laplaceBeltrami_withMetric_eq_on g_c hh (Φ x)
  have h3 := gN.laplaceBeltrami_rescale_const le_rfl hc hh (Φ x)
  have h4 := (laplaceBeltrami_withMetric_eq_on gN hh (Φ x)).symm
  have h5 :
      (let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
          (fun z : WithMetric gN ↦ TangentSpace (𝓡 n) z) :=
        IsContMDiffRiemannianBundle.of_le le_rfl;
        laplaceBeltrami (𝓡 n) (h ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric gN (Φ x))) =
      laplaceBeltrami (𝓡 n) h (Φ x) := by
    let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun z : WithMetric gN ↦ TangentSpace (𝓡 n) z) := IsContMDiffRiemannianBundle.of_le le_rfl
    have hisoB :
        IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric : WithMetric gN → N) :=
      ⟨WithMetric.contMDiff_ofWithMetric, fun y ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
        fun y a b ↦ by
          rw [WithMetric.inner_def,
            ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
          rfl⟩
    exact hisoB.laplaceBeltrami_comp (x := WithMetric.toWithMetric gN (Φ x)) (hh (Φ x))
  exact h1.trans (h2.trans (h3.trans (congrArg (c⁻¹ * ·) (h4.trans h5))))

/-- **Boundary Laplace--Beltrami scaling** under `warpedBoundarySphereDiffeomorph`:
`Δ_{∂M} f(x) = (ρ(R)²)⁻¹ * Δ_{S^n} (f ∘ Φ⁻¹)(Φ(x))`. -/
theorem laplaceBeltrami_boundary_warpedClosedBall_eq {n : ℕ} {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsSmoothWarpedBallProfile R ρ)
    [RiemannianBundle
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) ↦ TangentSpace (𝓡 n) x)]
    (h_ind : ∀ (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) (u v : TangentSpace (𝓡 n) x),
      inner ℝ u v =
        inner ℝ
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x u)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → WarpedClosedBall n hρ)
            x v))
    {f : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ) → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f)
    (x : (𝓡∂ (n + 1)).boundary (WarpedClosedBall n hρ)) :
    let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun q : Metric.sphere (0 : ESp n) 1 ↦ TangentSpace (𝓡 n) q) :=
      IsContMDiffRiemannianBundle.of_le le_top
    laplaceBeltrami (𝓡 n) f x =
      (ρ R ^ 2)⁻¹ *
        laplaceBeltrami (𝓡 n) (f ∘ (warpedBoundarySphereDiffeomorph n hρ).symm)
          (warpedBoundarySphereDiffeomorph n hρ x) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
    (fun q : Metric.sphere (0 : ESp n) 1 ↦ TangentSpace (𝓡 n) q) :=
    IsContMDiffRiemannianBundle.of_le le_top
  have hρR_pos : 0 < ρ R := hρ.rho_pos_of_pos ⟨hρ.radius_pos, le_rfl⟩
  refine laplaceBeltrami_diffeomorph_const_smul_inner (warpedBoundarySphereDiffeomorph n hρ)
    (pow_pos hρR_pos 2) (fun y u v ↦ ?_) hf x
  rw [h_ind y u v, inner_mfderiv_warpedBoundarySphereDiffeomorph hρ y u v,
    sphereRoundMetricOfRadius_inner]

end BoundarySphereIsometry

end TauCeti.Manifold

end
