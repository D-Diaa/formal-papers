/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curved-Ambient Second Fundamental Form and Gauss Curvature Equations

Curved-ambient Riemannian submanifold theory for smooth maps and isometric immersions `φ : M → N`
between finite-dimensional Riemannian manifolds: the ambient covariant derivative along geodesics,
the full bilinear normal-valued second fundamental form, the Gauss formula along geodesics and
general curves, and the curved-ambient Gauss curvature equations.

## Main declarations

- `TauCeti.Manifold.ambientCovDerivAlong`: ambient Levi-Civita derivative of `dφ(V)` along the
  maximal geodesic `maximalGeodesic I_M M x u` at `t = 0`.
- `TauCeti.Manifold.manifoldSecondFundamentalForm`,
  `TauCeti.Manifold.manifoldSecondFundamentalFormBilin`: full bilinear ambient second fundamental
  form in `(dφ_x(T_x M))ᗮ`, symmetry, bilinearity, extension independence, and diagonal
  characterization via normal projection of the ambient covariant acceleration.
- `TauCeti.Manifold.ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm`,
  `TauCeti.Manifold.alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm`:
  curved-ambient Gauss formula along geodesics and general curves.
- `TauCeti.Manifold.inner_curvatureTensor_eq_ambient_add_secondFundamentalForm`,
  `TauCeti.Manifold.linearIndependent_mfderiv_pair_of_isIsometricImmersion`,
  `TauCeti.Manifold.sectionalCurvature_sub_ambient_eq`,
  `TauCeti.Manifold.sectionalCurvature_sub_ambient_eq_of_orthonormal`,
  `TauCeti.Manifold.sectionalCurvature_sub_ambient_eq_norm_sq`,
  `TauCeti.Manifold.sectionalCurvature_le_ambient_add_of_otsuki_pair`: curved-ambient Gauss
  curvature equations and Otsuki-pair bounds.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Set VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Ambient along-immersion covariant derivative and bilinear second fundamental form -/

section SecondFundamentalForm

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y)]

/-- The ambient Levi-Civita covariant derivative along the maximal geodesic of `(M, I_M)`
starting at `x` with velocity `u`, applied to the pushed-forward vector field `dφ(V)`. -/
def ambientCovDerivAlong (φ : M → N) (V : Π y : M, TangentSpace I_M y) (x : M)
    (u : TangentSpace I_M x) : TangentSpace I_N (φ x) :=
  alongCurve (leviCivitaConnection I_N N) (φ ∘ maximalGeodesic I_M M x u)
    (fun t ↦ mfderiv I_M I_N φ (maximalGeodesic I_M M x u t)
      (V (maximalGeodesic I_M M x u t))) 0

theorem ambientCovDerivAlong_def (φ : M → N) (V : Π y : M, TangentSpace I_M y) (x : M)
    (u : TangentSpace I_M x) :
    ambientCovDerivAlong I_M I_N φ V x u =
      alongCurve (leviCivitaConnection I_N N) (φ ∘ maximalGeodesic I_M M x u)
        (fun t ↦ mfderiv I_M I_N φ (maximalGeodesic I_M M x u t)
          (V (maximalGeodesic I_M M x u t))) 0 := by
  rfl

/-- The **bilinear ambient second fundamental form** $\mathrm{II}_\varphi(x)(u, v) \in
(d\varphi_x(T_x M))^\perp$ of `φ : M → N`, defined as the normal projection of
`ambientCovDerivAlong` applied to a local differentiable extension of `v`. -/
def manifoldSecondFundamentalForm (φ : M → N) (x : M) (u v : TangentSpace I_M x) :
    TangentSpace I_N (φ x) :=
  (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
    (ambientCovDerivAlong I_M I_N φ (FiberBundle.extend E_M v) x u)

variable {I_M I_N}

theorem manifoldSecondFundamentalForm_def (φ : M → N) (x : M) (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u v =
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
        (ambientCovDerivAlong I_M I_N φ (FiberBundle.extend E_M v) x u) := by
  rfl

/-- The bilinear ambient second fundamental form lies in the normal space
$(d\varphi_x(T_x M))^\perp$. -/
theorem manifoldSecondFundamentalForm_mem_orthogonal (φ : M → N) (x : M)
    (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u v ∈
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ :=
  Submodule.starProjection_apply_mem _ _

@[simp]
theorem inner_manifoldSecondFundamentalForm_mfderiv_eq_zero (φ : M → N) (x : M)
    (u v w : TangentSpace I_M x) :
    inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u v) (mfderiv I_M I_N φ x w) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w)
    (manifoldSecondFundamentalForm_mem_orthogonal φ x u v)

omit [FiniteDimensional ℝ E_M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
/-- Chart reading of `(d/dt) (dφ(V(γ t)))` in the ambient trivialization at `φ (γ t)`. -/
private theorem continuousLinearMapAt_alongCurve_mfderiv_self
    {φ : M → N} {γ : ℝ → M} {t : ℝ}
    (hφ : ContMDiffAt I_M I_N 2 φ (γ t))
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ t) :
    let e_N := trivializationAt E_N (TangentSpace I_N) (φ (γ t))
    let ψ : M → E_N := extChartAt I_N (φ (γ t)) ∘ φ
    let Γ_N := christoffelMap (Module.finBasis ℝ E_N)
      ((leviCivitaConnection I_N N).isCovariantDerivativeOn (s := e_N.baseSet))
    e_N.continuousLinearMapAt ℝ (φ (γ t))
        (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r))) t) =
      mvfderiv I_M (fun y ↦ mvfderiv I_M ψ y (V y)) (γ t) (curveVelocity I_M γ t) +
        Γ_N (φ (γ t)) (mvfderiv I_M ψ (γ t) (V (γ t)))
          (mvfderiv I_M ψ (γ t) (curveVelocity I_M γ t)) := by
  intro e_N ψ Γ_N
  have hmem_chart : φ (γ t) ∈ (chartAt H_N (φ (γ t))).source :=
    mem_chart_source H_N (φ (γ t))
  have hψ : ContMDiffAt I_M 𝓘(ℝ, E_N) 2 ψ (γ t) :=
    (contMDiffAt_extChartAt' (I := I_N) (n := 2) hmem_chart).comp (γ t) hφ
  have h1 : ∀ᶠ y in 𝓝 (γ t), φ y ∈ (chartAt H_N (φ (γ t))).source :=
    hφ.continuousAt.preimage_mem_nhds ((chartAt H_N (φ (γ t))).open_source.mem_nhds hmem_chart)
  have h2 : ∀ᶠ y in 𝓝 (γ t), MDiffAt φ y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hφ).mono fun _ hy ↦
      hy.mdifferentiableAt (by norm_num)
  have h_eq : ∀ᶠ y in 𝓝 (γ t), ∀ w : TangentSpace I_M y,
      e_N.continuousLinearMapAt ℝ (φ y) (mfderiv I_M I_N φ y w) = mvfderiv I_M ψ y w := by
    filter_upwards [h1, h2] with y hy_chart hy_diff w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hy_chart]
    have hext : MDiffAt (extChartAt I_N (φ (γ t))) (φ y) := mdifferentiableAt_extChartAt hy_chart
    have hcomp := mfderiv_comp_apply y hext hy_diff w
    exact show (mfderiv I_N 𝓘(ℝ, E_N) (extChartAt I_N (φ (γ t))) (φ y))
        (mfderiv I_M I_N φ y w) = mvfderiv I_M ψ y w from hcomp.symm
  have hsec_eq : sectionCoord ℝ (F := E_N) (φ ∘ γ)
      (fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r))) (φ (γ t)) =ᶠ[𝓝 t]
      fun r ↦ mvfderiv I_M ψ (γ r) (V (γ r)) := by
    filter_upwards [hγ.continuousAt.tendsto.eventually h_eq] with r hr
    rw [sectionCoord_apply]
    exact hr (V (γ r))
  have hψV_diff : MDiffAt (fun y ↦ mvfderiv I_M ψ y (V y)) (γ t) := by
    have : IsManifold I_M (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    exact TauCeti.mdifferentiableAt_mvfderiv_apply hψ le_rfl hV
  have hderiv_sec : HasDerivAt
      (sectionCoord ℝ (F := E_N) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r))) (φ (γ t)))
      (mvfderiv I_M (fun y ↦ mvfderiv I_M ψ y (V y)) (γ t) (curveVelocity I_M γ t)) t :=
    (hasDerivAt_comp_curve hψV_diff (hasMFDerivAt_curveVelocity hγ)).congr_of_eventuallyEq hsec_eq
  have hderiv_chart : HasDerivAt (extChartAt I_N (φ (γ t)) ∘ (φ ∘ γ))
      (mvfderiv I_M ψ (γ t) (curveVelocity I_M γ t)) t := by
    have hψd : MDiffAt ψ (γ t) := hψ.mdifferentiableAt (by norm_num)
    simpa only [Function.comp_def, ψ] using
      hasDerivAt_comp_curve hψd (hasMFDerivAt_curveVelocity hγ)
  rw [← alongCurveWithin_univ]
  have hC := CovariantDerivative.continuousLinearMapAt_alongCurveWithin
    (leviCivitaConnection I_N N) (γ := φ ∘ γ) (s := Set.univ) (t := t) rfl
    (fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r)))
  dsimp only [Function.comp_apply] at hC
  rw [derivWithin_univ, derivWithin_univ, hderiv_sec.deriv, hderiv_chart.deriv,
    h_eq.self_of_nhds (V (γ t))] at hC
  exact hC

omit [FiniteDimensional ℝ E_M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
private theorem continuousLinearMapAt_alongCurve_mfderiv
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x)
    {γ : ℝ → M} {t : ℝ} (hγt : γ t = x) (u : TangentSpace I_M x)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ t) (hu : HEq (curveVelocity I_M γ t) u) :
    let e_N := trivializationAt E_N (TangentSpace I_N) (φ x)
    let ψ : M → E_N := extChartAt I_N (φ x) ∘ φ
    let Γ_N := christoffelMap (Module.finBasis ℝ E_N)
      ((leviCivitaConnection I_N N).isCovariantDerivativeOn (s := e_N.baseSet))
    e_N.continuousLinearMapAt ℝ (φ x)
        (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r))) t) =
      mvfderiv I_M (fun y ↦ mvfderiv I_M ψ y (V y)) x u +
        Γ_N (φ x) (mvfderiv I_M ψ x (V x)) (mvfderiv I_M ψ x u) := by
  rcases hγt with rfl
  rcases heq_iff_eq.mp hu with rfl
  exact continuousLinearMapAt_alongCurve_mfderiv_self hφ hV hγ

/-- Coordinate expression of `ambientCovDerivAlong` in the tangent trivialization at `φ x`. -/
theorem continuousLinearMapAt_ambientCovDerivAlong
    [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x)
    (u : TangentSpace I_M x) :
    let e_N := trivializationAt E_N (TangentSpace I_N) (φ x)
    let ψ : M → E_N := extChartAt I_N (φ x) ∘ φ
    let Γ_N := christoffelMap (Module.finBasis ℝ E_N)
      ((leviCivitaConnection I_N N).isCovariantDerivativeOn (s := e_N.baseSet))
    e_N.continuousLinearMapAt ℝ (φ x) (ambientCovDerivAlong I_M I_N φ V x u) =
      mvfderiv I_M (fun y ↦ mvfderiv I_M ψ y (V y)) x u +
        Γ_N (φ x) (mvfderiv I_M ψ x (V x)) (mvfderiv I_M ψ x u) := by
  set γ := maximalGeodesic I_M M x u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_nhds : geodesicInterval I_M M x u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hu_heq : HEq (curveVelocity I_M γ 0) u := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]
    exact hgeo.velocity_heq
  rw [ambientCovDerivAlong_def]
  exact continuousLinearMapAt_alongCurve_mfderiv hφ hV (maximalGeodesic_zero x u) u hγ_diff hu_heq

/-- Along any differentiable curve `γ` in `M`, the ambient covariant derivative of `dφ(V ∘ γ)`
depends only on `γ t`, the velocity `curveVelocity I_M γ t`, and `V`. -/
theorem alongCurve_mfderiv_comp_eq_ambientCovDerivAlong
    [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {γ : ℝ → M} {t : ℝ} (hφ : ContMDiffAt I_M I_N 2 φ (γ t))
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ t) :
    alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r))) t =
      ambientCovDerivAlong I_M I_N φ V (γ t) (curveVelocity I_M γ t) := by
  set e_N := trivializationAt E_N (TangentSpace I_N) (φ (γ t))
  have hmem : φ (γ t) ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ (γ t))
  have h1 := continuousLinearMapAt_alongCurve_mfderiv_self hφ hV hγ
  have h2 := continuousLinearMapAt_ambientCovDerivAlong hφ hV (curveVelocity I_M γ t)
  exact (e_N.continuousLinearEquivAt ℝ (φ (γ t)) hmem).injective <| by
    simpa only [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem] using h1.trans h2.symm

/-- `ambientCovDerivAlong` is additive in the direction vector `u`. -/
theorem ambientCovDerivAlong_add_left [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x)
    (u₁ u₂ : TangentSpace I_M x) :
    ambientCovDerivAlong I_M I_N φ V x (u₁ + u₂) =
      ambientCovDerivAlong I_M I_N φ V x u₁ + ambientCovDerivAlong I_M I_N φ V x u₂ := by
  set e_N := trivializationAt E_N (TangentSpace I_N) (φ x)
  have hmem : φ x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ x)
  apply (e_N.continuousLinearEquivAt ℝ (φ x) hmem).injective
  simp only [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem, map_add]
  rw [continuousLinearMapAt_ambientCovDerivAlong hφ hV (u₁ + u₂),
    continuousLinearMapAt_ambientCovDerivAlong hφ hV u₁,
    continuousLinearMapAt_ambientCovDerivAlong hφ hV u₂]
  simp only [map_add]
  abel

/-- `ambientCovDerivAlong` is homogeneous in the direction vector `u`. -/
theorem ambientCovDerivAlong_smul_left [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x)
    (a : ℝ) (u : TangentSpace I_M x) :
    ambientCovDerivAlong I_M I_N φ V x (a • u) =
      a • ambientCovDerivAlong I_M I_N φ V x u := by
  set e_N := trivializationAt E_N (TangentSpace I_N) (φ x)
  have hmem : φ x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ x)
  apply (e_N.continuousLinearEquivAt ℝ (φ x) hmem).injective
  simp only [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem, map_smul]
  rw [continuousLinearMapAt_ambientCovDerivAlong hφ hV (a • u),
    continuousLinearMapAt_ambientCovDerivAlong hφ hV u]
  simp only [map_smul, smul_add]

/-- `ambientCovDerivAlong` vanishes on the zero direction vector. -/
theorem ambientCovDerivAlong_zero_left [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x) :
    ambientCovDerivAlong I_M I_N φ V x 0 = 0 := by
  simpa using ambientCovDerivAlong_smul_left hφ hV 0 0

/-- Torsion-freeness of the ambient Levi-Civita connection along an immersion:
`D^φ_U V - D^φ_V U = dφ([U, V])`. -/
theorem ambientCovDerivAlong_sub_comm [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {U V : Π y : M, TangentSpace I_M y} (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
    ambientCovDerivAlong I_M I_N φ V x (U x) - ambientCovDerivAlong I_M I_N φ U x (V x) =
      mfderiv I_M I_N φ x (mlieBracket I_M U V x) := by
  set e_N := trivializationAt E_N (TangentSpace I_N) (φ x)
  have hmem_chart : φ x ∈ (chartAt H_N (φ x)).source := mem_chart_source H_N (φ x)
  have hmem_base : φ x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ x)
  have hmem_ext : φ x ∈ (extChartAt I_N (φ x)).source := by rwa [extChartAt_source]
  let ψ : M → E_N := extChartAt I_N (φ x) ∘ φ
  have hψ : ContMDiffAt I_M 𝓘(ℝ, E_N) 2 ψ x :=
    (contMDiffAt_extChartAt' (I := I_N) (n := 2) hmem_chart).comp x hφ
  have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  have : IsManifold I_M (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_N (minSmoothness ℝ 2) N := IsManifold.of_le (n := 2) (by simp)
  have hlie := mvfderiv_mlieBracket hψ hmin hU hV
  have htor : (leviCivitaConnection I_N N).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I_N)
  have hcomm := christoffelMap_comm htor
    (Module.finBasis ℝ E_N) (φ x) hmem_ext (mvfderiv I_M ψ x (V x)) (mvfderiv I_M ψ x (U x))
  have hcomp : e_N.continuousLinearMapAt ℝ (φ x) (mfderiv I_M I_N φ x (mlieBracket I_M U V x)) =
      mvfderiv I_M ψ x (mlieBracket I_M U V x) := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hmem_chart]
    exact show (mfderiv I_N 𝓘(ℝ, E_N) (extChartAt I_N (φ x)) (φ x))
        (mfderiv I_M I_N φ x (mlieBracket I_M U V x)) =
        mvfderiv I_M ψ x (mlieBracket I_M U V x) from
      (mfderiv_comp_apply x (mdifferentiableAt_extChartAt hmem_chart)
        (hφ.mdifferentiableAt (by norm_num)) (mlieBracket I_M U V x)).symm
  apply (e_N.continuousLinearEquivAt ℝ (φ x) hmem_base).injective
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem_base, map_sub,
    continuousLinearMapAt_ambientCovDerivAlong hφ hV,
    continuousLinearMapAt_ambientCovDerivAlong hφ hU, hcomm, hcomp, hlie]
  abel

/-- For a `C^2` map `φ : M → N`, the bilinear second fundamental form `II_φ(x)(u, V x)` is
independent of the local differentiable extension `V` of `v`. -/
theorem manifoldSecondFundamentalForm_eq_of_section [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x) (u : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u (V x) =
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
        (ambientCovDerivAlong I_M I_N φ V x u) := by
  let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
  let U : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M u
  let W : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M (V x)
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I_M E_M u
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I_M E_M (V x)
  have h1 := ambientCovDerivAlong_sub_comm hφ hU hW
  have h2 := ambientCovDerivAlong_sub_comm hφ hU hV
  simp only [U, W, FiberBundle.extend_apply_self] at h1 h2
  have hsub : ambientCovDerivAlong I_M I_N φ W x u - ambientCovDerivAlong I_M I_N φ V x u =
      mfderiv I_M I_N φ x (mlieBracket I_M U W x - mlieBracket I_M U V x) := by
    rw [map_sub, ← h1, ← h2]
    abel
  have hproj : Kᗮ.starProjection
      (ambientCovDerivAlong I_M I_N φ W x u - ambientCovDerivAlong I_M I_N φ V x u) = 0 := by
    rw [hsub]
    exact Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ _)
  rw [map_sub, sub_eq_zero] at hproj
  rw [manifoldSecondFundamentalForm_def]
  exact hproj

/-- Symmetry of the bilinear second fundamental form of a `C^2` map:
`II_φ(x)(u, v) = II_φ(x)(v, u)`. -/
theorem manifoldSecondFundamentalForm_symm [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u v =
      manifoldSecondFundamentalForm I_M I_N φ x v u := by
  let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
  let U : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M u
  let V : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M v
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I_M E_M u
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_M E_M v
  have hsub := ambientCovDerivAlong_sub_comm hφ hU hV
  simp only [U, V, FiberBundle.extend_apply_self] at hsub
  have hproj := congrArg Kᗮ.starProjection hsub
  have hzero : Kᗮ.starProjection (mfderiv I_M I_N φ x
      (mlieBracket I_M (FiberBundle.extend E_M u) (FiberBundle.extend E_M v) x)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (LinearMap.mem_range_self (mfderiv I_M I_N φ x).toLinearMap _)
  rw [map_sub, hzero, sub_eq_zero] at hproj
  rw [manifoldSecondFundamentalForm_def, manifoldSecondFundamentalForm_def]
  exact hproj

/-- Additivity of the bilinear second fundamental form in its first argument. -/
theorem manifoldSecondFundamentalForm_add_left [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (u₁ u₂ v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x (u₁ + u₂) v =
      manifoldSecondFundamentalForm I_M I_N φ x u₁ v +
        manifoldSecondFundamentalForm I_M I_N φ x u₂ v := by
  rw [manifoldSecondFundamentalForm_def, manifoldSecondFundamentalForm_def,
    manifoldSecondFundamentalForm_def,
    ambientCovDerivAlong_add_left hφ (FiberBundle.mdifferentiableAt_extend I_M E_M v), map_add]

/-- Homogeneity of the bilinear second fundamental form in its first argument. -/
theorem manifoldSecondFundamentalForm_smul_left [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (a : ℝ) (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x (a • u) v =
      a • manifoldSecondFundamentalForm I_M I_N φ x u v := by
  rw [manifoldSecondFundamentalForm_def, manifoldSecondFundamentalForm_def,
    ambientCovDerivAlong_smul_left hφ (FiberBundle.mdifferentiableAt_extend I_M E_M v), map_smul]

@[simp]
theorem manifoldSecondFundamentalForm_zero_left [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x 0 v = 0 := by
  simpa using manifoldSecondFundamentalForm_smul_left hφ 0 0 v

/-- Additivity of the bilinear second fundamental form in its second argument. -/
theorem manifoldSecondFundamentalForm_add_right [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (u v₁ v₂ : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u (v₁ + v₂) =
      manifoldSecondFundamentalForm I_M I_N φ x u v₁ +
        manifoldSecondFundamentalForm I_M I_N φ x u v₂ := by
  rw [manifoldSecondFundamentalForm_symm hφ u (v₁ + v₂),
    manifoldSecondFundamentalForm_add_left hφ v₁ v₂ u,
    manifoldSecondFundamentalForm_symm hφ v₁ u,
    manifoldSecondFundamentalForm_symm hφ v₂ u]

/-- Homogeneity of the bilinear second fundamental form in its second argument. -/
theorem manifoldSecondFundamentalForm_smul_right [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (u : TangentSpace I_M x) (a : ℝ) (v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u (a • v) =
      a • manifoldSecondFundamentalForm I_M I_N φ x u v := by
  rw [manifoldSecondFundamentalForm_symm hφ u (a • v),
    manifoldSecondFundamentalForm_smul_left hφ a v u,
    manifoldSecondFundamentalForm_symm hφ v u]

@[simp]
theorem manifoldSecondFundamentalForm_zero_right [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (u : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u 0 = 0 := by
  simpa using manifoldSecondFundamentalForm_smul_right hφ u 0 0

variable (I_M I_N) in
/-- The bilinear ambient second fundamental form bundled as a bilinear map
$T_x M \to_{\mathbb{R}} T_x M \to_{\mathbb{R}} T_{\varphi(x)} N$. -/
def manifoldSecondFundamentalFormBilin [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) :
    TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x →ₗ[ℝ] TangentSpace I_N (φ x) where
  toFun u :=
    { toFun := fun v ↦ manifoldSecondFundamentalForm I_M I_N φ x u v
      map_add' := fun v₁ v₂ ↦ manifoldSecondFundamentalForm_add_right hφ u v₁ v₂
      map_smul' := fun a v ↦ manifoldSecondFundamentalForm_smul_right hφ u a v }
  map_add' u₁ u₂ := by
    ext v
    exact manifoldSecondFundamentalForm_add_left hφ u₁ u₂ v
  map_smul' a u := by
    ext v
    exact manifoldSecondFundamentalForm_smul_left hφ a u v

@[simp]
theorem manifoldSecondFundamentalFormBilin_apply [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalFormBilin I_M I_N hφ u v =
      manifoldSecondFundamentalForm I_M I_N φ x u v := by
  rfl

private theorem hasDerivAt_inner_ambient_of_curve [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ) {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ t)
    {B C : Π y : M, TangentSpace I_M y} (hB : MDiffAt (T% B) (γ t)) (hC : MDiffAt (T% C) (γ t)) :
    mvfderiv I_M (fun y ↦ inner ℝ (B y) (C y)) (γ t) (curveVelocity I_M γ t) =
      inner ℝ (ambientCovDerivAlong I_M I_N φ B (γ t) (curveVelocity I_M γ t))
          (mfderiv I_M I_N φ (γ t) (C (γ t))) +
        inner ℝ (mfderiv I_M I_N φ (γ t) (B (γ t)))
          (ambientCovDerivAlong I_M I_N φ C (γ t) (curveVelocity I_M γ t)) := by
  have hφ2 : ContMDiffAt I_M I_N 2 φ (γ t) := hφ.contMDiff.contMDiffAt
  have hφγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_N (φ ∘ γ) t :=
    (hφ.mdifferentiableAt (by norm_num) (γ t)).comp t hγ
  have hcoord (Q : Π y : M, TangentSpace I_M y) (hQ : MDiffAt (T% Q) (γ t)) :
      DifferentiableAt ℝ
        (sectionCoord ℝ (F := E_N) (φ ∘ γ) (fun r ↦ mfderiv I_M I_N φ (γ r) (Q (γ r)))
          ((φ ∘ γ) t)) t := by
    have hQc := differentiableAt_sectionCoord γ (fun r ↦ Q (γ r)) (hQ.comp t hγ)
      (FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) (γ t))
    exact hφ2.differentiableAt_sectionCoord_mfderiv le_rfl hγ hQc
  have hBC : MDiffAt (fun y ↦ inner ℝ (B y) (C y)) (γ t) := by
    have : IsManifold I_M 1 M := inferInstance
    exact mdifferentiableAt_inner hB hC
  have hd1 := hasDerivAt_comp_curve hBC (hasMFDerivAt_curveVelocity hγ)
  have hinner_eq : (fun r ↦ inner ℝ (B (γ r)) (C (γ r))) =
      fun r ↦ inner ℝ (mfderiv I_M I_N φ (γ r) (B (γ r)))
        (mfderiv I_M I_N φ (γ r) (C (γ r))) :=
    funext fun r ↦ (hφ.inner_mfderiv (γ r) (B (γ r)) (C (γ r))).symm
  have hd2 := (isMetricCompatible_leviCivitaConnection I_N).hasDerivAt_inner_alongCurve
    hφγ_diff (hcoord B hB) (hcoord C hC)
  have huniq := hd1.unique (hinner_eq ▸ hd2)
  rw [alongCurve_mfderiv_comp_eq_ambientCovDerivAlong hφ2 hB hγ,
    alongCurve_mfderiv_comp_eq_ambientCovDerivAlong hφ2 hC hγ] at huniq
  exact huniq

/-- **Curved-ambient Gauss formula along a vector field**: for an isometric immersion `φ`,
$D^\varphi_u (d\varphi(V)) = d\varphi_x(\nabla^M_u V) + \mathrm{II}_\varphi(x)(u, V_x)$. -/
theorem ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm
    [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ) {x : M}
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x) (u : TangentSpace I_M x) :
    ambientCovDerivAlong I_M I_N φ V x u =
      mfderiv I_M I_N φ x (leviCivitaConnection I_M M V x u) +
        manifoldSecondFundamentalForm I_M I_N φ x u (V x) := by
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := hφ.contMDiff.contMDiffAt
  let U : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M u
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I_M E_M u
  have hmetric (A B C : Π y : M, TangentSpace I_M y) (hA : MDiffAt (T% A) x)
      (hB : MDiffAt (T% B) x) (hC : MDiffAt (T% C) x) :
      mvfderiv I_M (fun y ↦ inner ℝ (B y) (C y)) x (A x) =
        inner ℝ (ambientCovDerivAlong I_M I_N φ B x (A x)) (mfderiv I_M I_N φ x (C x)) +
          inner ℝ (mfderiv I_M I_N φ x (B x)) (ambientCovDerivAlong I_M I_N φ C x (A x)) := by
    have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x (A x)
    have hs_nhds : geodesicInterval I_M M x (A x) ∈ 𝓝 (0 : ℝ) :=
      isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
    set γ := maximalGeodesic I_M M x (A x)
    have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 :=
      (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
    have hγ0 : γ 0 = x := maximalGeodesic_zero x (A x)
    have hu_heq : HEq (curveVelocity I_M γ 0) (A x) := by
      rw [← curveVelocityWithin_of_mem_nhds hs_nhds]
      exact hgeo.velocity_heq
    have hB0 : MDiffAt (T% B) (γ 0) := by convert hB using 1
    have hC0 : MDiffAt (T% C) (γ 0) := by convert hC using 1
    have hraw := hasDerivAt_inner_ambient_of_curve hφ hγ_diff hB0 hC0
    have hcast : ∀ (y : M) (hxy : y = x) (v : TangentSpace I_M y) (hv : HEq v (A x)),
        mvfderiv I_M (fun z ↦ inner ℝ (B z) (C z)) y v =
          mvfderiv I_M (fun z ↦ inner ℝ (B z) (C z)) x (A x) ∧
        inner ℝ (ambientCovDerivAlong I_M I_N φ B y v) (mfderiv I_M I_N φ y (C y)) +
          inner ℝ (mfderiv I_M I_N φ y (B y)) (ambientCovDerivAlong I_M I_N φ C y v) =
        inner ℝ (ambientCovDerivAlong I_M I_N φ B x (A x)) (mfderiv I_M I_N φ x (C x)) +
          inner ℝ (mfderiv I_M I_N φ x (B x)) (ambientCovDerivAlong I_M I_N φ C x (A x)) := by
      rintro y rfl v hv
      rcases heq_iff_eq.mp hv with rfl
      exact ⟨rfl, rfl⟩
    obtain ⟨hlhs, hrhs⟩ := hcast (γ 0) hγ0 (curveVelocity I_M γ 0) hu_heq
    linarith [hraw, hlhs, hrhs]
  have hinner_tan (w : TangentSpace I_M x) :
      inner ℝ (ambientCovDerivAlong I_M I_N φ V x u) (mfderiv I_M I_N φ x w) =
        inner ℝ (mfderiv I_M I_N φ x (leviCivitaConnection I_M M V x u))
          (mfderiv I_M I_N φ x w) := by
    let W : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M w
    have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I_M E_M w
    have hk := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul hU hV hW
    rw [koszul_apply, hmetric U V W hU hV hW, hmetric V W U hV hW hU,
      hmetric W U V hW hU hV] at hk
    have hbr (A B C : Π y : M, TangentSpace I_M y) (hA : MDiffAt (T% A) x)
        (hB : MDiffAt (T% B) x) :
        inner ℝ (mlieBracket I_M A B x) (C x) =
          inner ℝ (ambientCovDerivAlong I_M I_N φ B x (A x)) (mfderiv I_M I_N φ x (C x)) -
            inner ℝ (ambientCovDerivAlong I_M I_N φ A x (B x))
              (mfderiv I_M I_N φ x (C x)) := by
      rw [← hφ.inner_mfderiv x, ← ambientCovDerivAlong_sub_comm hφ2 hA hB, inner_sub_left]
    rw [hbr U V W hU hV, hbr U W V hU hW, hbr V W U hV hW] at hk
    simp only [U, W, FiberBundle.extend_apply_self,
      real_inner_comm (mfderiv I_M I_N φ x _) (ambientCovDerivAlong I_M I_N φ _ x _)] at hk
    rw [hφ.inner_mfderiv x]
    conv_lhs => rw [real_inner_comm]
    linarith
  let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
  have hdiff_orth :
      ambientCovDerivAlong I_M I_N φ V x u -
          mfderiv I_M I_N φ x (leviCivitaConnection I_M M V x u) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    change inner ℝ (mfderiv I_M I_N φ x w)
      (ambientCovDerivAlong I_M I_N φ V x u -
        mfderiv I_M I_N φ x (leviCivitaConnection I_M M V x u)) = 0
    rw [real_inner_comm, inner_sub_left, hinner_tan w, sub_self]
  have hproj := Submodule.starProjection_eq_self_iff.mpr hdiff_orth
  have hzero : Kᗮ.starProjection
      (mfderiv I_M I_N φ x (leviCivitaConnection I_M M V x u)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (LinearMap.mem_range_self (mfderiv I_M I_N φ x).toLinearMap _)
  rw [map_sub, hzero, sub_zero] at hproj
  rw [← manifoldSecondFundamentalForm_eq_of_section hφ2 hV u] at hproj
  rw [hproj]
  abel

/-- For a `C^2` map `φ : M → N`, a differentiable curve `γ : ℝ → M`, and a differentiable
tangent field `W` along `γ`, the normal projection of the ambient covariant derivative of
`dφ(W)` along `φ ∘ γ` is `II_φ(γ t)(γ' t, W t)`. -/
theorem starProjection_alongCurve_mfderiv_eq_secondFundamentalForm
    [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {γ : ℝ → M} {t : ℝ} (hφ : ContMDiffAt I_M I_N 2 φ (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ t) {W : ∀ r, TangentSpace I_M (γ r)}
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := E_M) γ W (γ t)) t) :
    (LinearMap.range (mfderiv I_M I_N φ (γ t)).toLinearMap)ᗮ.starProjection
        (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ mfderiv I_M I_N φ (γ r) (W r)) t) =
      manifoldSecondFundamentalForm I_M I_N φ (γ t) (curveVelocity I_M γ t) (W t) := by
  let e_M := trivializationAt E_M (TangentSpace I_M) (γ t)
  let β := Module.finBasis ℝ E_M
  have hbase : γ t ∈ e_M.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) (γ t)
  have hnear : ∀ᶠ r in 𝓝 t, γ r ∈ e_M.baseSet :=
    hγ.continuousAt.preimage_mem_nhds (e_M.open_baseSet.mem_nhds hbase)
  let X : Fin (Module.finrank ℝ E_M) → Π y : M, TangentSpace I_M y := e_M.localFrame β
  have hframe (i : Fin (Module.finrank ℝ E_M)) : MDiffAt (T% (X i)) (γ t) :=
    (((e_M.isLocalFrameOn_localFrame_baseSet I_M 1 β).contMDiffOn i).mdifferentiableOn
      one_ne_zero).mdifferentiableAt (e_M.open_baseSet.mem_nhds hbase)
  have hXcoord (i : Fin (Module.finrank ℝ E_M)) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E_M) γ (fun r ↦ X i (γ r)) (γ t)) t :=
    differentiableAt_sectionCoord γ _ ((hframe i).comp t hγ) hbase
  let a : Fin (Module.finrank ℝ E_M) → ℝ → ℝ :=
    fun i r ↦ β.repr (sectionCoord ℝ (F := E_M) γ W (γ t) r) i
  have ha (i : Fin (Module.finrank ℝ E_M)) : DifferentiableAt ℝ (a i) t :=
    ((LinearMap.toContinuousLinearMap (β.coord i)).differentiableAt.comp t hW)
  have hXφcoord (i : Fin (Module.finrank ℝ E_M)) : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E_N) (φ ∘ γ) (fun r ↦ mfderiv I_M I_N φ (γ r) (X i (γ r)))
        ((φ ∘ γ) t)) t :=
    hφ.differentiableAt_sectionCoord_mfderiv le_rfl hγ (hXcoord i)
  have hterm_coord (i : Fin (Module.finrank ℝ E_M)) : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E_N) (φ ∘ γ)
        (fun r ↦ a i r • mfderiv I_M I_N φ (γ r) (X i (γ r))) ((φ ∘ γ) t)) t := by
    rw [sectionCoord_fun_smul]
    exact (ha i).smul (hXφcoord i)
  have hexp (r : ℝ) (hr : γ r ∈ e_M.baseSet) : ∑ i, a i r • X i (γ r) = W r := by
    change ∑ i, β.repr (sectionCoord ℝ (F := E_M) γ W (γ t) r) i •
      e_M.localFrame β i (γ r) = W r
    rw [sectionCoord_apply]
    exact (β.eq_sum_repr_continuousLinearMapAt_smul_localFrame hr (W r)).symm
  let U : Fin (Module.finrank ℝ E_M) → ∀ r, TangentSpace I_N ((φ ∘ γ) r) :=
    fun i r ↦ a i r • mfderiv I_M I_N φ (γ r) (X i (γ r))
  have hW_eq : (fun r ↦ mfderiv I_M I_N φ (γ r) (W r)) =ᶠ[𝓝 t] fun r ↦ ∑ i, U i r := by
    filter_upwards [hnear] with r hr
    rw [← hexp r hr, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ (a i r) (X i (γ r))
  have hcongr := alongCurve_congr (leviCivitaConnection I_N N) (φ ∘ γ)
    (fun r ↦ mfderiv I_M I_N φ (γ r) (W r)) hW_eq
  have hsum := alongCurve_sum (leviCivitaConnection I_N N) (φ ∘ γ) Finset.univ U
    fun i _ ↦ hterm_coord i
  have hsum_terms : ∑ i, alongCurve (leviCivitaConnection I_N N) (φ ∘ γ) (U i) t =
      ∑ i, (deriv (a i) t • mfderiv I_M I_N φ (γ t) (X i (γ t)) +
        a i t • ambientCovDerivAlong I_M I_N φ (X i) (γ t) (curveVelocity I_M γ t)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show U i = fun r ↦ a i r • mfderiv I_M I_N φ (γ r) (X i (γ r)) from rfl,
      alongCurve_smul _ (φ ∘ γ) _ _ (ha i) (hXφcoord i),
      alongCurve_mfderiv_comp_eq_ambientCovDerivAlong hφ (hframe i) hγ]
  rw [hcongr.trans (hsum.trans hsum_terms), map_sum]
  simp only [map_add, map_smul]
  have hzero (i : Fin (Module.finrank ℝ E_M)) :
      (LinearMap.range (mfderiv I_M I_N φ (γ t)).toLinearMap)ᗮ.starProjection
        (mfderiv I_M I_N φ (γ t) (X i (γ t))) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ _)
  simp only [hzero, smul_zero, zero_add]
  have hform : ∀ i, (LinearMap.range (mfderiv I_M I_N φ (γ t)).toLinearMap)ᗮ.starProjection
        (ambientCovDerivAlong I_M I_N φ (X i) (γ t) (curveVelocity I_M γ t)) =
      manifoldSecondFundamentalForm I_M I_N φ (γ t) (curveVelocity I_M γ t) (X i (γ t)) :=
    fun i ↦ (manifoldSecondFundamentalForm_eq_of_section hφ (hframe i) _).symm
  simp only [hform, ← manifoldSecondFundamentalForm_smul_right hφ]
  have hbilin : (∑ i, manifoldSecondFundamentalForm I_M I_N φ (γ t) (curveVelocity I_M γ t)
        (a i t • X i (γ t))) =
      manifoldSecondFundamentalForm I_M I_N φ (γ t) (curveVelocity I_M γ t)
        (∑ i, a i t • X i (γ t)) := by
    change ∑ i, manifoldSecondFundamentalFormBilin I_M I_N hφ (curveVelocity I_M γ t)
        (a i t • X i (γ t)) =
      manifoldSecondFundamentalFormBilin I_M I_N hφ (curveVelocity I_M γ t)
        (∑ i, a i t • X i (γ t))
    exact (map_sum _ _ _).symm
  rw [hbilin, hexp t hbase]

/-- Along the diagonal `u = v`, the bilinear second fundamental form is the normal projection of
the ambient covariant acceleration of `φ ∘ maximalGeodesic I_M M x u` at `t = 0`. -/
theorem manifoldSecondFundamentalForm_self_eq_starProjection_acceleration
    [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (u : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u u =
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
        (acceleration (leviCivitaConnection I_N N) (φ ∘ maximalGeodesic I_M M x u) 0) := by
  set γ := maximalGeodesic I_M M x u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_open : IsOpen (geodesicInterval I_M M x u) := isOpen_geodesicInterval
  have hs_nhds : geodesicInterval I_M M x u ∈ 𝓝 (0 : ℝ) :=
    hs_open.mem_nhds zero_mem_geodesicInterval
  have hγ_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I_M 2 γ (geodesicInterval I_M M x u) :=
    hgeo.isGeodesicCurveOn.contMDiffOn
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hvel_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E_M) γ (curveVelocity I_M γ) (γ 0)) 0 :=
    differentiableAt_sectionCoord_curveVelocity (γ := γ) hγ_C2 hs_open zero_mem_geodesicInterval
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  have hφ0 : ContMDiffAt I_M I_N 2 φ (γ 0) := by convert hφ using 1
  have hvel_ev : curveVelocity I_N (φ ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      fun r ↦ mfderiv I_M I_N φ (γ r) (curveVelocity I_M γ r) := by
    have hφ_nhds : ∀ᶠ r in 𝓝 (0 : ℝ), ContMDiffAt I_M I_N 2 φ (γ r) :=
      hγ_diff.continuousAt.tendsto.eventually
        ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hφ0)
    filter_upwards [hφ_nhds, hs_nhds] with r hrφ hrγ
    have hrd : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ r :=
      ((hγ_C2.mdifferentiableOn (by norm_num)) r hrγ).mdifferentiableAt (hs_open.mem_nhds hrγ)
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply r (hrφ.mdifferentiableAt (by norm_num)) hrd (1 : ℝ)
  have hacc : acceleration (leviCivitaConnection I_N N) (φ ∘ γ) 0 =
      alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (curveVelocity I_M γ r)) 0 := by
    rw [acceleration_def]
    exact alongCurve_congr (leviCivitaConnection I_N N) (φ ∘ γ)
      (curveVelocity I_N (φ ∘ γ)) hvel_ev
  have hstar := starProjection_alongCurve_mfderiv_eq_secondFundamentalForm hφ0 hγ_diff hvel_coord
  rw [← hacc] at hstar
  have hu_heq : HEq (curveVelocity I_M γ 0) u := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]
    exact hgeo.velocity_heq
  have hcast : ∀ (y : M) (hxy : y = x) (v : TangentSpace I_M y) (hv : HEq v u)
      (a : TangentSpace I_N (φ y)),
      (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ.starProjection a =
        manifoldSecondFundamentalForm I_M I_N φ y v v →
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection a =
        manifoldSecondFundamentalForm I_M I_N φ x u u := by
    rintro y rfl v hv a h
    rcases heq_iff_eq.mp hv with rfl
    exact h
  exact (hcast (γ 0) hγ0 (curveVelocity I_M γ 0) hu_heq _ hstar).symm

/-- **Curved-ambient Gauss formula along a curve**: for a `C^2` isometric immersion `φ : M → N`,
a differentiable curve `γ : ℝ → M`, and a differentiable tangent field `W` along `γ`,
$$\frac{D^N}{dt}(d\varphi(W)) = d\varphi\left(\frac{D^M W}{dt}\right)
  + \mathrm{II}_\varphi(\gamma(t))(\gamma'(t), W(t)).$$ -/
theorem alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm
    [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ) {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ t) {W : ∀ r, TangentSpace I_M (γ r)}
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := E_M) γ W (γ t)) t) :
    alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (W r)) t =
      mfderiv I_M I_N φ (γ t) (alongCurve (leviCivitaConnection I_M M) γ W t) +
        manifoldSecondFundamentalForm I_M I_N φ (γ t) (curveVelocity I_M γ t) (W t) := by
  have hφ2 : ContMDiffAt I_M I_N 2 φ (γ t) := hφ.contMDiff.contMDiffAt
  have hφγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_N (fun r ↦ φ (γ r)) t :=
    (hφ.mdifferentiableAt (by norm_num) (γ t)).comp t hγ
  have hW_N : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (fun r ↦ φ (γ r))
      (fun r ↦ mfderiv I_M I_N φ (γ r) (W r)) (φ (γ t))) t :=
    hφ2.differentiableAt_sectionCoord_mfderiv le_rfl hγ hW
  let K := LinearMap.range (mfderiv I_M I_N φ (γ t)).toLinearMap
  let A : TangentSpace I_N (φ (γ t)) := alongCurve (leviCivitaConnection I_N N)
    (fun r ↦ φ (γ r)) (fun r ↦ mfderiv I_M I_N φ (γ r) (W r)) t
  have hdiff_orth :
      A - mfderiv I_M I_N φ (γ t) (alongCurve (leviCivitaConnection I_M M) γ W t) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    let Z : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M z
    have hZ : MDiffAt (T% Z) (γ t) := FiberBundle.mdifferentiableAt_extend I_M E_M z
    have hZ_M : DifferentiableAt ℝ (sectionCoord ℝ (F := E_M) γ (fun r ↦ Z (γ r)) (γ t)) t :=
      differentiableAt_sectionCoord γ _ (hZ.comp t hγ)
        (FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) (γ t))
    have hZ_N : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (fun r ↦ φ (γ r))
        (fun r ↦ mfderiv I_M I_N φ (γ r) (Z (γ r))) (φ (γ t))) t :=
      hφ2.differentiableAt_sectionCoord_mfderiv le_rfl hγ hZ_M
    have hdN := (isMetricCompatible_leviCivitaConnection I_N).hasDerivAt_inner_alongCurve
      hφγ_diff hW_N hZ_N
    have hdM := (isMetricCompatible_leviCivitaConnection I_M).hasDerivAt_inner_alongCurve
      hγ hW hZ_M
    have hinner_eq : (fun r ↦ inner ℝ (W r) (Z (γ r))) =
        fun r ↦ inner ℝ (mfderiv I_M I_N φ (γ r) (W r))
          (mfderiv I_M I_N φ (γ r) (Z (γ r))) :=
      funext fun r ↦ (hφ.inner_mfderiv (γ r) (W r) (Z (γ r))).symm
    have huniq := hdM.unique (hinner_eq ▸ hdN)
    have hzero_W : inner ℝ (mfderiv I_M I_N φ (γ t) (W t))
        (manifoldSecondFundamentalForm I_M I_N φ (γ t) (curveVelocity I_M γ t) (Z (γ t))) =
        0 := by
      rw [real_inner_comm]
      exact inner_manifoldSecondFundamentalForm_mfderiv_eq_zero _ _ _ _ _
    have hZ_amb : alongCurve (leviCivitaConnection I_N N) (fun r ↦ φ (γ r))
          (fun r ↦ mfderiv I_M I_N φ (γ r) (Z (γ r))) t =
        ambientCovDerivAlong I_M I_N φ Z (γ t) (curveVelocity I_M γ t) :=
      alongCurve_mfderiv_comp_eq_ambientCovDerivAlong hφ2 hZ hγ
    rw [hZ_amb, ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm hφ hZ
        (curveVelocity I_M γ t), inner_add_right, hzero_W, add_zero,
      alongCurve_pullback (leviCivitaConnection I_M M) γ Z (hasMFDerivAt_curveVelocity hγ) hZ]
      at huniq
    simp only [Z, FiberBundle.extend_apply_self] at huniq
    rw [hφ.inner_mfderiv (γ t) (W t),
      ← hφ.inner_mfderiv (γ t) (alongCurve (leviCivitaConnection I_M M) γ W t) z] at huniq
    have htan : inner ℝ A (mfderiv I_M I_N φ (γ t) z) =
        inner ℝ (mfderiv I_M I_N φ (γ t) (alongCurve (leviCivitaConnection I_M M) γ W t))
          (mfderiv I_M I_N φ (γ t) z) := by
      linarith [huniq]
    change inner ℝ (mfderiv I_M I_N φ (γ t) z)
      (A - mfderiv I_M I_N φ (γ t) (alongCurve (leviCivitaConnection I_M M) γ W t)) = 0
    rw [real_inner_comm, inner_sub_left, htan, sub_self]
  have hproj := Submodule.starProjection_eq_self_iff.mpr hdiff_orth
  have hzero : Kᗮ.starProjection
      (mfderiv I_M I_N φ (γ t) (alongCurve (leviCivitaConnection I_M M) γ W t)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (LinearMap.mem_range_self (mfderiv I_M I_N φ (γ t)).toLinearMap _)
  rw [map_sub, hzero, sub_zero] at hproj
  have hstar : Kᗮ.starProjection A =
      manifoldSecondFundamentalForm I_M I_N φ (γ t) (curveVelocity I_M γ t) (W t) :=
    starProjection_alongCurve_mfderiv_eq_secondFundamentalForm hφ2 hγ hW
  change A = mfderiv I_M I_N φ (γ t) (alongCurve (leviCivitaConnection I_M M) γ W t) +
    manifoldSecondFundamentalForm I_M I_N φ (γ t) (curveVelocity I_M γ t) (W t)
  rw [← hstar, hproj]
  abel

end SecondFundamentalForm

/-! ### 2. Curved-ambient Gauss curvature equations -/

section GaussCurvature

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [I_M.Boundaryless]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

omit [T2Space N] in
private theorem inner_alongCurve_alongCurve_mfderiv_eq
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 3 φ)
    {W Z : Π y : M, TangentSpace I_M y} (hW_cmd : CMDiff ∞ (T% W)) (hZ_cmd : CMDiff ∞ (T% Z))
    {G : ℝ → ℝ → M}
    (hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_M 2 (fun p : ℝ × ℝ ↦ G p.1 p.2) (0, 0)) :
    let γ₁ : ℝ → M := fun q ↦ G q 0
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ₁)
        (fun q ↦ alongCurve (leviCivitaConnection I_N N) (φ ∘ G q)
          (fun r ↦ mfderiv I_M I_N φ (G q r) (W (G q r))) 0) 0)
        (mfderiv I_M I_N φ (G 0 0) (Z (G 0 0))) =
      inner ℝ (alongCurve (leviCivitaConnection I_M M) γ₁
          (fun q ↦ alongCurve (leviCivitaConnection I_M M) (G q) (fun r ↦ W (G q r)) 0) 0)
          (Z (G 0 0)) -
        inner ℝ (manifoldSecondFundamentalForm I_M I_N φ (G 0 0)
            (curveVelocity I_M (G 0) 0) (W (G 0 0)))
          (manifoldSecondFundamentalForm I_M I_N φ (G 0 0)
            (curveVelocity I_M γ₁ 0) (Z (G 0 0))) := by
  intro γ₁
  have hφ2 : IsIsometricImmersion I_M I_N 2 φ := hφ.of_le (by norm_num)
  have hW_md (y : M) : MDiffAt (T% W) y := (hW_cmd y).mdifferentiableAt (by simp)
  have hZ_md (y : M) : MDiffAt (T% Z) y := (hZ_cmd y).mdifferentiableAt (by simp)
  have hγ₁_md : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ₁ 0 :=
    (ContMDiffAt.comp (f := fun q : ℝ ↦ (q, (0 : ℝ))) (0 : ℝ) hG
      (contMDiff_iff_contDiff.mpr
        (contDiff_id.prodMk contDiff_const : ContDiff ℝ 2 fun q : ℝ ↦ (q, (0 : ℝ)))).contMDiffAt
      ).mdifferentiableAt (by norm_num)
  have hG_q_nhds : ∀ᶠ q in 𝓝 (0 : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) I_M (G q) 0 := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hG)] with q hq
    exact (hq.comp (0 : ℝ) (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_right (n := 2) q)).contMDiffAt).mdifferentiableAt (by norm_num)
  have hφγ₁_md : MDifferentiableAt 𝓘(ℝ, ℝ) I_N (φ ∘ γ₁) 0 :=
    (hφ2.mdifferentiableAt (by norm_num) (γ₁ 0)).comp 0 hγ₁_md
  let A : ∀ q, TangentSpace I_N ((φ ∘ γ₁) q) := fun q ↦
    alongCurve (leviCivitaConnection I_N N) (φ ∘ G q)
      (fun r ↦ mfderiv I_M I_N φ (G q r) (W (G q r))) 0
  let T_M : ∀ q, TangentSpace I_M (γ₁ q) := fun q ↦
    alongCurve (leviCivitaConnection I_M M) (G q) (fun r ↦ W (G q r)) 0
  let T_N : ∀ q, TangentSpace I_N ((φ ∘ γ₁) q) := fun q ↦ mfderiv I_M I_N φ (γ₁ q) (T_M q)
  let η : ∀ q, TangentSpace I_N ((φ ∘ γ₁) q) := fun q ↦ A q - T_N q
  have hφW_surf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_N.tangent 2
      (fun p : ℝ × ℝ ↦ TotalSpace.mk' E_N (φ (G p.1 p.2))
        (mfderiv I_M I_N φ (G p.1 p.2) (W (G p.1 p.2)))) (0, 0) := by
    have hW_G : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_M.tangent 2
        (fun p : ℝ × ℝ ↦ TotalSpace.mk' E_M (G p.1 p.2) (W (G p.1 p.2))) (0, 0) :=
      ContMDiffAt.comp (f := fun p : ℝ × ℝ ↦ G p.1 p.2) (0, 0) ((hW_cmd (G 0 0)).of_le (by simp))
        hG
    have hcomp := ContMDiffAt.comp
      (f := fun p : ℝ × ℝ ↦ TotalSpace.mk' E_M (G p.1 p.2) (W (G p.1 p.2))) (0, 0)
      ((hφ.contMDiff.contMDiff_tangentMap (m := 2) (by norm_num)).contMDiffAt
        (x := TotalSpace.mk' E_M (G 0 0) (W (G 0 0)))) hW_G
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hA_coord :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ₁) A ((φ ∘ γ₁) 0)) 0 := by
    let e_N := trivializationAt E_N (TangentSpace I_N) (φ (G 0 0))
    have hcov_N := (leviCivitaConnection I_N N).isCovariantDerivativeOn (s := e_N.baseSet)
    let Γ_N := christoffelMap (Module.finBasis ℝ E_N) hcov_N
    have : ContMDiffCovariantDerivativeOn E_N ∞ (leviCivitaConnection I_N N).toFun e_N.baseSet :=
      CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
        (m := ∞) (k := ∞) e_N.open_baseSet (by simp) (by simp)
    have : IsManifold I_N (∞ + 1 + 1) N := by simpa using (inferInstance : IsManifold I_N ∞ N)
    have : ContMDiffVectorBundle (∞ + 1) E_N (TangentSpace I_N : N → Type _) I_N :=
      TangentBundle.contMDiffVectorBundle
    have hbase_N : φ (G 0 0) ∈ e_N.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) _
    have hφG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_N 2 (fun p : ℝ × ℝ ↦ φ (G p.1 p.2)) (0, 0) :=
      hφ2.contMDiff.contMDiffAt.comp (0, 0) hG
    let ψ_N : ℝ × ℝ → E_N := fun p ↦ extChartAt I_N (φ (G 0 0)) (φ (G p.1 p.2))
    let w_N : ℝ × ℝ → E_N := fun p ↦ e_N.continuousLinearMapAt ℝ (φ (G p.1 p.2))
      (mfderiv I_M I_N φ (G p.1 p.2) (W (G p.1 p.2)))
    have hψ_N : ContDiffAt ℝ 2 ψ_N (0, 0) := contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (mem_chart_source H_N (φ (G 0 0)))).comp (0, 0) hφG)
    have hw_N : ContDiffAt ℝ 2 w_N (0, 0) :=
      hφW_surf.contDiffAt_continuousLinearMapAt_trivializationAt
    have hΓ_N : MDifferentiableAt I_N 𝓘(ℝ, E_N →L[ℝ] E_N →L[ℝ] E_N) Γ_N (φ (G 0 0)) :=
      ((contMDiffOn_christoffelMap (n := ∞) (Module.finBasis ℝ E_N) hcov_N).contMDiffAt
        (e_N.open_baseSet.mem_nhds hbase_N)).mdifferentiableAt (by simp)
    have hA_ev : sectionCoord ℝ (F := E_N) (φ ∘ γ₁) A ((φ ∘ γ₁) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun q ↦ deriv (fun r ↦ w_N (q, r)) 0 +
          Γ_N (φ (G q 0)) (w_N (q, 0)) (deriv (fun r ↦ ψ_N (q, r)) 0) := by
      filter_upwards [((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually
        (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hφW_surf).and
          (hφG.continuousAt.preimage_mem_nhds (e_N.open_baseSet.mem_nhds hbase_N)))] with q
        ⟨hq, hqb⟩
      have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) I_N.tangent 2
          (fun r : ℝ ↦ TotalSpace.mk' E_N (φ (G q r))
            (mfderiv I_M I_N φ (G q r) (W (G q r)))) 0 :=
        ContMDiffAt.comp (f := fun r : ℝ ↦ (q, r)) (0 : ℝ) hq
          (contMDiff_iff_contDiff.mpr
            (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 fun r : ℝ ↦ (q, r))).contMDiffAt
      have hfq : MDifferentiableAt 𝓘(ℝ, ℝ) I_N (φ ∘ G q) 0 :=
        ((Bundle.contMDiff_proj (TangentSpace I_N)).contMDiffAt.comp 0 hcurve).mdifferentiableAt
          (by norm_num)
      have hV := differentiableAt_sectionCoord (φ ∘ G q)
        (fun r ↦ mfderiv I_M I_N φ (G q r) (W (G q r)))
        (hcurve.mdifferentiableAt (by norm_num))
        (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) _)
      rw [sectionCoord_apply, show A q = alongCurveWithin (leviCivitaConnection I_N N)
          (φ ∘ G q) (fun r ↦ mfderiv I_M I_N φ (G q r) (W (G q r))) Set.univ 0 from
          (alongCurveWithin_univ _ _ _ _).symm,
        ← symmL_alongCurveInChartWithin (leviCivitaConnection I_N N) (φ ∘ G q) _ hqb
          hfq.mdifferentiableWithinAt hV.differentiableWithinAt]
      change e_N.continuousLinearMapAt ℝ (φ (G q 0)) (e_N.symmL ℝ (φ (G q 0)) _) = _
      have hqb' : φ (G q 0) ∈ e_N.baseSet := hqb
      rw [e_N.continuousLinearMapAt_symmL (R := ℝ) hqb', alongCurveInChartWithin_apply,
        derivWithin_univ, derivWithin_univ]
      have hsc : sectionCoord ℝ (F := E_N) (φ ∘ G q)
          (fun r ↦ mfderiv I_M I_N φ (G q r) (W (G q r))) (φ (G 0 0)) =
          fun r ↦ w_N (q, r) := funext fun r ↦ sectionCoord_apply _ _ _ _
      rw [hsc]; rfl
    have hΓw : DifferentiableAt ℝ (fun q : ℝ ↦ Γ_N (φ (G q 0)) (w_N (q, 0))) 0 :=
      (hΓ_N.comp 0 hφγ₁_md).differentiableAt.clm_apply
        (DifferentiableAt.comp (f := fun q : ℝ ↦ (q, (0 : ℝ))) (0 : ℝ)
          (hw_N.differentiableAt (by norm_num))
          (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ))))
    exact (hw_N.differentiableAt_deriv_snd.add
      (hΓw.clm_apply hψ_N.differentiableAt_deriv_snd)).congr_of_eventuallyEq hA_ev
  have hT_M_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_M) γ₁ T_M (γ₁ 0)) 0 := by
    have hT_eq : T_M =ᶠ[𝓝 (0 : ℝ)]
        fun q ↦ leviCivitaConnection I_M M W (G q 0) (curveVelocity I_M (G q) 0) := by
      filter_upwards [hG_q_nhds] with q hq
      exact alongCurve_pullback (leviCivitaConnection I_M M) (G q) W
        (hasMFDerivAt_curveVelocity hq) (hW_md (G q 0))
    let e_M := trivializationAt E_M (TangentSpace I_M) (G 0 0)
    have hbase_M : G 0 0 ∈ e_M.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) (G 0 0)
    let B_M : M → E_M →L[ℝ] E_M := fun y ↦
      (e_M.continuousLinearMap (RingHom.id ℝ) e_M
        (TotalSpace.mk' (E_M →L[ℝ] E_M) y (leviCivitaConnection I_M M W y))).2
    have hB_md : MDifferentiableAt I_M 𝓘(ℝ, E_M →L[ℝ] E_M) B_M (G 0 0) := by
      have eh_cmd : ContMDiffOn I_M 𝓘(ℝ, E_M →L[ℝ] E_M) 1 B_M e_M.baseSet := by
        rw [← (e_M.continuousLinearMap (RingHom.id ℝ) e_M).contMDiffOn_section_iff
          e_M.open_baseSet (by simp)]
        exact (CovariantDerivative.contMDiffOn_leviCivitaConnection (I := I_M) (M := M)
          (n := 1) (m := ∞) (k := ∞) isOpen_univ (by simp) (by simp)
          (hW_cmd.of_le (by simp)).contMDiffOn).mono (Set.subset_univ _)
      exact (eh_cmd.contMDiffAt (e_M.open_baseSet.mem_nhds hbase_M)).mdifferentiableAt one_ne_zero
    have hB_comp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E_M →L[ℝ] E_M) (B_M ∘ γ₁) 0 :=
      MDifferentiableAt.comp (f := γ₁) (0 : ℝ) hB_md hγ₁_md
    refine (hB_comp.differentiableAt.clm_apply
      (hG.differentiableAt_sectionCoord_curveVelocity_snd hbase_M)).congr_of_eventuallyEq ?_
    filter_upwards [hT_eq,
      hγ₁_md.continuousAt.preimage_mem_nhds (e_M.open_baseSet.mem_nhds hbase_M)] with q hTq hqb
    rw [sectionCoord_apply, hTq, sectionCoord_apply]
    simp only [B_M, Bundle.Trivialization.continuousLinearMap_apply, Function.comp_apply,
      ContinuousLinearMap.comp_apply]
    rw [show γ₁ q = G q 0 from rfl, e_M.symmL_continuousLinearMapAt hqb]
  have hT_N_coord := hφ2.contMDiff.contMDiffAt.differentiableAt_sectionCoord_mfderiv le_rfl
    hγ₁_md hT_M_coord
  have hη_coord :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ₁) η ((φ ∘ γ₁) 0)) 0 :=
    (show sectionCoord ℝ (F := E_N) (φ ∘ γ₁) η ((φ ∘ γ₁) 0) =
        sectionCoord ℝ (F := E_N) (φ ∘ γ₁) A ((φ ∘ γ₁) 0) -
          sectionCoord ℝ (F := E_N) (φ ∘ γ₁) T_N ((φ ∘ γ₁) 0) from
      funext fun _ ↦ by simp [sectionCoord_apply, η, map_sub]) ▸ hA_coord.sub hT_N_coord
  have hη_eq : ∀ᶠ q in 𝓝 (0 : ℝ), η q =
      manifoldSecondFundamentalForm I_M I_N φ (γ₁ q)
        (curveVelocity I_M (G q) 0) (W (γ₁ q)) := by
    filter_upwards [hG_q_nhds] with q hq
    have hWq := differentiableAt_sectionCoord (G q) _ ((hW_md (G q 0)).comp 0 hq)
      (FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) (G q 0))
    change A q - T_N q = _
    rw [show A q = T_N q + _ from
      alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ2 hq hWq]; abel
  have hZ_M_coord := differentiableAt_sectionCoord γ₁ (fun q ↦ Z (γ₁ q))
    (MDifferentiableAt.comp (f := γ₁) (0 : ℝ) (hZ_md (G 0 0)) hγ₁_md)
    (FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) (G 0 0))
  have hZ_N_coord := hφ2.contMDiff.contMDiffAt.differentiableAt_sectionCoord_mfderiv le_rfl
    hγ₁_md hZ_M_coord
  have huniq := ((isMetricCompatible_leviCivitaConnection I_N).hasDerivAt_inner_alongCurve
    hφγ₁_md hη_coord hZ_N_coord).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [hη_eq] with q hq
      rw [hq]; exact inner_manifoldSecondFundamentalForm_mfderiv_eq_zero _ _ _ _ _)
  have hηDZ : inner ℝ (η 0) (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ₁)
        (fun q ↦ mfderiv I_M I_N φ (γ₁ q) (Z (γ₁ q))) 0) =
      inner ℝ (manifoldSecondFundamentalForm I_M I_N φ (G 0 0)
          (curveVelocity I_M (G 0) 0) (W (G 0 0)))
        (manifoldSecondFundamentalForm I_M I_N φ (G 0 0)
          (curveVelocity I_M γ₁ 0) (Z (G 0 0))) := by
    rw [alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm
      hφ2 hγ₁_md hZ_M_coord, hη_eq.self_of_nhds, inner_add_right,
      inner_manifoldSecondFundamentalForm_mfderiv_eq_zero, zero_add]
  change inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ₁) A 0)
      (mfderiv I_M I_N φ (G 0 0) (Z (G 0 0))) = _
  rw [show A = fun q ↦ T_N q + η q from funext fun _ ↦ by simp [η],
    alongCurve_add (leviCivitaConnection I_N N) (φ ∘ γ₁) T_N η hT_N_coord hη_coord,
    alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ2 hγ₁_md hT_M_coord,
    inner_add_left, inner_add_left, hφ2.inner_mfderiv (G 0 0),
    inner_manifoldSecondFundamentalForm_mfderiv_eq_zero, add_zero]
  linarith [huniq, hηDZ]

/-- **Curved-ambient Gauss curvature equation**: for any `C³` isometric immersion `φ : M → N`,
`⟪R^M_x(u, v) w, z⟫ = ⟪R^N_{φ x}(dφ u, dφ v) dφ w, dφ z⟫ + ⟪II(v, w), II(u, z)⟫ -
⟪II(u, w), II(v, z)⟫`. -/
theorem inner_curvatureTensor_eq_ambient_add_secondFundamentalForm
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 3 φ) (x : M)
    (u v w z : TangentSpace I_M x) :
    inner ℝ ((leviCivitaConnection I_M M).curvatureTensor x u v w) z =
      inner ℝ ((leviCivitaConnection I_N N).curvatureTensor (φ x)
            (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x w))
          (mfderiv I_M I_N φ x z) +
        inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x v w)
          (manifoldSecondFundamentalForm I_M I_N φ x u z) -
        inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u w)
          (manifoldSecondFundamentalForm I_M I_N φ x v z) := by
  have hφ2 : IsIsometricImmersion I_M I_N 2 φ := hφ.of_le (by norm_num)
  obtain ⟨W, hW_cmd, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ w
  obtain ⟨Z, hZ_cmd, hZx⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ z
  let F : ℝ → ℝ → M := fun q r ↦ riemannianExp I_M M x (q • u + r • v)
  have hF_cmd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_M 2 (fun p : ℝ × ℝ ↦ F p.1 p.2) (0, 0) :=
    ((contMDiffAt_riemannianExp (by simp)).of_le (by simp)).comp (0, 0)
      (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ p.1 • u + p.2 • v).contMDiff.contMDiffAt
  have hF00 : F 0 0 = x := by simp [F]
  have hF_q0 : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (fun q ↦ F q 0) 0 :=
    (ContMDiffAt.comp (f := fun q : ℝ ↦ (q, (0 : ℝ))) (0 : ℝ) hF_cmd
      (contMDiff_iff_contDiff.mpr
        (contDiff_id.prodMk contDiff_const : ContDiff ℝ 2 fun q : ℝ ↦ (q, (0 : ℝ)))).contMDiffAt
      ).mdifferentiableAt (by norm_num)
  have hF_0r : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (fun r ↦ F 0 r) 0 :=
    (ContMDiffAt.comp (f := fun r : ℝ ↦ ((0 : ℝ), r)) (0 : ℝ) hF_cmd
      (contMDiff_iff_contDiff.mpr
        (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 fun r : ℝ ↦ ((0 : ℝ), r))).contMDiffAt
      ).mdifferentiableAt (by norm_num)
  have hvel_eq (a : TangentSpace I_M x) (γ : ℝ → M)
      (hEq : γ = fun t ↦ riemannianExp I_M M x (t • a)) :
      HEq (curveVelocity I_M γ 0) a := by
    subst hEq; rw [curveVelocity_riemannianExp_smul_zero]; rfl
  have hm1 := inner_alongCurve_alongCurve_mfderiv_eq hφ hW_cmd hZ_cmd hF_cmd
  have hm2 := inner_alongCurve_alongCurve_mfderiv_eq hφ hW_cmd hZ_cmd (G := fun r q ↦ F q r)
    (ContMDiffAt.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1)) (0, 0) hF_cmd
      (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ (p.2, p.1)).contMDiff.contMDiffAt)
  have hW_F : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_M.tangent 2
      (fun p : ℝ × ℝ ↦ TotalSpace.mk' E_M (F p.1 p.2) (W (F p.1 p.2))) (0, 0) :=
    ContMDiffAt.comp (f := fun p : ℝ × ℝ ↦ F p.1 p.2) (0, 0) ((hW_cmd (F 0 0)).of_le (by simp))
      hF_cmd
  have hφW_F : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_N.tangent 2
      (fun p : ℝ × ℝ ↦ TotalSpace.mk' E_N ((fun q r ↦ φ (F q r)) p.1 p.2)
        (mfderiv I_M I_N φ (F p.1 p.2) (W (F p.1 p.2)))) (0, 0) := by
    have hcomp := ContMDiffAt.comp
      (f := fun p : ℝ × ℝ ↦ TotalSpace.mk' E_M (F p.1 p.2) (W (F p.1 p.2))) (0, 0)
      ((hφ.contMDiff.contMDiff_tangentMap (m := 2) (by norm_num)).contMDiffAt
        (x := TotalSpace.mk' E_M (F 0 0) (W (F 0 0)))) hW_F
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcomm_M := alongCurve_alongCurve_sub_alongCurve_alongCurve (leviCivitaConnection I_M M)
    (f := F) (W := fun q r ↦ W (F q r)) hW_F
  have hcomm_N :=
    alongCurve_alongCurve_sub_alongCurve_alongCurve (leviCivitaConnection I_N N)
      (f := fun q r ↦ φ (F q r)) (W := fun q r ↦ mfderiv I_M I_N φ (F q r) (W (F q r))) hφW_F
  have hvel_φ {γ : ℝ → M} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0) :
      curveVelocity I_N (fun t ↦ φ (γ t)) 0 =
        mfderiv I_M I_N φ (γ 0) (curveVelocity I_M γ 0) := by
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply 0 (hφ2.mdifferentiableAt (by norm_num) (γ 0)) hγ (1 : ℝ)
  rw [hvel_φ hF_q0, hvel_φ hF_0r] at hcomm_N
  have hcast : ∀ (y : M) (hy : y = x) (u' v' : TangentSpace I_M y),
      HEq u' u → HEq v' v →
      inner ℝ ((leviCivitaConnection I_N N).curvatureTensor (φ y)
            (mfderiv I_M I_N φ y u') (mfderiv I_M I_N φ y v') (mfderiv I_M I_N φ y (W y)))
          (mfderiv I_M I_N φ y (Z y)) =
        inner ℝ ((leviCivitaConnection I_M M).curvatureTensor y u' v' (W y)) (Z y) -
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y v' (W y))
            (manifoldSecondFundamentalForm I_M I_N φ y u' (Z y)) +
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ y u' (W y))
            (manifoldSecondFundamentalForm I_M I_N φ y v' (Z y)) →
      inner ℝ ((leviCivitaConnection I_M M).curvatureTensor x u v w) z =
        inner ℝ ((leviCivitaConnection I_N N).curvatureTensor (φ x)
              (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) (mfderiv I_M I_N φ x w))
            (mfderiv I_M I_N φ x z) +
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x v w)
            (manifoldSecondFundamentalForm I_M I_N φ x u z) -
          inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u w)
            (manifoldSecondFundamentalForm I_M I_N φ x v z) := by
    rintro y rfl u' v' hu' hv' h
    rcases heq_iff_eq.mp hu' with rfl; rcases heq_iff_eq.mp hv' with rfl
    rw [hWx, hZx] at h; linarith
  refine hcast (F 0 0) hF00 _ _
    (hvel_eq u (fun q ↦ F q 0) (funext fun q ↦ by simp [F]))
    (hvel_eq v (fun r ↦ F 0 r) (funext fun r ↦ by simp [F])) ?_
  rw [← hcomm_N, ← hcomm_M, inner_sub_left, inner_sub_left]; dsimp only at hm1 hm2
  change inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ fun q ↦ F q 0)
        (fun q ↦ alongCurve (leviCivitaConnection I_N N) (φ ∘ F q)
          (fun r ↦ mfderiv I_M I_N φ (F q r) (W (F q r))) 0) 0)
        (mfderiv I_M I_N φ (F 0 0) (Z (F 0 0))) -
      inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ fun r ↦ F 0 r)
        (fun r ↦ alongCurve (leviCivitaConnection I_N N) (φ ∘ fun q ↦ F q r)
          (fun q ↦ mfderiv I_M I_N φ (F q r) (W (F q r))) 0) 0)
        (mfderiv I_M I_N φ (F 0 0) (Z (F 0 0))) = _
  linarith [hm1, hm2]

omit [FiniteDimensional ℝ E_M] [T2Space M] [I_M.Boundaryless] [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [FiniteDimensional ℝ E_N] [T2Space N] [IsManifold I_N ∞ N]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
/-- The differential of an isometric immersion preserves linear independence of tangent pairs. -/
theorem linearIndependent_mfderiv_pair_of_isIsometricImmersion {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N r φ) (x : M) {u v : TangentSpace I_M x}
    (huv : LinearIndependent ℝ ![u, v]) :
    LinearIndependent ℝ ![mfderiv I_M I_N φ x u, mfderiv I_M I_N φ x v] := by
  rw [show ![mfderiv I_M I_N φ x u, mfderiv I_M I_N φ x v] =
      (mfderiv I_M I_N φ x).toLinearMap ∘ ![u, v] by ext i; fin_cases i <;> rfl]
  exact huv.map' _ (LinearMap.ker_eq_bot.mpr (hφ.mfderiv_injective x))

/-- **Gauss sectional curvature equation** for linearly independent `u, v ∈ T_x M`. -/
theorem sectionalCurvature_sub_ambient_eq {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 3 φ)
    (x : M) {u v : TangentSpace I_M x} (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection I_M M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I_M)
        x u v -
      (leviCivitaConnection I_N N).sectionalCurvature (isMetricCompatible_leviCivitaConnection I_N)
        (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) =
      (inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u u)
          (manifoldSecondFundamentalForm I_M I_N φ x v v) -
        ‖manifoldSecondFundamentalForm I_M I_N φ x u v‖ ^ 2) /
        (‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2) := by
  have hgram : (Matrix.gram ℝ ![mfderiv I_M I_N φ x u, mfderiv I_M I_N φ x v]).det =
      (Matrix.gram ℝ ![u, v]).det := by
    rw [Matrix.real_det_gram_fin_two, Matrix.real_det_gram_fin_two,
      hφ.inner_mfderiv, hφ.inner_mfderiv, hφ.inner_mfderiv]
  have hdet_eq : (Matrix.gram ℝ ![u, v]).det = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hdet_ne : ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 ≠ 0 :=
    hdet_eq ▸ Matrix.det_gram_ne_zero_iff_linearIndependent.mpr huv
  rw [CovariantDerivative.sectionalCurvature_apply, CovariantDerivative.sectionalCurvature_apply,
    hgram, ← sub_div, hdet_eq, div_eq_iff hdet_ne, div_mul_cancel₀ _ hdet_ne,
    inner_curvatureTensor_eq_ambient_add_secondFundamentalForm hφ x u v v u,
    manifoldSecondFundamentalForm_symm (hφ.contMDiff.of_le (by norm_num) x) v u,
    real_inner_comm (manifoldSecondFundamentalForm _ _ _ _ v v), real_inner_self_eq_norm_sq]
  ring

/-- **Gauss sectional curvature equation for an orthonormal pair**. -/
theorem sectionalCurvature_sub_ambient_eq_of_orthonormal {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N 3 φ) (x : M) {u v : TangentSpace I_M x}
    (huv : Orthonormal ℝ ![u, v]) :
    (leviCivitaConnection I_M M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I_M)
        x u v -
      (leviCivitaConnection I_N N).sectionalCurvature (isMetricCompatible_leviCivitaConnection I_N)
        (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) =
      inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u u)
          (manifoldSecondFundamentalForm I_M I_N φ x v v) -
        ‖manifoldSecondFundamentalForm I_M I_N φ x u v‖ ^ 2 := by
  rw [sectionalCurvature_sub_ambient_eq hφ x huv.linearIndependent,
    show ‖u‖ = 1 by simpa using huv.1 0, show ‖v‖ = 1 by simpa using huv.1 1,
    show inner ℝ u v = 0 by simpa using huv.2 (show (0 : Fin 2) ≠ 1 by decide)]
  norm_num

/-- **Otsuki-pair sectional curvature identity** for orthogonal nonzero `u, v` with
`II(u, u) = II(v, v)` and `II(u, v) = 0`. -/
theorem sectionalCurvature_sub_ambient_eq_norm_sq {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N 3 φ) (x : M) {u v : TangentSpace I_M x}
    (hu : u ≠ 0) (hv : v ≠ 0) (horth : inner ℝ u v = 0)
    (heq : manifoldSecondFundamentalForm I_M I_N φ x u u =
      manifoldSecondFundamentalForm I_M I_N φ x v v)
    (hzero : manifoldSecondFundamentalForm I_M I_N φ x u v = 0) :
    (leviCivitaConnection I_M M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I_M)
        x u v -
      (leviCivitaConnection I_N N).sectionalCurvature (isMetricCompatible_leviCivitaConnection I_N)
        (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) =
      ‖manifoldSecondFundamentalForm I_M I_N φ x u u‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]; intro c hc
    have h0 := congrArg (inner ℝ u) hc
    rw [inner_smul_right, horth, real_inner_self_eq_norm_sq] at h0
    have hc0 : c = 0 :=
      (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
    exact hv (by simpa [hc0] using hc.symm)
  rw [sectionalCurvature_sub_ambient_eq hφ x hli, ← heq, hzero, horth,
    real_inner_self_eq_norm_sq, norm_zero]
  ring

/-- **Otsuki-pair sectional curvature upper bound** for linearly independent `u, v`. -/
theorem sectionalCurvature_le_ambient_add_of_otsuki_pair {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N 3 φ) (x : M) {u v : TangentSpace I_M x}
    (huv : LinearIndependent ℝ ![u, v])
    (heq : manifoldSecondFundamentalForm I_M I_N φ x u u =
      manifoldSecondFundamentalForm I_M I_N φ x v v)
    (hzero : manifoldSecondFundamentalForm I_M I_N φ x u v = 0) :
    (leviCivitaConnection I_M M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I_M)
        x u v ≤
      (leviCivitaConnection I_N N).sectionalCurvature (isMetricCompatible_leviCivitaConnection I_N)
          (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) +
        ‖manifoldSecondFundamentalForm I_M I_N φ x u u‖ ^ 2 /
          (‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2) := by
  have h := sectionalCurvature_sub_ambient_eq hφ x huv
  rw [← heq, hzero, real_inner_self_eq_norm_sq, norm_zero, zero_pow two_ne_zero, sub_zero] at h
  linarith

end GaussCurvature

end TauCeti.Manifold

end
