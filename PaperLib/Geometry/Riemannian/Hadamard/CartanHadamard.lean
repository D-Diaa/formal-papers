/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicFlow.UnitTangent
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Sphere.Connected

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RiemannianCovering
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Nonsingular
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# The Riemannian Cartan–Hadamard Theorem and Global Logarithm

This module proves the Riemannian Cartan–Hadamard theorem and develops the global exponential
diffeomorphism, global Riemannian logarithm, normal domains, isometric geodesic lines, unique
unit-speed connecting geodesics, and smooth isometry equivariance on complete, simply connected,
boundaryless smooth finite-dimensional Riemannian manifolds of nonpositive sectional curvature
(`HasNonposSectionalCurvature I M`), under standard Lean axioms.

## Main declarations

* `Riemannian.geodesicInterval_eq_univ_of_completeSpace`:
  completeness makes `geodesicInterval I M p v = Set.univ`.
* `Riemannian.hadamardExpDiffeomorph`, `Riemannian.coe_hadamardExpDiffeomorph`,
  `Riemannian.hadamardExpDiffeomorph_zero`:
  global smooth exponential diffeomorphism `T_p M ≃ₘ^∞ M`.
* `Riemannian.hadamardLog`, `Riemannian.hadamardLog_def`,
  `Riemannian.riemannianExp_hadamardLog`, `Riemannian.hadamardLog_riemannianExp`,
  `Riemannian.hadamardLog_self`, `Riemannian.hadamardLog_eq_zero_iff`,
  `Riemannian.contMDiff_hadamardLog`, `Riemannian.continuous_hadamardLog`,
  `Riemannian.hadamardLog_eq_riemannianLog_of_mem_image`,
  `Riemannian.hadamardLog_eq_riemannianLog_ball`:
  global smooth Riemannian logarithm and its API.
* `Riemannian.isNormalDomain_univ_of_hasNonposSectionalCurvature`,
  `Riemannian.isNormalDomain_ball_of_hasNonposSectionalCurvature`,
  `Riemannian.norm_hadamardLog`, `Riemannian.dist_riemannianExp_eq_norm`,
  `Riemannian.dist_maximalGeodesic_eq_abs_mul_norm`,
  `Riemannian.isIsometricLine_maximalGeodesic_of_unit`,
  `Riemannian.existsUnique_unitGeodesic_connecting`:
  global normal domains, exact radial distances, isometric geodesic lines, and unique unit
  connecting geodesics.
* `Riemannian.riemannianIsometry_hasNonposSectionalCurvature_iff`,
  `Riemannian.mfderiv_hadamardLog`:
  curvature preservation and equivariance of `hadamardLog` under `RiemannianIsometry`.
* `Riemannian.hasNonposSectionalCurvature_upperHalfSpace`,
  `Riemannian.euclideanSpace_cartanHadamard_witness`,
  `Riemannian.sphere_two_cartanHadamard_sharpness_witness`,
  `Riemannian.sphere_one_cartanHadamard_sharpness_witness`:
  positive witnesses on `ℝ²` and `ℍⁿ` and negative sharpness witnesses on `S²` and `S¹`.
-/

public noncomputable section

open Bundle Filter Manifold Metric PaperLib.Geometry.Riemannian Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Riemannian

/-! ### 1. Completeness and Nonpositive-Curvature Helpers -/

section CompleteNonposHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem contMDiff_riemannianExp_of_completeSpace (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
  have hcont := contMDiffOn_riemannianExp (I := I) (M := M) p
  rwa [expDomain_eq_univ_of_completeSpace p, contMDiffOn_univ] at hcont

private theorem norm_le_norm_mfderiv_riemannianExp_of_hadamard
    (hK : HasNonposSectionalCurvature I M) (p : M) (v w : TangentSpace I p) :
    ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ := by
  have hv : v ∈ expDomain I M p := by rw [expDomain_eq_univ_of_completeSpace p]; exact mem_univ v
  rw [hasNonposSectionalCurvature_iff] at hK
  exact norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos hv (fun t _ ↦ hK _) w

/-- On a complete Riemannian manifold, every maximal geodesic is defined on all of `ℝ`. -/
theorem geodesicInterval_eq_univ_of_completeSpace (p : M) (v : TangentSpace I p) :
    geodesicInterval I M p v = Set.univ := by
  rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace p, preimage_univ]

end CompleteNonposHelpers

/-! ### 2. Cartan–Hadamard Diffeomorphism, Global Logarithm, and Geodesic Lines -/

section CartanHadamard

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Cartan–Hadamard Theorem.** On a complete, simply connected, boundaryless smooth
finite-dimensional Riemannian manifold of nonpositive sectional curvature, the exponential map at
any base point `p` is a global `C^∞` diffeomorphism `T_p M ≃ₘ^∞ M`. -/
def hadamardExpDiffeomorph (hK : HasNonposSectionalCurvature I M) (p : M) :
    Diffeomorph 𝓘(ℝ, TangentSpace I p) I (TangentSpace I p) M ∞ :=
  let _ : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  TauCeti.expandingDiffeomorph
    (contMDiff_riemannianExp_of_completeSpace p)
    (norm_le_norm_mfderiv_riemannianExp_of_hadamard hK p)
    (TauCeti.finrank_tangentSpace p)

@[simp]
theorem coe_hadamardExpDiffeomorph (hK : HasNonposSectionalCurvature I M) (p : M)
    (v : TangentSpace I p) :
    hadamardExpDiffeomorph hK p v = riemannianExp I M p v := by
  dsimp only [hadamardExpDiffeomorph]
  exact TauCeti.coe_expandingDiffeomorph
    (contMDiff_riemannianExp_of_completeSpace p)
    (norm_le_norm_mfderiv_riemannianExp_of_hadamard hK p)
    (TauCeti.finrank_tangentSpace p) v

/-- At the zero tangent vector, `hadamardExpDiffeomorph hK p 0` evaluates to the base point `p`. -/
theorem hadamardExpDiffeomorph_zero (hK : HasNonposSectionalCurvature I M) (p : M) :
    hadamardExpDiffeomorph hK p 0 = p := by
  rw [coe_hadamardExpDiffeomorph, riemannianExp_zero]

/-- The **global Riemannian logarithm** on a Hadamard manifold, defined as the inverse of the
global exponential diffeomorphism `hadamardExpDiffeomorph hK p`. -/
def hadamardLog (hK : HasNonposSectionalCurvature I M) (p q : M) : TangentSpace I p :=
  (hadamardExpDiffeomorph hK p).symm q

/-- Definitional formula for `hadamardLog`. -/
theorem hadamardLog_def (hK : HasNonposSectionalCurvature I M) (p q : M) :
    hadamardLog hK p q = (hadamardExpDiffeomorph hK p).symm q := by rfl

@[simp]
theorem riemannianExp_hadamardLog (hK : HasNonposSectionalCurvature I M) (p q : M) :
    riemannianExp I M p (hadamardLog hK p q) = q := by
  rw [hadamardLog_def, ← coe_hadamardExpDiffeomorph hK p,
    (hadamardExpDiffeomorph hK p).apply_symm_apply]

@[simp]
theorem hadamardLog_riemannianExp (hK : HasNonposSectionalCurvature I M) (p : M)
    (v : TangentSpace I p) :
    hadamardLog hK p (riemannianExp I M p v) = v := by
  rw [hadamardLog_def, ← coe_hadamardExpDiffeomorph hK p,
    (hadamardExpDiffeomorph hK p).symm_apply_apply]

@[simp]
theorem hadamardLog_self (hK : HasNonposSectionalCurvature I M) (p : M) :
    hadamardLog hK p p = 0 := by
  simpa only [riemannianExp_zero] using hadamardLog_riemannianExp hK p 0

@[simp, grind =]
theorem hadamardLog_eq_zero_iff (hK : HasNonposSectionalCurvature I M) {p q : M} :
    hadamardLog hK p q = 0 ↔ q = p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← riemannianExp_hadamardLog hK p q, h, riemannianExp_zero]
  · subst h
    exact hadamardLog_self hK q

/-- The global Riemannian logarithm `hadamardLog hK p` is `C^∞` on all of `M`. -/
theorem contMDiff_hadamardLog (hK : HasNonposSectionalCurvature I M) (p : M) :
    ContMDiff I 𝓘(ℝ, TangentSpace I p) ∞ (hadamardLog hK p) :=
  (hadamardExpDiffeomorph hK p).symm.contMDiff

/-- The global Riemannian logarithm `hadamardLog hK p` is continuous on all of `M`. -/
theorem continuous_hadamardLog (hK : HasNonposSectionalCurvature I M) (p : M) :
    Continuous (hadamardLog hK p) :=
  (contMDiff_hadamardLog hK p).continuous

/-- Injectivity of `riemannianExp I M p` on a Hadamard manifold. -/
theorem injective_riemannianExp_of_hasNonposSectionalCurvature
    (hK : HasNonposSectionalCurvature I M) (p : M) :
    Function.Injective (riemannianExp I M p) := by
  intro v₁ v₂ h
  have h' : hadamardExpDiffeomorph hK p v₁ = hadamardExpDiffeomorph hK p v₂ := by
    simpa only [coe_hadamardExpDiffeomorph] using h
  exact (hadamardExpDiffeomorph hK p).injective h'

/-- On a Hadamard manifold, the entire tangent space `Set.univ` at any base point `p` is a normal
domain. -/
theorem isNormalDomain_univ_of_hasNonposSectionalCurvature
    (hK : HasNonposSectionalCurvature I M) (p : M) :
    IsNormalDomain I M p Set.univ := by
  have hexp_univ := expDomain_eq_univ_of_completeSpace (I := I) p
  have hK' := (hasNonposSectionalCurvature_iff I M).mp hK
  have hld : IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) Set.univ := by
    rw [← hexp_univ]
    exact isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos hK' p
  exact
    { isOpen := isOpen_univ
      zero_mem := mem_univ 0
      starConvex := starConvex_univ 0
      subset_expDomain := hexp_univ.symm ▸ Subset.rfl
      injOn := (injective_riemannianExp_of_hasNonposSectionalCurvature hK p).injOn
      isLocalDiffeomorphOn := hld }

/-- On a Hadamard manifold, every open tangent ball `Metric.ball 0 r` (`r > 0`) at any base point
`p` is a normal domain. -/
theorem isNormalDomain_ball_of_hasNonposSectionalCurvature
    (hK : HasNonposSectionalCurvature I M) (p : M) {r : ℝ} (hr : 0 < r) :
    IsNormalDomain I M p (Metric.ball 0 r) :=
  (isNormalDomain_univ_of_hasNonposSectionalCurvature hK p).ball (subset_univ _) hr

/-- On the exponential image of any subset `U ⊆ T_p M`, `hadamardLog` agrees with
`riemannianLog`. -/
theorem hadamardLog_eq_riemannianLog_of_mem_image (hK : HasNonposSectionalCurvature I M)
    {p q : M} {U : Set (TangentSpace I p)} (hq : q ∈ riemannianExp I M p '' U) :
    hadamardLog hK p q = riemannianLog I M p U q := by
  conv_lhs => rw [← riemannianExp_riemannianLog hq, hadamardLog_riemannianExp]

/-- On a Hadamard manifold, the norm of the global logarithm equals the Riemannian distance. -/
theorem norm_hadamardLog (hK : HasNonposSectionalCurvature I M) (p q : M) :
    ‖hadamardLog hK p q‖ = dist p q := by
  obtain ⟨v, hv_exp, hv_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) p) q
  have hv_log : v = hadamardLog hK p q := by
    rw [← hv_exp, hadamardLog_riemannianExp]
  rwa [← hv_log]

/-- On a Hadamard manifold, `dist p (exp_p v) = ‖v‖` for every tangent vector `v : T_p M`. -/
theorem dist_riemannianExp_eq_norm (hK : HasNonposSectionalCurvature I M) (p : M)
    (v : TangentSpace I p) :
    dist p (riemannianExp I M p v) = ‖v‖ := by
  rw [← norm_hadamardLog hK p (riemannianExp I M p v), hadamardLog_riemannianExp]

/-- Inside any open ball `dist p q < r`, `hadamardLog hK p q` agrees with
`riemannianLog I M p (Metric.ball 0 r) q`. -/
theorem hadamardLog_eq_riemannianLog_ball (hK : HasNonposSectionalCurvature I M)
    {p q : M} (r : ℝ) (hr : dist p q < r) :
    hadamardLog hK p q = riemannianLog I M p (Metric.ball 0 r) q := by
  refine hadamardLog_eq_riemannianLog_of_mem_image hK ?_
  refine ⟨hadamardLog hK p q, ?_, riemannianExp_hadamardLog hK p q⟩
  rw [mem_ball_zero_iff, norm_hadamardLog]
  exact hr

/-- Along any maximal geodesic `maximalGeodesic I M p v` on a Hadamard manifold, distances scale
proportionally to parameter separation: `dist (γ s) (γ t) = |s - t| * ‖v‖`. -/
theorem dist_maximalGeodesic_eq_abs_mul_norm (hK : HasNonposSectionalCurvature I M)
    (p : M) (v : TangentSpace I p) (s t : ℝ) :
    dist (maximalGeodesic I M p v s) (maximalGeodesic I M p v t) = |s - t| * ‖v‖ := by
  have hI : geodesicInterval I M p v = Set.univ := geodesicInterval_eq_univ_of_completeSpace p v
  have hs : s ∈ geodesicInterval I M p v := hI ▸ mem_univ s
  have hadd := maximalGeodesic_add (I := I) (M := M) (p := p) (v := v) hs
    (hI ▸ mem_univ (s + (t - s)))
  rw [add_sub_cancel] at hadd
  have hvel_norm : ‖curveVelocityWithin I (maximalGeodesic I M p v)
      (geodesicInterval I M p v) s‖ = ‖v‖ := by
    rw [hI, curveVelocityWithin_univ, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      inner_curveVelocity_maximalGeodesic_self hs]
  have h1 := dist_riemannianExp_eq_norm hK (maximalGeodesic I M p v s)
    ((t - s) • curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) s)
  rw [riemannianExp_smul, ← hadd, norm_smul, Real.norm_eq_abs, hvel_norm, abs_sub_comm] at h1
  exact h1

/-- **Isometric lines in a Hadamard manifold.** Every unit-speed maximal geodesic is a global
isometric embedding `ℝ → M`. -/
theorem isIsometricLine_maximalGeodesic_of_unit (hK : HasNonposSectionalCurvature I M)
    {p : M} {u : TangentSpace I p} (hu : ‖u‖ = 1) (s t : ℝ) :
    dist (maximalGeodesic I M p u s) (maximalGeodesic I M p u t) = |s - t| := by
  rw [dist_maximalGeodesic_eq_abs_mul_norm hK p u s t, hu, mul_one]

/-- **Unique connecting geodesic on a Hadamard manifold.** For distinct points `p ≠ q`, there is
a unique unit tangent vector `u : T_p M` whose maximal geodesic reaches `q` at time `dist p q`. -/
theorem existsUnique_unitGeodesic_connecting (hK : HasNonposSectionalCurvature I M)
    {p q : M} (hpq : p ≠ q) :
    ∃! u : TangentSpace I p, ‖u‖ = 1 ∧ maximalGeodesic I M p u (dist p q) = q := by
  have hpos : 0 < dist p q := dist_pos.mpr hpq
  set v := hadamardLog hK p q
  have hv_norm : ‖v‖ = dist p q := norm_hadamardLog hK p q
  set u := (dist p q)⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hv_norm, inv_mul_cancel₀ hpos.ne']
  have hu_exp : maximalGeodesic I M p u (dist p q) = q := by
    rw [← riemannianExp_smul, show dist p q • u = v from smul_inv_smul₀ hpos.ne' v]
    exact riemannianExp_hadamardLog hK p q
  refine ⟨u, ⟨hu_norm, hu_exp⟩, fun u' ⟨_, hu'_exp⟩ ↦ ?_⟩
  rw [← riemannianExp_smul] at hu'_exp
  have hsmul : dist p q • u' = v :=
    injective_riemannianExp_of_hasNonposSectionalCurvature hK p
      (hu'_exp.trans (riemannianExp_hadamardLog hK p q).symm)
  calc
    u' = (dist p q)⁻¹ • (dist p q • u') := (inv_smul_smul₀ hpos.ne' u').symm
    _ = u := by rw [hsmul]

end CartanHadamard

/-! ### 3. Isometry Equivariance of Curvature and Global Logarithm -/

section IsometryEquivariance

/-- Smooth Riemannian isometries preserve `HasNonposSectionalCurvature`. -/
theorem riemannianIsometry_hasNonposSectionalCurvature_iff
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (Φ : RiemannianIsometry I₁ I₂ M₁ M₂) :
    HasNonposSectionalCurvature I₂ M₂ ↔ HasNonposSectionalCurvature I₁ M₁ := by
  rw [hasNonposSectionalCurvature_iff, hasNonposSectionalCurvature_iff]
  constructor
  · intro hK x u v huv
    rw [← Φ.isLocalRiemannianIsometry.sectionalCurvature_mfderiv]
    refine hK (Φ x) _ _ ?_
    let e := (Φ.mfderivToLinearIsometryEquiv x).toLinearEquiv
    have he : ∀ w, e w = mfderiv I₁ I₂ Φ x w := Φ.mfderivToLinearIsometryEquiv_apply x
    have hcomp : e ∘ ![u, v] = ![mfderiv I₁ I₂ Φ x u, mfderiv I₁ I₂ Φ x v] := by
      ext i; fin_cases i <;> simp [he]
    rw [← hcomp]
    exact (e.toLinearMap.linearIndependent_iff (LinearEquiv.ker e)).2 huv
  · intro hK y u' v' huv
    have hsurj : Function.Surjective Φ := Φ.toEquiv.surjective
    obtain ⟨x, rfl⟩ := hsurj y
    let e := (Φ.mfderivToLinearIsometryEquiv x).toLinearEquiv
    have he : ∀ w, e w = mfderiv I₁ I₂ Φ x w := Φ.mfderivToLinearIsometryEquiv_apply x
    obtain ⟨u, rfl⟩ := e.surjective u'
    obtain ⟨v, rfl⟩ := e.surjective v'
    rw [he, he, Φ.isLocalRiemannianIsometry.sectionalCurvature_mfderiv]
    refine hK x u v ?_
    have hcomp : e ∘ ![u, v] = ![e u, e v] := by ext i; fin_cases i <;> simp
    rw [← hcomp] at huv
    exact (e.toLinearMap.linearIndependent_iff (LinearEquiv.ker e)).1 huv

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [SimplyConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [SimplyConnectedSpace N]
  [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N] [CompleteSpace N]

/-- **Equivariance of the global Riemannian logarithm under smooth Riemannian isometries.** -/
theorem mfderiv_hadamardLog (Φ : RiemannianIsometry I J M N)
    (hKM : HasNonposSectionalCurvature I M) (hKN : HasNonposSectionalCurvature J N)
    (p q : M) :
    mfderiv I J Φ p (hadamardLog hKM p q) = hadamardLog hKN (Φ p) (Φ q) := by
  have h := congrArg (hadamardLog hKN (Φ p)) (Φ.riemannianExp_mfderiv p (hadamardLog hKM p q))
  simpa only [hadamardLog_riemannianExp, riemannianExp_hadamardLog] using h

end IsometryEquivariance

/-! ### 4. Model Witnesses and Hypothesis-Sharpness Counterexamples -/

section Witnesses

/-- Every finite-dimensional upper half-space hyperbolic model `UpperHalfSpace E` has nonpositive
sectional curvature. -/
theorem hasNonposSectionalCurvature_upperHalfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    HasNonposSectionalCurvature 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) := by
  rw [hasNonposSectionalCurvature_iff]
  intro x u v huv
  rw [(UpperHalfSpace.hasConstantSectionalCurvature.hasSectionalCurvatureAt x).sectionalCurvature_eq
    u v huv]
  norm_num

/-- **Positive witness on the Euclidean plane `ℝ²`.** `EuclideanSpace ℝ (Fin 2)` satisfies all
hypotheses of Cartan–Hadamard, and its global logarithm is `q ↦ q - p` with norm `dist p q`. -/
theorem euclideanSpace_cartanHadamard_witness (p q : EuclideanSpace ℝ (Fin 2)) :
    let hK : HasNonposSectionalCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) := hasNonposSectionalCurvature_model_space
    let _ : SimplyConnectedSpace (EuclideanSpace ℝ (Fin 2)) :=
      let _ : SimplyConnectedSpace (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
        @SimplyConnectedSpace.ofContractible _ _
          ((convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).contractibleSpace
            ⟨0, trivial⟩)
      (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 2))).symm.toHomotopyEquiv.simplyConnectedSpace
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      hadamardLog hK p q = (NormedSpace.fromTangentSpace p).symm (q - p) ∧
      ‖hadamardLog hK p q‖ = dist p q := by
  intro hK instSC
  have e₀_ne : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congrArg norm h
    simp at h0
  refine ⟨⟨0, EuclideanSpace.single 0 1, e₀_ne.symm⟩, ?_, norm_hadamardLog hK p q⟩
  apply (hadamardExpDiffeomorph hK p).injective
  change hadamardExpDiffeomorph hK p (hadamardLog hK p q) =
    hadamardExpDiffeomorph hK p ((NormedSpace.fromTangentSpace p).symm (q - p))
  rw [coe_hadamardExpDiffeomorph, coe_hadamardExpDiffeomorph, riemannianExp_hadamardLog,
    riemannianExp_model_space, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]

/-- **Negative sharpness witness for `HasNonposSectionalCurvature` on `S²`.** The round unit
2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` is nontrivial, complete, simply
connected, boundaryless, and `C^∞` Riemannian, yet has positive sectional curvature (`¬
HasNonposSectionalCurvature`) and its exponential map fails to be injective at every point. -/
theorem sphere_two_cartanHadamard_sharpness_witness :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let S2 := Metric.sphere (0 : E₃) 1
    let _ : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    let _ : ConnectedSpace S2 := TauCeti.connectedSpace_euclideanSphere (by norm_num)
    let ms := MetricSpace.ofRiemannianMetric (𝓡 2) S2
    Nontrivial S2 ∧
      @CompleteSpace S2 ms.toPseudoMetricSpace.toUniformSpace ∧
      SimplyConnectedSpace S2 ∧
      @IsRiemannianManifold (EuclideanSpace ℝ (Fin 2)) _ _ _ _ (𝓡 2) S2 _
        ms.toPseudoEMetricSpace _ _ ∧
      ¬ HasNonposSectionalCurvature (𝓡 2) S2 ∧
      ∀ p : S2, ¬ Function.Injective (riemannianExp (𝓡 2) S2 p) := by
  intro E₃ S2 instFact instConn ms
  have hcomp : @CompleteSpace S2 ms.toPseudoMetricSpace.toUniformSpace :=
    @complete_of_compact S2 ms.toPseudoMetricSpace.toUniformSpace _
  have hsc : SimplyConnectedSpace S2 :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  have hRM : @IsRiemannianManifold (EuclideanSpace ℝ (Fin 2)) _ _ _ _ (𝓡 2) S2 _
      ms.toPseudoEMetricSpace _ _ :=
    inferInstance
  have hnt : Nontrivial S2 :=
    ⟨⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; simp⟩,
      ⟨-EuclideanSpace.single 0 1, by
        rw [mem_sphere_zero_iff_norm, norm_neg, PiLp.norm_single]; simp⟩,
      fun h ↦ by
        have h0 := congrArg (fun q : S2 ↦ (q : E₃) 0) h
        simp at h0
        linarith⟩
  have hnotK : ¬ HasNonposSectionalCurvature (𝓡 2) S2 := by
    intro hK
    rw [hasNonposSectionalCurvature_iff] at hK
    obtain ⟨p₀⟩ : Nonempty S2 := inferInstance
    let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p₀)
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) p₀) = 2 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    let i₀ : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) p₀)) := ⟨0, by rw [hdim]; norm_num⟩
    let i₁ : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) p₀)) := ⟨1, by rw [hdim]; norm_num⟩
    have hli : LinearIndependent ℝ ![b i₀, b i₁] := by
      have hcomp' : ![b i₀, b i₁] = b ∘ ![i₀, i₁] := by ext k; fin_cases k <;> rfl
      rw [hcomp']
      exact b.orthonormal.linearIndependent.comp _ (fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [i₀, i₁])
    have hle := hK p₀ (b i₀) (b i₁) hli
    have heq := (TauCeti.hasConstantSectionalCurvature_sphere.hasSectionalCurvatureAt
      p₀).sectionalCurvature_eq (b i₀) (b i₁) hli
    linarith
  have hnot_inj : ∀ p : S2, ¬ Function.Injective (riemannianExp (𝓡 2) S2 p) := by
    intro p hinj
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    have _ : Nontrivial (TangentSpace (𝓡 2) p) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨w, hw0⟩ := exists_ne (0 : TangentSpace (𝓡 2) p)
    let u : TangentSpace (𝓡 2) p := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hw0
    let v : TangentSpace (𝓡 2) p := (2 * Real.pi) • u
    have hv_norm : ‖v‖ = 2 * Real.pi := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    have hexp : riemannianExp (𝓡 2) S2 p v = riemannianExp (𝓡 2) S2 p 0 := by
      apply Subtype.ext
      rw [TauCeti.coe_riemannianExp_sphere, riemannianExp_zero, hv_norm, Real.cos_two_pi,
        Real.sin_two_pi, zero_div, one_smul, zero_smul, add_zero]
    have hv0 : v = 0 := hinj hexp
    rw [hv0, norm_zero] at hv_norm
    linarith [Real.pi_pos]
  exact ⟨hnt, hcomp, hsc, hRM, hnotK, hnot_inj⟩

/-- **Negative sharpness witness for `SimplyConnectedSpace` on `S¹`.** The round unit circle
`Metric.sphere (0 : ℂ) 1` is nontrivial, complete, boundaryless, `C^∞` Riemannian, and satisfies
`HasNonposSectionalCurvature` vacuously in dimension `1`, yet is not simply connected and its
exponential map fails to be injective. -/
theorem sphere_one_cartanHadamard_sharpness_witness :
    let S1 := Metric.sphere (0 : ℂ) 1
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
      ⟨by norm_num [Complex.finrank_real_complex]⟩
    let _ : ConnectedSpace S1 := connectedSpace_sphere 1
    let ms := MetricSpace.ofRiemannianMetric (𝓡 1) S1
    Nontrivial S1 ∧
      @CompleteSpace S1 ms.toPseudoMetricSpace.toUniformSpace ∧
      @IsRiemannianManifold (EuclideanSpace ℝ (Fin 1)) _ _ _ _ (𝓡 1) S1 _
        ms.toPseudoEMetricSpace _ _ ∧
      HasNonposSectionalCurvature (𝓡 1) S1 ∧
      ¬ SimplyConnectedSpace S1 ∧
      ∀ p : S1, ¬ Function.Injective (riemannianExp (𝓡 1) S1 p) := by
  intro S1 instFact instConn ms
  have hcomp : @CompleteSpace S1 ms.toPseudoMetricSpace.toUniformSpace :=
    @complete_of_compact S1 ms.toPseudoMetricSpace.toUniformSpace _
  have hRM : @IsRiemannianManifold (EuclideanSpace ℝ (Fin 1)) _ _ _ _ (𝓡 1) S1 _
      ms.toPseudoEMetricSpace _ _ :=
    inferInstance
  have hnt : Nontrivial S1 :=
    ⟨⟨1, by rw [mem_sphere_zero_iff_norm]; simp⟩,
      ⟨-1, by rw [mem_sphere_zero_iff_norm, norm_neg]; simp⟩,
      fun h ↦ by
        have h1 : (1 : ℂ) = -1 := congrArg Subtype.val h
        norm_num at h1⟩
  have hK : HasNonposSectionalCurvature (𝓡 1) S1 := by
    rw [hasNonposSectionalCurvature_iff]
    intro x u v huv
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 1) x) = 1 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    have hle := huv.fintype_card_le_finrank
    rw [Fintype.card_fin, hdim] at hle
    omega
  have hnotSC : ¬ SimplyConnectedSpace S1 := by
    intro hsc
    let e : Circle ≃ₜ S1 :=
      { toFun := fun z ↦ ⟨z.1, mem_sphere_zero_iff_norm.mpr z.norm_coe⟩
        invFun := fun z ↦ ⟨z.1, by simp [Submonoid.unitSphere]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk
          (fun z ↦ by simp [Submonoid.unitSphere]) }
    exact Circle.not_simplyConnectedSpace e.toHomotopyEquiv.simplyConnectedSpace
  have hnot_inj : ∀ p : S1, ¬ Function.Injective (riemannianExp (𝓡 1) S1 p) := by
    intro p hinj
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 1) p) = 1 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    have _ : Nontrivial (TangentSpace (𝓡 1) p) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨w, hw0⟩ := exists_ne (0 : TangentSpace (𝓡 1) p)
    let u : TangentSpace (𝓡 1) p := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hw0
    let v : TangentSpace (𝓡 1) p := (2 * Real.pi) • u
    have hv_norm : ‖v‖ = 2 * Real.pi := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    have hexp : riemannianExp (𝓡 1) S1 p v = riemannianExp (𝓡 1) S1 p 0 := by
      apply Subtype.ext
      rw [TauCeti.coe_riemannianExp_sphere, riemannianExp_zero, hv_norm, Real.cos_two_pi,
        Real.sin_two_pi, zero_div, one_smul, zero_smul, add_zero]
    have hv0 : v = 0 := hinj hexp
    rw [hv0, norm_zero] at hv_norm
    linarith [Real.pi_pos]
  exact ⟨hnt, hcomp, hRM, hK, hnotSC, hnot_inj⟩

end Witnesses

end Riemannian

end
