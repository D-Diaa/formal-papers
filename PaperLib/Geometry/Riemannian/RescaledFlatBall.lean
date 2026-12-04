/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryCodimOne
public import TauCeti.Geometry.Manifold.Degree.Basic
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Orientation.ClosedBall
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Rescaled Flat Closed Balls, Boundary Curvature, and Canonical Rescaling Maps

This module develops the Riemannian geometry of constant conformal rescalings of the Euclidean
closed unit `(d + 1)`-ball `FlatClosedBall d` under standard Lean axioms:

1. **Pullback orientation on balls with smooth Riemannian metrics**:
   `closedBallWithMetricOrientation` equips `TauCeti.WithMetric g` on the closed unit
   `(d + 1)`-ball with the smooth orientation pulled back from the Euclidean ball, with
   `isOrientationPreservingAt_ofWithMetric` characterizing its pushforward to the standard
   Euclidean ball orientation.
2. **Radius-`r` flat closed balls**: for any `r > 0`, `flatClosedBallRescaledMetric d hr` scales
   the flat Euclidean metric by `r ^ 2`, making `TauCeti.WithMetric (flatClosedBallRescaledMetric
   d hr)` locally isometric to the Euclidean closed ball of radius `r`, with identically vanishing
   Riemann curvature tensor, Ricci tensor, and scalar curvature, convex boundary, tangential
   boundary second fundamental form `r⁻¹ • g`, and constant boundary mean curvature `d / r`.
3. **Canonical rescaling diffeomorphism**: `flatClosedBallToRescaled d hr` is a smooth
   orientation-preserving bijection mapping the unit ball onto the radius-`r` ball and boundary to
   boundary, scaling tangent norms by `r`, admitting an interior regular value of mapping degree
   `1`, failing to be a local Riemannian isometry whenever `r ≠ 1`, and strictly decreasing
   boundary mean curvature whenever `1 ≤ d` and `1 < r`.

## Main definitions

* `PaperLib.Geometry.Riemannian.FlatBall.closedBallWithMetricOrientation`: canonical orientation
  on `TauCeti.WithMetric g` pulled back from the closed Euclidean unit ball.
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallRescaledMetric`: flat Euclidean metric on
  the closed unit `(d + 1)`-ball rescaled by `r ^ 2` (`r > 0`), isometric to the Euclidean closed
  ball of radius `r`.
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallToRescaled`: canonical smooth diffeomorphism
  from `FlatClosedBall d` to `TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)`.

## Main results

* `PaperLib.Geometry.Riemannian.FlatBall.isOrientationPreservingAt_ofWithMetric`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallRescaled_curvatureTensor_eq_zero`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallRescaled_ricciTensor_eq_zero`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallRescaled_scalarCurvature`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallRescaled_boundarySecondFundamentalForm`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallRescaled_isConvexBoundary`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallRescaled_boundaryMeanCurvature`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallToRescaled_contMDiff`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallToRescaled_bijective`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallToRescaled_mapsTo_boundary`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallToRescaled_norm_mfderiv`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallToRescaled_isOrientationPreservingAt`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallToRescaled_degree_eq_one`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallToRescaled_not_isLocalRiemannianIsometry`
* `PaperLib.Geometry.Riemannian.FlatBall.flatClosedBallToRescaled_boundaryMeanCurvature_lt`

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, DOI `10.1007/978-1-4757-2201-7`.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018,
  DOI `10.1007/978-3-319-91755-9`.

## Tags

Riemannian geometry, flat closed ball, conformal rescaling, boundary mean curvature,
second fundamental form, mapping degree
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
  TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti
  TauCeti.WithMetric

namespace PaperLib.Geometry.Riemannian.FlatBall

private lemma closedBall_isManifold_top (d : ℕ) :
    IsManifold (𝓡∂ (d + 1)) ∞ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  inferInstance

local instance instIsManifoldClosedBallTop (d : ℕ) :
    IsManifold (𝓡∂ (d + 1)) ∞ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  closedBall_isManifold_top d

local instance instIsManifoldClosedBallTwo (d : ℕ) :
    IsManifold (𝓡∂ (d + 1)) 2 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  IsManifold.of_le (n := ∞) (by simp)

local instance instIsManifoldClosedBallOne (d : ℕ) :
    IsManifold (𝓡∂ (d + 1)) 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  IsManifold.of_le (n := ∞) (by simp)

local instance instIsManifoldWithMetricClosedBallTop (d : ℕ)
    (g : ContMDiffRiemannianMetric (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        TangentSpace (𝓡∂ (d + 1)) x)) :
    IsManifold (𝓡∂ (d + 1)) ∞ (TauCeti.WithMetric g) :=
  WithMetric.instIsManifoldReal g

local instance instIsManifoldWithMetricClosedBallTwo (d : ℕ)
    (g : ContMDiffRiemannianMetric (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        TangentSpace (𝓡∂ (d + 1)) x)) :
    IsManifold (𝓡∂ (d + 1)) 2 (TauCeti.WithMetric g) :=
  IsManifold.of_le (n := ∞) (by simp)

local instance instIsManifoldWithMetricClosedBallOne (d : ℕ)
    (g : ContMDiffRiemannianMetric (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        TangentSpace (𝓡∂ (d + 1)) x)) :
    IsManifold (𝓡∂ (d + 1)) 1 (TauCeti.WithMetric g) :=
  IsManifold.of_le (n := ∞) (by simp)

local instance instIsContMDiffRiemannianBundleWithMetricClosedBallTop (d : ℕ)
    (g : ContMDiffRiemannianMetric (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        TangentSpace (𝓡∂ (d + 1)) x)) :
    IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : TauCeti.WithMetric g ↦ TangentSpace (𝓡∂ (d + 1)) x) :=
  inferInstance

local instance instIsContMDiffRiemannianBundleWithMetricClosedBallOne (d : ℕ)
    (g : ContMDiffRiemannianMetric (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        TangentSpace (𝓡∂ (d + 1)) x)) :
    IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : TauCeti.WithMetric g ↦ TangentSpace (𝓡∂ (d + 1)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local instance instIsContMDiffRiemannianBundleEuclideanTop (d : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
      (EuclideanSpace ℝ (Fin (d + 1)))
      (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) z) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

/-! ### 1. Orientation on Closed Balls with Smooth Riemannian Metrics -/

section ClosedBallOrientation

/-- Canonical orientation on `TauCeti.WithMetric g` pulled back from the Euclidean closed unit
`(d + 1)`-ball. -/
def closedBallWithMetricOrientation (d : ℕ)
    (g : ContMDiffRiemannianMetric (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        TangentSpace (𝓡∂ (d + 1)) x)) :
    TauCeti.Manifold.Orientation (𝓡∂ (d + 1)) (TauCeti.WithMetric g) (Fin (d + 1)) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let o0 := (TauCeti.Manifold.Orientation.closedBall
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.orientation :
    TauCeti.Manifold.Orientation (𝓡∂ (d + 1))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (Fin (d + 1)))
  o0.pullback (WithMetric.contMDiff_ofWithMetric (k := 1))
    (fun x ↦ ⟨ContinuousLinearEquiv.refl ℝ _, by rw [WithMetric.mfderiv_ofWithMetric]; rfl⟩)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

/-- `WithMetric.ofWithMetric` is orientation-preserving at every point with respect to
`closedBallWithMetricOrientation d g` and the standard Euclidean orientation on the closed unit
`(d + 1)`-ball. -/
theorem isOrientationPreservingAt_ofWithMetric (d : ℕ)
    (g : ContMDiffRiemannianMetric (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        TangentSpace (𝓡∂ (d + 1)) x))
    (x : TauCeti.WithMetric g) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (closedBallWithMetricOrientation d g)
      (TauCeti.Manifold.Orientation.closedBall
        (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.orientation :
        TauCeti.Manifold.Orientation (𝓡∂ (d + 1))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (Fin (d + 1)))
      WithMetric.ofWithMetric x :=
  TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ x

end ClosedBallOrientation

/-! ### 2. Constant Rescalings of `FlatClosedBall d` -/

section RescaledFlatBall

/-- The flat metric on the closed unit `(d + 1)`-ball rescaled by `r ^ 2` (`0 < r`), making it
isometric to the Euclidean closed ball of radius `r`. -/
def flatClosedBallRescaledMetric (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ContMDiffRiemannianMetric (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        TangentSpace (𝓡∂ (d + 1)) x) :=
  (flatClosedBallMetric d).rescale (fun _ ↦ r ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hr)

@[simp]
theorem flatClosedBallRescaledMetric_inner (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (v w : TangentSpace (𝓡∂ (d + 1)) x) :
    (flatClosedBallRescaledMetric d hr).inner x v w =
      r ^ 2 * (flatClosedBallMetric d).inner x v w := by
  rw [flatClosedBallRescaledMetric, ContMDiffRiemannianMetric.rescale_inner]

private def rescaledProj (d : ℕ) {r : ℝ} (hr : 0 < r) :
    TauCeti.WithMetric (flatClosedBallRescaledMetric d hr) → FlatClosedBall d :=
  WithMetric.toWithMetric (flatClosedBallMetric d) ∘ WithMetric.ofWithMetric

private lemma rescaledProj_contMDiff (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ContMDiff (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) ∞ (rescaledProj d hr) :=
  (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric d) (k := ∞)).comp
    (WithMetric.contMDiff_ofWithMetric (k := ∞))

private lemma rescaledProj_mfderiv_apply (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (u : TangentSpace (𝓡∂ (d + 1)) y) :
    mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (rescaledProj d hr) y u =
      mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1))
        (WithMetric.toWithMetric (flatClosedBallMetric d)) y.ofWithMetric
        (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) WithMetric.ofWithMetric y u) :=
  DFunLike.congr_fun
    (WithMetric.mfderiv_comp_ofWithMetric (WithMetric.toWithMetric (flatClosedBallMetric d)) y) u

private lemma rescaledFlatBall_inner (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (u w : TangentSpace (𝓡∂ (d + 1)) y) :
    inner ℝ u w =
      r ^ 2 * inner ℝ
        (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (rescaledProj d hr) y u)
        (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (rescaledProj d hr) y w) := by
  rw [WithMetric.inner_def (g := flatClosedBallRescaledMetric d hr) y u w,
    flatClosedBallRescaledMetric_inner d hr y.ofWithMetric,
    WithMetric.inner_def (g := flatClosedBallMetric d) (rescaledProj d hr y)]
  have hu : mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) WithMetric.ofWithMetric (rescaledProj d hr y)
      (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (rescaledProj d hr) y u) =
      mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) WithMetric.ofWithMetric y u := by
    rw [rescaledProj_mfderiv_apply]
    exact WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric
      (g := flatClosedBallMetric d) y.ofWithMetric _
  have hw : mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) WithMetric.ofWithMetric (rescaledProj d hr y)
      (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (rescaledProj d hr) y w) =
      mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) WithMetric.ofWithMetric y w := by
    rw [rescaledProj_mfderiv_apply]
    exact WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric
      (g := flatClosedBallMetric d) y.ofWithMetric _
  rw [hu, hw]
  rfl

private def rescaledEmb (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  r • flatClosedBallVal d (rescaledProj d hr y)

private lemma rescaledFlatBall_emb_isLocalRiemannianIsometry (d : ℕ) {r : ℝ} (hr : 0 < r) :
    TauCeti.IsLocalRiemannianIsometry (𝓡∂ (d + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (rescaledEmb d hr) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let I := 𝓡∂ (d + 1)
  let M := TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hproj_cmd : ContMDiff I I ∞ (rescaledProj d hr) := rescaledProj_contMDiff d hr
  have hval_cmd : ContMDiff I 𝓘(ℝ, E) ∞ (flatClosedBallVal d) := contMDiff_flatClosedBallVal d
  have hf_emb_cmd : ContMDiff I 𝓘(ℝ, E) ∞ (rescaledEmb d hr) := by
    have hsmul : ContDiff ℝ ∞ (fun z : E ↦ r • z) :=
      (contDiff_const (c := r)).smul contDiff_id
    exact hsmul.contMDiff.comp (hval_cmd.comp hproj_cmd)
  have hf_emb_mfderiv : ∀ (y : M) (u : TangentSpace I y),
      NormedSpace.fromTangentSpace (rescaledEmb d hr y)
          (mfderiv I 𝓘(ℝ, E) (rescaledEmb d hr) y u) =
        r • NormedSpace.fromTangentSpace (flatClosedBallVal d (rescaledProj d hr y))
          (mfderiv I 𝓘(ℝ, E) (flatClosedBallVal d) (rescaledProj d hr y)
            (mfderiv I I (rescaledProj d hr) y u)) := fun y u ↦ by
    have h1 : MDifferentiableAt I 𝓘(ℝ, E) (flatClosedBallVal d) (rescaledProj d hr y) :=
      (hval_cmd.contMDiffAt (x := rescaledProj d hr y)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I I (rescaledProj d hr) y :=
      (hproj_cmd.contMDiffAt (x := y)).mdifferentiableAt (by simp)
    rw [← mvfderiv_apply_eq_mfderiv_apply,
      show rescaledEmb d hr = r • (flatClosedBallVal d ∘ rescaledProj d hr) from rfl,
      TauCeti.mvfderiv_const_smul_field, smul_apply,
      mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp y h1 h2, ContinuousLinearMap.comp_apply]
    rfl
  have hf_emb_inner : ∀ (y : M) (u w : TangentSpace I y),
      inner ℝ (mfderiv I 𝓘(ℝ, E) (rescaledEmb d hr) y u)
        (mfderiv I 𝓘(ℝ, E) (rescaledEmb d hr) y w) = inner ℝ u w := by
    intro y u w
    rw [inner_tangentSpace_vectorSpace, hf_emb_mfderiv, hf_emb_mfderiv, real_inner_smul_left,
      real_inner_smul_right, ← inner_tangentSpace_vectorSpace,
      (isLocalRiemannianIsometry_flatClosedBallVal d).inner_mfderiv (rescaledProj d hr y),
      rescaledFlatBall_inner d hr y u w]
    ring
  refine
    { contMDiff := hf_emb_cmd
      isInvertible_mfderiv := fun y ↦ TauCeti.isInvertible_mfderiv_of_injective rfl
        fun u₁ u₂ hu ↦ ?_
      inner_mfderiv := hf_emb_inner }
  have hsub : mfderiv I 𝓘(ℝ, E) (rescaledEmb d hr) y (u₁ - u₂) = 0 := by
    rw [map_sub, hu, sub_self]
  have hnorm : inner ℝ (u₁ - u₂) (u₁ - u₂) = 0 := by
    rw [← hf_emb_inner y (u₁ - u₂) (u₁ - u₂), hsub, inner_zero_left]
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm
  exact hnorm

/-- Every constantly rescaled flat closed `(d + 1)`-ball (`r > 0`) has vanishing Riemann curvature
tensor. -/
theorem flatClosedBallRescaled_curvatureTensor_eq_zero (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (u v w : TangentSpace (𝓡∂ (d + 1)) y) :
    (leviCivitaConnection (𝓡∂ (d + 1))
      (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))).curvatureTensor y u v w = 0 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hf_emb_iso := rescaledFlatBall_emb_isLocalRiemannianIsometry d hr
  apply hf_emb_iso.mfderiv_injective y
  rw [map_zero, hf_emb_iso.mfderiv_curvatureTensor,
    curvatureTensor_leviCivitaConnection_model_space]
  simp

/-- Every constantly rescaled flat closed `(d + 1)`-ball (`r > 0`) has vanishing Ricci tensor. -/
theorem flatClosedBallRescaled_ricciTensor_eq_zero (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (u v : TangentSpace (𝓡∂ (d + 1)) y) :
    (leviCivitaConnection (𝓡∂ (d + 1))
      (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))).ricciTensor y u v = 0 := by
  let conn := leviCivitaConnection (𝓡∂ (d + 1))
    (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
  have hcurv : conn.curvatureTensor y = 0 := by
    ext u' v' w'
    exact flatClosedBallRescaled_curvatureTensor_eq_zero d hr y u' v' w'
  rw [conn.ricciTensor_eq_zero_of_curvatureTensor_eq_zero y hcurv]
  simp

/-- Every constantly rescaled flat closed `(d + 1)`-ball (`r > 0`) has zero scalar curvature. -/
theorem flatClosedBallRescaled_scalarCurvature (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)) :
    (leviCivitaConnection (𝓡∂ (d + 1))
      (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))).scalarCurvature y = 0 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hf_emb_iso := rescaledFlatBall_emb_isLocalRiemannianIsometry d hr
  rw [← hf_emb_iso.scalarCurvature_map y, scalarCurvature_leviCivitaConnection_model_space]

private def rescaledPotential (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)) : ℝ :=
  (1 / (2 * r)) * ‖rescaledEmb d hr y‖ ^ 2

private lemma rescaledFlatBall_hessian_potential (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (u w : TangentSpace (𝓡∂ (d + 1)) y) :
    hessian (𝓡∂ (d + 1)) (rescaledPotential d hr) y u w = r⁻¹ * inner ℝ u w := by
  let I := 𝓡∂ (d + 1)
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let V : E → ℝ := fun z ↦ (1 / (2 * r)) * ‖z‖ ^ 2
  have hV_cd : ContDiff ℝ ∞ V := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hf_emb_iso := rescaledFlatBall_emb_isLocalRiemannianIsometry d hr
  have hr_ne : r ≠ 0 := hr.ne'
  have hfd1 (z : E) : HasFDerivAt V (r⁻¹ • innerSL ℝ z) z := by
    have h0 := ((hasFDerivAt_id z).norm_sq).const_smul (1 / (2 * r))
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      simp [V, smul_eq_mul])).congr_fderiv ?_
    ext q
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, id_eq,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Nat.cast_ofNat]
    field_simp [hr_ne]
  have hgradV : gradient V = fun z : E ↦ r⁻¹ • z := by
    ext z : 1
    exact ext_inner_right ℝ fun q ↦ by
      rw [inner_gradient_left, (hfd1 z).fderiv, smul_apply, innerSL_apply_apply,
        real_inner_smul_left]
      rfl
  have hgrad_diff : DifferentiableAt ℝ (gradient V) (rescaledEmb d hr y) := by
    rw [hgradV]
    exact (differentiableAt_id (𝕜 := ℝ) (x := rescaledEmb d hr y)).const_smul r⁻¹
  change hessian I (V ∘ rescaledEmb d hr) y u w = _
  rw [hf_emb_iso.hessian_comp (hV_cd.of_le (by simp)).contMDiff.contMDiffAt,
    hessian_eq_iteratedFDeriv_model_space hgrad_diff,
    iteratedFDeriv_two_apply, show fderiv ℝ V = fun z ↦ r⁻¹ • innerSL ℝ z from
      funext fun z ↦ (hfd1 z).fderiv,
    show fderiv ℝ (fun z : E ↦ r⁻¹ • innerSL ℝ z) (rescaledEmb d hr y) =
      r⁻¹ • (innerSL ℝ (E := E)).toContinuousLinearMap from by
      have h : (fun z : E ↦ r⁻¹ • innerSL ℝ z) =
          ⇑(r⁻¹ • (innerSL ℝ (E := E)).toContinuousLinearMap) := rfl
      rw [h]; exact ContinuousLinearMap.fderiv _]
  simp only [smul_apply, smul_eq_mul]
  change r⁻¹ * inner ℝ
    (NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, E) (rescaledEmb d hr) y u))
    (NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, E) (rescaledEmb d hr) y w)) = _
  rw [← inner_tangentSpace_vectorSpace, hf_emb_iso.inner_mfderiv]

private lemma rescaledPotential_contMDiff (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ) ∞ (rescaledPotential d hr) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).contMDiff.comp
    (rescaledFlatBall_emb_isLocalRiemannianIsometry d hr).contMDiff

private lemma rescaledPotential_eq (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)) :
    rescaledPotential d hr y = r * flatClosedBallHalfNormSq d (rescaledProj d hr y) := by
  dsimp only [rescaledPotential, rescaledEmb]
  rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, flatClosedBallHalfNormSq_apply]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]

/-- Canonical smooth map from the unit flat `(d + 1)`-ball `FlatClosedBall d` to its constant
conformal rescaling `TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)`. -/
def flatClosedBallToRescaled (d : ℕ) {r : ℝ} (hr : 0 < r) :
    FlatClosedBall d → TauCeti.WithMetric (flatClosedBallRescaledMetric d hr) :=
  WithMetric.toWithMetric (flatClosedBallRescaledMetric d hr) ∘ WithMetric.ofWithMetric

@[simp]
theorem ofWithMetric_flatClosedBallToRescaled (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : FlatClosedBall d) :
    (flatClosedBallToRescaled d hr x).ofWithMetric = x.ofWithMetric := by
  simp [flatClosedBallToRescaled]

/-- The canonical map `flatClosedBallToRescaled d hr` is `C^∞`. -/
theorem flatClosedBallToRescaled_contMDiff (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ContMDiff (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) ∞ (flatClosedBallToRescaled d hr) :=
  (WithMetric.contMDiff_toWithMetric (g := flatClosedBallRescaledMetric d hr) (k := ∞)).comp
    (WithMetric.contMDiff_ofWithMetric (k := ∞))

/-- The canonical rescaling map `flatClosedBallToRescaled d hr` is bijective. -/
theorem flatClosedBallToRescaled_bijective (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Function.Bijective (flatClosedBallToRescaled d hr) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ⟨rescaledProj d hr y, ?_⟩⟩
  · have h' := congrArg WithMetric.ofWithMetric h
    simpa [flatClosedBallToRescaled] using
      congrArg (WithMetric.toWithMetric (flatClosedBallMetric d)) h'
  · simp [flatClosedBallToRescaled, rescaledProj]

private lemma rescaledProj_mfderiv_flatClosedBallToRescaled (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : FlatClosedBall d) (w : TangentSpace (𝓡∂ (d + 1)) x) :
    mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (rescaledProj d hr) (flatClosedBallToRescaled d hr x)
        (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (flatClosedBallToRescaled d hr) x w) = w := by
  have h1 : MDifferentiableAt (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (rescaledProj d hr)
      (flatClosedBallToRescaled d hr x) :=
    ((rescaledProj_contMDiff d hr).contMDiffAt
      (x := flatClosedBallToRescaled d hr x)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (flatClosedBallToRescaled d hr) x :=
    ((flatClosedBallToRescaled_contMDiff d hr).contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hcomp : rescaledProj d hr ∘ flatClosedBallToRescaled d hr = id :=
    funext fun z ↦ by simp [rescaledProj, flatClosedBallToRescaled]
  have hmf := DFunLike.congr_fun (mfderiv_comp x h1 h2) w
  rw [hcomp, mfderiv_id] at hmf
  exact hmf.symm

private lemma rescaledPotential_mgradient (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)) :
    mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (rescaledProj d hr) y
        (mgradient (𝓡∂ (d + 1)) (rescaledPotential d hr) y) =
      r⁻¹ • mgradient (𝓡∂ (d + 1)) (flatClosedBallHalfNormSq d) (rescaledProj d hr y) := by
  let I := 𝓡∂ (d + 1)
  have hr_ne : r ≠ 0 := hr.ne'
  refine ext_inner_right ℝ fun w ↦ ?_
  let w' : TangentSpace I y :=
    mfderiv I I (flatClosedBallToRescaled d hr) (rescaledProj d hr y) w
  have hw' : mfderiv I I (rescaledProj d hr) y w' = w := by
    have hy : flatClosedBallToRescaled d hr (rescaledProj d hr y) = y := by
      simp [rescaledProj, flatClosedBallToRescaled]
    have h1 : MDifferentiableAt I I (rescaledProj d hr) y :=
      ((rescaledProj_contMDiff d hr).contMDiffAt (x := y)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I I (flatClosedBallToRescaled d hr) (rescaledProj d hr y) :=
      ((flatClosedBallToRescaled_contMDiff d hr).contMDiffAt
        (x := rescaledProj d hr y)).mdifferentiableAt (by simp)
    have hcomp : rescaledProj d hr ∘ flatClosedBallToRescaled d hr = id :=
      funext fun z ↦ by simp [rescaledProj, flatClosedBallToRescaled]
    have hmf := DFunLike.congr_fun (mfderiv_comp (I'' := I) (rescaledProj d hr y)
      (by rwa [hy]) h2) w
    rw [hcomp, mfderiv_id] at hmf
    exact hmf.symm
  have h1 : inner ℝ (mfderiv I I (rescaledProj d hr) y (mgradient I (rescaledPotential d hr) y))
      (mfderiv I I (rescaledProj d hr) y w') =
      (r ^ 2)⁻¹ * inner ℝ (mgradient I (rescaledPotential d hr) y) w' := by
    rw [rescaledFlatBall_inner d hr y]
    field_simp [hr_ne]
    rfl
  have hv_M_fun : rescaledPotential d hr =
      r • (flatClosedBallHalfNormSq d ∘ rescaledProj d hr) :=
    funext fun z ↦ by simpa [smul_eq_mul] using rescaledPotential_eq d hr z
  have h2 : inner ℝ (mgradient I (rescaledPotential d hr) y) w' =
      r * inner ℝ (mgradient I (flatClosedBallHalfNormSq d) (rescaledProj d hr y))
        (mfderiv I I (rescaledProj d hr) y w') := by
    rw [inner_mgradient, inner_mgradient, hv_M_fun, TauCeti.mvfderiv_const_smul_field,
      smul_apply, smul_eq_mul, mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_apply_eq_mfderiv_apply,
      mfderiv_comp y
        (((contMDiff_flatClosedBallHalfNormSq d).contMDiffAt
          (x := rescaledProj d hr y)).mdifferentiableAt (by simp))
        (((rescaledProj_contMDiff d hr).contMDiffAt (x := y)).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply]
  rw [← hw', real_inner_smul_left, h1, h2]
  field_simp [hr_ne]
  rfl

private lemma rescaledPotential_isOutwardPointing (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (hy : y ∈ (𝓡∂ (d + 1)).boundary (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)))
    (hprojy : rescaledProj d hr y ∈ (𝓡∂ (d + 1)).boundary (FlatClosedBall d)) :
    TauCeti.IsOutwardPointing y (mgradient (𝓡∂ (d + 1)) (rescaledPotential d hr) y) := by
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : FlatClosedBall d ↦ TangentSpace (𝓡∂ (d + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hout0 := (TauCeti.isOutwardPointing_iff.mp
    (isOutwardPointing_unitOutwardNormal hprojy)).2
  rw [TauCeti.isOutwardPointing_iff]
  refine ⟨hy, ?_⟩
  have hev : (extChartAt (𝓡∂ (d + 1)) y :
        TauCeti.WithMetric (flatClosedBallRescaledMetric d hr) →
          EuclideanSpace ℝ (Fin (d + 1))) =
      extChartAt (𝓡∂ (d + 1)) (rescaledProj d hr y) ∘ rescaledProj d hr := by
    ext z
    simp only [Function.comp_apply, rescaledProj, WithMetric.extChartAt_apply]
  have hcomp_app :
      NormedSpace.fromTangentSpace (extChartAt (𝓡∂ (d + 1)) y y)
        (mfderiv (𝓡∂ (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
          (extChartAt (𝓡∂ (d + 1)) y) y (mgradient (𝓡∂ (d + 1)) (rescaledPotential d hr) y)) =
      NormedSpace.fromTangentSpace
        (extChartAt (𝓡∂ (d + 1)) (rescaledProj d hr y) (rescaledProj d hr y))
        (mfderiv (𝓡∂ (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
          (extChartAt (𝓡∂ (d + 1)) (rescaledProj d hr y)) (rescaledProj d hr y)
          (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (rescaledProj d hr) y
            (mgradient (𝓡∂ (d + 1)) (rescaledPotential d hr) y))) := by
    rw [← mvfderiv_apply_eq_mfderiv_apply, hev,
      mvfderiv_comp y
        (mdifferentiableAt_extChartAt (I := 𝓡∂ (d + 1))
          (mem_chart_source _ (rescaledProj d hr y)))
        (((rescaledProj_contMDiff d hr).contMDiffAt (x := y)).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_mfderiv_apply]
    rfl
  rw [hcomp_app, rescaledPotential_mgradient d hr y, map_smul, map_smul, PiLp.smul_apply,
    mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal hprojy, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) hout0

private lemma rescaledProj_mem_boundary_iff (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)) :
    rescaledProj d hr y ∈ (𝓡∂ (d + 1)).boundary (FlatClosedBall d) ↔
      y ∈ (𝓡∂ (d + 1)).boundary (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)) := by
  simp only [ModelWithCorners.boundary, Set.mem_ofPred_eq,
    ModelWithCorners.isBoundaryPoint_iff, WithMetric.extChartAt_apply, rescaledProj,
    Function.comp_apply]

private lemma norm_mgradient_rescaledPotential (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (hprojy : rescaledProj d hr y ∈ (𝓡∂ (d + 1)).boundary (FlatClosedBall d)) :
    ‖mgradient (𝓡∂ (d + 1)) (rescaledPotential d hr) y‖ = 1 := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hsq : ‖mgradient (𝓡∂ (d + 1)) (rescaledPotential d hr) y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, rescaledFlatBall_inner d hr y,
      rescaledPotential_mgradient d hr y, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),
      mgradient_flatClosedBallHalfNormSq_eq_unitOutwardNormal hprojy,
      norm_unitOutwardNormal hprojy, mul_one]
    field_simp [hr_ne]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private lemma inner_mgradient_rescaledPotential_boundaryTangent (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (hy : y ∈ (𝓡∂ (d + 1)).boundary (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)))
    (u : TangentSpace (𝓡 d)
      (⟨y, hy⟩ : ↥((𝓡∂ (d + 1)).boundary
        (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))))) :
    inner ℝ (mgradient (𝓡∂ (d + 1)) (rescaledPotential d hr) y)
      (mfderiv (𝓡 d) (𝓡∂ (d + 1)) Subtype.val ⟨y, hy⟩ u) = 0 := by
  let I := 𝓡∂ (d + 1)
  let M := TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)
  have hconst : boundaryRestrict (n := d) (rescaledPotential d hr) = fun _ ↦ r / 2 := by
    ext ⟨z, hz⟩
    have hz' : rescaledProj d hr z ∈ I.boundary (FlatClosedBall d) :=
      (rescaledProj_mem_boundary_iff d hr z).mpr hz
    rw [boundaryRestrict_apply, rescaledPotential_eq, flatClosedBallHalfNormSq_apply,
      (mem_boundary_flatClosedBall_iff d (rescaledProj d hr z)).mp hz']
    ring
  have hmd1 : MDifferentiableAt I 𝓘(ℝ) (rescaledPotential d hr) y :=
    ((rescaledPotential_contMDiff d hr).contMDiffAt (x := y)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt (𝓡 d) I (Subtype.val : ↥(I.boundary M) → M) ⟨y, hy⟩ :=
    ((contMDiff_boundaryInclusion (n := d) (M := M) (r := 1) one_ne_zero).contMDiffAt
      (x := ⟨y, hy⟩)).mdifferentiableAt one_ne_zero
  rw [inner_mgradient, mvfderiv_apply_eq_mfderiv_apply, ← ContinuousLinearMap.comp_apply,
    ← mfderiv_comp (⟨y, hy⟩ : ↥(I.boundary M)) hmd1 hmd2]
  change (mfderiv (𝓡 d) 𝓘(ℝ) (boundaryRestrict (n := d) (rescaledPotential d hr)) ⟨y, hy⟩ u) = 0
  rw [hconst, mfderiv_const]; rfl

private lemma rescaledPotential_mgradient_eq_unitOutwardNormal (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (hy : y ∈ (𝓡∂ (d + 1)).boundary (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))) :
    mgradient (𝓡∂ (d + 1)) (rescaledPotential d hr) y = unitOutwardNormal hy := by
  have hprojy : rescaledProj d hr y ∈ (𝓡∂ (d + 1)).boundary (FlatClosedBall d) :=
    (rescaledProj_mem_boundary_iff d hr y).mpr hy
  exact eq_unitOutwardNormal_of_isUnitOutwardNormal hy
    ((isUnitOutwardNormal_iff hy _).mpr
      ⟨norm_mgradient_rescaledPotential d hr y hprojy,
       rescaledPotential_isOutwardPointing d hr y hy hprojy,
       inner_mgradient_rescaledPotential_boundaryTangent d hr y hy⟩)

/-- The boundary second fundamental form of the radius-`r` flat closed `(d + 1)`-ball equals
`r⁻¹ • g` on tangential vectors. -/
theorem flatClosedBallRescaled_boundarySecondFundamentalForm (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (hy : y ∈ (𝓡∂ (d + 1)).boundary (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)))
    (u w : TangentSpace (𝓡∂ (d + 1)) y)
    (hu : inner ℝ (unitOutwardNormal hy) u = 0)
    (hw : inner ℝ (unitOutwardNormal hy) w = 0) :
    boundarySecondFundamentalForm hy u w = r⁻¹ * inner ℝ u w := by
  let I := 𝓡∂ (d + 1)
  let M := TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hN_md : MDifferentiableAt I I.tangent (T% (mgradient I (rescaledPotential d hr))) y :=
    (contMDiffAt_mgradient (n := 1)
      (((rescaledPotential_contMDiff d hr).of_le (by simp)) y)).mdifferentiableAt one_ne_zero
  have hu' : inner ℝ u (unitOutwardNormal hy) = 0 := by rwa [real_inner_comm]
  have hw' : inner ℝ w (unitOutwardNormal hy) = 0 := by rwa [real_inner_comm]
  rw [boundarySecondFundamentalForm_eq_inner_normal_deriv hy hN_md
      (Eventually.of_forall fun _ hz ↦
        rescaledPotential_mgradient_eq_unitOutwardNormal d hr _ hz)
      hu' hw',
    ← hessian_def, rescaledFlatBall_hessian_potential d hr y u w]

/-- Every radius-`r` (`r > 0`) flat closed `(d + 1)`-ball has convex boundary. -/
theorem flatClosedBallRescaled_isConvexBoundary (d : ℕ) {r : ℝ} (hr : 0 < r) :
    IsConvexBoundary d (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)) := by
  rw [isConvexBoundary_iff]
  intro y hy u
  let ν := unitOutwardNormal hy
  let uT := u - inner ℝ u ν • ν
  have huT : inner ℝ ν uT = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm ν u,
      real_inner_self_eq_norm_sq, norm_unitOutwardNormal]
    ring
  have hII_eq : boundarySecondFundamentalForm hy u u =
      boundarySecondFundamentalForm hy uT uT := by
    conv_lhs => rw [show u = uT + inner ℝ u ν • ν by simp [uT]]
    simp only [ν, boundarySecondFundamentalForm_add_left, boundarySecondFundamentalForm_add_right,
      boundarySecondFundamentalForm_smul_left, boundarySecondFundamentalForm_smul_right,
      boundarySecondFundamentalForm_unitOutwardNormal_left,
      boundarySecondFundamentalForm_unitOutwardNormal_right, mul_zero, add_zero]
  rw [hII_eq, flatClosedBallRescaled_boundarySecondFundamentalForm d hr y hy uT uT huT huT]
  exact mul_nonneg (inv_nonneg.mpr hr.le) real_inner_self_nonneg

/-- The boundary mean curvature of the radius-`r` (`r > 0`) flat closed `(d + 1)`-ball equals
`d / r` at every boundary point. -/
theorem flatClosedBallRescaled_boundaryMeanCurvature (d : ℕ) {r : ℝ} (hr : 0 < r)
    (y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))
    (hy : y ∈ (𝓡∂ (d + 1)).boundary (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))) :
    boundaryMeanCurvature hy = (d : ℝ) / r := by
  let I := 𝓡∂ (d + 1)
  let M := TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)
  let by_pt : ↥(I.boundary M) := ⟨y, hy⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 d) by_pt)
  change boundaryMeanCurvature by_pt.2 = (d : ℝ) / r
  rw [boundaryMeanCurvature_eq_sum_boundary_orthonormalBasis by_pt b]
  have hterm (i) : boundarySecondFundamentalForm by_pt.2
      (mfderiv (𝓡 d) I boundaryInclusion by_pt (b i))
      (mfderiv (𝓡 d) I boundaryInclusion by_pt (b i)) = r⁻¹ := by
    rw [flatClosedBallRescaled_boundarySecondFundamentalForm d hr y hy _ _
        (inner_unitOutwardNormal_boundaryTangent hy _)
        (inner_unitOutwardNormal_boundaryTangent hy _),
      ← inner_tangentSpace_boundary, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, _root_.TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin,
    nsmul_eq_mul, div_eq_mul_inv]

private lemma inner_flatClosedBall_congr {d : ℕ} {y x : FlatClosedBall d} (hyx : y = x)
    (u : TangentSpace (𝓡∂ (d + 1)) y) (v : TangentSpace (𝓡∂ (d + 1)) x)
    (huv : u = v) :
    inner ℝ u u = inner ℝ v v := by
  subst hyx
  rw [huv]

/-- The differential of `flatClosedBallToRescaled d hr` scales tangent vector norms by `r`. -/
theorem flatClosedBallToRescaled_norm_mfderiv (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : FlatClosedBall d) (v : TangentSpace (𝓡∂ (d + 1)) x) :
    ‖mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (flatClosedBallToRescaled d hr) x v‖ = r * ‖v‖ := by
  let I := 𝓡∂ (d + 1)
  have hx : rescaledProj d hr (flatClosedBallToRescaled d hr x) = x := by
    simp [rescaledProj, flatClosedBallToRescaled]
  have h1 := rescaledFlatBall_inner d hr (flatClosedBallToRescaled d hr x)
    (mfderiv I I (flatClosedBallToRescaled d hr) x v)
    (mfderiv I I (flatClosedBallToRescaled d hr) x v)
  have h3 := inner_flatClosedBall_congr hx _ v
    (rescaledProj_mfderiv_flatClosedBallToRescaled d hr x v)
  rw [real_inner_self_eq_norm_sq, h3, real_inner_self_eq_norm_sq] at h1
  have hsq : ‖mfderiv I I (flatClosedBallToRescaled d hr) x v‖ ^ 2 = (r * ‖v‖) ^ 2 := by
    rw [h1]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.le (norm_nonneg _))).mp hsq

private lemma flatClosedBallToRescaled_isInvertible_mfderiv (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : FlatClosedBall d) :
    (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (flatClosedBallToRescaled d hr) x).IsInvertible :=
  TauCeti.isInvertible_mfderiv_of_injective rfl fun u₁ u₂ hu ↦ by
    have h1 := rescaledProj_mfderiv_flatClosedBallToRescaled d hr x u₁
    have h2 := rescaledProj_mfderiv_flatClosedBallToRescaled d hr x u₂
    rw [hu] at h1
    exact h1.symm.trans h2

/-- The canonical rescaling map `flatClosedBallToRescaled d hr` is orientation-preserving at every
point with respect to `closedBallWithMetricOrientation`. -/
theorem flatClosedBallToRescaled_isOrientationPreservingAt (d : ℕ) {r : ℝ} (hr : 0 < r)
    (z₀ : FlatClosedBall d) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (closedBallWithMetricOrientation d (flatClosedBallMetric d))
      (closedBallWithMetricOrientation d (flatClosedBallRescaledMetric d hr))
      (flatClosedBallToRescaled d hr) z₀ :=
  (isOrientationPreservingAt_ofWithMetric d (flatClosedBallRescaledMetric d hr)
    (flatClosedBallToRescaled d hr z₀)).of_comp
    (isOrientationPreservingAt_ofWithMetric d (flatClosedBallMetric d) z₀)
    (((flatClosedBallToRescaled_contMDiff d hr).contMDiffAt
      (x := z₀)).mdifferentiableAt (by simp))

/-- The canonical rescaling map `flatClosedBallToRescaled d hr` maps the boundary of
`FlatClosedBall d` into the boundary of the radius-`r` flat ball. -/
theorem flatClosedBallToRescaled_mapsTo_boundary (d : ℕ) {r : ℝ} (hr : 0 < r) :
    MapsTo (flatClosedBallToRescaled d hr)
      ((𝓡∂ (d + 1)).boundary (FlatClosedBall d))
      ((𝓡∂ (d + 1)).boundary (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr))) :=
  fun x hx ↦
    (rescaledProj_mem_boundary_iff d hr (flatClosedBallToRescaled d hr x)).mp
      (by simpa [rescaledProj, flatClosedBallToRescaled] using hx)

private lemma t2Space_rescaledFlatBall (d : ℕ) {r : ℝ} (hr : 0 < r) :
    T2Space (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)) :=
  (WithMetric.homeomorph (flatClosedBallRescaledMetric d hr)).isEmbedding.t2Space

private lemma connectedSpace_rescaledFlatBall (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ConnectedSpace (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hconn : IsConnected (Metric.closedBall (0 : E) 1) :=
    ⟨⟨0, by simp⟩, (convex_closedBall (0 : E) 1).isPreconnected⟩
  have : ConnectedSpace (Metric.closedBall (0 : E) 1) :=
    isConnected_iff_connectedSpace.mp hconn
  exact (WithMetric.homeomorph (flatClosedBallRescaledMetric d hr)).symm.surjective.connectedSpace
    (WithMetric.homeomorph (flatClosedBallRescaledMetric d hr)).symm.continuous

/-- For any `r > 0` with `r ≠ 1`, `flatClosedBallToRescaled d hr` is not a local Riemannian
isometry. -/
theorem flatClosedBallToRescaled_not_isLocalRiemannianIsometry (d : ℕ) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≠ 1) :
    ¬ TauCeti.IsLocalRiemannianIsometry (𝓡∂ (d + 1)) (𝓡∂ (d + 1))
        (flatClosedBallToRescaled d hr) := by
  let I := 𝓡∂ (d + 1)
  intro hloc
  obtain ⟨x_bd, _⟩ := boundary_flatClosedBall_nonempty d
  let b := stdOrthonormalBasis ℝ (TangentSpace I x_bd)
  let i₀ : Fin (Module.finrank ℝ (TangentSpace I x_bd)) :=
    ⟨0, by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; omega⟩
  have hnorm_v : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have hiso_norm : ‖mfderiv I I (flatClosedBallToRescaled d hr) x_bd (b i₀)‖ = ‖b i₀‖ := by
    have hin := hloc.inner_mfderiv x_bd (b i₀) (b i₀)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hin
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hin
  have hscale := flatClosedBallToRescaled_norm_mfderiv d hr x_bd (b i₀)
  rw [hiso_norm, hnorm_v, mul_one] at hscale
  exact hr1 hscale.symm

/-- `flatClosedBallToRescaled d hr` admits an interior regular value of mapping degree `1` with
respect to `closedBallWithMetricOrientation`. -/
theorem flatClosedBallToRescaled_degree_eq_one (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ ((𝓡∂ (d + 1)).boundary (TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)))ᶜ,
      TauCeti.IsRegularValue (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (flatClosedBallToRescaled d hr) y ∧
      TauCeti.degreeAtRegularValue
        (closedBallWithMetricOrientation d (flatClosedBallMetric d))
        (closedBallWithMetricOrientation d (flatClosedBallRescaledMetric d hr))
        (flatClosedBallToRescaled d hr) y = 1 := by
  let I := 𝓡∂ (d + 1)
  let M := TauCeti.WithMetric (flatClosedBallRescaledMetric d hr)
  let _ : T2Space M := t2Space_rescaledFlatBall d hr
  let _ : ConnectedSpace M := connectedSpace_rescaledFlatBall d hr
  obtain ⟨z₀, hz₀⟩ := interior_flatClosedBall_nonempty d
  let y₀ : M := flatClosedBallToRescaled d hr z₀
  have hproj_f : ∀ z : FlatClosedBall d, rescaledProj d hr (flatClosedBallToRescaled d hr z) = z :=
    fun z ↦ by simp [rescaledProj, flatClosedBallToRescaled]
  have hy₀_mem : y₀ ∈ (I.boundary M)ᶜ := by
    rw [Set.mem_compl_iff]
    intro hy₀
    have hz₀_bd : z₀ ∈ I.boundary (FlatClosedBall d) := by
      rw [← hproj_f z₀]
      exact (rescaledProj_mem_boundary_iff d hr y₀).mpr hy₀
    have hz₀_int := (mem_interior_flatClosedBall_iff d z₀).mp hz₀
    rw [mem_boundary_flatClosedBall_iff] at hz₀_bd
    exact hz₀_int.ne hz₀_bd
  refine ⟨y₀, hy₀_mem,
    TauCeti.isRegularValue_iff.mpr fun x _ ↦
      (TauCeti.isRegularPoint_iff_isInvertible_mfderiv rfl).mpr
        (flatClosedBallToRescaled_isInvertible_mfderiv d hr x), ?_⟩
  rw [TauCeti.degreeAtRegularValue_eq_sum (s := {z₀}) (fun x ↦ ⟨fun hx ↦ by
    rw [Finset.mem_singleton.mp hx], fun hx ↦ Finset.mem_singleton.mpr (by
      have h := congrArg (rescaledProj d hr) hx
      dsimp only [y₀] at h
      rwa [hproj_f, hproj_f] at h)⟩), Finset.sum_singleton,
    TauCeti.Manifold.Orientation.orientationSign_of_isOrientationPreservingAt
      (flatClosedBallToRescaled_isOrientationPreservingAt d hr z₀)]

/-- For `1 ≤ d` and `1 < r`, the rescaled flat ball of radius `r` has strictly smaller boundary
mean curvature (`d / r < d`) than the unit flat ball at every boundary point. -/
theorem flatClosedBallToRescaled_boundaryMeanCurvature_lt {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr : 1 < r) (x : FlatClosedBall d)
    (hx : x ∈ (𝓡∂ (d + 1)).boundary (FlatClosedBall d)) :
    let hr0 : 0 < r := zero_lt_one.trans hr
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun y : TauCeti.WithMetric (flatClosedBallRescaledMetric d hr0) ↦
        TangentSpace (𝓡∂ (d + 1)) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    boundaryMeanCurvature (flatClosedBallToRescaled_mapsTo_boundary d hr0 hx) <
      boundaryMeanCurvature hx := by
  intro hr0 _
  rw [flatClosedBallRescaled_boundaryMeanCurvature d hr0
      (flatClosedBallToRescaled d hr0 x) (flatClosedBallToRescaled_mapsTo_boundary d hr0 hx),
    boundaryMeanCurvature_flatClosedBall hx, div_lt_iff₀ hr0]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact lt_mul_of_one_lt_right hd_pos hr

end RescaledFlatBall

end PaperLib.Geometry.Riemannian.FlatBall

end
