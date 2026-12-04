/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Eikonal
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Regularity

/-!
# Radial Metric Matching and Converse Gauss Lemma

This module develops radial Riemannian metric matching on finite-dimensional smooth boundaryless
Hausdorff Riemannian manifolds:

1. **Radial matching (`TauCeti.Manifold.MatchesRadiallyOnBall`)**:
   A smooth metric `gStar` on an open neighborhood `U` of `p : M` matches the ambient metric `g`
   radially on a normal ball of radius `R > 0` at `p` when
   `gStar(d(exp_p)_v v, d(exp_p)_v w) = ⟪v, w⟫` for all `v ∈ ball 0 R` and `w ∈ T_p M`.
   This is equivalent to `gStar(γ'(t), W) = g(γ'(t), W)` along all radial geodesics
   `γ(t) = exp_p(t • v)`, and implies `gStar = g` at `p` (`matchesRadiallyOnBall_inner_self`).
2. **Converse Gauss Lemma**:
   Under `MatchesRadiallyOnBall I p U gStar R`, radial geodesics from `p` are `gStar`-geodesics
   (`MatchesRadiallyOnBall.isGeodesicCurveOn_withMetric`), `exp_p` coincides with the
   `gStar`-exponential map on `ball 0 R` (`MatchesRadiallyOnBall.riemannianExp_withMetric_eq`),
   `ball 0 R` is a normal domain for `WithMetric gStar`
   (`MatchesRadiallyOnBall.isNormalDomain_withMetric`), radial Riemannian distances from `p`
   agree for `gStar`, `g|_U`, and `g` (`MatchesRadiallyOnBall.riemannianEDist_withMetric_eq`),
   and Jacobi fields along radial geodesics vanishing at `p` correspond under transport
   (`MatchesRadiallyOnBall.isJacobiFieldOn_withMetric_iff`).

## Main declarations

* `RiemannianGeometry.MatchesRadiallyOnBall`,
  `RiemannianGeometry.matchesRadiallyOnBall_iff`,
  `RiemannianGeometry.matchesRadiallyOnBall_inner_self`,
  `RiemannianGeometry.matchesRadiallyOnBall_iff_radialGeodesic`
* `RiemannianGeometry.MatchesRadiallyOnBall.isGeodesicCurveOn_withMetric`,
  `RiemannianGeometry.MatchesRadiallyOnBall.riemannianExp_withMetric_eq`,
  `RiemannianGeometry.MatchesRadiallyOnBall.isNormalDomain_withMetric`,
  `RiemannianGeometry.MatchesRadiallyOnBall.riemannianEDist_withMetric_eq`,
  `RiemannianGeometry.MatchesRadiallyOnBall.isJacobiFieldOn_withMetric_iff`

## References

* L. Mouillé, *Local symmetry rank bound for positive intermediate Ricci curvatures*,
  Geom. Dedicata 216, 23 (2022), Section 4 (Converse Gauss Lemma and C¹ Sewing Theorem).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Set TopologicalSpace
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Radial Matching Predicate and Equivalence Along Radial Geodesics -/

section RadialMatching

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A smooth Riemannian metric `gStar` on an open subset `U` of `M` **matches the ambient metric
radially on the ball of radius `R` at `p`** when `0 < R`, `Metric.ball 0 R` is a normal domain at
`p` whose exponential image lies in `U`, and `gStar` agrees with the ambient metric on all pairs
`(d(exp_p)_v v, d(exp_p)_v w)` for `v ∈ Metric.ball 0 R` and `w ∈ T_p M`. -/
def MatchesRadiallyOnBall (p : M) (U : Opens M)
    (gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x))
    (R : ℝ) : Prop :=
  0 < R ∧
    IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R) ∧
    riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R ⊆ (U : Set M) ∧
    ∀ (v : TangentSpace I p), v ∈ Metric.ball (0 : TangentSpace I p) R →
      ∀ (hmem : riemannianExp I M p v ∈ U) (w : TangentSpace I p),
        gStar.inner ⟨riemannianExp I M p v, hmem⟩
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v))
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)) =
          inner ℝ v w

/-- Unfolding characterization of `MatchesRadiallyOnBall`. -/
theorem matchesRadiallyOnBall_iff (p : M) (U : Opens M)
    (gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)) (R : ℝ) :
    MatchesRadiallyOnBall I p U gStar R ↔
      0 < R ∧
        IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R) ∧
        riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R ⊆ (U : Set M) ∧
        ∀ (v : TangentSpace I p), v ∈ Metric.ball (0 : TangentSpace I p) R →
          ∀ (hmem : riemannianExp I M p v ∈ U) (w : TangentSpace I p),
            gStar.inner ⟨riemannianExp I M p v, hmem⟩
              ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
                (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v))
              ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
                (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)) =
              inner ℝ v w :=
  Iff.rfl

namespace MatchesRadiallyOnBall

variable {p : M} {U : Opens M}
  {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}

/-- The radius of a radial matching ball is positive. -/
theorem pos (h : MatchesRadiallyOnBall I p U gStar R) : 0 < R := h.1

/-- The tangent ball of radius `R` is a normal domain at `p`. -/
theorem isNormalDomain (h : MatchesRadiallyOnBall I p U gStar R) :
    IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R) := h.2.1

/-- The normal ball `exp_p '' ball 0 R` lies in the domain `U` of `gStar`. -/
theorem image_subset (h : MatchesRadiallyOnBall I p U gStar R) :
    riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R ⊆ (U : Set M) := h.2.2.1

/-- Every point `exp_p v` with `‖v‖ < R` lies in `U`. -/
theorem mem_opens (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p}
    (hv : v ∈ Metric.ball (0 : TangentSpace I p) R) : riemannianExp I M p v ∈ U :=
  h.image_subset (mem_image_of_mem _ hv)

/-- Radial inner-product matching with `inner ℝ v w`. -/
theorem inner_mfderiv_riemannianExp (h : MatchesRadiallyOnBall I p U gStar R)
    {v : TangentSpace I p} (hv : v ∈ Metric.ball (0 : TangentSpace I p) R)
    (hmem : riemannianExp I M p v ∈ U) (w : TangentSpace I p) :
    gStar.inner ⟨riemannianExp I M p v, hmem⟩
      ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v))
      ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)) =
      inner ℝ v w :=
  h.2.2.2 v hv hmem w

variable [I.Boundaryless] [T2Space M]

/-- The base point `p` lies in `U`. -/
theorem self_mem_opens (h : MatchesRadiallyOnBall I p U gStar R) : p ∈ U := by
  simpa only [riemannianExp_zero] using h.mem_opens (Metric.mem_ball_self h.pos)

/-- Radial inner-product matching expressed directly against the ambient metric at `exp_p v`. -/
theorem inner_mfderiv_riemannianExp_eq_ambient (h : MatchesRadiallyOnBall I p U gStar R)
    {v : TangentSpace I p} (hv : v ∈ Metric.ball (0 : TangentSpace I p) R)
    (hmem : riemannianExp I M p v ∈ U) (w : TangentSpace I p) :
    gStar.inner ⟨riemannianExp I M p v, hmem⟩
      ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v))
      ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)) =
      inner ℝ
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) :=
  (h.inner_mfderiv_riemannianExp hv hmem w).trans
    (inner_mfderiv_riemannianExp_radial (h.isNormalDomain.subset_expDomain hv)).symm

/-- The base point `p` viewed as a point of `WithMetric gStar`. -/
@[expose] def pStar (h : MatchesRadiallyOnBall I p U gStar R) : WithMetric gStar :=
  WithMetric.toWithMetric gStar ⟨p, h.self_mem_opens⟩

@[simp]
theorem ofWithMetric_pStar (h : MatchesRadiallyOnBall I p U gStar R) :
    (h.pStar.ofWithMetric : M) = p := by
  rw [pStar, WithMetric.ofWithMetric_toWithMetric]

end MatchesRadiallyOnBall

variable [I.Boundaryless] [T2Space M]
  {p : M} {U : Opens M}
  {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}

/-- Local map from `T_p M` into `U` matching `exp_p` on `ball 0 R`. -/
private def expToOpens (h : MatchesRadiallyOnBall I p U gStar R) (v : TangentSpace I p) : U := by
  classical
  exact if hv : riemannianExp I M p v ∈ U then ⟨riemannianExp I M p v, hv⟩
    else ⟨p, h.self_mem_opens⟩

private theorem expToOpens_of_mem (h : MatchesRadiallyOnBall I p U gStar R)
    {v : TangentSpace I p} (hv : v ∈ Metric.ball (0 : TangentSpace I p) R) :
    expToOpens h v = ⟨riemannianExp I M p v, h.mem_opens hv⟩ := by
  classical
  dsimp [expToOpens]
  exact dite_eq_left (h.mem_opens hv)

private theorem contMDiffOn_expToOpens (h : MatchesRadiallyOnBall I p U gStar R) :
    ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞ (expToOpens h)
      (Metric.ball (0 : TangentSpace I p) R) := by
  have hval : ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞ (Subtype.val ∘ expToOpens h)
      (Metric.ball (0 : TangentSpace I p) R) :=
    ((contMDiffOn_riemannianExp p).mono h.isNormalDomain.subset_expDomain).congr
      fun v hv ↦ by simp [expToOpens_of_mem h hv]
  intro v hv
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (hval v hv)

private theorem mfderiv_expToOpens_apply (h : MatchesRadiallyOnBall I p U gStar R)
    {v : TangentSpace I p} (hv : v ∈ Metric.ball (0 : TangentSpace I p) R)
    (w : TangentSpace I p) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (expToOpens h) v w =
      (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) := by
  have hev : Subtype.val ∘ expToOpens h =ᶠ[𝓝 v] riemannianExp I M p :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hv) fun z hz ↦ by
      simp [expToOpens_of_mem h hz]
  have hd : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (expToOpens h) v :=
    ((contMDiffOn_expToOpens h).contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt
      (by simp)
  have hval : MDifferentiableAt I I (Subtype.val : U → M) (expToOpens h v) :=
    (contMDiff_subtype_val (n := ∞) (expToOpens h v)).mdifferentiableAt (by simp)
  have h1 := DFunLike.congr_fun ((mfderiv_comp v hval hd).symm.trans hev.mfderiv_eq) w
  change mfderiv I I Subtype.val (expToOpens h v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (expToOpens h) v w) =
    (tangentSpaceCast I (riemannianExp I M p v) ((Subtype.val ∘ expToOpens h) v))
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) at h1
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at h1
  apply (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hcast : ∀ (q : U), q = ⟨riemannianExp I M p v, h.mem_opens hv⟩ →
      (tangentSpaceOpenEquiv (I := I) q) (mfderiv 𝓘(ℝ, TangentSpace I p) I (expToOpens h) v w) =
        (tangentSpaceCast I (riemannianExp I M p v) (q : M))
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) →
      (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (expToOpens h) v w) =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w := by
    rintro _ rfl hq
    exact hq
  exact hcast (expToOpens h v) (expToOpens_of_mem h hv) h1

/-- If `gStar` matches the ambient metric radially on `ball 0 R` at `p`, then `gStar` agrees with
the ambient metric at the center `p`. -/
theorem matchesRadiallyOnBall_inner_self
    (h : MatchesRadiallyOnBall I p U gStar R) (hp : p ∈ U) (v w : TangentSpace I p) :
    gStar.inner ⟨p, hp⟩
      ((tangentSpaceOpenEquiv (I := I) ⟨p, hp⟩).symm v)
      ((tangentSpaceOpenEquiv (I := I) ⟨p, hp⟩).symm w) =
      inner ℝ v w := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [map_zero, zero_apply, inner_zero_left]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let ψ : TangentSpace I p → WithMetric gStar := WithMetric.toWithMetric gStar ∘ expToOpens h
  have hψ_smooth : ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞ ψ
      (Metric.ball (0 : TangentSpace I p) R) :=
    WithMetric.contMDiff_toWithMetric.comp_contMDiffOn (contMDiffOn_expToOpens h)
  have hinner_cd : ContDiffOn ℝ ∞
      (fun z ↦ inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ z v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ z w))
      (Metric.ball (0 : TangentSpace I p) R) :=
    hψ_smooth.contDiffOn_inner_mfderiv (by simp) Metric.isOpen_ball v w
  have hψ_eq (z : TangentSpace I p) (hz : z ∈ Metric.ball (0 : TangentSpace I p) R)
      (a : TangentSpace I p) :
      mfderiv 𝓘(ℝ, TangentSpace I p) I ψ z a =
        mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p z, h.mem_opens hz⟩
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p z, h.mem_opens hz⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z a)) := by
    have hd1 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (expToOpens h) z :=
      ((contMDiffOn_expToOpens h).contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
        (by simp)
    have hd2 : MDifferentiableAt I I (WithMetric.toWithMetric gStar) (expToOpens h z) :=
      (WithMetric.contMDiff_toWithMetric (k := ∞) (expToOpens h z)).mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply (I := 𝓘(ℝ, TangentSpace I p)) (I' := I) (I'' := I) z hd2 hd1 a,
      mfderiv_expToOpens_apply h hz a, expToOpens_of_mem h hz]
  have hev_const : (fun t : ℝ ↦ inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ (t • v) v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ (t • v) w)) =ᶠ[𝓝[>] 0] fun _ ↦ inner ℝ v w := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos h.pos hvpos)] with t ht
    have htball : t • v ∈ Metric.ball (0 : TangentSpace I p) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (lt_div_iff₀ hvpos).mp ht.2
    have hψv := hψ_eq _ htball v
    have hψw := hψ_eq _ htball w
    dsimp only [ψ]
    rw [WithMetric.inner_def (WithMetric.toWithMetric gStar (expToOpens h (t • v))),
      WithMetric.ofWithMetric_toWithMetric, expToOpens_of_mem h htball, hψv, hψw,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    have hmatch := h.inner_mfderiv_riemannianExp htball (h.mem_opens htball) w
    have hlinL : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • v) =
        t • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v :=
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)).map_smul t v
    rw [hlinL, ContinuousLinearEquiv.map_smul, map_smul] at hmatch
    simp only [smul_apply, smul_eq_mul, real_inner_smul_left] at hmatch
    exact mul_left_cancel₀ ht.1.ne' hmatch
  have hlim : Tendsto (fun t : ℝ ↦ inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ (t • v) v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ (t • v) w)) (𝓝[>] 0)
      (𝓝 (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ 0 v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I ψ 0 w))) := by
    have hca := (hinner_cd.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self h.pos))).tendsto
    have hsm : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
      simpa only [zero_smul] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hca.comp hsm
  have hval := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev_const.symm)
  have hψ0v := hψ_eq 0 (Metric.mem_ball_self h.pos) v
  have hψ0w := hψ_eq 0 (Metric.mem_ball_self h.pos) w
  dsimp only [ψ] at hval
  rw [WithMetric.inner_def (WithMetric.toWithMetric gStar (expToOpens h 0)),
    WithMetric.ofWithMetric_toWithMetric, expToOpens_of_mem h (Metric.mem_ball_self h.pos),
    hψ0v, hψ0w, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at hval
  have h0_eq : ∀ (x : M) (hx : x = p) (hxU : x ∈ U) (u₁ u₂ : TangentSpace I x),
      hx ▸ u₁ = v → hx ▸ u₂ = w →
      gStar.inner ⟨x, hxU⟩ ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm u₁)
        ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm u₂) = inner ℝ v w →
      gStar.inner ⟨p, hp⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p, hp⟩).symm v)
        ((tangentSpaceOpenEquiv (I := I) ⟨p, hp⟩).symm w) = inner ℝ v w := by
    rintro _ rfl hxU _ _ rfl rfl h; exact h
  have hu₁ : (riemannianExp_zero (I := I) p) ▸
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v) = v := by
    have h0 := DFunLike.congr_fun (mfderiv_riemannianExp_zero (I := I) p) v
    change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v = v at h0
    have hcast : ∀ (x : M) (hx : x = p) (z : TangentSpace I x) (z₀ : TangentSpace I p),
        z = z₀ → hx ▸ z = z₀ := by
      rintro _ rfl _ _ rfl; rfl
    exact hcast _ (riemannianExp_zero (I := I) p) _ v h0
  have hw₁ : (riemannianExp_zero (I := I) p) ▸
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 w) = w := by
    have h0 := DFunLike.congr_fun (mfderiv_riemannianExp_zero (I := I) p) w
    change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 w = w at h0
    have hcast : ∀ (x : M) (hx : x = p) (z : TangentSpace I x) (z₀ : TangentSpace I p),
        z = z₀ → hx ▸ z = z₀ := by
      rintro _ rfl _ _ rfl; rfl
    exact hcast _ (riemannianExp_zero (I := I) p) _ w h0
  exact h0_eq _ (riemannianExp_zero p) (h.mem_opens (Metric.mem_ball_self h.pos)) _ _
    hu₁ hw₁ hval

namespace MatchesRadiallyOnBall

/-- The canonical linear isometric equivalence `T_p M ≃ₗᵢ[ℝ] T_{pStar} (WithMetric gStar)` induced
by a radial matching metric. -/
def tangentToWithMetric (h : MatchesRadiallyOnBall I p U gStar R) :
    TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I h.pStar where
  toFun v := mfderiv I I (WithMetric.toWithMetric gStar) ⟨p, h.self_mem_opens⟩
    ((tangentSpaceOpenEquiv (I := I) ⟨p, h.self_mem_opens⟩).symm v)
  invFun vStar := tangentSpaceOpenEquiv (I := I) ⟨p, h.self_mem_opens⟩
    (mfderiv I I WithMetric.ofWithMetric
      (WithMetric.toWithMetric gStar ⟨p, h.self_mem_opens⟩) vStar)
  left_inv v := by
    dsimp only
    rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      ContinuousLinearEquiv.apply_symm_apply]
  right_inv vStar := by
    unfold MatchesRadiallyOnBall.pStar at vStar ⊢
    dsimp only
    rw [ContinuousLinearEquiv.symm_apply_apply,
      WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric]
  map_add' _ _ := by unfold MatchesRadiallyOnBall.pStar; simp only [map_add]
  map_smul' _ _ := by unfold MatchesRadiallyOnBall.pStar; simp only [map_smul, RingHom.id_apply]
  norm_map' v := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1
    change inner ℝ
      (mfderiv I I (WithMetric.toWithMetric gStar) ⟨p, h.self_mem_opens⟩
        ((tangentSpaceOpenEquiv (I := I) ⟨p, h.self_mem_opens⟩).symm v))
      (mfderiv I I (WithMetric.toWithMetric gStar) ⟨p, h.self_mem_opens⟩
        ((tangentSpaceOpenEquiv (I := I) ⟨p, h.self_mem_opens⟩).symm v)) = inner ℝ v v
    rw [WithMetric.inner_def (WithMetric.toWithMetric gStar ⟨p, h.self_mem_opens⟩),
      WithMetric.ofWithMetric_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    exact matchesRadiallyOnBall_inner_self h h.self_mem_opens v v

@[simp]
theorem tangentToWithMetric_apply (h : MatchesRadiallyOnBall I p U gStar R)
    (v : TangentSpace I p) :
    h.tangentToWithMetric v =
      mfderiv I I (WithMetric.toWithMetric gStar) ⟨p, h.self_mem_opens⟩
        ((tangentSpaceOpenEquiv (I := I) ⟨p, h.self_mem_opens⟩).symm v) := by
  unfold tangentToWithMetric; rfl

@[simp]
theorem tangentToWithMetric_symm_apply (h : MatchesRadiallyOnBall I p U gStar R)
    (vStar : TangentSpace I h.pStar) :
    h.tangentToWithMetric.symm vStar =
      tangentSpaceOpenEquiv (I := I) ⟨p, h.self_mem_opens⟩
        (mfderiv I I WithMetric.ofWithMetric h.pStar vStar) := by
  unfold tangentToWithMetric; rfl

end MatchesRadiallyOnBall

/-- `MatchesRadiallyOnBall` is equivalent to `gStar(γ'(t), W) = g(γ'(t), W)` along all radial
geodesics `γ(t) = riemannianExp I M p (t • v)` (`0 < ‖v‖ < R`, `‖t • v‖ < R`). -/
theorem matchesRadiallyOnBall_iff_radialGeodesic (p : M) (U : Opens M)
    (gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)) (R : ℝ) :
    MatchesRadiallyOnBall I p U gStar R ↔
      0 < R ∧
        IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R) ∧
        riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R ⊆ (U : Set M) ∧
        ∀ (v : TangentSpace I p), 0 < ‖v‖ → ‖v‖ < R →
          ∀ (t : ℝ), ‖t • v‖ < R →
            ∀ (hmem : riemannianExp I M p (t • v) ∈ U)
              (W : TangentSpace I (riemannianExp I M p (t • v))),
              gStar.inner ⟨riemannianExp I M p (t • v), hmem⟩
                ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p (t • v), hmem⟩).symm
                  (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t))
                ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p (t • v), hmem⟩).symm W) =
                inner ℝ (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t) W := by
  constructor
  · intro h
    refine ⟨h.pos, h.isNormalDomain, h.image_subset, fun v _hvpos _hvlt t htv hmem W ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht
    · have hsub : ∀ (q : M) (hq : q ∈ U) (hq0 : q = p) (V : TangentSpace I q)
          (u : TangentSpace I q), hq0 ▸ u = v →
          gStar.inner ⟨q, hq⟩ ((tangentSpaceOpenEquiv (I := I) ⟨q, hq⟩).symm u)
            ((tangentSpaceOpenEquiv (I := I) ⟨q, hq⟩).symm V) = inner ℝ u V := by
        rintro _ hq rfl V _ rfl
        exact matchesRadiallyOnBall_inner_self h hq _ V
      have hq0 : riemannianExp I M p ((0 : ℝ) • v) = p := by rw [zero_smul, riemannianExp_zero]
      have hvel0 : hq0 ▸ curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) 0 = v := by
        rw [curveVelocity_riemannianExp_smul_zero]
        have hcast0 : ∀ (x : M) (hx : x = p) (w : TangentSpace I p), hx ▸ w = w := by
          rintro _ rfl _; rfl
        exact hcast0 _ hq0 v
      exact hsub _ hmem hq0 W _ hvel0
    · have htv_ball : t • v ∈ Metric.ball (0 : TangentSpace I p) R := mem_ball_zero_iff.mpr htv
      rw [curveVelocity_riemannianExp_smul (h.isNormalDomain.subset_expDomain htv_ball)]
      obtain ⟨A, hA⟩ := (h.isNormalDomain.isLocalDiffeomorphOn
        ⟨t • v, htv_ball⟩).isInvertible_mfderiv (by simp)
      let w : TangentSpace I p := A.symm W
      have hw : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) w = W := by
        rw [← hA]; simp [w]
      have hmatch := h.inner_mfderiv_riemannianExp_eq_ambient htv_ball hmem w
      rw [hw] at hmatch
      have hlinL : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • v) =
          t • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v :=
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)).map_smul t v
      rw [hlinL, map_smul] at hmatch
      have hmul : t * gStar.inner ⟨riemannianExp I M p (t • v), hmem⟩
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p (t • v), hmem⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v))
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p (t • v), hmem⟩).symm W) =
          t * inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v) W := by
        simpa only [map_smul, smul_apply, real_inner_smul_left, smul_eq_mul] using hmatch
      exact mul_left_cancel₀ ht hmul
  · rintro ⟨hR, hN, hU, hrad⟩
    refine ⟨hR, hN, hU, fun v hv hmem w ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · have h0 :
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (0 : TangentSpace I p))
            (0 : TangentSpace I p) = 0 :=
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (0 : TangentSpace I p)).map_zero
      rw [h0, map_zero, map_zero, zero_apply, inner_zero_left]
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hvlt : ‖v‖ < R := mem_ball_zero_iff.mp hv
    have hv1 : (1 : ℝ) • v ∈ Metric.ball (0 : TangentSpace I p) R := by
      simpa only [one_smul] using hv
    have hmem1 : riemannianExp I M p ((1 : ℝ) • v) ∈ U := by simpa only [one_smul] using hmem
    have h1 := hrad v hvpos hvlt 1 (by simpa only [one_smul] using hvlt) hmem1
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((1 : ℝ) • v) w)
    rw [curveVelocity_riemannianExp_smul (hN.subset_expDomain hv1)] at h1
    have h1_sub : ∀ (u : TangentSpace I p) (hu : u = v) (hmem_u : riemannianExp I M p u ∈ U),
        gStar.inner ⟨riemannianExp I M p u, hmem_u⟩
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p u, hmem_u⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u v))
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p u, hmem_u⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u w)) =
          inner ℝ
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u v)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u w) →
        gStar.inner ⟨riemannianExp I M p v, hmem⟩
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v))
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, hmem⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)) =
          inner ℝ
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) := by
      rintro _ rfl _ h; exact h
    exact (h1_sub ((1 : ℝ) • v) (one_smul ℝ v) hmem1 h1).trans
      (inner_mfderiv_riemannianExp_radial (hN.subset_expDomain hv))

end RadialMatching

/-! ### 2. Converse Gauss Lemma -/

section ConverseGaussLemma

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The radial curve `t ↦ exp_p (t • v)` lifted to `WithMetric gStar` (defaulting to `h.pStar`
outside `U`). -/
def MatchesRadiallyOnBall.radialCurveWithMetric {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) (v : TangentSpace I p) (t : ℝ) :
    WithMetric gStar := by
  classical
  exact if ht : riemannianExp I M p (t • v) ∈ U then
    WithMetric.toWithMetric gStar ⟨riemannianExp I M p (t • v), ht⟩
  else h.pStar

@[simp]
theorem MatchesRadiallyOnBall.radialCurveWithMetric_of_mem {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p} {t : ℝ}
    (ht : riemannianExp I M p (t • v) ∈ U) :
    h.radialCurveWithMetric v t =
      WithMetric.toWithMetric gStar ⟨riemannianExp I M p (t • v), ht⟩ := by
  classical
  dsimp [MatchesRadiallyOnBall.radialCurveWithMetric]
  exact dite_eq_left ht

@[simp]
theorem MatchesRadiallyOnBall.radialCurveWithMetric_zero {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) (v : TangentSpace I p) :
    h.radialCurveWithMetric v 0 = h.pStar := by
  have h0 : riemannianExp I M p ((0 : ℝ) • v) ∈ U := by
    simpa only [zero_smul, riemannianExp_zero] using h.self_mem_opens
  rw [h.radialCurveWithMetric_of_mem h0]
  exact congrArg (WithMetric.toWithMetric gStar) (Subtype.ext (by simp))

private theorem contMDiffOn_radialCurveWithMetric {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) (v : TangentSpace I p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (h.radialCurveWithMetric v)
      {t : ℝ | t • v ∈ Metric.ball (0 : TangentSpace I p) R} := by
  let s : Set ℝ := {t : ℝ | t • v ∈ Metric.ball (0 : TangentSpace I p) R}
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ (fun t : ℝ ↦ t • v) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  have hval : ContMDiffOn 𝓘(ℝ, ℝ) I ∞
      (Subtype.val ∘ WithMetric.ofWithMetric ∘ h.radialCurveWithMetric v) s :=
    ((contMDiffOn_riemannianExp p).comp hlin.contMDiffOn fun t ht ↦
      h.isNormalDomain.subset_expDomain ht).congr fun t ht ↦ by
        simp [h.radialCurveWithMetric_of_mem (h.mem_opens ht)]
  exact WithMetric.contMDiff_toWithMetric.comp_contMDiffOn fun t ht ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (hval t ht)

private theorem curveVelocity_radialCurveWithMetric {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p} {t : ℝ}
    (ht : t • v ∈ Metric.ball (0 : TangentSpace I p) R) :
    curveVelocity I (h.radialCurveWithMetric v) t =
      mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩
        ((tangentSpaceOpenEquiv (I := I)
          ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩).symm
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v)) := by
  let s : Set ℝ := {r : ℝ | r • v ∈ Metric.ball (0 : TangentSpace I p) R}
  have hs : IsOpen s := Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have hev : Subtype.val ∘ WithMetric.ofWithMetric ∘ h.radialCurveWithMetric v =ᶠ[𝓝 t]
      fun r : ℝ ↦ riemannianExp I M p (r • v) :=
    Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ by
      simp [h.radialCurveWithMetric_of_mem (h.mem_opens hr)]
  have hmd : MDifferentiableAt 𝓘(ℝ) I (h.radialCurveWithMetric v) t :=
    ((contMDiffOn_radialCurveWithMetric h v).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt
      (by simp)
  have hval : MDifferentiableAt I I (Subtype.val ∘ WithMetric.ofWithMetric)
      (h.radialCurveWithMetric v t) :=
    ((contMDiff_subtype_val (n := ∞)).comp
      (WithMetric.contMDiff_ofWithMetric (k := ∞))).mdifferentiableAt (by simp)
  have h1 := DFunLike.congr_fun
    ((mfderiv_comp t hval hmd).symm.trans hev.mfderiv_eq) (1 : ℝ)
  have h1_lhs : (mfderiv I I (Subtype.val ∘ WithMetric.ofWithMetric) (h.radialCurveWithMetric v t)
      |>.comp (mfderiv 𝓘(ℝ) I (h.radialCurveWithMetric v) t)) 1 =
      mfderiv I I (Subtype.val ∘ WithMetric.ofWithMetric) (h.radialCurveWithMetric v t)
        (curveVelocity I (h.radialCurveWithMetric v) t) := by
    rw [curveVelocity_apply]; rfl
  have h1_rhs : ((tangentSpaceCast I (riemannianExp I M p (t • v))
      ((Subtype.val ∘ WithMetric.ofWithMetric ∘
        h.radialCurveWithMetric v) t)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ ↦ riemannianExp I M p (r • v)) t)) 1 =
      tangentSpaceCast I (riemannianExp I M p (t • v))
        ((Subtype.val ∘ WithMetric.ofWithMetric ∘ h.radialCurveWithMetric v) t)
        (curveVelocity I (fun r : ℝ ↦ riemannianExp I M p (r • v)) t) := by
    rw [curveVelocity_apply]; rfl
  have h1_eq : mfderiv I I (Subtype.val ∘ WithMetric.ofWithMetric) (h.radialCurveWithMetric v t)
      (curveVelocity I (h.radialCurveWithMetric v) t) =
    tangentSpaceCast I (riemannianExp I M p (t • v))
      ((Subtype.val ∘ WithMetric.ofWithMetric ∘ h.radialCurveWithMetric v) t)
      (curveVelocity I (fun r : ℝ ↦ riemannianExp I M p (r • v)) t) :=
    h1_lhs.symm.trans (h1.trans h1_rhs)
  rw [curveVelocity_riemannianExp_smul (h.isNormalDomain.subset_expDomain ht),
    mfderiv_comp_apply (h.radialCurveWithMetric v t)
      ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
      ((WithMetric.contMDiff_ofWithMetric (k := ∞) _).mdifferentiableAt (by simp)),
    mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    WithMetric.mfderiv_ofWithMetric_apply] at h1_eq
  have hstep : ∀ (x : WithMetric gStar),
      x = WithMetric.toWithMetric gStar ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩ →
      (tangentSpaceOpenEquiv (I := I) x.ofWithMetric)
        (curveVelocity I (h.radialCurveWithMetric v) t) =
        (tangentSpaceCast I (riemannianExp I M p (t • v)) (x.ofWithMetric : M))
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v) →
      curveVelocity I (h.radialCurveWithMetric v) t =
        mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩
          ((tangentSpaceOpenEquiv (I := I)
            ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v)) := by
    rintro _ rfl hq
    change (tangentSpaceOpenEquiv (I := I)
        ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩)
      (curveVelocity I (h.radialCurveWithMetric v) t) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v at hq
    rw [WithMetric.mfderiv_toWithMetric_apply]
    apply (tangentSpaceOpenEquiv (I := I)
      ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hq
  exact hstep (h.radialCurveWithMetric v t) (h.radialCurveWithMetric_of_mem (h.mem_opens ht)) h1_eq

/-- Unit radial rays `t ↦ h.radialCurveWithMetric u t` are geodesics on `Ioo 0 R` via the eikonal
equation on the punctured normal ball in `WithMetric gStar`. -/
private theorem isGeodesicCurveOn_radialCurveWithMetric_Ioo_pos {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {u : TangentSpace I p} (hu : ‖u‖ = 1) :
    IsGeodesicCurveOn I (h.radialCurveWithMetric u) (Ioo 0 R) := by
  let W : Set (WithMetric gStar) :=
    (Subtype.val ∘ WithMetric.ofWithMetric) ⁻¹'
      ((riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R) \ {p})
  have hW_open : IsOpen W :=
    (h.isNormalDomain.isOpen_image.sdiff isClosed_singleton).preimage
      (continuous_subtype_val.comp WithMetric.continuous_ofWithMetric)
  let f : WithMetric gStar → ℝ := fun x ↦
    ‖riemannianLog I M p (Metric.ball (0 : TangentSpace I p) R) x.ofWithMetric.1‖
  have hf_smooth : ContMDiffOn I 𝓘(ℝ) ∞ f W := fun x hx ↦ by
    have hv_ne : riemannianLog I M p (Metric.ball 0 R) x.ofWithMetric.1 ≠ 0 := fun hv0 ↦ hx.2 <| by
      have hexp : riemannianExp I M p (riemannianLog I M p (Metric.ball 0 R) x.ofWithMetric.1) =
          x.ofWithMetric.1 := riemannianExp_riemannianLog hx.1
      rw [hv0, riemannianExp_zero] at hexp
      exact hexp.symm
    have hlog := h.isNormalDomain.contMDiffOn_riemannianLog.contMDiffAt
      (h.isNormalDomain.isOpen_image.mem_nhds hx.1)
    have hproj : ContMDiffAt I I ∞ (fun y : WithMetric gStar ↦ y.ofWithMetric.1) x :=
      ((contMDiff_subtype_val (n := ∞)).comp
        (WithMetric.contMDiff_ofWithMetric (k := ∞))).contMDiffAt
    exact ((contDiffAt_norm ℝ hv_ne).contMDiffAt.comp x (hlog.comp x hproj)).contMDiffWithinAt
  have hf_eikonal : ∀ x ∈ W, ‖mgradient I f x‖ = 1 ∧
      ∀ (v : TangentSpace I p) (hv : v ∈ Metric.ball 0 R)
        (hvx : x = WithMetric.toWithMetric gStar ⟨riemannianExp I M p v, h.mem_opens hv⟩)
        (hv0 : v ≠ 0),
        mgradient I f x =
          mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p v, h.mem_opens hv⟩
            ((tangentSpaceOpenEquiv (I := I)
              ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
              (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (‖v‖⁻¹ • v))) := by
    intro x hx
    rcases x with ⟨⟨y, hyU⟩⟩
    let v₀ : TangentSpace I p := riemannianLog I M p (Metric.ball 0 R) y
    have hv₀_ball : v₀ ∈ Metric.ball 0 R := riemannianLog_mem hx.1
    have hv₀_exp : riemannianExp I M p v₀ = y := riemannianExp_riemannianLog hx.1
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hx.2 <| by
      change y = p
      rw [← hv₀_exp, h0, riemannianExp_zero]
    clear_value v₀
    subst hv₀_exp
    let G : TangentSpace I (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v₀, hyU⟩) :=
      mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p v₀, hyU⟩
        ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v₀, hyU⟩).symm
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀ (‖v₀‖⁻¹ • v₀)))
    have hpair (X : TangentSpace I (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v₀, hyU⟩)) :
        inner ℝ G X =
          inner ℝ (‖v₀‖⁻¹ • v₀)
            (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R))
              (riemannianExp I M p v₀)
              (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v₀, hyU⟩
                (mfderiv I I WithMetric.ofWithMetric
                  (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v₀, hyU⟩) X))) ∧
          mvfderiv I f (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v₀, hyU⟩) X =
            inner ℝ (‖v₀‖⁻¹ • v₀)
              (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R))
                (riemannianExp I M p v₀)
                (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v₀, hyU⟩
                  (mfderiv I I WithMetric.ofWithMetric
                    (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v₀, hyU⟩) X))) := by
      let X_M : TangentSpace I (riemannianExp I M p v₀) :=
        tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v₀, hyU⟩
          (mfderiv I I WithMetric.ofWithMetric
            (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v₀, hyU⟩) X)
      let w : TangentSpace I p :=
        mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R))
          (riemannianExp I M p v₀) X_M
      have hXw : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀ w = X_M :=
        DFunLike.congr_fun
          (h.isNormalDomain.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv₀_ball) X_M
      refine ⟨?_, ?_⟩
      · rw [WithMetric.inner_def _ _ _]
        have hG_mfd : mfderiv I I WithMetric.ofWithMetric
              (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v₀, hyU⟩) G =
            (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v₀, hyU⟩).symm
              (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀ (‖v₀‖⁻¹ • v₀)) := by
          simp only [G, WithMetric.mfderiv_toWithMetric_apply]
          exact WithMetric.mfderiv_ofWithMetric_apply _ _
        have hX_mfd : mfderiv I I WithMetric.ofWithMetric
              (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v₀, hyU⟩) X =
            (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v₀, hyU⟩).symm
              (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀ w) := by
          rw [hXw]
          exact ((tangentSpaceOpenEquiv (I := I)
            ⟨riemannianExp I M p v₀, hyU⟩).symm_apply_apply _).symm
        conv_lhs => rw [hG_mfd, hX_mfd]
        have hmatch := h.inner_mfderiv_riemannianExp hv₀_ball hyU w
        have hlin_v0 : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀ (‖v₀‖⁻¹ • v₀) =
            ‖v₀‖⁻¹ • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀ v₀ :=
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀).map_smul _ _
        rw [hlin_v0, ContinuousLinearEquiv.map_smul, map_smul]
        simp only [smul_apply, smul_eq_mul, hmatch]
        have hlog_exp : mfderiv I 𝓘(ℝ, TangentSpace I p)
            (riemannianLog I M p (Metric.ball 0 R)) (riemannianExp I M p v₀)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀ w) = w :=
          DFunLike.congr_fun
            (h.isNormalDomain.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hv₀_ball) w
        change ‖v₀‖⁻¹ * inner ℝ v₀ w = inner ℝ (‖v₀‖⁻¹ • v₀)
          (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R))
            (riemannianExp I M p v₀) X_M)
        rw [← hXw, hlog_exp, real_inner_smul_left]
      · have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
        let B : E →L[ℝ] E →L[ℝ] ℝ :=
          (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner p
        let v₀E : E := v₀
        have hB_eq (z : TangentSpace I p) : Real.sqrt (B z z) = ‖z‖ := by
          change Real.sqrt (inner ℝ z z) = ‖z‖
          rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
        have hB_v₀E : B v₀E v₀E ≠ 0 := by
          change inner ℝ v₀ v₀ ≠ 0
          rw [real_inner_self_eq_norm_sq]
          exact pow_ne_zero 2 hv_pos.ne'
        have hB_fderiv : HasFDerivAt (𝕜 := ℝ) (E := E) (fun z : E ↦ B z z)
            (B.flip v₀E + B v₀E) v₀E := by
          have h2 := (B.hasFDerivAt (x := v₀E)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) v₀E)
          refine h2.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
          simp [add_comm]
        have hfderiv_norm : HasFDerivAt (𝕜 := ℝ) (E := E)
            (fun z : E ↦ Real.sqrt (B z z))
            ((1 / (2 * Real.sqrt (B v₀E v₀E))) • (B.flip v₀E + B v₀E)) v₀E :=
          (Real.hasDerivAt_sqrt hB_v₀E).comp_hasFDerivAt
            (f := fun z : E ↦ B z z) v₀E hB_fderiv
        let x₀ : WithMetric gStar := WithMetric.toWithMetric gStar ⟨riemannianExp I M p v₀, hyU⟩
        let logE : M → E := fun y ↦ riemannianLog I M p (Metric.ball 0 R) y
        have hlog_x₀ : (logE ∘ fun z : WithMetric gStar ↦ z.ofWithMetric.1) x₀ = v₀E :=
          h.isNormalDomain.riemannianLog_riemannianExp hv₀_ball
        rw [← hlog_x₀] at hfderiv_norm
        have hlog_md : MDifferentiableAt I 𝓘(ℝ, E) logE x₀.ofWithMetric.1 :=
          (h.isNormalDomain.contMDiffOn_riemannianLog.contMDiffAt
            (h.isNormalDomain.isOpen_image.mem_nhds hx.1)).mdifferentiableAt (by simp)
        have hproj_md : MDifferentiableAt I I (fun z : WithMetric gStar ↦ z.ofWithMetric.1) x₀ :=
          ((contMDiff_subtype_val (n := ∞)).comp
            (WithMetric.contMDiff_ofWithMetric (k := ∞))).mdifferentiableAt (by simp)
        have hf_hasmfd := hfderiv_norm.hasMFDerivAt.comp x₀ (hlog_md.comp x₀ hproj_md).hasMFDerivAt
        have hf_eq_comp : f =
            (fun z : E ↦ Real.sqrt (B z z)) ∘
              (logE ∘ fun z : WithMetric gStar ↦ z.ofWithMetric.1) :=
          funext fun z ↦ (hB_eq _).symm
        change (NormedSpace.fromTangentSpace (f x₀)) (mfderiv I 𝓘(ℝ) f x₀ X) = _
        rw [hf_eq_comp, hf_hasmfd.mfderiv, hlog_x₀]
        change 1 / (2 * Real.sqrt (B v₀E v₀E)) *
            (B (mfderiv I 𝓘(ℝ, E) (logE ∘ fun z : WithMetric gStar ↦ z.ofWithMetric.1) x₀ X) v₀E +
              B v₀E (mfderiv I 𝓘(ℝ, E) (logE ∘ fun z : WithMetric gStar ↦ z.ofWithMetric.1) x₀ X)) =
          inner ℝ (‖v₀‖⁻¹ • v₀) w
        rw [mfderiv_comp_apply x₀ hlog_md hproj_md]
        have hproj_mfd : mfderiv I I (fun z : WithMetric gStar ↦ z.ofWithMetric.1) x₀ X =
            tangentSpaceOpenEquiv (I := I) x₀.ofWithMetric
              (mfderiv I I WithMetric.ofWithMetric x₀ X) := by
          change mfderiv I I (Subtype.val ∘ WithMetric.ofWithMetric) x₀ X = _
          rw [mfderiv_comp_apply x₀ ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
            ((WithMetric.contMDiff_ofWithMetric (k := ∞) _).mdifferentiableAt (by simp)),
            mfderiv_subtype_val]
          rfl
        rw [hproj_mfd]
        change 1 / (2 * Real.sqrt (B v₀ v₀)) * (inner ℝ w v₀ + inner ℝ v₀ w) =
          inner ℝ (‖v₀‖⁻¹ • v₀) w
        rw [hB_eq, real_inner_comm v₀ w, real_inner_smul_left]
        field_simp [hv_pos.ne']
        ring
    let x₀ : WithMetric gStar := WithMetric.toWithMetric gStar ⟨riemannianExp I M p v₀, hyU⟩
    have hgrad_eq : mgradient I f x₀ = G :=
      (eq_mgradient_iff.mpr fun X ↦ (hpair X).1.trans (hpair X).2.symm).symm
    have hnorm_G : ‖mgradient I f x₀‖ = 1 := by
      rw [hgrad_eq, norm_eq_sqrt_real_inner, (hpair G).1]
      have hG_mfd : tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v₀, hyU⟩
          (mfderiv I I WithMetric.ofWithMetric x₀ G) =
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀ (‖v₀‖⁻¹ • v₀) := by
        have h1 : mfderiv I I WithMetric.ofWithMetric x₀ G =
            (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v₀, hyU⟩).symm
              (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v₀ (‖v₀‖⁻¹ • v₀)) := by
          simp only [G, WithMetric.mfderiv_toWithMetric_apply]
          exact WithMetric.mfderiv_ofWithMetric_apply _ _
        rw [h1, ContinuousLinearEquiv.apply_symm_apply]
      have hlogG : mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R))
          (riemannianExp I M p v₀)
          (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v₀, hyU⟩
            (mfderiv I I WithMetric.ofWithMetric x₀ G)) = ‖v₀‖⁻¹ • v₀ := by
        rw [hG_mfd]
        exact DFunLike.congr_fun
          (h.isNormalDomain.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hv₀_ball) _
      rw [hlogG, real_inner_self_eq_norm_sq, norm_smul, norm_inv,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne),
        one_pow, Real.sqrt_one]
    refine ⟨hnorm_G, fun v hv hvx hv0 ↦ ?_⟩
    have hexp_eq : riemannianExp I M p v₀ = riemannianExp I M p v :=
      congrArg (fun z : WithMetric gStar ↦ z.ofWithMetric.1) hvx
    have hv_eq : v₀ = v := h.isNormalDomain.injOn hv₀_ball hv hexp_eq
    subst hv_eq
    exact hgrad_eq
  have hsub : Ioo (0 : ℝ) R ⊆ {t : ℝ | t • u ∈ Metric.ball (0 : TangentSpace I p) R} :=
    fun t ht ↦ by
      rw [mem_ofPred_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le, hu, mul_one]
      exact ht.2
  have hγ_c2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (h.radialCurveWithMetric u) (Ioo 0 R) :=
    ((contMDiffOn_radialCurveWithMetric h u).mono hsub).of_le (by simp)
  have hγ_W : ∀ t ∈ Ioo (0 : ℝ) R, h.radialCurveWithMetric u t ∈ W := fun t ht ↦ by
    have hball := hsub ht
    rw [h.radialCurveWithMetric_of_mem (h.mem_opens hball)]
    refine ⟨mem_image_of_mem _ hball, fun heq ↦ ?_⟩
    have hn := congrArg norm (h.isNormalDomain.injOn hball (Metric.mem_ball_self h.pos)
      ((heq : riemannianExp I M p (t • u) = p).trans (riemannianExp_zero p).symm))
    rw [norm_smul, Real.norm_of_nonneg ht.1.le, hu, mul_one, norm_zero] at hn
    exact ht.1.ne' hn
  have hvel_eq : ∀ t ∈ Ioo (0 : ℝ) R,
      curveVelocity I (h.radialCurveWithMetric u) t =
        mgradient I f (h.radialCurveWithMetric u t) := fun t ht ↦ by
    have hball := hsub ht
    have hne : t • u ≠ 0 := fun h0 ↦ by
      have hn := congrArg norm h0
      rw [norm_smul, Real.norm_of_nonneg ht.1.le, hu, mul_one, norm_zero] at hn
      exact ht.1.ne' hn
    have hunit : ‖t • u‖⁻¹ • (t • u) = u := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le, hu, mul_one, smul_smul,
        inv_mul_cancel₀ ht.1.ne', one_smul]
    rw [curveVelocity_radialCurveWithMetric h hball,
      (hf_eikonal _ (hγ_W t ht)).2 (t • u) hball
        (h.radialCurveWithMetric_of_mem (h.mem_opens hball)) hne, hunit]
  have hman2 : IsManifold I ((1 : ℕ∞ω) + 1) (WithMetric gStar) := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 (WithMetric gStar))
  refine ⟨uniqueDiffOn_Ioo 0 R, hγ_c2, fun t ht ↦ ?_⟩
  have hγt : MDifferentiableAt 𝓘(ℝ) I (h.radialCurveWithMetric u) t :=
    (hγ_c2.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt two_ne_zero
  have hft : ContMDiffAt I 𝓘(ℝ) 2 f (h.radialCurveWithMetric u t) :=
    ((hf_smooth _ (hγ_W t ht)).contMDiffAt (hW_open.mem_nhds (hγ_W t ht))).of_le (by simp)
  have hGt : MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I (WithMetric gStar)))
      (h.radialCurveWithMetric u t) :=
    (contMDiffAt_mgradient (n := (1 : ℕ∞ω))
      (by simpa only [one_add_one_eq_two] using hft)).mdifferentiableAt (by simp)
  have hev_vel : curveVelocity I (h.radialCurveWithMetric u) =ᶠ[𝓝 t]
      fun r ↦ mgradient I f (h.radialCurveWithMetric u r) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hvel_eq
  have hev_sq : (fun y ↦ ‖mgradient I f y‖ ^ 2) =ᶠ[𝓝 (h.radialCurveWithMetric u t)]
      fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hW_open.mem_nhds (hγ_W t ht)) fun y hy ↦ by
      dsimp only; rw [(hf_eikonal y hy).1, one_pow]
  rw [accelerationWithin_of_mem_nhds _ _ (isOpen_Ioo.mem_nhds ht), acceleration_def,
    alongCurve_congr _ (h.radialCurveWithMetric u) _ hev_vel,
    alongCurve_pullback (leviCivitaConnection I (WithMetric gStar))
      (h.radialCurveWithMetric u) _ (hasMFDerivAt_curveVelocity hγt) hGt, hvel_eq t ht]
  apply ext_inner_right ℝ
  intro w
  rw [inner_zero_left, ← hessian_def]
  exact hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const (c := 1) hft hev_sq w

/-- **Converse Gauss Lemma (unit ray on `Ioo (-R) R`).** Every unit radial ray is a geodesic of
`WithMetric gStar` on `Ioo (-R) R`. -/
private theorem isGeodesicCurveOn_radialCurveWithMetric_unit {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {u : TangentSpace I p} (hu : ‖u‖ = 1) :
    IsGeodesicCurveOn I (h.radialCurveWithMetric u) (Ioo (-R) R) := by
  have hpos := isGeodesicCurveOn_radialCurveWithMetric_Ioo_pos h hu
  have hneg_geo :=
    (isGeodesicCurveOn_radialCurveWithMetric_Ioo_pos h (by rw [norm_neg, hu])).comp_affine
      (-1) 0 (uniqueDiffOn_Ioo (-R) 0) fun t ht ↦ by
        simp only [neg_one_mul, add_zero, mem_Ioo]
        exact ⟨neg_pos.mpr ht.2, neg_lt.mpr ht.1⟩
  have hneg : IsGeodesicCurveOn I (h.radialCurveWithMetric u) (Ioo (-R) 0) :=
    hneg_geo.congr fun t _ ↦ by
      have hsm : ((-1 : ℝ) * t + 0) • (-u) = t • u := by
        simp only [add_zero, neg_one_mul, neg_smul, smul_neg, neg_neg]
      dsimp only [Function.comp_apply, MatchesRadiallyOnBall.radialCurveWithMetric]
      rw [hsm]
  have hsub : Ioo (-R) R ⊆ {t : ℝ | t • u ∈ Metric.ball (0 : TangentSpace I p) R} := fun t ht ↦ by
    rw [mem_ofPred_eq, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hu, mul_one, abs_lt]
    exact ht
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (h.radialCurveWithMetric u) (Ioo (-R) R) :=
    (contMDiffOn_radialCurveWithMetric h u).mono hsub
  rw [isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo]
  refine ⟨hγ_smooth.of_le (by simp), fun t ht ↦ ?_⟩
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [← accelerationWithin_of_mem_nhds _ _ (isOpen_Ioo.mem_nhds ⟨ht.1, ht_neg⟩)]
    exact hneg.accelerationWithin_eq_zero t ⟨ht.1, ht_neg⟩
  · have hcov : ∀ x : WithMetric gStar, ContMDiffCovariantDerivativeOn E (0 : ℕ∞ω)
        (leviCivitaConnection I (WithMetric gStar)).toFun
        (trivializationAt E (TangentSpace I) x).baseSet := fun x ↦
      contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
        (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp)
    have hman1 : IsManifold I ((0 : ℕ∞ω) + 1) (WithMetric gStar) := by
      simpa only [zero_add] using (inferInstance : IsManifold I 1 (WithMetric gStar))
    have hvb1 : ContMDiffVectorBundle ((0 : ℕ∞ω) + 1) E
        (TangentSpace I : WithMetric gStar → Type _) I := by
      simpa only [zero_add] using
        (inferInstance : ContMDiffVectorBundle 1 E (TangentSpace I : WithMetric gStar → Type _) I)
    have hlift : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ((0 : ℕ∞ω) + 1)
        (fun r ↦ TotalSpace.mk' E (h.radialCurveWithMetric u r)
          (curveVelocityWithin I (h.radialCurveWithMetric u) (Ioo (-R) R) r)) (Ioo (-R) R) := by
      simpa only [← curveVelocityLiftWithin_apply, zero_add] using
        hγ_smooth.contMDiffOn_curveVelocityLiftWithin (m := 1) (by simp)
          (uniqueDiffOn_Ioo (-R) R).uniqueMDiffOn
    have hacc_cont : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
        (fun r ↦ TotalSpace.mk' E (h.radialCurveWithMetric u r)
          (accelerationWithin (leviCivitaConnection I (WithMetric gStar))
            (h.radialCurveWithMetric u) (Ioo (-R) R) r)) (Ioo (-R) R) := by
      simp_rw [accelerationWithin_def]
      exact contMDiffOn_alongCurveWithin (leviCivitaConnection I (WithMetric gStar))
        (h.radialCurveWithMetric u)
        (curveVelocityWithin I (h.radialCurveWithMetric u) (Ioo (-R) R))
        hcov (uniqueDiffOn_Ioo (-R) R) hlift
    let e := trivializationAt E (TangentSpace I) (h.radialCurveWithMetric u 0)
    have h0mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr h.pos, h.pos⟩
    have hbase : h.radialCurveWithMetric u 0 ∈ e.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (h.radialCurveWithMetric u 0)
    have hcont0 : ContinuousAt
        (fun r ↦ (e ⟨h.radialCurveWithMetric u r,
          accelerationWithin (leviCivitaConnection I (WithMetric gStar))
            (h.radialCurveWithMetric u) (Ioo (-R) R) r⟩).2) 0 := by
      let acc : ℝ → TotalSpace E (TangentSpace I (M := WithMetric gStar)) := fun r ↦
        ⟨h.radialCurveWithMetric u r,
          accelerationWithin (leviCivitaConnection I (WithMetric gStar))
            (h.radialCurveWithMetric u) (Ioo (-R) R) r⟩
      have hca : ContinuousAt acc 0 :=
        hacc_cont.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0mem)
      have he0 : acc 0 ∈ e.source := by
        rw [TangentBundle.trivializationAt_source]
        exact mem_chart_source H (h.radialCurveWithMetric u 0)
      exact (e.continuousAt he0).snd.comp hca
    have h0_mem_pre : (0 : ℝ) ∈ (fun r : ℝ ↦ r • u) ⁻¹' Metric.ball (0 : TangentSpace I p) R := by
      change (0 : ℝ) • u ∈ Metric.ball (0 : TangentSpace I p) R
      simpa only [zero_smul] using Metric.mem_ball_self h.pos
    have hγ_cont0 : ContinuousAt (h.radialCurveWithMetric u) 0 :=
      (contMDiffOn_radialCurveWithMetric h u).continuousOn.continuousAt
        ((Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)).mem_nhds h0_mem_pre)
    have hlim : Tendsto
        (fun r ↦ (e ⟨h.radialCurveWithMetric u r,
          accelerationWithin (leviCivitaConnection I (WithMetric gStar))
            (h.radialCurveWithMetric u) (Ioo (-R) R) r⟩).2)
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h.pos,
        nhdsWithin_le_nhds (hγ_cont0 (e.open_baseSet.mem_nhds hbase))] with r hr hb_r
      have hacc_r : acceleration (leviCivitaConnection I (WithMetric gStar))
          (h.radialCurveWithMetric u) r = 0 := by
        rw [← accelerationWithin_of_mem_nhds _ _ (isOpen_Ioo.mem_nhds hr)]
        exact hpos.accelerationWithin_eq_zero r hr
      rw [accelerationWithin_of_mem_nhds _ _
        (isOpen_Ioo.mem_nhds ⟨(neg_lt_zero.mpr h.pos).trans hr.1, hr.2⟩), hacc_r]
      exact (map_zero _).symm.trans (e.continuousLinearMapAt_apply_of_mem ℝ hb_r 0)
    have hzero := tendsto_nhds_unique (hcont0.tendsto.mono_left nhdsWithin_le_nhds) hlim
    have hacc0 : accelerationWithin (leviCivitaConnection I (WithMetric gStar))
        (h.radialCurveWithMetric u) (Ioo (-R) R) 0 = 0 := by
      rw [← e.symmL_continuousLinearMapAt (R := ℝ) hbase
          (y := accelerationWithin (leviCivitaConnection I (WithMetric gStar))
            (h.radialCurveWithMetric u) (Ioo (-R) R) 0),
        e.continuousLinearMapAt_apply_of_mem ℝ hbase, hzero, map_zero]
    rwa [← accelerationWithin_of_mem_nhds _ _ (isOpen_Ioo.mem_nhds h0mem)]
  · rw [← accelerationWithin_of_mem_nhds _ _ (isOpen_Ioo.mem_nhds ⟨ht_pos, ht.2⟩)]
    exact hpos.accelerationWithin_eq_zero t ⟨ht_pos, ht.2⟩

/-- **Converse Gauss Lemma (radial geodesics).** For every `v ∈ Metric.ball 0 R`, the radial curve
`t ↦ WithMetric.toWithMetric gStar ⟨riemannianExp I M p (t • v), ...⟩` is a geodesic of
`WithMetric gStar` on `Ioo (-1) 1`. -/
theorem MatchesRadiallyOnBall.isGeodesicCurveOn_withMetric {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p}
    (hv : v ∈ Metric.ball (0 : TangentSpace I p) R) :
    IsGeodesicCurveOn I (h.radialCurveWithMetric v) (Ioo (-1) 1) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact (isGeodesicCurveOn_const (uniqueDiffOn_Ioo (-1) 1) h.pStar).congr fun t _ ↦ by
      simp [MatchesRadiallyOnBall.radialCurveWithMetric, h.self_mem_opens,
        MatchesRadiallyOnBall.pStar]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hvlt : ‖v‖ < R := mem_ball_zero_iff.mp hv
  let u : TangentSpace I p := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hvpos.le, inv_mul_cancel₀ hvpos.ne']
  have hres := (isGeodesicCurveOn_radialCurveWithMetric_unit h hu).comp_affine ‖v‖ 0
    (uniqueDiffOn_Ioo (-1) 1) fun t ht ↦ by
      simp only [add_zero, mem_Ioo]
      constructor <;> nlinarith [ht.1, ht.2]
  refine hres.congr fun t _ ↦ ?_
  have huv : (‖v‖ * t + 0) • u = t • v := by
    simp only [u, add_zero, smul_smul, mul_assoc, mul_inv_cancel₀ hvpos.ne', mul_one, mul_comm]
  dsimp only [Function.comp_apply, MatchesRadiallyOnBall.radialCurveWithMetric]
  rw [huv]

/-- **Converse Gauss Lemma (exponential map).** On `Metric.ball 0 R`, the Riemannian exponential
map of `WithMetric gStar` at `h.pStar` coincides with `riemannianExp I M p`. -/
theorem MatchesRadiallyOnBall.riemannianExp_withMetric_eq {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p}
    (hv : v ∈ Metric.ball (0 : TangentSpace I p) R) :
    h.tangentToWithMetric v ∈ expDomain I (WithMetric gStar) h.pStar ∧
      riemannianExp I (WithMetric gStar) h.pStar (h.tangentToWithMetric v) =
        WithMetric.toWithMetric gStar ⟨riemannianExp I M p v, h.mem_opens hv⟩ := by
  let _ : T2Space (WithMetric gStar) := (WithMetric.homeomorph gStar).isEmbedding.t2Space
  rcases eq_or_ne v 0 with rfl | hv0
  · refine ⟨by rw [map_zero]; exact zero_mem_expDomain h.pStar, ?_⟩
    simp only [map_zero, riemannianExp_zero]
    rfl
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hvlt : ‖v‖ < R := mem_ball_zero_iff.mp hv
  obtain ⟨ε, hε, hεR⟩ : ∃ ε > 0, (1 + ε) * ‖v‖ < R := by
    refine ⟨(R - ‖v‖) / (2 * ‖v‖), div_pos (sub_pos.mpr hvlt) (by positivity), ?_⟩
    have hmul : (1 + (R - ‖v‖) / (2 * ‖v‖)) * ‖v‖ = (R + ‖v‖) / 2 := by
      field_simp [hvpos.ne']; ring
    linarith
  let u : TangentSpace I p := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hvpos.le, inv_mul_cancel₀ hvpos.ne']
  let a : ℝ := -(1 + ε)
  let b : ℝ := 1 + ε
  have ha0 : a < 0 := by linarith
  have hb1 : 1 < b := by linarith
  have hgeo_ab : IsGeodesicCurveOn I (h.radialCurveWithMetric v) (Ioo a b) := by
    have hres := (isGeodesicCurveOn_radialCurveWithMetric_unit h hu).comp_affine ‖v‖ 0
      (uniqueDiffOn_Ioo a b) fun t ht ↦ by
        simp only [add_zero, mem_Ioo]
        constructor <;> nlinarith [ht.1, ht.2]
    refine hres.congr fun t _ ↦ ?_
    have huv : (‖v‖ * t + 0) • u = t • v := by
      simp only [u, add_zero, smul_smul, mul_assoc, mul_inv_cancel₀ hvpos.ne', mul_one, mul_comm]
    dsimp only [Function.comp_apply, MatchesRadiallyOnBall.radialCurveWithMetric]
    rw [huv]
  have h0ab : (0 : ℝ) ∈ Ioo a b := ⟨ha0, zero_lt_one.trans hb1⟩
  have h0ball : (0 : ℝ) • v ∈ Metric.ball (0 : TangentSpace I p) R := by
    simpa only [zero_smul] using Metric.mem_ball_self h.pos
  have hvel0 : curveVelocityWithin I (h.radialCurveWithMetric v) (Ioo a b) 0 =
      h.tangentToWithMetric v := by
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0ab),
      curveVelocity_radialCurveWithMetric h h0ball, MatchesRadiallyOnBall.tangentToWithMetric_apply]
    have hcongr_mfd := (DFunLike.congr_fun
      (mfderiv_congr_point (I := 𝓘(ℝ, TangentSpace I p)) (I' := I)
        (f := riemannianExp I M p) (zero_smul ℝ v)) v).trans
      (mfderiv_riemannianExp_apply_zero (I := I) p v)
    have hx0 : riemannianExp I M p ((0 : ℝ) • v) = p := by rw [zero_smul, riemannianExp_zero]
    have hstep : ∀ (x : M) (hx : x = p) (hxU : x ∈ U) (w : TangentSpace I x), w = v →
        mfderiv I I (WithMetric.toWithMetric gStar) ⟨x, hxU⟩
          ((tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm w) =
          mfderiv I I (WithMetric.toWithMetric gStar) ⟨p, h.self_mem_opens⟩
            ((tangentSpaceOpenEquiv (I := I) ⟨p, h.self_mem_opens⟩).symm v) := by
      rintro _ rfl hxU _ rfl; rfl
    exact hstep _ hx0 (h.mem_opens h0ball) _ hcongr_mfd
  have hfrom : IsGeodesicCurveOnFrom I (h.radialCurveWithMetric v) (Ioo a b)
      h.pStar (h.tangentToWithMetric v) :=
    ⟨hgeo_ab, h0ab, by rw [h.radialCurveWithMetric_zero, hvel0]⟩
  have h1ab : (1 : ℝ) ∈ Ioo a b := ⟨ha0.trans zero_lt_one, hb1⟩
  refine ⟨mem_expDomain_iff.mpr (hfrom.subset_geodesicInterval h1ab), ?_⟩
  rw [riemannianExp_def, hfrom.eqOn_maximalGeodesic h1ab,
    h.radialCurveWithMetric_of_mem (by simpa only [one_smul] using h.mem_opens hv)]
  exact congrArg (WithMetric.toWithMetric gStar) (Subtype.ext (by simp))

/-- Rescaled exponential map identity for `t • v ∈ ball 0 R`. -/
theorem MatchesRadiallyOnBall.riemannianExp_withMetric_smul_eq {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p} {t : ℝ}
    (ht : t • v ∈ Metric.ball (0 : TangentSpace I p) R) :
    riemannianExp I (WithMetric gStar) h.pStar (t • h.tangentToWithMetric v) =
      WithMetric.toWithMetric gStar ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩ := by
  rw [← h.tangentToWithMetric.map_smul]
  exact (h.riemannianExp_withMetric_eq ht).2

/-- Chain-rule identification of `d(exp^{gStar})_{vStar}(wStar)` with `d(exp_p)_v w`. -/
private theorem mfderiv_riemannianExp_withMetric_eq {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p}
    (hv : v ∈ Metric.ball (0 : TangentSpace I p) R) (w : TangentSpace I p) :
    mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I (riemannianExp I (WithMetric gStar) h.pStar)
        (h.tangentToWithMetric v) (h.tangentToWithMetric w) =
      cast (congrArg (TangentSpace I) (h.riemannianExp_withMetric_eq hv).2.symm)
        (mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p v, h.mem_opens hv⟩
          ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w))) := by
  let _ : T2Space (WithMetric gStar) := (WithMetric.homeomorph gStar).isEmbedding.t2Space
  have hvStar : h.tangentToWithMetric v ∈ Metric.ball (0 : TangentSpace I h.pStar) R := by
    rw [mem_ball_zero_iff, h.tangentToWithMetric.norm_map]
    exact mem_ball_zero_iff.mp hv
  have hsub_dom : Metric.ball (0 : TangentSpace I h.pStar) R ⊆
      expDomain I (WithMetric gStar) h.pStar := fun z hz ↦ by
    have hzM : h.tangentToWithMetric.symm z ∈ Metric.ball (0 : TangentSpace I p) R := by
      rw [mem_ball_zero_iff, h.tangentToWithMetric.symm.norm_map]
      exact mem_ball_zero_iff.mp hz
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (h.riemannianExp_withMetric_eq hzM).1
  have hev : Subtype.val ∘ WithMetric.ofWithMetric ∘
      riemannianExp I (WithMetric gStar) h.pStar =ᶠ[𝓝 (h.tangentToWithMetric v)]
      riemannianExp I M p ∘ h.tangentToWithMetric.symm := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hvStar] with z hz
    have hzM : h.tangentToWithMetric.symm z ∈ Metric.ball (0 : TangentSpace I p) R := by
      rw [mem_ball_zero_iff, h.tangentToWithMetric.symm.norm_map]
      exact mem_ball_zero_iff.mp hz
    have heq := (h.riemannianExp_withMetric_eq hzM).2
    simp only [LinearIsometryEquiv.apply_symm_apply] at heq
    simp [heq]
  have hmd_exp : MDifferentiableAt 𝓘(ℝ, TangentSpace I h.pStar) I
      (riemannianExp I (WithMetric gStar) h.pStar) (h.tangentToWithMetric v) :=
    (contMDiffAt_riemannianExp (hsub_dom hvStar)).mdifferentiableAt (by simp)
  have hmd_proj : MDifferentiableAt I I (Subtype.val ∘ WithMetric.ofWithMetric)
      (riemannianExp I (WithMetric gStar) h.pStar (h.tangentToWithMetric v)) :=
    ((contMDiff_subtype_val (n := ∞)).comp
      (WithMetric.contMDiff_ofWithMetric (k := ∞))).mdifferentiableAt (by simp)
  have h1 := DFunLike.congr_fun
    ((mfderiv_comp (h.tangentToWithMetric v) hmd_proj hmd_exp).symm.trans hev.mfderiv_eq)
    (h.tangentToWithMetric w)
  have hmd_expM : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v :=
    (contMDiffAt_riemannianExp (h.isNormalDomain.subset_expDomain hv)).mdifferentiableAt (by simp)
  have hmd_L : MDifferentiableAt 𝓘(ℝ, TangentSpace I h.pStar) 𝓘(ℝ, TangentSpace I p)
      h.tangentToWithMetric.symm (h.tangentToWithMetric v) :=
    h.tangentToWithMetric.symm.toContinuousLinearMap.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  have hmd_expM' : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
      (h.tangentToWithMetric.symm (h.tangentToWithMetric v)) := by
    convert hmd_expM
    exact h.tangentToWithMetric.symm_apply_apply v
  have hcomp_R := mfderiv_comp_apply (I := 𝓘(ℝ, TangentSpace I h.pStar))
    (I' := 𝓘(ℝ, TangentSpace I p)) (I'' := I)
    (f := h.tangentToWithMetric.symm) (g := riemannianExp I M p)
    (h.tangentToWithMetric v) hmd_expM' hmd_L (h.tangentToWithMetric w)
  have hL_apply : mfderiv 𝓘(ℝ, TangentSpace I h.pStar) 𝓘(ℝ, TangentSpace I p)
      h.tangentToWithMetric.symm (h.tangentToWithMetric v) (h.tangentToWithMetric w) = w := by
    have hlin : mfderiv 𝓘(ℝ, TangentSpace I h.pStar) 𝓘(ℝ, TangentSpace I p)
        h.tangentToWithMetric.symm (h.tangentToWithMetric v) =
        h.tangentToWithMetric.symm.toContinuousLinearMap :=
      (h.tangentToWithMetric.symm.toContinuousLinearMap.hasMFDerivAt).mfderiv
    rw [hlin]
    exact h.tangentToWithMetric.symm_apply_apply w
  have h1' : mfderiv I I (Subtype.val ∘ WithMetric.ofWithMetric)
      (riemannianExp I (WithMetric gStar) h.pStar (h.tangentToWithMetric v))
      (mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I (riemannianExp I (WithMetric gStar) h.pStar)
        (h.tangentToWithMetric v) (h.tangentToWithMetric w)) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w := by
    have h1'' := h1.trans hcomp_R
    rw [hL_apply, LinearIsometryEquiv.symm_apply_apply] at h1''
    exact h1''
  rw [mfderiv_comp_apply _ ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
    ((WithMetric.contMDiff_ofWithMetric (k := ∞) _).mdifferentiableAt (by simp)),
    mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at h1'
  have hcast_eq : ∀ {x y : WithMetric gStar} (hxy : x = y)
      (a : TangentSpace I x) (b : TangentSpace I y),
      mfderiv I I WithMetric.ofWithMetric x a = mfderiv I I WithMetric.ofWithMetric y b →
      cast (congrArg (TangentSpace I) hxy) a = b := by
    rintro x _ rfl a b hab
    simp only [cast_eq]
    have h2 := congrArg (mfderiv I I (WithMetric.toWithMetric gStar) x.ofWithMetric) hab
    rw [WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric,
      WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric] at h2
    exact h2
  symm
  refine hcast_eq (h.riemannianExp_withMetric_eq hv).2.symm _ _ ?_
  rw [WithMetric.mfderiv_toWithMetric_apply]
  let y := riemannianExp I (WithMetric gStar) h.pStar (h.tangentToWithMetric v)
  have heq_y : y = WithMetric.toWithMetric gStar ⟨riemannianExp I M p v, h.mem_opens hv⟩ :=
    (h.riemannianExp_withMetric_eq hv).2
  change _ = mfderiv I I WithMetric.ofWithMetric y
    (mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I (riemannianExp I (WithMetric gStar) h.pStar)
      (h.tangentToWithMetric v) (h.tangentToWithMetric w))
  have h_eq_val : tangentSpaceOpenEquiv (I := I) y.ofWithMetric
      (mfderiv I I WithMetric.ofWithMetric y
        (mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I (riemannianExp I (WithMetric gStar) h.pStar)
          (h.tangentToWithMetric v) (h.tangentToWithMetric w))) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w := h1'
  clear h1 h1'
  have h2 := congrArg (tangentSpaceOpenEquiv (I := I) y.ofWithMetric).symm h_eq_val
  rw [ContinuousLinearEquiv.symm_apply_apply] at h2
  rw [heq_y, WithMetric.ofWithMetric_toWithMetric] at h2
  clear_value y
  subst heq_y
  have hL : mfderiv I I WithMetric.ofWithMetric
      (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v, h.mem_opens hv⟩)
      ((tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)) =
      (tangentSpaceOpenEquiv (I := I) ⟨riemannianExp I M p v, h.mem_opens hv⟩).symm
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) :=
    WithMetric.mfderiv_ofWithMetric_apply _ _
  exact hL.trans h2.symm

/-- **Converse Gauss Lemma (normal domain).** `Metric.ball 0 R` in `T_{pStar} (WithMetric gStar)`
is a normal domain for `WithMetric gStar`. -/
theorem MatchesRadiallyOnBall.isNormalDomain_withMetric {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) :
    IsNormalDomain I (WithMetric gStar) h.pStar (Metric.ball (0 : TangentSpace I h.pStar) R) := by
  let _ : T2Space (WithMetric gStar) := (WithMetric.homeomorph gStar).isEmbedding.t2Space
  have hsub_dom : Metric.ball (0 : TangentSpace I h.pStar) R ⊆
      expDomain I (WithMetric gStar) h.pStar := fun vStar hvStar ↦ by
    have hv : h.tangentToWithMetric.symm vStar ∈ Metric.ball (0 : TangentSpace I p) R := by
      rw [mem_ball_zero_iff, h.tangentToWithMetric.symm.norm_map]; exact mem_ball_zero_iff.mp hvStar
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (h.riemannianExp_withMetric_eq hv).1
  have hinj : InjOn (riemannianExp I (WithMetric gStar) h.pStar)
      (Metric.ball (0 : TangentSpace I h.pStar) R) := by
    intro v₁ hv₁ v₂ hv₂ hveq
    have hw₁ : h.tangentToWithMetric.symm v₁ ∈ Metric.ball (0 : TangentSpace I p) R := by
      rw [mem_ball_zero_iff, h.tangentToWithMetric.symm.norm_map]; exact mem_ball_zero_iff.mp hv₁
    have hw₂ : h.tangentToWithMetric.symm v₂ ∈ Metric.ball (0 : TangentSpace I p) R := by
      rw [mem_ball_zero_iff, h.tangentToWithMetric.symm.norm_map]; exact mem_ball_zero_iff.mp hv₂
    have he₁ := (h.riemannianExp_withMetric_eq hw₁).2
    have he₂ := (h.riemannianExp_withMetric_eq hw₂).2
    simp only [LinearIsometryEquiv.apply_symm_apply] at he₁ he₂
    rw [he₁, he₂] at hveq
    have hm := congrArg (fun x : WithMetric gStar ↦ x.ofWithMetric.1) hveq
    change riemannianExp I M p (h.tangentToWithMetric.symm v₁) =
      riemannianExp I M p (h.tangentToWithMetric.symm v₂) at hm
    exact h.tangentToWithMetric.symm.injective (h.isNormalDomain.injOn hw₁ hw₂ hm)
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self h.pos,
    (convex_ball 0 R).starConvex (Metric.mem_ball_self h.pos), hsub_dom, hinj, ?_⟩
  intro ⟨vStar, hvStar⟩
  have hvM : h.tangentToWithMetric.symm vStar ∈ Metric.ball (0 : TangentSpace I p) R := by
    rw [mem_ball_zero_iff, h.tangentToWithMetric.symm.norm_map]; exact mem_ball_zero_iff.mp hvStar
  have hinj_mfd : Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I
      (riemannianExp I (WithMetric gStar) h.pStar) vStar) := by
    intro w₁ w₂ hw
    let u₁ := h.tangentToWithMetric.symm w₁
    let u₂ := h.tangentToWithMetric.symm w₂
    have hm₁ := mfderiv_riemannianExp_withMetric_eq h hvM u₁
    have hm₂ := mfderiv_riemannianExp_withMetric_eq h hvM u₂
    have hvw : vStar = h.tangentToWithMetric (h.tangentToWithMetric.symm vStar) :=
      (h.tangentToWithMetric.apply_symm_apply vStar).symm
    have hu₁ : h.tangentToWithMetric u₁ = w₁ := h.tangentToWithMetric.apply_symm_apply w₁
    have hu₂ : h.tangentToWithMetric u₂ = w₂ := h.tangentToWithMetric.apply_symm_apply w₂
    rw [hu₁] at hm₁
    rw [hu₂] at hm₂
    rw [hvw, hm₁, hm₂] at hw
    have hw' := congrArg (cast (congrArg (TangentSpace I)
      (h.riemannianExp_withMetric_eq hvM).2)) hw
    simp only [cast_cast, cast_eq] at hw'
    have hinj_to : Function.Injective (mfderiv I I (WithMetric.toWithMetric gStar)
        ⟨riemannianExp I M p (h.tangentToWithMetric.symm vStar), h.mem_opens hvM⟩) := by
      intro a b hab
      have hback := congrArg (mfderiv I I WithMetric.ofWithMetric _) hab
      rwa [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at hback
    have hw'' := (tangentSpaceOpenEquiv (I := I) _).symm.injective (hinj_to hw')
    have hu : u₁ = u₂ := (h.isNormalDomain.injective_mfderiv_riemannianExp hvM) hw''
    exact h.tangentToWithMetric.symm.injective hu
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    ((contMDiffOn_riemannianExp h.pStar).mono hsub_dom) Metric.isOpen_ball hvStar
    BoundarylessManifold.isInteriorPoint (by simp) hinj_mfd
    (TauCeti.finrank_tangentSpace (I := I) h.pStar)

/-- **Converse Gauss Lemma (Riemannian distance).** On `exp_p '' Metric.ball 0 R`, the
Riemannian extended distance from `p` for `WithMetric gStar`, `(U, g|_U)`, and `(M, g)` all
coincide with `ENNReal.ofReal ‖v‖`. -/
theorem MatchesRadiallyOnBall.riemannianEDist_withMetric_eq {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p}
    (hv : v ∈ Metric.ball (0 : TangentSpace I p) R) :
    riemannianEDist I h.pStar
        (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v, h.mem_opens hv⟩) =
        ENNReal.ofReal ‖v‖ ∧
      (let _ := instRiemannianBundleOpen (I := I) U;
        riemannianEDist I (⟨p, h.self_mem_opens⟩ : U)
          ⟨riemannianExp I M p v, h.mem_opens hv⟩ = ENNReal.ofReal ‖v‖) ∧
      riemannianEDist I p (riemannianExp I M p v) = ENNReal.ofReal ‖v‖ := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hdist_M : riemannianEDist I p (riemannianExp I M p v) = ENNReal.ofReal ‖v‖ := by
    let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    have hed := h.isNormalDomain.edist_riemannianExp_eq_of_mem_ball Subset.rfl hv
    rwa [IsRiemannianManifold.out (I := I), ← ofReal_norm] at hed
  have hdist_gStar : riemannianEDist I h.pStar
      (WithMetric.toWithMetric gStar ⟨riemannianExp I M p v, h.mem_opens hv⟩) =
      ENNReal.ofReal ‖v‖ := by
    let _ : T2Space (WithMetric gStar) := (WithMetric.homeomorph gStar).isEmbedding.t2Space
    let _ : LocallyCompactSpace (WithMetric gStar) :=
      Manifold.locallyCompact_of_finiteDimensional I
    let _ : EMetricSpace (WithMetric gStar) :=
      EMetricSpace.ofRiemannianMetric I (WithMetric gStar)
    have hvStar : h.tangentToWithMetric v ∈ Metric.ball (0 : TangentSpace I h.pStar) R := by
      rw [mem_ball_zero_iff, h.tangentToWithMetric.norm_map]; exact mem_ball_zero_iff.mp hv
    have hed := h.isNormalDomain_withMetric.edist_riemannianExp_eq_of_mem_ball Subset.rfl hvStar
    rw [IsRiemannianManifold.out (I := I), (h.riemannianExp_withMetric_eq hv).2,
      ← ofReal_norm, h.tangentToWithMetric.norm_map] at hed
    exact hed
  have hdist_U : let _ := instRiemannianBundleOpen (I := I) U
      riemannianEDist I (⟨p, h.self_mem_opens⟩ : U)
        ⟨riemannianExp I M p v, h.mem_opens hv⟩ = ENNReal.ofReal ‖v‖ := by
    let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) := instRiemannianBundleOpen (I := I) U
    refine le_antisymm ?_ (by
      rw [← hdist_M]
      exact U.riemannianEDist_le_riemannianEDist_subtype ⟨p, h.self_mem_opens⟩
        ⟨riemannianExp I M p v, h.mem_opens hv⟩)
    let γ_U : ℝ → U := fun t ↦ expToOpens h (t • v)
    have hsub : Icc (0 : ℝ) 1 ⊆ {t : ℝ | t • v ∈ Metric.ball (0 : TangentSpace I p) R} :=
      fun t ht ↦ by
        rw [mem_ofPred_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt (mem_ball_zero_iff.mp hv)
    have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ (fun t : ℝ ↦ t • v) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
    have hγ_U : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ_U (Icc 0 1) :=
      ((contMDiffOn_expToOpens h).comp hlin.contMDiffOn hsub).of_le (by simp)
    have h0 : γ_U 0 = ⟨p, h.self_mem_opens⟩ := by
      have h0ball : (0 : ℝ) • v ∈ Metric.ball (0 : TangentSpace I p) R := by
        simpa only [zero_smul] using Metric.mem_ball_self h.pos
      refine (expToOpens_of_mem h h0ball).trans ?_
      exact Subtype.ext (by simp only [zero_smul, riemannianExp_zero])
    have h1 : γ_U 1 = ⟨riemannianExp I M p v, h.mem_opens hv⟩ := by
      have h1ball : (1 : ℝ) • v ∈ Metric.ball (0 : TangentSpace I p) R := by
        simpa only [one_smul] using hv
      refine (expToOpens_of_mem h h1ball).trans ?_
      exact Subtype.ext (by simp)
    have hlen_U : pathELength I γ_U 0 1 = ENNReal.ofReal ‖v‖ := by
      let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
      let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
      have hcongr : pathELength I (Subtype.val ∘ γ_U) 0 1 =
          pathELength I (fun t : ℝ ↦ riemannianExp I M p (t • v)) 0 1 :=
        pathELength_congr fun t ht ↦ congrArg Subtype.val (expToOpens_of_mem h (hsub ht))
      rw [pathELength_subtypeVal_comp, hcongr]
      exact (pathELength_riemannianExp_smul_zero_one h.isNormalDomain hv).trans
        (ofReal_norm _).symm
    exact (riemannianEDist_le_pathELength hγ_U h0 h1 zero_le_one).trans hlen_U.le
  exact ⟨hdist_gStar, hdist_U, hdist_M⟩

/-- Transport of a tangent field along a radial geodesic `t ↦ exp_p (t • v)` (`t ∈ Icc 0 a` with
`a * ‖v‖ < R`) from `M` to `WithMetric gStar`. -/
def MatchesRadiallyOnBall.transportRadialField {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) (v : TangentSpace I p)
    (J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))) (t : ℝ) :
    TangentSpace I (riemannianExp I (WithMetric gStar) h.pStar (t • h.tangentToWithMetric v)) := by
  classical
  exact if ht : t • v ∈ Metric.ball (0 : TangentSpace I p) R then
    cast (congrArg (TangentSpace I) (h.riemannianExp_withMetric_smul_eq ht).symm)
      (mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩
        ((tangentSpaceOpenEquiv (I := I)
          ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩).symm (J t)))
  else 0

private theorem transportRadialField_of_mem {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p} {t : ℝ}
    (ht : t • v ∈ Metric.ball (0 : TangentSpace I p) R)
    (J : ∀ r : ℝ, TangentSpace I (riemannianExp I M p (r • v))) :
    h.transportRadialField v J t =
      cast (congrArg (TangentSpace I) (h.riemannianExp_withMetric_smul_eq ht).symm)
        (mfderiv I I (WithMetric.toWithMetric gStar) ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩
          ((tangentSpaceOpenEquiv (I := I)
            ⟨riemannianExp I M p (t • v), h.mem_opens ht⟩).symm (J t))) := by
  classical
  dsimp [MatchesRadiallyOnBall.transportRadialField]
  exact dite_eq_left ht

/-- **Converse Gauss Lemma (Jacobi fields).** Along any radial geodesic `γ(t) = exp_p (t • v)`
(`t ∈ Icc 0 a` with `0 < a` and `a * ‖v‖ < R`), a vector field `J` along `γ` with `J 0 = 0` is a
`g`-Jacobi field if and only if its transport to `WithMetric gStar` is a `gStar`-Jacobi field. -/
theorem MatchesRadiallyOnBall.isJacobiFieldOn_withMetric_iff {p : M} {U : Opens M}
    {gStar : ContMDiffRiemannianMetric I ∞ E (fun x : U ↦ TangentSpace I x)} {R : ℝ}
    (h : MatchesRadiallyOnBall I p U gStar R) {v : TangentSpace I p}
    {J : ∀ t : ℝ, TangentSpace I (riemannianExp I M p (t • v))} (hJ0 : J 0 = 0) :
    let _ : T2Space (WithMetric gStar) := (WithMetric.homeomorph gStar).isEmbedding.t2Space
    ∀ {a : ℝ}, 0 < a → a * ‖v‖ < R →
      (IsJacobiFieldOn I (fun t : ℝ ↦ riemannianExp I M p (t • v)) J (Icc 0 a) ↔
        IsJacobiFieldOn I
          (fun t : ℝ ↦ riemannianExp I (WithMetric gStar) h.pStar (t • h.tangentToWithMetric v))
          (h.transportRadialField v J) (Icc 0 a)) := by
  intro _ a ha hav
  let s : Set ℝ := Icc 0 a
  let vStar : TangentSpace I h.pStar := h.tangentToWithMetric v
  have hball_s : ∀ t ∈ s, t • v ∈ Metric.ball (0 : TangentSpace I p) R := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt hav
  have hs_sub : s ⊆ geodesicInterval I M p v := fun t ht ↦
    mem_geodesicInterval_iff_smul_mem_expDomain.mpr
      (h.isNormalDomain.subset_expDomain (hball_s t ht))
  have hs_sub_star : s ⊆ geodesicInterval I (WithMetric gStar) h.pStar vStar := fun t ht ↦ by
    rw [mem_geodesicInterval_iff_smul_mem_expDomain]
    have htStar : t • vStar ∈ Metric.ball (0 : TangentSpace I h.pStar) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, h.tangentToWithMetric.norm_map]
      simpa only [norm_smul, Real.norm_of_nonneg ht.1] using mem_ball_zero_iff.mp (hball_s t ht)
    exact h.isNormalDomain_withMetric.subset_expDomain htStar
  have hdiff_match : ∀ (w : TangentSpace I p) {t : ℝ}
      (ht : t • v ∈ Metric.ball (0 : TangentSpace I p) R),
      h.transportRadialField v
          (fun r ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w)) t =
        mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I (riemannianExp I (WithMetric gStar) h.pStar)
          (t • vStar) (t • h.tangentToWithMetric w) := by
    intro w t ht
    rw [transportRadialField_of_mem h ht]
    have hm := mfderiv_riemannianExp_withMetric_eq h ht (t • w)
    simp only [map_smul] at hm
    have hsm : t • h.tangentToWithMetric v = h.tangentToWithMetric (t • v) :=
      (h.tangentToWithMetric.map_smul t v).symm
    have hsmw : t • h.tangentToWithMetric w = h.tangentToWithMetric (t • w) :=
      (h.tangentToWithMetric.map_smul t w).symm
    rw [hsmw] at hm
    apply eq_of_heq
    rw [hsmw]
    have hcast_r : ∀ (x y : WithMetric gStar) (hxy : x = y)
        (a : TangentSpace I x) (b : TangentSpace I y),
        b = cast (congrArg (TangentSpace I) hxy) a → HEq a b := by
      rintro x _ rfl a b rfl; exact HEq.rfl
    have hcongr_v : ∀ (z₁ z₂ : TangentSpace I h.pStar), z₁ = z₂ →
        HEq (mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I
              (riemannianExp I (WithMetric gStar) h.pStar) z₁ (h.tangentToWithMetric (t • w)))
            (mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I
              (riemannianExp I (WithMetric gStar) h.pStar) z₂ (h.tangentToWithMetric (t • w))) := by
      rintro _ _ rfl; exact HEq.rfl
    exact ((cast_heq _ _).trans
      (hcast_r _ _ (h.riemannianExp_withMetric_eq ht).2.symm _ _ hm)).trans
      (hcongr_v _ _ hsm.symm)
  constructor
  · intro hJ
    let w : TangentSpace I p :=
      alongCurveWithin (leviCivitaConnection I M) (fun t ↦ riemannianExp I M p (t • v)) J s 0
    have hJ_formula : ∀ t ∈ s,
        J t = mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w) :=
      fun t ht ↦ hJ.eq_mfderiv_riemannianExp isPreconnected_Icc hs_sub ⟨le_rfl, ha.le⟩ hJ0 rfl ht
    have hK := (isJacobiFieldOn_mfderiv_riemannianExp (I := I) (M := WithMetric gStar)
      h.pStar vStar (h.tangentToWithMetric w)).mono (uniqueDiffOn_Icc ha) hs_sub_star
    refine hK.congr fun t ht ↦ ?_
    have hJt := hJ_formula t ht
    rw [← hdiff_match w (hball_s t ht), transportRadialField_of_mem h (hball_s t ht),
      transportRadialField_of_mem h (hball_s t ht), hJt]
  · intro hJstar
    have h0s : (0 : ℝ) ∈ s := ⟨le_rfl, ha.le⟩
    have hJstar0 : h.transportRadialField v J 0 = 0 := by
      rw [transportRadialField_of_mem h (hball_s 0 h0s)]
      have hcast0 : ∀ {x z : WithMetric gStar} (hxz : x = z) (a : TangentSpace I x),
          a = 0 → cast (congrArg (TangentSpace I) hxz) a = 0 := by
        rintro _ _ rfl a ha0; simp [ha0]
      exact hcast0 (h.riemannianExp_withMetric_smul_eq (hball_s 0 h0s)).symm _
        (by simp [hJ0])
    let wStar : TangentSpace I h.pStar :=
      alongCurveWithin (leviCivitaConnection I (WithMetric gStar))
        (fun t ↦ riemannianExp I (WithMetric gStar) h.pStar (t • vStar))
        (h.transportRadialField v J) s 0
    have hJstar_formula : ∀ t ∈ s,
        h.transportRadialField v J t =
          mfderiv 𝓘(ℝ, TangentSpace I h.pStar) I (riemannianExp I (WithMetric gStar) h.pStar)
            (t • vStar) (t • wStar) :=
      fun t ht ↦ hJstar.eq_mfderiv_riemannianExp isPreconnected_Icc hs_sub_star h0s
        hJstar0 rfl ht
    let w : TangentSpace I p := h.tangentToWithMetric.symm wStar
    have hw : h.tangentToWithMetric w = wStar := h.tangentToWithMetric.apply_symm_apply wStar
    have hJ_formula : ∀ t ∈ s,
        J t = mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w) := by
      intro t ht
      have h1 := hJstar_formula t ht
      rw [← hw, ← hdiff_match w (hball_s t ht)] at h1
      rw [transportRadialField_of_mem h (hball_s t ht),
        transportRadialField_of_mem h (hball_s t ht)] at h1
      have h2 := congrArg (cast (congrArg (TangentSpace I)
        (h.riemannianExp_withMetric_smul_eq (hball_s t ht)))) h1
      simp only [cast_cast, cast_eq] at h2
      have h3 := congrArg (mfderiv I I WithMetric.ofWithMetric
        (WithMetric.toWithMetric gStar
          ⟨riemannianExp I M p (t • v), h.mem_opens (hball_s t ht)⟩)) h2
      rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at h3
      exact (tangentSpaceOpenEquiv (I := I)
        ⟨riemannianExp I M p (t • v), h.mem_opens (hball_s t ht)⟩).symm.injective h3
    exact ((isJacobiFieldOn_mfderiv_riemannianExp (I := I) (M := M) p v w).mono
      (uniqueDiffOn_Icc ha) hs_sub).congr hJ_formula

end ConverseGaussLemma

end RiemannianGeometry

end
