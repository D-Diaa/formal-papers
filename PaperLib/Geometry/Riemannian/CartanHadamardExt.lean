/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.ComparisonFunction
import PaperLib.Geometry.Riemannian.HessianComparison
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Nonsingular
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Homotopy.Covering

/-!
# The Cartan–Hadamard Theorem and Global Squared-Distance Geometry

This module proves that every local Riemannian isometry from a geodesically complete Riemannian
manifold is a Riemannian covering map, deduces that the exponential map of a complete Riemannian
manifold of nonpositive sectional curvature is a covering map, and establishes the
**Cartan–Hadamard theorem** together with global smoothness, eikonal gradient, and Hessian
comparison estimates for the squared distance function on Hadamard manifolds.

## Main declarations
* `RiemannianGeometry.mfderiv_mem_expDomain_of_isLocalRiemannianIsometry`,
  `RiemannianGeometry.riemannianExp_mfderiv_of_isLocalRiemannianIsometry`:
  naturality of the Riemannian exponential map under a local Riemannian isometry at a
  geodesically complete basepoint.
* `RiemannianGeometry.isCoveringMap_of_isLocalRiemannianIsometry`:
  a local Riemannian isometry from a geodesically complete boundaryless smooth Hausdorff
  Riemannian manifold is a covering map.
* `RiemannianGeometry.isCoveringMap_riemannianExp_of_sectionalCurvature_nonpos`:
  on a complete Riemannian manifold of nonpositive sectional curvature, the exponential map at
  every basepoint is a covering map.
* `RiemannianGeometry.bijective_riemannianExp_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.isNormalDomain_univ_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.isNormalDomain_ball_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.cartanHadamardDiffeomorph`:
  the **Cartan–Hadamard theorem** on complete simply connected nonpositively curved Riemannian
  manifolds.
* `RiemannianGeometry.dist_eq_norm_cartanHadamardDiffeomorph_symm`,
  `RiemannianGeometry.contMDiff_dist_sq_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.norm_mgradient_dist_sq_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.hessian_dist_sq_self_of_sectionalCurvature_nonpos`,
  `RiemannianGeometry.hessian_dist_sq_ge_two_mul_norm_sq`:
  global smoothness, exact gradient norm `2 * dist p x`, center Hessian `2 * ‖v‖ ^ 2`, and global
  Hessian lower bound `2 * ‖v‖ ^ 2 ≤ Hess (dist p · ^ 2) x v v` on Hadamard manifolds.
* `RiemannianGeometry.sectionalCurvature_nonpos_euclideanSpace`,
  `RiemannianGeometry.cartanHadamardDiffeomorph_euclideanSpace_apply`,
  `RiemannianGeometry.hessian_dist_sq_euclideanSpace_eq`:
  concrete flat-space witness on `EuclideanSpace ℝ (Fin 2)` attaining equality in the global
  squared-distance Hessian bound.

## References
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Theorem 12.6 and Theorem 12.8.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser (1992), Chapter 7, Lemma 3.3 and
  Theorem 3.1.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace RiemannianGeometry

/-- Helper: transporting a fiber element along a basepoint equality preserves its `TotalSpace.mk'`.
-/
private theorem totalSpace_mk_eq_of_eq {E' : Type*} {M' : Type*} {V : M' → Type*}
    {p q : M'} (hpq : p = q) (v : V p) :
    TotalSpace.mk' E' p v = TotalSpace.mk' E' q (hpq ▸ v) := by
  subst hpq
  rfl

/-! ### 1. Local Riemannian isometries from geodesically complete manifolds -/

section LocalIsometryCovering

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

omit [T2Space M] [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- Helper: geodesic completeness at `x` means every maximal geodesic interval from `x` is `univ`.
-/
private theorem geodesicInterval_eq_univ_of_isGeodesicallyCompleteAt {x : M}
    (hx : IsGeodesicallyCompleteAt I M x) (v : TangentSpace I x) :
    geodesicInterval I M x v = univ := by
  rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.mpr hx, preimage_univ]

omit [I.Boundaryless] [T2Space M] [J.Boundaryless] [T2Space N] in
/-- Helper: a local Riemannian isometry carries a geodesic with initial data `(p, v)` to a
geodesic with initial data `(f p, df_p v)`. -/
private theorem isGeodesicCurveOnFrom_comp_of_isLocalRiemannianIsometry {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {γ : ℝ → M} {s : Set ℝ} {p : M}
    {v : TangentSpace I p} (hγ : IsGeodesicCurveOnFrom I γ s p v) :
    IsGeodesicCurveOnFrom J (f ∘ γ) s (f p) (mfderiv I J f p v) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ⟨hf.isGeodesicCurveOn_comp hγ.isGeodesicCurveOn, hγ.zero_mem, ?_⟩
  have hinitial := congrArg (tangentMap I J f) hγ.initial_eq
  calc TotalSpace.mk' F ((f ∘ γ) 0) (curveVelocityWithin J (f ∘ γ) s 0)
      = curveVelocityLiftWithin J (f ∘ γ) s 0 :=
        (curveVelocityLiftWithin_apply (I := J) (f ∘ γ) s 0).symm
    _ = tangentMap I J f (curveVelocityLiftWithin I γ s 0) :=
        (tangentMap_curveVelocityLiftWithin (hf.mdifferentiableAt (γ 0))
          (hγ.isGeodesicCurveOn.mdifferentiableOn 0 hγ.zero_mem)
          (hγ.isGeodesicCurveOn.uniqueDiffOn 0 hγ.zero_mem).uniqueMDiffWithinAt).symm
    _ = tangentMap I J f (TotalSpace.mk' E p v) := by
        simpa only [curveVelocityLiftWithin_apply] using hinitial
    _ = TotalSpace.mk' F (f p) (mfderiv I J f p v) :=
        TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)

/-- Helper: a local Riemannian isometry preserves maximal geodesic intervals by inclusion and
intertwines maximal geodesics on the source maximal interval. -/
private theorem mem_geodesicInterval_and_maximalGeodesic_of_isLocalRiemannianIsometry {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {x : M} {v : TangentSpace I x} {t : ℝ}
    (ht : t ∈ geodesicInterval I M x v) :
    t ∈ geodesicInterval J N (f x) (mfderiv I J f x v) ∧
      f (maximalGeodesic I M x v t) = maximalGeodesic J N (f x) (mfderiv I J f x v) t := by
  obtain ⟨γ, a, b, hγ, htab⟩ := (mem_geodesicInterval_iff (I := I) (M := M)).1 ht
  have hfγ := isGeodesicCurveOnFrom_comp_of_isLocalRiemannianIsometry hf hγ
  refine ⟨hfγ.subset_geodesicInterval htab, ?_⟩
  rw [hγ.eqOn_maximalGeodesic htab, hfγ.eqOn_maximalGeodesic htab, Function.comp_apply]

/-- If `f : M → N` is a local Riemannian isometry and `M` is geodesically complete at `x`, then
every image vector `df_x v` lies in the domain of `exp_{f x}`. -/
theorem mfderiv_mem_expDomain_of_isLocalRiemannianIsometry {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {x : M} (hx : IsGeodesicallyCompleteAt I M x)
    (v : TangentSpace I x) :
    mfderiv I J f x v ∈ expDomain J N (f x) := by
  have h1 : (1 : ℝ) ∈ geodesicInterval I M x v := by
    rw [geodesicInterval_eq_univ_of_isGeodesicallyCompleteAt hx v]; exact mem_univ 1
  exact mem_expDomain_iff.mpr
    (mem_geodesicInterval_and_maximalGeodesic_of_isLocalRiemannianIsometry hf h1).1

/-- **Naturality of the exponential map under local Riemannian isometries.** If `f : M → N` is a
local Riemannian isometry and `M` is geodesically complete at `x`, then
`f (exp_x v) = exp_{f x} (df_x v)` for every `v ∈ T_x M`. -/
theorem riemannianExp_mfderiv_of_isLocalRiemannianIsometry {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {x : M} (hx : IsGeodesicallyCompleteAt I M x)
    (v : TangentSpace I x) :
    f (riemannianExp I M x v) = riemannianExp J N (f x) (mfderiv I J f x v) := by
  have h1 : (1 : ℝ) ∈ geodesicInterval I M x v := by
    rw [geodesicInterval_eq_univ_of_isGeodesicallyCompleteAt hx v]; exact mem_univ 1
  rw [riemannianExp_def, riemannianExp_def]
  exact (mem_geodesicInterval_and_maximalGeodesic_of_isLocalRiemannianIsometry hf h1).2

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- Helper: a local Riemannian isometry between boundaryless smooth manifolds is a smooth local
diffeomorphism everywhere. -/
private theorem isLocalDiffeomorph_of_isLocalRiemannianIsometry {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) :
    IsLocalDiffeomorph I J ∞ f :=
  isLocalDiffeomorph_of_mfderiv_eq hf.contMDiff (by simp) fun x ↦ by
    obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
    exact ⟨e, he⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space N] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- Helper: norm preservation for the differential of a local Riemannian isometry. -/
private theorem norm_mfderiv_of_isLocalRiemannianIsometry {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I J f x v‖ = ‖v‖ := by
  have h := hf.inner_mfderiv x v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (mfderiv I J f x v), norm_nonneg v]

/-- Helper: local sheet properties for `sheet = exp_x '' ball 0 r` over a normal neighborhood
`U = exp_{f x} '' ball 0 r`. -/
private theorem localSheet_properties {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {x : M} (hx : IsGeodesicallyCompleteAt I M x) {r : ℝ}
    (hU : IsNormalDomain J N (f x) (Metric.ball 0 r)) :
    let U : Set N := riemannianExp J N (f x) '' Metric.ball 0 r
    let S : Set M := riemannianExp I M x '' Metric.ball 0 r
    IsOpen S ∧ S.InjOn f ∧ S.SurjOn f U ∧
      ∀ {W : Set N}, W ⊆ U → (IsOpen W ↔ IsOpen (f ⁻¹' W ∩ S)) := by
  intro U S
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let s : N → M := fun y ↦
    riemannianExp I M x (e.symm (riemannianLog J N (f x) (Metric.ball 0 r) y))
  have hexp_dom : expDomain I M x = univ := expDomain_eq_univ_iff.mpr hx
  have hexp_smooth : ContMDiff 𝓘(ℝ, TangentSpace I x) I ∞ (riemannianExp I M x) := by
    rw [← contMDiffOn_univ, ← hexp_dom]
    exact contMDiffOn_riemannianExp x
  have hs_smooth : ContMDiffOn J I ∞ s U := by
    have he_smooth : ContMDiff 𝓘(ℝ, TangentSpace J (f x)) 𝓘(ℝ, TangentSpace I x) ∞ e.symm :=
      e.symm.toContinuousLinearMap.contMDiff
    exact hexp_smooth.comp_contMDiffOn (he_smooth.comp_contMDiffOn hU.contMDiffOn_riemannianLog)
  have hright : ∀ y ∈ U, f (s y) = y := fun y hy ↦ by
    dsimp only [s]
    rw [riemannianExp_mfderiv_of_isLocalRiemannianIsometry hf hx, ← he, e.apply_symm_apply,
      riemannianExp_riemannianLog hy]
  have hleft : ∀ z ∈ S, s (f z) = z := by
    rintro _ ⟨v, hv, rfl⟩
    dsimp only [s]
    have hev : e v ∈ Metric.ball (0 : TangentSpace J (f x)) r := by
      simpa only [mem_ball_zero_iff, e.norm_map] using hv
    rw [riemannianExp_mfderiv_of_isLocalRiemannianIsometry hf hx, ← he,
      hU.riemannianLog_riemannianExp hev, e.symm_apply_apply]
  have hs_img : s '' U = S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.symm (riemannianLog J N (f x) (Metric.ball 0 r) y), ?_, rfl⟩
      simpa only [mem_ball_zero_iff, e.symm.norm_map] using riemannianLog_mem hy
    · rintro ⟨v, hv, rfl⟩
      have hev : e v ∈ Metric.ball (0 : TangentSpace J (f x)) r := by
        simpa only [mem_ball_zero_iff, e.norm_map] using hv
      refine ⟨riemannianExp J N (f x) (e v), mem_image_of_mem _ hev, ?_⟩
      dsimp only [s]
      rw [hU.riemannianLog_riemannianExp hev, e.symm_apply_apply]
  have hf_loc : IsLocalDiffeomorph I J ∞ f :=
    isLocalDiffeomorph_of_isLocalRiemannianIsometry hf
  have hs_loc : IsLocalDiffeomorphOn J I ∞ s U := by
    intro ⟨y, hy⟩
    let Φid : PartialDiffeomorph J J N N ∞ :=
      (Diffeomorph.refl J N ∞).toPartialDiffeomorph.restrOpen U hU.isOpen_image
    have hcomp : IsLocalDiffeomorphAt J J ∞ (f ∘ s) y := by
      refine isLocalDiffeomorphAt_of_eqOn (f := f ∘ s) (Φ := Φid) (by simp [Φid, hy]) fun z hz ↦ ?_
      have hzU : z ∈ U := by simpa [Φid] using hz
      simp only [Φid, Function.comp_apply, PartialDiffeomorph.restrOpen_toPartialEquiv,
        Diffeomorph.toPartialDiffeomorph_toPartialEquiv, Diffeomorph.refl_toEquiv,
        PartialEquiv.restr_coe, Equiv.toPartialEquiv_apply, Equiv.refl_apply]
      exact hright z hzU
    exact hcomp.of_comp_left (hf_loc (s y))
      (hs_smooth.continuousOn.continuousAt (hU.isOpen_image.mem_nhds hy))
  have hS_open : IsOpen S := by
    rw [← hs_img]
    exact hs_loc.isLocalHomeomorphOn.isOpen_image hU.isOpen_image
  have hS_inj : S.InjOn f := fun z₁ hz₁ z₂ hz₂ hfz ↦ by
    rw [← hleft z₁ hz₁, ← hleft z₂ hz₂, hfz]
  have hS_surj : S.SurjOn f U := fun y hy ↦ by
    refine ⟨s y, hs_img ▸ mem_image_of_mem s hy, hright y hy⟩
  refine ⟨hS_open, hS_inj, hS_surj, fun {W} hWU ↦ ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩⟩
  · exact (hW.preimage hf.contMDiff.continuous).inter hS_open
  · convert hs_smooth.continuousOn.isOpen_inter_preimage hU.isOpen_image hW using 1
    ext y
    constructor
    · intro hy
      refine ⟨hWU hy, ?_, hs_img ▸ mem_image_of_mem s (hWU hy)⟩
      rwa [mem_preimage, hright y (hWU hy)]
    · rintro ⟨hyU, hyW, -⟩
      rwa [mem_preimage, hright y hyU] at hyW

/-- Helper: reversing an all-time geodesic from `x` to `y = exp_x v` yields a geodesic from `y` to
`x`, and if two such sheets over the same basepoint `q` intersect, their basepoints coincide. -/
private theorem eq_of_mem_inter_localSheet {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) {q : N} {r : ℝ}
    (hU : IsNormalDomain J N q (Metric.ball 0 r)) {x₁ x₂ y : M}
    (hx₁ : f x₁ = q) (hx₂ : f x₂ = q)
    (hy₁ : y ∈ riemannianExp I M x₁ '' Metric.ball 0 r)
    (hy₂ : y ∈ riemannianExp I M x₂ '' Metric.ball 0 r) :
    x₁ = x₂ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨v₁, hv₁, rfl⟩ := hy₁
  obtain ⟨v₂, hv₂, hvy⟩ := hy₂
  let γ₁ : ℝ → M := maximalGeodesic I M x₁ v₁
  let γ₂ : ℝ → M := maximalGeodesic I M x₂ v₂
  have hγ₁_from : IsGeodesicCurveOnFrom I γ₁ univ x₁ v₁ := by
    have hdom := geodesicInterval_eq_univ_of_isGeodesicallyCompleteAt (hcomp x₁) v₁
    simpa only [hdom] using isGeodesicCurveOnFrom_maximalGeodesic (I := I) x₁ v₁
  have hγ₂_from : IsGeodesicCurveOnFrom I γ₂ univ x₂ v₂ := by
    have hdom := geodesicInterval_eq_univ_of_isGeodesicallyCompleteAt (hcomp x₂) v₂
    simpa only [hdom] using isGeodesicCurveOnFrom_maximalGeodesic (I := I) x₂ v₂
  let δ₁ : ℝ → M := γ₁ ∘ fun t : ℝ ↦ (-1) * t + 1
  let δ₂ : ℝ → M := γ₂ ∘ fun t : ℝ ↦ (-1) * t + 1
  have hδ₁ : IsGeodesicCurveOn I δ₁ univ :=
    hγ₁_from.isGeodesicCurveOn.comp_affine (-1) 1 uniqueDiffOn_univ (mapsTo_univ _ _)
  have hδ₂ : IsGeodesicCurveOn I δ₂ univ :=
    hγ₂_from.isGeodesicCurveOn.comp_affine (-1) 1 uniqueDiffOn_univ (mapsTo_univ _ _)
  have hδ₁_0 : δ₁ 0 = riemannianExp I M x₁ v₁ := by
    simp [δ₁, γ₁, riemannianExp_def]
  have hδ₂_0 : δ₂ 0 = riemannianExp I M x₁ v₁ := by
    simpa only [δ₂, γ₂, Function.comp_apply, mul_zero, zero_add, ← riemannianExp_def] using hvy
  have hδ₁_1 : δ₁ 1 = x₁ := by simp [δ₁, γ₁]
  have hδ₂_1 : δ₂ 1 = x₂ := by simp [δ₂, γ₂]
  -- Show that `f ∘ δ₁` and `f ∘ δ₂` agree everywhere on `ℝ`.
  have hf_eq : f ∘ δ₁ = f ∘ δ₂ := by
    have htransport : ∀ (z₁ z₂ : M) (hz₁ : f z₁ = q) (hz₂ : f z₂ = q)
        (w₁ : TangentSpace I z₁) (w₂ : TangentSpace I z₂),
        w₁ ∈ Metric.ball 0 r → w₂ ∈ Metric.ball 0 r →
        riemannianExp I M z₂ w₂ = riemannianExp I M z₁ w₁ →
        ∀ t : ℝ, f (maximalGeodesic I M z₁ w₁ t) = f (maximalGeodesic I M z₂ w₂ t) := by
      intro z₁ z₂ hz₁ hz₂ w₁ w₂ hw₁ hw₂ hzw t
      have hw₁_n : ‖mfderiv I J f z₁ w₁‖ < r := by
        rw [norm_mfderiv_of_isLocalRiemannianIsometry hf]; exact mem_ball_zero_iff.mp hw₁
      have hw₂_n : ‖mfderiv I J f z₂ w₂‖ < r := by
        rw [norm_mfderiv_of_isLocalRiemannianIsometry hf]; exact mem_ball_zero_iff.mp hw₂
      have hf1 : ∀ s : ℝ, f (maximalGeodesic I M z₁ w₁ s) =
          maximalGeodesic J N (f z₁) (mfderiv I J f z₁ w₁) s := fun s ↦
        (mem_geodesicInterval_and_maximalGeodesic_of_isLocalRiemannianIsometry hf
          (by
            rw [geodesicInterval_eq_univ_of_isGeodesicallyCompleteAt (hcomp z₁) w₁]
            exact mem_univ s)).2
      have hf2 : ∀ s : ℝ, f (maximalGeodesic I M z₂ w₂ s) =
          maximalGeodesic J N (f z₂) (mfderiv I J f z₂ w₂) s := fun s ↦
        (mem_geodesicInterval_and_maximalGeodesic_of_isLocalRiemannianIsometry hf
          (by
            rw [geodesicInterval_eq_univ_of_isGeodesicallyCompleteAt (hcomp z₂) w₂]
            exact mem_univ s)).2
      have hsame : ∀ (q₁ q₂ : N) (hq₁ : q₁ = q) (hq₂ : q₂ = q)
          (u₁ : TangentSpace J q₁) (u₂ : TangentSpace J q₂),
          ‖u₁‖ < r → ‖u₂‖ < r →
          riemannianExp J N q₂ u₂ = riemannianExp J N q₁ u₁ →
          maximalGeodesic J N q₁ u₁ t = maximalGeodesic J N q₂ u₂ t := by
        intro q₁ q₂ hq₁ hq₂ u₁ u₂ hu₁ hu₂ heq
        subst hq₁; subst hq₂
        have hu_eq : u₂ = u₁ := hU.injOn (mem_ball_zero_iff.mpr hu₂)
          (mem_ball_zero_iff.mpr hu₁) heq
        rw [hu_eq]
      rw [hf1 t, hf2 t]
      refine hsame (f z₁) (f z₂) hz₁ hz₂ (mfderiv I J f z₁ w₁) (mfderiv I J f z₂ w₂)
        hw₁_n hw₂_n ?_
      rw [← riemannianExp_mfderiv_of_isLocalRiemannianIsometry hf (hcomp z₂),
        ← riemannianExp_mfderiv_of_isLocalRiemannianIsometry hf (hcomp z₁), hzw]
    funext t
    exact htransport x₁ x₂ hx₁ hx₂ v₁ v₂ hv₁ hv₂ hvy ((-1) * t + 1)
  -- Since `f ∘ δ₁ = f ∘ δ₂` and `df` is injective, `δ₁` and `δ₂` have equal initial velocity lift.
  have hlift_eq : curveVelocityLiftWithin I δ₁ univ 0 = curveVelocityLiftWithin I δ₂ univ 0 := by
    have htan₁ := tangentMap_curveVelocityLiftWithin (hf.mdifferentiableAt (δ₁ 0))
      (hδ₁.mdifferentiableOn 0 (mem_univ 0)) (uniqueDiffOn_univ 0 (mem_univ 0)).uniqueMDiffWithinAt
    have htan₂ := tangentMap_curveVelocityLiftWithin (hf.mdifferentiableAt (δ₂ 0))
      (hδ₂.mdifferentiableOn 0 (mem_univ 0)) (uniqueDiffOn_univ 0 (mem_univ 0)).uniqueMDiffWithinAt
    have htan_eq : tangentMap I J f (curveVelocityLiftWithin I δ₁ univ 0) =
        tangentMap I J f (curveVelocityLiftWithin I δ₂ univ 0) := by
      rw [htan₁, htan₂, hf_eq]
    have hvel_eq : ∀ (p₁ p₂ : M) (hp : p₁ = p₂) (u₁ : TangentSpace I p₁) (u₂ : TangentSpace I p₂),
        tangentMap I J f (TotalSpace.mk' E p₁ u₁) = tangentMap I J f (TotalSpace.mk' E p₂ u₂) →
        TotalSpace.mk' E p₁ u₁ = TotalSpace.mk' E p₂ u₂ := by
      intro p₁ p₂ hp u₁ u₂ h
      subst hp
      have hmk₁ : tangentMap I J f (TotalSpace.mk' E p₁ u₁) =
          TotalSpace.mk' F (f p₁) (mfderiv I J f p₁ u₁) :=
        TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
      have hmk₂ : tangentMap I J f (TotalSpace.mk' E p₁ u₂) =
          TotalSpace.mk' F (f p₁) (mfderiv I J f p₁ u₂) :=
        TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
      rw [hmk₁, hmk₂] at h
      exact congrArg (TotalSpace.mk' E p₁) (hf.mfderiv_injective p₁ (TotalSpace.mk_inj.mp h))
    simpa only [curveVelocityLiftWithin_apply] using
      hvel_eq (δ₁ 0) (δ₂ 0) (hδ₁_0.trans hδ₂_0.symm)
        (curveVelocityWithin I δ₁ univ 0) (curveVelocityWithin I δ₂ univ 0)
        (by simpa only [curveVelocityLiftWithin_apply] using htan_eq)
  have hδ_eq := hδ₁.eqOn_of_curveVelocityLiftWithin_eq hδ₂ isPreconnected_univ (mem_univ 0) hlift_eq
  calc x₁ = δ₁ 1 := hδ₁_1.symm
    _ = δ₂ 1 := hδ_eq (mem_univ 1)
    _ = x₂ := hδ₂_1

/-- Helper: every point `y` over the normal neighborhood `U = exp_q '' ball 0 r` lies on the
local sheet of some point `x ∈ f ⁻¹' {q}`. -/
private theorem exists_mem_localSheet_of_mem_normalBall {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    {q : N} {r : ℝ} (hU : IsNormalDomain J N q (Metric.ball 0 r)) {y : M}
    (hy : f y ∈ riemannianExp J N q '' Metric.ball 0 r) :
    ∃ x : M, f x = q ∧ y ∈ riemannianExp I M x '' Metric.ball 0 r := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J 3 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨u, hu, hfu⟩ := hy
  let dom : Set ℝ := geodesicInterval J N q u
  let s : Set ℝ := (fun t : ℝ ↦ (-1) * t + 1) ⁻¹' dom
  have hdom_open : IsOpen dom := isOpen_geodesicInterval
  have hs_open : IsOpen s := hdom_open.preimage (by fun_prop)
  have h0s : (0 : ℝ) ∈ s := by
    simpa only [s, mem_preimage, mul_zero, zero_add] using
      mem_expDomain_iff.mp (hU.subset_expDomain hu)
  have h1s : (1 : ℝ) ∈ s := by
    simpa only [s, mem_preimage, mul_one, neg_add_cancel] using
      (zero_mem_geodesicInterval (I := J) (M := N) (p := q) (v := u))
  have hs_preconn : IsPreconnected s := by
    have heq : s = (fun t : ℝ ↦ (-1) * t + 1) '' dom := by
      ext t
      constructor
      · intro ht
        exact ⟨(-1) * t + 1, ht, by ring⟩
      · rintro ⟨a, ha, rfl⟩
        simpa only [s, mem_preimage, show (-1 : ℝ) * ((-1) * a + 1) + 1 = a by ring] using ha
    rw [heq]
    exact isPreconnected_geodesicInterval.image _
      (by fun_prop : Continuous fun t : ℝ ↦ (-1) * t + 1).continuousOn
  let η : ℝ → N := maximalGeodesic J N q u ∘ fun t : ℝ ↦ (-1) * t + 1
  have hη : IsGeodesicCurveOn J η s :=
    (isGeodesicCurveOnFrom_maximalGeodesic q u).isGeodesicCurveOn.comp_affine (-1) 1
      hs_open.uniqueDiffOn fun _ ht ↦ ht
  have hη0 : η 0 = f y := by
    simpa only [η, Function.comp_apply, mul_zero, zero_add, ← riemannianExp_def] using hfu
  have hη1 : η 1 = q := by
    simp [η]
  -- Lift the initial velocity of `η` at `0` from `T_{f y} N` to `T_y M`.
  let wN : TangentSpace J (f y) := hη0 ▸ curveVelocity J η 0
  obtain ⟨wM, hwM⟩ := hf.mfderiv_surjective y wN
  let γ : ℝ → M := maximalGeodesic I M y wM
  have hγ_from : IsGeodesicCurveOnFrom I γ univ y wM := by
    have hdom_y := geodesicInterval_eq_univ_of_isGeodesicallyCompleteAt (hcomp y) wM
    simpa only [hdom_y] using isGeodesicCurveOnFrom_maximalGeodesic (I := I) y wM
  have hfγ_from : IsGeodesicCurveOnFrom J (f ∘ γ) univ (f y) (mfderiv I J f y wM) :=
    isGeodesicCurveOnFrom_comp_of_isLocalRiemannianIsometry hf hγ_from
  have hfγ_s : IsGeodesicCurveOn J (f ∘ γ) s :=
    hfγ_from.isGeodesicCurveOn.mono hs_open.uniqueDiffOn (subset_univ _)
  -- Compare `f ∘ γ` and `η` on `s` via their initial velocity lifts at `0`.
  have hlift_eq : curveVelocityLiftWithin J (f ∘ γ) s 0 = curveVelocityLiftWithin J η s 0 := by
    have h1 := (hfγ_from.mono hs_open.uniqueDiffOn (subset_univ _) h0s).initial_eq
    have h2 : curveVelocityLiftWithin J η s 0 = TotalSpace.mk' F (f y) wN := by
      rw [curveVelocityLiftWithin_apply, curveVelocityWithin_of_mem_nhds (hs_open.mem_nhds h0s)]
      exact totalSpace_mk_eq_of_eq hη0 (curveVelocity J η 0)
    rw [curveVelocityLiftWithin_apply, h1, hwM, h2]
  have hfg_eq : EqOn (f ∘ γ) η s :=
    hfγ_s.eqOn_of_curveVelocityLiftWithin_eq hη hs_preconn h0s hlift_eq
  -- Set `x := γ 1`; then `f x = q` and reversing `γ` gives a radial geodesic from `x` to `y`.
  let x : M := γ 1
  have hfx : f x = q := (hfg_eq h1s).trans hη1
  let γrev : ℝ → M := γ ∘ fun t : ℝ ↦ (-1) * t + 1
  have hγrev : IsGeodesicCurveOn I γrev univ :=
    hγ_from.isGeodesicCurveOn.comp_affine (-1) 1 uniqueDiffOn_univ (mapsTo_univ _ _)
  have hγrev0 : γrev 0 = x := by simp [γrev, x]
  have hγrev1 : γrev 1 = y := by simp [γrev, γ]
  let vM : TangentSpace I x := hγrev0 ▸ curveVelocity I γrev 0
  have hγrev_from : IsGeodesicCurveOnFrom I γrev univ x vM := by
    refine ⟨hγrev, mem_univ 0, ?_⟩
    rw [curveVelocityWithin_univ]
    exact totalSpace_mk_eq_of_eq hγrev0 (curveVelocity I γrev 0)
  have hexp_vM : riemannianExp I M x vM = y := by
    rw [riemannianExp_def, hγrev_from.eq_maximalGeodesic_of_univ 1, hγrev1]
  -- Compute `df_x vM = u` (up to `f x = q`) by comparing `f ∘ γrev` with `maximalGeodesic J N q u`.
  have hrev_ev : f ∘ γrev =ᶠ[𝓝 (0 : ℝ)] maximalGeodesic J N q u := by
    filter_upwards [hdom_open.mem_nhds (zero_mem_geodesicInterval (I := J) (M := N) (p := q)
      (v := u))] with t ht
    have ht_s : (-1) * t + 1 ∈ s := by
      simpa only [s, mem_preimage, show (-1 : ℝ) * ((-1) * t + 1) + 1 = t by ring] using ht
    calc (f ∘ γrev) t = (f ∘ γ) ((-1) * t + 1) := rfl
      _ = η ((-1) * t + 1) := hfg_eq ht_s
      _ = maximalGeodesic J N q u t := by
        simp only [η, Function.comp_apply, show (-1 : ℝ) * ((-1) * t + 1) + 1 = t by ring]
  have hnorm_vM : ‖vM‖ = ‖u‖ := by
    have htan₁ := (isGeodesicCurveOnFrom_comp_of_isLocalRiemannianIsometry hf hγrev_from).initial_eq
    have htan₂ := (isGeodesicCurveOnFrom_maximalGeodesic (I := J) q u).initial_eq
    rw [curveVelocityWithin_univ] at htan₁
    rw [curveVelocityWithin_of_mem_nhds (hdom_open.mem_nhds
      (zero_mem_geodesicInterval (I := J) (M := N) (p := q) (v := u)))] at htan₂
    have hrev_within : f ∘ γrev =ᶠ[𝓝[univ] (0 : ℝ)] maximalGeodesic J N q u := by
      rwa [nhdsWithin_univ]
    have hvel_ev : TotalSpace.mk' F (f x) (mfderiv I J f x vM) = TotalSpace.mk' F q u := by
      rw [← htan₁, ← htan₂]
      simpa only [curveVelocityLiftWithin_apply, curveVelocityWithin_univ] using
        hrev_within.curveVelocityLiftWithin_eq hrev_ev.self_of_nhds
    have hnorm_eq : ∀ (q₁ q₂ : N) (u₁ : TangentSpace J q₁) (u₂ : TangentSpace J q₂),
        TotalSpace.mk' F q₁ u₁ = TotalSpace.mk' F q₂ u₂ → ‖u₁‖ = ‖u₂‖ := by
      intro q₁ q₂ u₁ u₂ h
      have hq : q₁ = q₂ := congrArg TotalSpace.proj h
      subst hq
      rw [TotalSpace.mk_inj.mp h]
    rw [← norm_mfderiv_of_isLocalRiemannianIsometry hf x vM]
    exact hnorm_eq (f x) q (mfderiv I J f x vM) u hvel_ev
  refine ⟨x, hfx, vM, ?_, hexp_vM⟩
  rw [mem_ball_zero_iff, hnorm_vM]
  exact mem_ball_zero_iff.mp hu

/-- **Covering property of complete local Riemannian isometries.** Every local Riemannian isometry
`f : M → N` from a geodesically complete boundaryless smooth Hausdorff Riemannian manifold `M` to a
boundaryless smooth Hausdorff Riemannian manifold `N` is a covering map. -/
theorem isCoveringMap_of_isLocalRiemannianIsometry {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f)
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    IsCoveringMap f := by
  intro q
  obtain ⟨r, hr, hU⟩ := exists_isNormalDomain_ball (I := J) (M := N) q
  let U : Set N := riemannianExp J N q '' Metric.ball 0 r
  have hU_open : IsOpen U := hU.isOpen_image
  have hqU : q ∈ U := hU.self_mem_image
  by_cases hF : (f ⁻¹' {q}).Nonempty
  · let sheet : (f ⁻¹' {q}) → Set M := fun x ↦ riemannianExp I M x.1 '' Metric.ball 0 r
    have hsheet : ∀ x : f ⁻¹' {q},
        IsOpen (sheet x) ∧ (sheet x).InjOn f ∧ (sheet x).SurjOn f U ∧
          ∀ {W : Set N}, W ⊆ U → (IsOpen W ↔ IsOpen (f ⁻¹' W ∩ sheet x)) := by
      rintro ⟨x, hx⟩
      have hfx : f x = q := mem_singleton_iff.mp (mem_preimage.mp hx)
      have hU' : IsNormalDomain J N (f x) (Metric.ball 0 r) := hfx.symm ▸ hU
      have hU_eq : riemannianExp J N (f x) '' Metric.ball 0 r = U := by rw [hfx]
      simpa only [sheet, hU_eq] using localSheet_properties hf (hcomp x) hU'
    have hdisc : DiscreteTopology (f ⁻¹' {q}) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have hopen : IsOpen ((Subtype.val : f ⁻¹' {q} → M) ⁻¹' sheet x) :=
        (hsheet x).1.preimage continuous_subtype_val
      convert hopen using 1
      ext z
      constructor
      · rintro rfl
        exact ⟨0, Metric.mem_ball_self hr, riemannianExp_zero z.1⟩
      · intro hz
        have hfx : f x.1 = q := mem_singleton_iff.mp (mem_preimage.mp x.2)
        have hfz : f z.1 = q := mem_singleton_iff.mp (mem_preimage.mp z.2)
        have hx_mem : x.1 ∈ sheet x := ⟨0, Metric.mem_ball_self hr, riemannianExp_zero x.1⟩
        exact Subtype.ext ((hsheet x).2.1 hz hx_mem (hfz.trans hfx.symm))
    have : Nonempty (N → M) := ⟨fun _ ↦ hF.some⟩
    have : Nonempty (f ⁻¹' {q}) := hF.to_subtype
    refine IsEvenlyCovered.of_trivialization (t := hU_open.trivializationDiscrete sheet U
      (fun x _ hWU ↦ (hsheet x).2.2.2 hWU)
      (fun x ↦ (hsheet x).2.1)
      (fun x ↦ (hsheet x).2.2.1)
      (fun x₁ x₂ hne ↦ disjoint_left.mpr fun y hy₁ hy₂ ↦ hne (Subtype.ext
        (eq_of_mem_inter_localSheet hf hcomp hU
          (mem_singleton_iff.mp (mem_preimage.mp x₁.2))
          (mem_singleton_iff.mp (mem_preimage.mp x₂.2)) hy₁ hy₂)))
      (fun y hy ↦ by
        obtain ⟨x, hfx, hyx⟩ := exists_mem_localSheet_of_mem_normalBall hf hcomp hU hy
        exact mem_iUnion.mpr ⟨⟨x, hfx⟩, hyx⟩)) hqU
  · have : IsEmpty (f ⁻¹' {q}) := isEmpty_coe_sort.mpr (not_nonempty_iff_eq_empty.mp hF)
    refine IsEvenlyCovered.of_preimage_eq_empty (f ⁻¹' {q}) (hU_open.mem_nhds hqU) ?_
    refine eq_empty_of_forall_notMem fun y hy ↦ ?_
    obtain ⟨x, hfx, -⟩ := exists_mem_localSheet_of_mem_normalBall hf hcomp hU hy
    exact hF ⟨x, hfx⟩

end LocalIsometryCovering

/-! ### 2. Covering property of the exponential map in nonpositive curvature -/

section NonpositiveCurvatureCovering

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **The exponential map in nonpositive sectional curvature is a covering map.** On a complete
boundaryless finite-dimensional smooth Riemannian manifold `M` with everywhere nonpositive
sectional curvature, `exp_p : T_p M → M` is a covering map for every `p ∈ M`. -/
theorem isCoveringMap_riemannianExp_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    IsCoveringMap (riemannianExp I M p) := by
  have hexp_dom : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  have hexp_smooth : ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
    rw [← contMDiffOn_univ, ← hexp_dom]
    exact contMDiffOn_riemannianExp p
  have hexp_loc : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
    have hlocOn := isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos hK p
    intro v
    exact hlocOn ⟨v, hexp_dom.symm ▸ mem_univ v⟩
  have hinv : ∀ v : TangentSpace I p,
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v).IsInvertible :=
    fun v ↦ hexp_loc.isInvertible_mfderiv (by simp) v
  have hinj : ∀ v : TangentSpace I p,
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v) :=
    fun v ↦ (hinv v).injective
  -- Pull back the metric of `M` along `exp_p` onto `T_p M` and wrap in `WithMetric`.
  let gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  have hexp_smooth' : ContMDiff 𝓘(ℝ, TangentSpace I p) I (∞ + 1) (riemannianExp I M p) :=
    hexp_smooth.of_le (by simp)
  let gT : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
      (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v) :=
    gM.pullback (riemannianExp I M p) hexp_smooth' hinj
  let W := WithMetric gT
  let f : W → M := riemannianExp I M p ∘ WithMetric.ofWithMetric
  have hf : IsLocalRiemannianIsometry 𝓘(ℝ, TangentSpace I p) I f := by
    refine ⟨hexp_smooth.comp WithMetric.contMDiff_ofWithMetric, fun x ↦ ?_, fun x v w ↦ ?_⟩
    · rw [WithMetric.mfderiv_comp_ofWithMetric, WithMetric.mfderiv_ofWithMetric]
      exact (hinv x.ofWithMetric).comp ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · rw [WithMetric.inner_def, ContMDiffRiemannianMetric.pullback_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
        WithMetric.mfderiv_comp_ofWithMetric,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      rfl
  -- Topological instances on `W` transferred from `TangentSpace I p`.
  let eW : W ≃ₜ TangentSpace I p := WithMetric.homeomorph gT
  have _ : T3Space W := eW.isEmbedding.t3Space
  have _ : T2Space W := inferInstance
  have _ : PreconnectedSpace W :=
    preconnectedSpace_iff_univ.mpr <| by
      simpa only [image_univ, eW.symm.surjective.range_eq] using
        isPreconnected_univ.image _ eW.symm.continuous.continuousOn
  -- Radial lines through `0` in `W` are all-time geodesics, so `W` is complete at `0`.
  let x₀ : W := WithMetric.toWithMetric gT 0
  have hx₀ : IsGeodesicallyCompleteAt 𝓘(ℝ, TangentSpace I p) W x₀ := by
    rw [isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval]
    intro v
    let v₀ : TangentSpace I p := mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p)
      WithMetric.ofWithMetric x₀ v
    let γ : ℝ → W := WithMetric.toWithMetric gT ∘ fun t : ℝ ↦ t • v₀
    have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ γ :=
      WithMetric.contMDiff_toWithMetric.comp
        (contMDiff_iff_contDiff.mpr (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦ t • v₀))
    have hfγ_eq : f ∘ γ = maximalGeodesic I M p v₀ := by
      funext t
      exact riemannianExp_smul p v₀ t
    have hfγ_geo : IsGeodesicCurveOn I (f ∘ γ) univ := by
      rw [hfγ_eq]
      exact (isGeodesicCurveOnFrom_maximalGeodesic_univ p v₀).isGeodesicCurveOn
    have hγ_geo : IsGeodesicCurveOn 𝓘(ℝ, TangentSpace I p) γ univ := by
      let _ : IsManifold 𝓘(ℝ, TangentSpace I p) 2 W := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, TangentSpace I p) 1 (TangentSpace I p)
          (fun x : W ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      exact (hf.isGeodesicCurveOn_comp_iff (hγ_smooth.of_le (by simp)).contMDiffOn).mp hfγ_geo
    have hγ0 : γ 0 = x₀ := by simp [γ, x₀]
    have hγ_vel : curveVelocity 𝓘(ℝ, TangentSpace I p) γ 0 =
        (v₀ : TangentSpace 𝓘(ℝ, TangentSpace I p) (γ 0)) := by
      have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun t : ℝ ↦ t • v₀) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight v₀) := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const v₀).hasFDerivAt
        rw [one_smul] at h
        exact hasMFDerivAt_iff_hasFDerivAt.2 h
      have hto : HasMFDerivAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p)
          (WithMetric.toWithMetric gT) ((0 : ℝ) • v₀)
          (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v₀))) :=
        WithMetric.hasMFDerivAt_toWithMetric (g := gT) ((0 : ℝ) • v₀)
      have hcomp := hto.comp (0 : ℝ) hray
      have hv_eq : ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v₀)) ∘L
          ((1 : ℝ →L[ℝ] ℝ).smulRight v₀) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (v₀ : TangentSpace 𝓘(ℝ, TangentSpace I p) (γ 0)) := by
        apply ContinuousLinearMap.ext
        intro z
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
        rfl
      have hwithin := curveVelocityWithin_eq_of_hasMFDerivWithinAt
        (hcomp.hasMFDerivWithinAt.congr_mfderiv hv_eq) uniqueDiffWithinAt_univ
      simpa only [curveVelocityWithin_univ] using hwithin
    have hγ_from : IsGeodesicCurveOnFrom 𝓘(ℝ, TangentSpace I p) γ (Ioo (-1) 2) x₀ v := by
      refine ⟨hγ_geo.mono (uniqueDiffOn_Ioo (-1) 2) (subset_univ _), ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩), hγ_vel]
      have hv0 : v₀ = v := WithMetric.mfderiv_ofWithMetric_apply x₀ v
      exact TotalSpace.ext hγ0 (heq_of_eq hv0)
    exact hγ_from.subset_geodesicInterval ⟨by norm_num, by norm_num⟩
  -- Propagate geodesic completeness from `x₀` to every point of `W` via Hopf–Rinow.
  have hcompW : ∀ x : W, IsGeodesicallyCompleteAt 𝓘(ℝ, TangentSpace I p) W x := by
    let _ : MetricSpace W := MetricSpace.ofRiemannianMetric 𝓘(ℝ, TangentSpace I p) W
    exact (isGeodesicallyCompleteAt_iff_forall (I := 𝓘(ℝ, TangentSpace I p)) (M := W) x₀).mp hx₀
  have hcovW : IsCoveringMap f :=
    isCoveringMap_of_isLocalRiemannianIsometry hf hcompW
  have hcomp_eq : f ∘ eW.symm = riemannianExp I M p := funext fun v ↦ by
    change riemannianExp I M p (eW.symm v).ofWithMetric = riemannianExp I M p v
    rw [show eW.symm v = WithMetric.toWithMetric gT v from
      congrFun (WithMetric.coe_homeomorph_symm gT) v, WithMetric.ofWithMetric_toWithMetric]
  rw [← hcomp_eq]
  exact hcovW.comp_homeomorph eW.symm

end NonpositiveCurvatureCovering

/-! ### 3. Cartan–Hadamard theorem and global squared-distance properties -/

section CartanHadamard

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]

/-- **Cartan–Hadamard theorem (bijectivity).** On a complete simply connected Riemannian manifold
of nonpositive sectional curvature, the exponential map `exp_p : T_p M → M` is bijective at every
basepoint `p`. -/
theorem bijective_riemannianExp_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    Function.Bijective (riemannianExp I M p) := by
  have hcov := isCoveringMap_riemannianExp_of_sectionalCurvature_nonpos hK p
  exact ⟨hcov.injective, hcov.surjective⟩

/-- On a complete simply connected Riemannian manifold of nonpositive sectional curvature, the
entire tangent space `Set.univ` is a normal domain at every point `p`. -/
theorem isNormalDomain_univ_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    IsNormalDomain I M p Set.univ where
  isOpen := isOpen_univ
  zero_mem := mem_univ 0
  starConvex := starConvex_univ 0
  subset_expDomain := (expDomain_eq_univ_of_completeSpace (I := I) p).symm.subset
  injOn := (bijective_riemannianExp_of_sectionalCurvature_nonpos hK p).1.injOn
  isLocalDiffeomorphOn v :=
    isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos hK p
      ⟨v.1, (expDomain_eq_univ_of_completeSpace (I := I) p).symm ▸ mem_univ v.1⟩

/-- On a complete simply connected Riemannian manifold of nonpositive sectional curvature, every
tangent ball `Metric.ball 0 r` of positive radius `r > 0` is a normal domain at `p`. -/
theorem isNormalDomain_ball_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) {r : ℝ} (hr : 0 < r) :
    IsNormalDomain I M p (Metric.ball 0 r) :=
  (isNormalDomain_univ_of_sectionalCurvature_nonpos hK p).ball (subset_univ _) hr

/-- **Cartan–Hadamard diffeomorphism.** On a complete simply connected Riemannian manifold of
nonpositive sectional curvature, the exponential map at `p` upgrades to a global `C^∞`
diffeomorphism `T_p M ≃ₘ M`. -/
def cartanHadamardDiffeomorph
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    TangentSpace I p ≃ₘ⟮𝓘(ℝ, TangentSpace I p), I⟯ M :=
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := fun v ↦
    isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos hK p
      ⟨v, (expDomain_eq_univ_of_completeSpace (I := I) p).symm ▸ mem_univ v⟩
  hloc.diffeomorphOfBijective (bijective_riemannianExp_of_sectionalCurvature_nonpos hK p)

/-- The forward map of `cartanHadamardDiffeomorph` is the exponential map `riemannianExp I M p`. -/
@[simp]
theorem cartanHadamardDiffeomorph_apply
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (v : TangentSpace I p) :
    cartanHadamardDiffeomorph hK p v = riemannianExp I M p v :=
  congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) v

/-- Applying `riemannianExp I M p` to the inverse Cartan–Hadamard diffeomorphism recovers `x`. -/
@[simp]
theorem riemannianExp_cartanHadamardDiffeomorph_symm
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    riemannianExp I M p ((cartanHadamardDiffeomorph hK p).symm x) = x := by
  rw [← cartanHadamardDiffeomorph_apply hK p]
  exact (cartanHadamardDiffeomorph hK p).apply_symm_apply x

/-- Applying the inverse Cartan–Hadamard diffeomorphism to `riemannianExp I M p v` recovers `v`. -/
@[simp]
theorem cartanHadamardDiffeomorph_symm_riemannianExp
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (v : TangentSpace I p) :
    (cartanHadamardDiffeomorph hK p).symm (riemannianExp I M p v) = v := by
  rw [← cartanHadamardDiffeomorph_apply hK p]
  exact (cartanHadamardDiffeomorph hK p).symm_apply_apply v

/-- The Cartan–Hadamard diffeomorphism at `p` maps the origin of `T_p M` to `p`. -/
theorem cartanHadamardDiffeomorph_zero
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    cartanHadamardDiffeomorph hK p 0 = p := by
  simp

/-- The inverse Cartan–Hadamard diffeomorphism at `p` maps `p` to the origin of `T_p M`. -/
@[simp]
theorem cartanHadamardDiffeomorph_symm_self
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    (cartanHadamardDiffeomorph hK p).symm p = 0 := by
  simpa only [riemannianExp_zero] using
    cartanHadamardDiffeomorph_symm_riemannianExp hK p 0

/-- **Global radial distance identity on Hadamard manifolds.** For every `x ∈ M`, `dist p x`
equals the Riemannian norm of `(cartanHadamardDiffeomorph hK p).symm x`. -/
theorem dist_eq_norm_cartanHadamardDiffeomorph_symm
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    dist p x = ‖(cartanHadamardDiffeomorph hK p).symm x‖ := by
  set v : TangentSpace I p := (cartanHadamardDiffeomorph hK p).symm x
  have hU := isNormalDomain_univ_of_sectionalCurvature_nonpos hK p
  have hv : v ∈ Metric.ball (0 : TangentSpace I p) (‖v‖ + 1) := by
    rw [mem_ball_zero_iff]; linarith
  have hdist := hU.dist_riemannianExp_eq_of_mem_ball (subset_univ _) hv
  simpa only [v, riemannianExp_cartanHadamardDiffeomorph_symm] using hdist

/-- **Global smoothness of squared distance on Hadamard manifolds.** On a complete simply connected
Riemannian manifold of nonpositive sectional curvature, `x ↦ dist p x ^ 2` is `C^∞` everywhere,
including at `p`. -/
theorem contMDiff_dist_sq_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ dist p x ^ 2) := by
  have heq : (fun x ↦ dist p x ^ 2) =
      (fun v : TangentSpace I p ↦ ‖v‖ ^ 2) ∘ (cartanHadamardDiffeomorph hK p).symm := by
    funext x
    simp only [Function.comp_apply, dist_eq_norm_cartanHadamardDiffeomorph_symm hK p x]
  rw [heq]
  exact (contDiff_norm_sq ℝ).contMDiff.comp (cartanHadamardDiffeomorph hK p).symm.contMDiff

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M] in
/-- Helper: local equality of the Riemannian Hessian for two `C²` functions agreeing near `q`. -/
private theorem hessian_eq_of_eventuallyEq {f g : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f q) (hg : ContMDiffAt I 𝓘(ℝ) 2 g q)
    (hfg : f =ᶠ[𝓝 q] g) (v w : TangentSpace I q) :
    hessian I f q v w = hessian I g q v w := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hGf : MDiffAt (T% (mgradient I f)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  have hGg : MDiffAt (T% (mgradient I g)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hg)).mdifferentiableAt
      one_ne_zero
  have hgrad_ev : mgradient I f =ᶠ[𝓝 q] mgradient I g := by
    filter_upwards [hfg.eventuallyEq_nhds] with x hx
    refine @ext_inner_right ℝ (TangentSpace I x) _ _ _ _ _ fun u ↦ ?_
    rw [inner_mgradient, inner_mgradient, hx.mvfderiv_eq]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hGf hGg Filter.univ_mem hgrad_ev
  rw [hessian_def, hessian_def, hcov]

/-- **Gradient norm of squared distance on Hadamard manifolds.** At every point `x ∈ M`,
`‖∇ (dist p · ^ 2)(x)‖ = 2 * dist p x`. -/
theorem norm_mgradient_dist_sq_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) :
    ‖mgradient I (fun y ↦ dist p y ^ 2) x‖ = 2 * dist p x := by
  let r : ℝ := dist p x + 1
  have hr : 0 < r := by positivity
  have hx : x ∈ Metric.ball p r := by rw [Metric.mem_ball, dist_comm]; linarith
  have hU := isNormalDomain_ball_of_sectionalCurvature_nonpos hK p hr
  have hr_dom : InRadialComparisonDomain 0 r := InRadialComparisonDomain.of_nonpos le_rfl hr
  have hev : (fun y ↦ dist p y ^ 2) =ᶠ[𝓝 x] radialPotentialOnNormalBall I M 0 p r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hy,
      radialDistancePotential_zero_left]
  have hgrad_eq : mgradient I (fun y ↦ dist p y ^ 2) x =
      mgradient I (radialPotentialOnNormalBall I M 0 p r) x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_mgradient, inner_mgradient, hev.mvfderiv_eq]
  rw [hgrad_eq, norm_mgradient_radialPotentialOnNormalBall hU hr_dom hx,
    radialDistancePotentialDeriv_zero_left]

/-- **Center Hessian of squared distance on Hadamard manifolds.** At the basepoint `p`,
`Hess (dist p · ^ 2) p v v = 2 * ‖v‖ ^ 2` for every `v ∈ T_p M`. -/
theorem hessian_dist_sq_self_of_sectionalCurvature_nonpos
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p : M) (v : TangentSpace I p) :
    hessian I (fun x ↦ dist p x ^ 2) p v v = 2 * ‖v‖ ^ 2 := by
  have hU := isNormalDomain_ball_of_sectionalCurvature_nonpos hK p zero_lt_one
  have hp : p ∈ Metric.ball p 1 := Metric.mem_ball_self zero_lt_one
  have hev : (fun x ↦ dist p x ^ 2) =ᶠ[𝓝 p] radialPotentialOnNormalBall I M 0 p 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with y hy
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hy,
      radialDistancePotential_zero_left]
  have hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ dist p x ^ 2) p :=
    ((contMDiff_dist_sq_of_sectionalCurvature_nonpos hK p).contMDiffAt).of_le (by simp)
  have hpot_c2 : ContMDiffAt I 𝓘(ℝ) 2 (radialPotentialOnNormalBall I M 0 p 1) p :=
    ((contMDiffOn_radialPotentialOnNormalBall hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hp)).of_le (by simp)
  rw [hessian_eq_of_eventuallyEq hf_c2 hpot_c2 hev v v,
    hessian_radialPotentialOnNormalBall_self hU v, radialDistancePotentialSecondDeriv_zero_left]

/-- **Global Hessian lower bound for squared distance on Hadamard manifolds.** On a complete simply
connected Riemannian manifold of nonpositive sectional curvature,
`2 * ‖v‖ ^ 2 ≤ Hess (dist p · ^ 2) x v v` for all `p, x ∈ M` and all `v ∈ T_x M`. -/
theorem hessian_dist_sq_ge_two_mul_norm_sq
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0)
    (p x : M) (v : TangentSpace I x) :
    2 * ‖v‖ ^ 2 ≤ hessian I (fun y ↦ dist p y ^ 2) x v v := by
  let r : ℝ := dist p x + 1
  have hr : 0 < r := by positivity
  have hx : x ∈ Metric.ball p r := by rw [Metric.mem_ball, dist_comm]; linarith
  have hU := isNormalDomain_ball_of_sectionalCurvature_nonpos hK p hr
  have hr_dom : InRadialComparisonDomain 0 r := InRadialComparisonDomain.of_nonpos le_rfl hr
  have hev : (fun y ↦ dist p y ^ 2) =ᶠ[𝓝 x] radialPotentialOnNormalBall I M 0 p r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hy,
      radialDistancePotential_zero_left]
  have hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ dist p y ^ 2) x :=
    ((contMDiff_dist_sq_of_sectionalCurvature_nonpos hK p).contMDiffAt).of_le (by simp)
  have hpot_c2 : ContMDiffAt I 𝓘(ℝ) 2 (radialPotentialOnNormalBall I M 0 p r) x :=
    ((contMDiffOn_radialPotentialOnNormalBall hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
  rw [hessian_eq_of_eventuallyEq hf_c2 hpot_c2 hev v v]
  simpa only [radialDistancePotentialSecondDeriv_zero_left] using
    hessian_radialPotentialOnNormalBall_ge hU hr_dom
      (fun _ _ _ _ w hli ↦ hK _ w _ hli) hx v

end CartanHadamard

/-! ### 4. Concrete flat witness on `EuclideanSpace ℝ (Fin 2)` -/

section FlatWitness

/-- `EuclideanSpace ℝ (Fin 2)` has identically vanishing (hence nonpositive) sectional curvature. -/
theorem sectionalCurvature_nonpos_euclideanSpace
    (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x u v ≤ 0 := by
  rw [CovariantDerivative.sectionalCurvature_apply,
    curvatureTensor_leviCivitaConnection_model_space x]
  simp

/-- **Concrete witness on `EuclideanSpace ℝ (Fin 2)`.** The Cartan–Hadamard diffeomorphism at `0`
agrees with the canonical identification `T_0 ℝ² ≃ ℝ²`. -/
theorem cartanHadamardDiffeomorph_euclideanSpace_apply
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2))) :
    cartanHadamardDiffeomorph (fun x u w _ ↦ sectionalCurvature_nonpos_euclideanSpace x u w)
      (0 : EuclideanSpace ℝ (Fin 2)) v = NormedSpace.fromTangentSpace 0 v := by
  rw [cartanHadamardDiffeomorph_apply, riemannianExp_model_space, zero_add]

/-- **Sharpness witness on `EuclideanSpace ℝ (Fin 2)`.** The global Hessian lower bound
`hessian_dist_sq_ge_two_mul_norm_sq` attains exact equality `2 * ‖v‖ ^ 2` everywhere on flat
`ℝ²`. -/
theorem hessian_dist_sq_euclideanSpace_eq (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ dist (0 : EuclideanSpace ℝ (Fin 2)) y ^ 2) x v v =
      2 * ‖v‖ ^ 2 := by
  let r : ℝ := dist (0 : EuclideanSpace ℝ (Fin 2)) x + 1
  have hr : 0 < r := by positivity
  have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_comm]; linarith
  have hU := isNormalDomain_ball_model_space (F := EuclideanSpace ℝ (Fin 2)) 0 hr
  have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ dist (0 : EuclideanSpace ℝ (Fin 2)) y ^ 2) =ᶠ[𝓝 x]
      radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 0 r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hy,
      radialDistancePotential_zero_left]
  have hf_c2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ dist (0 : EuclideanSpace ℝ (Fin 2)) y ^ 2) x :=
    ((contMDiff_dist_sq_of_sectionalCurvature_nonpos
      (fun y u w _ ↦ sectionalCurvature_nonpos_euclideanSpace y u w) 0).contMDiffAt).of_le
      (by simp)
  have hpot_c2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2
      (radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 0 r) x :=
    ((contMDiffOn_radialPotentialOnNormalBall hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
  rw [hessian_eq_of_eventuallyEq hf_c2 hpot_c2 hev v v,
    hessian_radialPotentialOnNormalBall_euclideanSpace_eq hx v]

end FlatWitness

end RiemannianGeometry
