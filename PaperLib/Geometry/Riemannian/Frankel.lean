/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Riemannian.TubeComparison

import PaperLib.Geometry.Riemannian.BonnetMyers
import PaperLib.Geometry.Riemannian.ParallelTransport
import PaperLib.Geometry.Riemannian.SecondFundamentalForm
import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Sphere.Connected

/-!
# Frankel's Intersection Theorem and Connectedness of Minimal Hypersurfaces

Pure-formalization under standard Lean axioms of Frankel's intersection theorem for closed minimal
hypersurfaces in
compact connected Riemannian manifolds of strictly positive Ricci curvature, together with
connectedness of closed minimal hypersurfaces, connectedness of focal-free metric tubes, and
concrete positive and sharpness witnesses on round spheres and flat tori.

## Main declarations

* `TauCeti.Manifold.sum_immersionSecondFundamentalFormDiag_eq_immersionMeanCurvature`:
  orthonormal-basis invariance of the ambient mean curvature trace.
* `TauCeti.Manifold.not_disjoint_of_isClosedMinimalSubmanifold_ricci_pos`:
  **Frankel's intersection theorem**: on a compact connected boundaryless smooth Riemannian
  `n`-manifold (`n ≥ 2`) with strictly positive Ricci curvature, any two closed embedded minimal
  hypersurfaces intersect.
* `TauCeti.Manifold.isConnected_of_isClosedMinimalSubmanifold_ricci_pos`:
  every closed embedded minimal hypersurface in such a manifold is connected.
* `TauCeti.Manifold.isConnected_openMetricTube_of_isConnected_of_isFocalFreeTubeRadius`,
  `TauCeti.Manifold.isConnected_openMetricTube_of_isFocalFreeTubeRadius`,
  `TauCeti.Manifold.connectedComponentIn_openMetricTube_eq_self_of_isFocalFreeTubeRadius`:
  connectedness of focal-free open metric tubes around closed minimal hypersurfaces.
* `TauCeti.Manifold.equatorSet_inter_nonempty_and_isConnected`,
  `TauCeti.Manifold.exists_disjoint_isClosedMinimalSubmanifold_ricci_eq_zero_torus`:
  positive round-sphere witness and flat 2-torus sharpness counterexample at `Ric = 0`.
-/

public section

universe u

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open PaperLib.Geometry.MinimalSurface
  TopologicalSpace Topology
open PaperLib.Geometry.Riemannian
open TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Tangent-space transport, mean curvature trace invariance, and clopen restriction -/

section TransportHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private def tangentSpaceEqEquiv {x y : M} (h : x = y) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y := by
  cases h; exact LinearIsometryEquiv.refl ℝ _

private theorem totalSpace_mk_tangentSpaceEqEquiv {x y : M} (h : x = y) (v : TangentSpace I x) :
    TotalSpace.mk' E y (tangentSpaceEqEquiv (I := I) h v) = TotalSpace.mk' E x v := by
  cases h; rfl

private theorem totalSpace_mk_tangentSpaceEqEquiv_symm
    {x y : M} (h : x = y) (v : TangentSpace I y) :
    TotalSpace.mk' E x ((tangentSpaceEqEquiv (I := I) h).symm v) = TotalSpace.mk' E y v := by
  cases h; rfl

private theorem starProjection_tangentSpaceEqEquiv [FiniteDimensional ℝ E] {x y : M} (h : x = y)
    (K : Submodule ℝ (TangentSpace I y)) (a : TangentSpace I x) :
    K.starProjection (tangentSpaceEqEquiv (I := I) h a) =
      K.starProjection (a : TangentSpace I y) := by
  cases h; rfl

private theorem starProjection_orthogonal_congr [FiniteDimensional ℝ E] {x : M}
    {K₁ K₂ : Submodule ℝ (TangentSpace I x)} (hK : K₁ = K₂) (v : TangentSpace I x) :
    K₁ᗮ.starProjection v = K₂ᗮ.starProjection v := by
  subst hK; rfl

end TransportHelpers

section MeanCurvatureHelpers

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N) [I_N.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 2 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
  [IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y)]

/-- **Orthonormal-basis invariance of the ambient mean curvature vector.** The trace of the
diagonal ambient second fundamental form over any orthonormal basis of $T_x N$ equals
`immersionMeanCurvature I_N I_M f x`. -/
theorem sum_immersionSecondFundamentalFormDiag_eq_immersionMeanCurvature
    {f : N → M} {x : N} (hf : ContMDiffAt I_N I_M 2 f x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I_N x)) :
    ∑ i : ι, immersionSecondFundamentalFormDiag I_N I_M f x (b i) =
      immersionMeanCurvature I_N I_M f x := by
  let B := manifoldSecondFundamentalFormBilin I_N I_M hf
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I_N x)
  have hdiag : ∀ u : TangentSpace I_N x,
      immersionSecondFundamentalFormDiag I_N I_M f x u = B u u := fun u ↦ by
    rw [immersionSecondFundamentalFormDiag_def,
      ← manifoldSecondFundamentalForm_self_eq_starProjection_acceleration hf u,
      manifoldSecondFundamentalFormBilin_apply]
  rw [immersionMeanCurvature_def]
  simp_rw [hdiag]
  apply ext_inner_right ℝ
  intro ν
  rw [sum_inner, sum_inner]
  have hexpand : ∀ i : ι,
      inner ℝ (B (b i) (b i)) ν =
        ∑ j, ∑ k, ⟪b₀ j, b i⟫_ℝ * ⟪b₀ k, b i⟫_ℝ * inner ℝ (B (b₀ j) (b₀ k)) ν := fun i ↦ by
    have hbi : b i = ∑ j, ⟪b₀ j, b i⟫_ℝ • b₀ j := (b₀.sum_repr' (b i)).symm
    conv_lhs => rw [hbi]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
      real_inner_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym : B (b₀ k) (b₀ j) = B (b₀ j) (b₀ k) := by
      simp only [B, manifoldSecondFundamentalFormBilin_apply]
      exact manifoldSecondFundamentalForm_symm hf (b₀ k) (b₀ j)
    rw [hsym]; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k,
      (∑ i : ι, ⟪b₀ j, b i⟫_ℝ * ⟪b₀ k, b i⟫_ℝ * inner ℝ (B (b₀ j) (b₀ k)) ν) =
        ⟪b₀ j, b₀ k⟫_ℝ * inner ℝ (B (b₀ j) (b₀ k)) ν := fun k ↦ by
    rw [← Finset.sum_mul]
    congr 1
    simpa only [real_inner_comm (b₀ k)] using b.sum_inner_mul_inner (b₀ j) (b₀ k)
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k, Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, b₀.orthonormal.1 j, one_pow, one_mul]
  · intro k _ hkj; rw [b₀.orthonormal.2 (Ne.symm hkj), zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

omit [I_N.Boundaryless] [T2Space N] in
private theorem inner_acceleration_maximalGeodesic_eq_immersionSecondFundamentalFormDiag
    (f : N → M) (x : N) (u : TangentSpace I_N x) {ν : TangentSpace I_M (f x)}
    (hν : ν ∈ (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ) :
    inner ℝ (tangentSpaceEqEquiv (I := I_M)
        (show (f ∘ maximalGeodesic I_N N x u) 0 = f x by simp)
        (acceleration (leviCivitaConnection I_M M) (f ∘ maximalGeodesic I_N N x u) 0)) ν =
      inner ℝ (immersionSecondFundamentalFormDiag I_N I_M f x u) ν := by
  have h0 : (f ∘ maximalGeodesic I_N N x u) 0 = f x := by simp
  let K := (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ
  rw [immersionSecondFundamentalFormDiag_def, ← starProjection_tangentSpaceEqEquiv h0 K,
    Submodule.inner_starProjection_left_eq_right K, Submodule.starProjection_eq_self_iff.mpr hν]

end MeanCurvatureHelpers

private theorem acceleration_eq_of_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {γ₁ γ₂ : ℝ → M} {t : ℝ} (h : γ₁ =ᶠ[𝓝 t] γ₂) :
    TotalSpace.mk' E (γ₁ t) (acceleration (leviCivitaConnection I M) γ₁ t) =
      TotalSpace.mk' E (γ₂ t) (acceleration (leviCivitaConnection I M) γ₂ t) := by
  obtain ⟨U, hU_sub, hUo, htU⟩ := _root_.mem_nhds_iff.mp h
  have hvel : EqOn (fun r ↦ TotalSpace.mk' E (γ₁ r) (curveVelocity I γ₁ r))
      (fun r ↦ TotalSpace.mk' E (γ₂ r) (curveVelocity I γ₂ r)) U := fun r hr ↦ by
    have hev : γ₁ =ᶠ[𝓝 r] γ₂ := Filter.eventually_of_mem (hUo.mem_nhds hr) hU_sub
    have hlift := Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I) (s := univ)
      (by rwa [nhdsWithin_univ]) (mem_of_mem_nhds hev)
    simpa only [curveVelocityLiftWithin_apply, curveVelocityWithin_univ] using hlift
  have htot := totalSpace_alongCurveWithin_eq_of_eqOn (leviCivitaConnection I M) hvel htU
  rwa [alongCurveWithin_of_mem_nhds _ _ _ (hUo.mem_nhds htU),
    alongCurveWithin_of_mem_nhds _ _ _ (hUo.mem_nhds htU),
    ← acceleration_def, ← acceleration_def] at htot

private theorem isClosedMinimalSubmanifold_image_clopen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) X] [IsManifold (𝓡 k) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x)]
    [IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun x : X ↦ TangentSpace (𝓡 k) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 k) I ∞ f)
    (hH : ∀ x : X, immersionMeanCurvature (𝓡 k) I f x = 0)
    {U : Set X} (hU_clopen : IsClopen U) (hU_ne : U.Nonempty) :
    IsClosedMinimalSubmanifold I M k (f '' U) := by
  let Uo : Opens X := ⟨U, hU_clopen.isOpen⟩
  let gX : ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun x : X ↦ TangentSpace (𝓡 k) x) :=
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let gU := gX.restrictOpenTangentSpace Uo
  let _ : RiemannianBundle (fun x : Uo ↦ TangentSpace (𝓡 k) x) := ⟨gU.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun x : Uo ↦ TangentSpace (𝓡 k) x) := Bundle.instIsContMDiffRiemannianBundle gU
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle (𝓡 k) 1 (EuclideanSpace ℝ (Fin k))
      (fun x : X ↦ TangentSpace (𝓡 k) x) := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle (𝓡 k) 1 (EuclideanSpace ℝ (Fin k))
      (fun x : Uo ↦ TangentSpace (𝓡 k) x) := .of_le (n := ∞) (by simp)
  have hcomp_U : CompactSpace Uo := isCompact_iff_compactSpace.mp hU_clopen.isClosed.isCompact
  have hne_U : Nonempty Uo := hU_ne.to_subtype
  have hval_cd : ContMDiff (𝓡 k) (𝓡 k) ∞ (Subtype.val : Uo → X) := contMDiff_subtype_val
  have hiso : IsLocalRiemannianIsometry (𝓡 k) (𝓡 k) (Subtype.val : Uo → X) :=
    { contMDiff := hval_cd
      isInvertible_mfderiv := fun x ↦
        ⟨TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 k) x,
          (TauCeti.Manifold.mfderiv_subtype_val x).symm⟩
      inner_mfderiv := fun x v w ↦ by
        change inner ℝ (mfderiv (𝓡 k) (𝓡 k) (Subtype.val : Uo → X) x v)
            (mfderiv (𝓡 k) (𝓡 k) (Subtype.val : Uo → X) x w) = gU.inner x v w
        rw [ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
          TauCeti.Manifold.mfderiv_subtype_val]
        rfl }
  have hsub_iso : IsIsometricImmersion (𝓡 k) I ∞ (f ∘ (Subtype.val : Uo → X)) := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hf.contMDiff.comp hval_cd, fun z v w ↦ ?_⟩
    rw [mfderiv_comp_apply z (hf.contMDiff.mdifferentiableAt (by simp))
          (hval_cd.mdifferentiableAt (by simp)),
      mfderiv_comp_apply z (hf.contMDiff.mdifferentiableAt (by simp))
          (hval_cd.mdifferentiableAt (by simp)),
      hf.inner_mfderiv, hiso.inner_mfderiv]
  have hsub_emb : IsIsometricEmbedding (𝓡 k) I ∞ (f ∘ (Subtype.val : Uo → X)) :=
    isIsometricEmbedding_of_isIsometricImmersion_of_injective hsub_iso
      (hf.isSmoothEmbedding.isEmbedding.injective.comp Subtype.val_injective)
  have hrange : Set.range (f ∘ (Subtype.val : Uo → X)) = f '' U := by ext y; simp [Uo]
  have hH_U : ∀ z : Uo, immersionMeanCurvature (𝓡 k) I (f ∘ (Subtype.val : Uo → X)) z = 0 := by
    intro z
    obtain ⟨e, he⟩ := hiso.exists_linearIsometryEquiv_eq_mfderiv z
    have hrange_df : LinearMap.range (mfderiv (𝓡 k) I (f ∘ (Subtype.val : Uo → X)) z).toLinearMap =
        LinearMap.range (mfderiv (𝓡 k) I f z.1).toLinearMap := by
      have hcomp := mfderiv_comp z (hf.contMDiff.mdifferentiableAt (by simp))
        (hval_cd.mdifferentiableAt (by simp))
      ext w
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hcomp,
        ContinuousLinearMap.comp_apply]
      refine ⟨fun ⟨v, hv⟩ ↦ ⟨mfderiv (𝓡 k) (𝓡 k) (Subtype.val : Uo → X) z v, hv⟩,
        fun ⟨v, hv⟩ ↦ ⟨e.symm v, ?_⟩⟩
      change mfderiv (𝓡 k) I f z.1 (mfderiv (𝓡 k) (𝓡 k) (Subtype.val : Uo → X) z (e.symm v)) = w
      rw [← he (e.symm v), e.apply_symm_apply, hv]
    have hdiag : ∀ u : TangentSpace (𝓡 k) z,
        immersionSecondFundamentalFormDiag (𝓡 k) I (f ∘ (Subtype.val : Uo → X)) z u =
          immersionSecondFundamentalFormDiag (𝓡 k) I f z.1 (e u) := fun u ↦ by
      set γU := maximalGeodesic (𝓡 k) Uo z u
      set sU := geodesicInterval (𝓡 k) Uo z u
      have hsU_nhds : sU ∈ 𝓝 (0 : ℝ) :=
        isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
      have hgeoU := isGeodesicCurveOnFrom_maximalGeodesic (I := 𝓡 k) (M := Uo) z u
      have hgeoX : IsGeodesicCurveOnFrom (𝓡 k) ((Subtype.val : Uo → X) ∘ γU) sU z.1 (e u) := by
        refine ⟨hiso.isGeodesicCurveOn_comp hgeoU.isGeodesicCurveOn,
          zero_mem_geodesicInterval, ?_⟩
        have hvel : curveVelocityWithin (𝓡 k) ((Subtype.val : Uo → X) ∘ γU) sU 0 =
            mfderiv (𝓡 k) (𝓡 k) (Subtype.val : Uo → X) (γU 0)
              (curveVelocityWithin (𝓡 k) γU sU 0) := by
          rw [curveVelocityWithin_of_mem_nhds hsU_nhds, curveVelocityWithin_of_mem_nhds hsU_nhds,
            curveVelocity_apply, curveVelocity_apply]
          exact mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 k) (I'' := 𝓡 k) 0
            (hiso.contMDiff.mdifferentiableAt (by simp))
            ((hgeoU.isGeodesicCurveOn.contMDiffOn.contMDiffAt hsU_nhds).mdifferentiableAt
              (by norm_num)) (1 : ℝ)
        rw [hvel]
        have hcast : ∀ (y : Uo), y = z → ∀ v : TangentSpace (𝓡 k) y,
            TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) y v =
              TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) z u →
            TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) y.1
              (mfderiv (𝓡 k) (𝓡 k) (Subtype.val : Uo → X) y v) =
            TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) z.1 (e u) := by
          rintro y rfl v hv; rw [TotalSpace.mk_inj.mp hv, ← he u]
        exact hcast (γU 0) hgeoU.base_eq _ hgeoU.initial_eq
      obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hsU_nhds
      have hIoo_sub : Ioo (-ε) ε ⊆ sU := fun t ht ↦
        hε_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr ht)
      have hev : (f ∘ (Subtype.val : Uo → X)) ∘ γU =ᶠ[𝓝 (0 : ℝ)]
          f ∘ maximalGeodesic (𝓡 k) X z.1 (e u) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩) fun t ht ↦
          congrArg f ((hgeoX.mono (uniqueDiffOn_Ioo (-ε) ε) hIoo_sub
            ⟨neg_lt_zero.mpr hε, hε⟩).eqOn_maximalGeodesic ht).symm
      have hacc := acceleration_eq_of_eventuallyEq (I := I) hev
      have hbase0 : ((f ∘ (Subtype.val : Uo → X)) ∘ γU) 0 = f z.1 := by simp [γU]
      have hbase1 : (f ∘ maximalGeodesic (𝓡 k) X z.1 (e u)) 0 = f z.1 := by simp
      have hacc_val :
          tangentSpaceEqEquiv (I := I) hbase0
            (acceleration (leviCivitaConnection I M) ((f ∘ Subtype.val) ∘ γU) 0) =
          tangentSpaceEqEquiv (I := I) hbase1
            (acceleration (leviCivitaConnection I M)
              (f ∘ maximalGeodesic (𝓡 k) X z.1 (e u)) 0) :=
        TotalSpace.mk_inj.mp (by
          rw [totalSpace_mk_tangentSpaceEqEquiv, totalSpace_mk_tangentSpaceEqEquiv]; exact hacc)
      have hproj :
          (LinearMap.range (mfderiv (𝓡 k) I (f ∘ Subtype.val) z).toLinearMap)ᗮ.starProjection
            (tangentSpaceEqEquiv (I := I) hbase0
              (acceleration (leviCivitaConnection I M) ((f ∘ Subtype.val) ∘ γU) 0)) =
          (LinearMap.range (mfderiv (𝓡 k) I f z.1).toLinearMap)ᗮ.starProjection
            (tangentSpaceEqEquiv (I := I) hbase1
              (acceleration (leviCivitaConnection I M)
                (f ∘ maximalGeodesic (𝓡 k) X z.1 (e u)) 0)) := by
        rw [hacc_val, starProjection_orthogonal_congr hrange_df]
      rw [immersionSecondFundamentalFormDiag_def, immersionSecondFundamentalFormDiag_def,
        ← starProjection_tangentSpaceEqEquiv hbase0,
        ← starProjection_tangentSpaceEqEquiv hbase1]
      exact hproj
    rw [immersionMeanCurvature_def]
    simp_rw [hdiag]
    let bU := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 k) z)).map e
    have hsum := sum_immersionSecondFundamentalFormDiag_eq_immersionMeanCurvature (𝓡 k) I
      (hf.contMDiff.of_le (by simp)).contMDiffAt bU
    simpa only [bU, OrthonormalBasis.map_apply, hH z.1] using hsum
  exact isClosedMinimalSubmanifold_of_isIsometricEmbedding hsub_emb hrange hH_U

/-! ### 2. Endpoint-prescribing smooth variations along a geodesic -/

section EndpointVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
private theorem contMDiffAt_extChartAt_of_mem_source {p x : M}
    (hx : x ∈ (extChartAt I p).source) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) x :=
  contMDiffAt_extChartAt' (I := I) ((extChartAt_source I p) ▸ hx)

private theorem contMDiffAt_extChartAt_symm_of_mem_target {p : M} {y : E}
    (hy : y ∈ (extChartAt I p).target) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm y :=
  (contMDiffOn_extChartAt_symm (I := I) p).contMDiffAt
    ((isOpen_extChartAt_target (I := I) p).mem_nhds hy)

/-- Local single-endpoint deformation of a smooth two-parameter family `F₀ : ℝ → ℝ → M` at `t = t₀`
to match a smooth transverse curve `α : ℝ → M` with the same initial point and velocity, supported
inside `ball t₀ r₀` and leaving `F₀ 0` and all variation vectors `variationField I F₀ t`
unchanged. -/
private theorem exists_single_endpoint_deform
    {F₀ : ℝ → ℝ → M} {t₀ r₀ : ℝ} (hr₀ : 0 < r₀)
    (hF₀_cd : ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F₀ z.1 z.2) (0, t))
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    {α : ℝ → M} (hα : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ α 0) (hα0 : α 0 = F₀ 0 t₀)
    (hαv : TotalSpace.mk' E (α 0) (curveVelocity I α 0) =
      TotalSpace.mk' E (F₀ 0 t₀) (variationField I F₀ t₀)) :
    ∃ F : ℝ → ℝ → M,
      F 0 = F₀ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        TotalSpace.mk' E (F 0 t) (variationField I F t) =
          TotalSpace.mk' E (F₀ 0 t) (variationField I F₀ t)) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), F s t₀ = α s) ∧
      (∀ s t, r₀ ≤ |t - t₀| → F s t = F₀ s t) := by
  let e := extChartAt I (F₀ 0 t₀)
  have hF₀0_at : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (F₀ 0) t₀ :=
    (hF₀_cd t₀ ht₀).comp t₀
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (0 : ℝ))).contMDiffAt
  have hsrc : (F₀ 0) ⁻¹' e.source ∈ 𝓝 t₀ :=
    hF₀0_at.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) (F₀ 0 t₀)).mem_nhds
        (mem_extChartAt_source (I := I) (F₀ 0 t₀)))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp hsrc
  set r := min (r₀ / 2) (r₁ / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt0 : 3 * r / 2 < r₀ := by have : r ≤ r₀ / 2 := min_le_left _ _; linarith
  have hr_lt1 : 2 * r < r₁ := by have : r ≤ r₁ / 4 := min_le_right _ _; linarith
  have hmem_src : ∀ t, |t - t₀| < 2 * r → F₀ 0 t ∈ e.source := fun t ht ↦
    hr₁ (by rw [Metric.mem_ball, Real.dist_eq]; exact ht.trans hr_lt1)
  let b : ContDiffBump t₀ := ⟨r / 2, r, by positivity, by linarith⟩
  let G : ℝ × ℝ → E := fun z ↦ e (F₀ z.1 z.2) + b z.2 • (e (α z.1) - e (F₀ z.1 t₀))
  classical
  let F : ℝ → ℝ → M := fun s t ↦
    if |t - t₀| < 3 * r / 2 then e.symm (G (s, t)) else F₀ s t
  have hF0 : F 0 = F₀ 0 := by
    funext t
    dsimp only [F, G]
    split_ifs with h1
    · rw [hα0, sub_self, smul_zero, add_zero]
      exact e.left_inv (hmem_src t (by linarith))
    · rfl
  have hG_cd : ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < 2 * r → ContDiffAt ℝ ∞ G (0, t) := by
    intro t ht hdist
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun z : ℝ × ℝ ↦ e (F₀ z.1 z.2)) (0, t) :=
      (contMDiffAt_extChartAt_of_mem_source (I := I) (hmem_src t hdist)).comp (0, t) (hF₀_cd t ht)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun z : ℝ × ℝ ↦ e (α z.1)) (0, t) :=
      (contMDiffAt_extChartAt_of_mem_source (I := I)
        (hα0.symm ▸ mem_extChartAt_source (I := I) (F₀ 0 t₀))).comp (0, t)
        (hα.comp (0, t) (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt)
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun z : ℝ × ℝ ↦ e (F₀ z.1 t₀)) (0, t) :=
      (contMDiffAt_extChartAt_of_mem_source (I := I)
        (mem_extChartAt_source (I := I) (F₀ 0 t₀))).comp (0, t)
        ((hF₀_cd t₀ ht₀).comp (0, t)
          (contMDiff_iff_contDiff.mpr (contDiff_fst.prodMk contDiff_const)).contMDiffAt)
    exact (contMDiffAt_iff_contDiffAt.mp h1).add ((b.contDiff.comp contDiff_snd).contDiffAt.smul
      ((contMDiffAt_iff_contDiffAt.mp h2).sub (contMDiffAt_iff_contDiffAt.mp h3)))
  have hcont_abs : Continuous fun z : ℝ × ℝ ↦ |z.2 - t₀| :=
    continuous_abs.comp (continuous_snd.sub continuous_const)
  have hF_cd : ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) := by
    intro t ht
    by_cases hlt : |t - t₀| < 3 * r / 2
    · have hnhds : {z : ℝ × ℝ | |z.2 - t₀| < 3 * r / 2} ∈ 𝓝 (0, t) :=
        (hcont_abs.continuousAt (x := (0, t))).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
      have hev : (fun z : ℝ × ℝ ↦ F z.1 z.2) =ᶠ[𝓝 (0, t)] fun z ↦ e.symm (G z) := by
        filter_upwards [hnhds] with z hz; dsimp only [F]; simp only [hz, ↓reduceIte]
      have hG0 : G (0, t) = e (F₀ 0 t) := by simp [G, hα0]
      have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm (G (0, t)) := by
        rw [hG0]
        exact contMDiffAt_extChartAt_symm_of_mem_target (I := I)
          (e.map_source (hmem_src t (by linarith)))
      exact (hsymm.comp (0, t)
        (contMDiffAt_iff_contDiffAt.mpr (hG_cd t ht (by linarith)))).congr_of_eventuallyEq hev
    · by_cases hlt2 : |t - t₀| < 2 * r
      · have hnhds_r : {z : ℝ × ℝ | r < |z.2 - t₀|} ∈ 𝓝 (0, t) :=
          (hcont_abs.continuousAt (x := (0, t))).preimage_mem_nhds
            (isOpen_Ioi.mem_nhds (by linarith : r < |t - t₀|))
        have hsrc_nhds := (hF₀_cd t ht).continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source (I := I) (F₀ 0 t₀)).mem_nhds (hmem_src t hlt2))
        refine (hF₀_cd t ht).congr_of_eventuallyEq ?_
        filter_upwards [hnhds_r, hsrc_nhds] with z hz hzs
        have hbz : b z.2 = 0 := b.zero_of_le_dist (by rw [Real.dist_eq]; exact hz.le)
        dsimp only [F]
        split_ifs
        · simp only [G, hbz, zero_smul, add_zero]; exact e.left_inv hzs
        · rfl
      · have hnhds : {z : ℝ × ℝ | 3 * r / 2 < |z.2 - t₀|} ∈ 𝓝 (0, t) :=
          (hcont_abs.continuousAt (x := (0, t))).preimage_mem_nhds
            (isOpen_Ioi.mem_nhds (by linarith : 3 * r / 2 < |t - t₀|))
        refine (hF₀_cd t ht).congr_of_eventuallyEq ?_
        filter_upwards [hnhds] with z hz
        dsimp only [F]; simp only [not_lt.mpr hz.le, ↓reduceIte]
  have hvar_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      TotalSpace.mk' E (F 0 t) (variationField I F t) =
        TotalSpace.mk' E (F₀ 0 t) (variationField I F₀ t) := by
    intro t ht
    have hF0t : F 0 t = F₀ 0 t := congrFun hF0 t
    by_cases h1 : |t - t₀| < 3 * r / 2
    · have ht_src : F₀ 0 t ∈ e.source := hmem_src t (by linarith)
      have hslice_cd : ∀ (c : ℝ → ℝ → M) (r' : ℝ),
          ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ c z.1 z.2) (0, r') →
          ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun s ↦ c s r') 0 := fun c r' hc ↦
        hc.comp 0 (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left r')).contMDiffAt
      have hcd_F0t := hslice_cd F₀ t (hF₀_cd t ht)
      have hcd_Ft := hslice_cd F t (hF_cd t ht)
      have hcd_F0t0 := hslice_cd F₀ t₀ (hF₀_cd t₀ ht₀)
      have hderiv_comp : ∀ (c : ℝ → M), c 0 = F₀ 0 t₀ → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c 0 →
          deriv (e ∘ c) 0 = mfderiv I 𝓘(ℝ, E) e (c 0) (curveVelocity I c 0) :=
        fun c hc0 hcd ↦ by
          rw [show deriv (e ∘ c) 0 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ c) 0 1 from by
            rw [mfderiv_eq_fderiv]; rfl, curveVelocity_apply]
          exact mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, E)) 0
            ((contMDiffAt_extChartAt_of_mem_source (I := I) (p := F₀ 0 t₀)
              (hc0.symm ▸ mem_extChartAt_source (I := I) (F₀ 0 t₀))).mdifferentiableAt (by simp))
            (hcd.mdifferentiableAt (by simp)) (1 : ℝ)
      have hchart_eq : deriv (e ∘ α) 0 = deriv (e ∘ fun s ↦ F₀ s t₀) 0 := by
        rw [hderiv_comp α hα0 hα, hderiv_comp (fun s ↦ F₀ s t₀) rfl hcd_F0t0,
          ← variationField_apply]
        have hcast : ∀ (y : M) (hy : y = F₀ 0 t₀) (v₁ : TangentSpace I y)
            (v₂ : TangentSpace I (F₀ 0 t₀)),
            TotalSpace.mk' E y v₁ = TotalSpace.mk' E (F₀ 0 t₀) v₂ →
            mfderiv I 𝓘(ℝ, E) e y v₁ = mfderiv I 𝓘(ℝ, E) e (F₀ 0 t₀) v₂ := by
          rintro y rfl v₁ v₂ hv; rw [TotalSpace.mk_inj.mp hv]
        exact hcast (α 0) hα0 (curveVelocity I α 0) (variationField I F₀ t₀) hαv
      have hev_chart : (e ∘ fun s ↦ F s t) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ G (s, t) := by
        have hG0_at : G (0, t) ∈ e.target := by
          rw [show G (0, t) = e (F₀ 0 t) by simp [G, hα0]]; exact e.map_source ht_src
        have hcont : ContinuousAt (fun s ↦ G (s, t)) 0 :=
          ((hG_cd t ht (by linarith)).continuousAt).comp
            (f := fun s : ℝ ↦ (s, t)) (Continuous.prodMk_left t).continuousAt
        filter_upwards [hcont.preimage_mem_nhds
          ((isOpen_extChartAt_target (I := I) (F₀ 0 t₀)).mem_nhds hG0_at)] with s hs
        change e (F s t) = G (s, t)
        dsimp only [F]; simp only [h1, ↓reduceIte]; exact e.right_inv hs
      have hd_chart : ∀ {c : ℝ → M}, c 0 ∈ e.source → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c 0 →
          DifferentiableAt ℝ (e ∘ c) 0 := fun hc0 hcd ↦
        ((contMDiffAt_extChartAt_of_mem_source (I := I) hc0).comp 0
          hcd).contDiffAt.differentiableAt (by simp)
      have hdeq : deriv (e ∘ fun s ↦ F s t) 0 = deriv (e ∘ fun s ↦ F₀ s t) 0 := by
        rw [hev_chart.deriv_eq]
        have hdα := hd_chart (hα0.symm ▸ mem_extChartAt_source (I := I) (F₀ 0 t₀)) hα
        have hdF0t0 := hd_chart (mem_extChartAt_source (I := I) (F₀ 0 t₀)) hcd_F0t0
        have hdF0t := hd_chart ht_src hcd_F0t
        have hdG : HasDerivAt (fun s ↦ G (s, t))
            (deriv (e ∘ fun s ↦ F₀ s t) 0 +
              b t • (deriv (e ∘ α) 0 - deriv (e ∘ fun s ↦ F₀ s t₀) 0)) 0 :=
          hdF0t.hasDerivAt.add ((hdα.hasDerivAt.sub hdF0t0.hasDerivAt).const_smul (b t))
        rw [hdG.deriv, hchart_eq, sub_self, smul_zero, add_zero]
      have hsymm_d : MDifferentiableAt 𝓘(ℝ, E) I e.symm (e (F₀ 0 t)) :=
        (contMDiffAt_extChartAt_symm_of_mem_target (I := I) (e.map_source ht_src)).mdifferentiableAt
          (by simp)
      have hvel_chart : ∀ (c : ℝ → M), c 0 = F₀ 0 t → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c 0 →
          DifferentiableAt ℝ (e ∘ c) 0 →
          TotalSpace.mk' E (c 0) (curveVelocity I c 0) =
            TotalSpace.mk' (F := E) (E := TangentSpace I) (F₀ 0 t)
              (mfderiv 𝓘(ℝ, E) I e.symm (e (F₀ 0 t)) (deriv (e ∘ c) 0)) := by
        intro c hc0 hc_cd hdc
        have hevc : (fun s ↦ e.symm ((e ∘ c) s)) =ᶠ[𝓝 (0 : ℝ)] c := by
          filter_upwards [hc_cd.continuousAt.preimage_mem_nhds
            ((isOpen_extChartAt_source (I := I) (F₀ 0 t₀)).mem_nhds
              (hc0.symm ▸ ht_src))] with s hs
          exact e.left_inv hs
        have hlift := Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
          (by rwa [nhdsWithin_univ] : (fun s ↦ e.symm ((e ∘ c) s)) =ᶠ[𝓝[univ] (0 : ℝ)] c)
          (mem_of_mem_nhds hevc)
        simp only [curveVelocityLiftWithin_apply, curveVelocityWithin_univ] at hlift
        rw [← hlift]
        have hmf : curveVelocity I (fun s ↦ e.symm ((e ∘ c) s)) 0 =
            mfderiv 𝓘(ℝ, E) I e.symm ((e ∘ c) 0) (deriv (e ∘ c) 0) := by
          rw [curveVelocity_apply]
          exact (mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := I) 0
            (by simpa [Function.comp_apply, hc0] using hsymm_d)
            hdc.mdifferentiableAt (1 : ℝ)).trans (by congr 1; rw [mfderiv_eq_fderiv]; rfl)
        rw [hmf]
        have hcast : ∀ y : E, y = e (F₀ 0 t) →
            TotalSpace.mk' E (e.symm y) (mfderiv 𝓘(ℝ, E) I e.symm y (deriv (e ∘ c) 0)) =
            TotalSpace.mk' (F := E) (E := TangentSpace I) (F₀ 0 t)
              (mfderiv 𝓘(ℝ, E) I e.symm (e (F₀ 0 t)) (deriv (e ∘ c) 0)) := by
          rintro y rfl
          have hpt : ∀ (a : M), a = F₀ 0 t → ∀ v : TangentSpace I a,
              TotalSpace.mk' E a v = TotalSpace.mk' (F := E) (E := TangentSpace I) (F₀ 0 t) v := by
            rintro a rfl v; rfl
          exact hpt _ (e.left_inv ht_src) _
        exact hcast _ (by simp [hc0])
      rw [variationField_apply, variationField_apply,
        hvel_chart (fun s ↦ F s t) hF0t hcd_Ft (hd_chart (hF0t.symm ▸ ht_src) hcd_Ft),
        hvel_chart (fun s ↦ F₀ s t) rfl hcd_F0t (hd_chart ht_src hcd_F0t)]
      exact congrArg (fun v : E ↦ TotalSpace.mk' (F := E) (E := TangentSpace I) (F₀ 0 t)
        (mfderiv 𝓘(ℝ, E) I e.symm (e (F₀ 0 t)) v)) hdeq
    · have hslice : (fun s ↦ F s t) = fun s ↦ F₀ s t := funext fun s ↦ by
        dsimp only [F]; simp only [h1, ↓reduceIte]
      rw [variationField_apply, variationField_apply]
      exact congrArg (fun g : ℝ → M ↦ TotalSpace.mk' E (g 0) (curveVelocity I g 0)) hslice
  have hmatch : ∀ᶠ s in 𝓝 (0 : ℝ), F s t₀ = α s := by
    have h0_lt : |t₀ - t₀| < 3 * r / 2 := by rw [sub_self, abs_zero]; linarith
    have hb0 : b t₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    filter_upwards [hα.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) (F₀ 0 t₀)).mem_nhds
        (hα0.symm ▸ mem_extChartAt_source (I := I) (F₀ 0 t₀)))] with s hs
    dsimp only [F]; simp only [h0_lt, ↓reduceIte, G, hb0, one_smul, add_sub_cancel]
    exact e.left_inv hs
  have hout : ∀ s t, r₀ ≤ |t - t₀| → F s t = F₀ s t := fun s t ht ↦ by
    have hnot : ¬ |t - t₀| < 3 * r / 2 := not_lt.mpr (hr_lt0.le.trans ht)
    dsimp only [F]; simp only [hnot, ↓reduceIte]
  exact ⟨F, hF0, hF_cd, hvar_eq, hmatch, hout⟩

end EndpointVariation

private theorem exists_endpoint_variation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {η : ℝ → M} {V : ∀ t, TangentSpace I (η t)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (V t)))
    {α β : ℝ → M}
    (hα : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ α 0) (hα0 : α 0 = η 0)
    (hαv : TotalSpace.mk' E (α 0) (curveVelocity I α 0) = TotalSpace.mk' E (η 0) (V 0))
    (hβ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ β 0) (hβ0 : β 0 = η 1)
    (hβv : TotalSpace.mk' E (β 0) (curveVelocity I β 0) = TotalSpace.mk' E (η 1) (V 1)) :
    ∃ F : ℝ → ℝ → M,
      F 0 = η ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        TotalSpace.mk' E (F 0 t) (variationField I F t) = TotalSpace.mk' E (η t) (V t)) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), F s 0 = α s) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), F s 1 = β s) := by
  let F₀ := exponentialVariation I η V
  have hF₀_0 : F₀ 0 = η := exponentialVariation_zero η V
  have hF₀_cd : ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F₀ z.1 z.2) (0, t) :=
    fun t _ ↦ contMDiffAt_exponentialVariation_zero η V hV.contMDiffAt
  have hF₀_var : ∀ t, TotalSpace.mk' E (F₀ 0 t) (variationField I F₀ t) =
      TotalSpace.mk' E (η t) (V t) := fun t ↦
    TotalSpace.ext (congrFun hF₀_0 t) (heq_of_eq (variationField_exponentialVariation η V t))
  obtain ⟨F₁, hF₁_0, hF₁_cd, hF₁_var, hF₁_left, -⟩ :=
    exists_single_endpoint_deform (I := I) (t₀ := 0) (r₀ := 1 / 4) (by norm_num) hF₀_cd
      ⟨le_rfl, zero_le_one⟩ hα (hα0.trans (congrFun hF₀_0 0).symm) (hαv.trans (hF₀_var 0).symm)
  obtain ⟨F, hF_0, hF_cd, hF_var, hF_right, hF_out⟩ :=
    exists_single_endpoint_deform (I := I) (t₀ := 1) (r₀ := 1 / 4) (by norm_num) hF₁_cd
      ⟨zero_le_one, le_rfl⟩ hβ (hβ0.trans (congrFun (hF₁_0.trans hF₀_0) 1).symm)
      (hβv.trans ((hF₁_var 1 ⟨zero_le_one, le_rfl⟩).trans (hF₀_var 1)).symm)
  refine ⟨F, hF_0.trans (hF₁_0.trans hF₀_0), hF_cd,
    fun t ht ↦ (hF_var t ht).trans ((hF₁_var t ht).trans (hF₀_var t)), ?_, hF_right⟩
  filter_upwards [hF₁_left] with s hs
  rw [hF_out s 0 (by norm_num), hs]

/-! ### 3. Frankel's Intersection Theorem -/

section FrankelTheorem

private theorem isLocalMin_energy_of_dist_min
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {S₁ S₂ : Set M} {η : ℝ → M} {L : ℝ} (hL_pos : 0 < L)
    (hdist_min : ∀ p ∈ S₁, ∀ q ∈ S₂, L ≤ dist p q)
    (hη_energy : energy I η 0 1 = L ^ 2 / 2)
    {F : ℝ → ℝ → M} (hF0 : F 0 = η)
    (hF_cd : ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hF_left : ∀ᶠ s in 𝓝 (0 : ℝ), F s 0 ∈ S₁)
    (hF_right : ∀ᶠ s in 𝓝 (0 : ℝ), F s 1 ∈ S₂) :
    IsLocalMin (fun s ↦ energy I (F s) 0 1) 0 := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨U, V, hUo, -, h0U, hV_sub, hfUV⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (2 : ℕ∞ω)) (by simp)
      (fun t ht ↦ hF_cd t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
  filter_upwards [hUo.mem_nhds h0U, hF_left, hF_right] with s hs hs₁ hs₂
  have hV_Icc : Icc (0 : ℝ) 1 ⊆ V := by rwa [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hFs_C1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (F s) V :=
    (hfUV.of_le (by norm_num)).comp
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right s)).contMDiffOn
      (fun t ht ↦ ⟨hs, ht⟩)
  have hle_len : ENNReal.ofReal L ≤ ENNReal.ofReal √(2 * (1 - 0) * energy I (F s) 0 1) := by
    calc ENNReal.ofReal L
        ≤ ENNReal.ofReal (dist (F s 0) (F s 1)) :=
          ENNReal.ofReal_le_ofReal (hdist_min _ hs₁ _ hs₂)
      _ = edist (F s 0) (F s 1) := (edist_dist _ _).symm
      _ ≤ pathELength I (F s) 0 1 :=
          IsRiemannianManifold.edist_le_pathELength (hFs_C1.mono hV_Icc) zero_le_one
      _ ≤ ENNReal.ofReal √(2 * (1 - 0) * energy I (F s) 0 1) :=
          hFs_C1.pathELength_le_ofReal_sqrt_energy hV_Icc
  have hle_real : L ≤ √(2 * (1 - 0) * energy I (F s) 0 1) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hle_len
  have hsq : L ^ 2 ≤ 2 * (1 - 0) * energy I (F s) 0 1 := by
    have h1 := pow_le_pow_left₀ hL_pos.le hle_real 2
    rwa [Real.sq_sqrt (mul_nonneg (by norm_num) (energy_nonneg (F s) zero_le_one))] at h1
  change energy I (F 0) 0 1 ≤ energy I (F s) 0 1
  rw [hF0, hη_energy]
  linarith

private theorem sum_curvatureTensor_parallel_eq_ricciTensor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {η : ℝ → M} (hη : IsGeodesicCurveOn I η (Icc 0 1))
    {ι : Type*} [Fintype ι]
    (bOrth : OrthonormalBasis ι ℝ (ℝ ∙ curveVelocityWithin I η (Icc 0 1) 0)ᗮ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ i : ι, ⟪(leviCivitaConnection I M).curvatureTensor (η t)
      (geodesicParallelSection hη zero_le_one (bOrth i : TangentSpace I (η 0)) t)
      (curveVelocityWithin I η (Icc 0 1) t) (curveVelocityWithin I η (Icc 0 1) t),
      geodesicParallelSection hη zero_le_one (bOrth i : TangentSpace I (η 0)) t⟫_ℝ =
      (leviCivitaConnection I M).ricciTensor (η t)
        (curveVelocityWithin I η (Icc 0 1) t) (curveVelocityWithin I η (Icc 0 1) t) := by
  let Pt : TangentSpace I (η 0) →ₗᵢ[ℝ] TangentSpace I (η t) :=
    { toFun := fun u ↦ geodesicParallelSection hη zero_le_one u t
      map_add' := fun u w ↦ geodesicParallelSection_add hη zero_le_one u w ht
      map_smul' := fun c u ↦ geodesicParallelSection_smul hη zero_le_one c u ht
      norm_map' := fun u ↦ norm_geodesicParallelSection hη zero_le_one u ht }
  let et : TangentSpace I (η 0) ≃ₗᵢ[ℝ] TangentSpace I (η t) :=
    LinearIsometryEquiv.ofSurjective Pt
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Pt.toLinearMap)
        ((TauCeti.finrank_tangentSpace (I := I) (η 0)).trans
          (TauCeti.finrank_tangentSpace (I := I) (η t)).symm)).mp Pt.injective)
  have het_v₀ : et (curveVelocityWithin I η (Icc 0 1) 0) = curveVelocityWithin I η (Icc 0 1) t :=
    geodesicParallelSection_curveVelocityWithin hη zero_le_one ht
  have hmap_orth :
      (ℝ ∙ curveVelocityWithin I η (Icc 0 1) 0)ᗮ.map (et.toLinearEquiv : _ →ₗ[ℝ] _) =
        (ℝ ∙ curveVelocityWithin I η (Icc 0 1) t)ᗮ := by
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span]
    simp only [Set.image_singleton, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      het_v₀]
  let bt := bOrth.map ((LinearIsometryEquiv.submoduleMap _ et).trans
    (LinearIsometryEquiv.ofEq _ _ hmap_orth))
  have hbt_coe : ∀ i, (bt i : TangentSpace I (η t)) =
      geodesicParallelSection hη zero_le_one (bOrth i : TangentSpace I (η 0)) t := fun _ ↦ rfl
  simpa only [hbt_coe] using
    (leviCivitaConnection I M).sum_inner_curvatureTensor_orthogonal_eq_ricciTensor
      (η t) (curveVelocityWithin I η (Icc 0 1) t) bt

private theorem maximalGeodesic_comp_props
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) X] [IsManifold (𝓡 k) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x)]
    [IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun x : X ↦ TangentSpace (𝓡 k) x)]
    {f : X → M} (hf : ContMDiff (𝓡 k) I ∞ f) {x₀ : X} {q : M} (hq : q = f x₀)
    (w : TangentSpace (𝓡 k) x₀) :
    let γ := f ∘ maximalGeodesic (𝓡 k) X x₀ w
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ 0 ∧ γ 0 = q ∧ (∀ s, γ s ∈ Set.range f) ∧
    TotalSpace.mk' E (γ 0) (curveVelocity I γ 0) =
      TotalSpace.mk' E q ((tangentSpaceEqEquiv (I := I) hq).symm (mfderiv (𝓡 k) I f x₀ w)) := by
  intro γ
  have : IsContMDiffRiemannianBundle (𝓡 k) 1 (EuclideanSpace ℝ (Fin k))
      (fun x : X ↦ TangentSpace (𝓡 k) x) := .of_le (n := ∞) (by simp)
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := 𝓡 k) x₀ w
  have hγ_cd : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    hf.comp (isGeodesicCurveOn_univ.mp hgeo.isGeodesicCurveOn).contMDiff_infty
  have hvel : TotalSpace.mk' E (γ 0) (curveVelocity I γ 0) =
      TotalSpace.mk' E (f x₀) (mfderiv (𝓡 k) I f x₀ w) := by
    have hc : curveVelocity I γ 0 = mfderiv (𝓡 k) I f (maximalGeodesic (𝓡 k) X x₀ w 0)
        (curveVelocity (𝓡 k) (maximalGeodesic (𝓡 k) X x₀ w) 0) := by
      rw [curveVelocity_apply, curveVelocity_apply]
      exact mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 k) (I'' := I) 0
        (hf.mdifferentiableAt (by simp))
        ((isGeodesicCurveOn_univ.mp hgeo.isGeodesicCurveOn).contMDiff_infty.mdifferentiableAt
          (by simp)) (1 : ℝ)
    rw [hc]
    have hcast : ∀ (y : X) (hy : y = x₀) (u : TangentSpace (𝓡 k) y),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) y u =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) x₀ w →
        TotalSpace.mk' E (f y) (mfderiv (𝓡 k) I f y u) =
          TotalSpace.mk' E (f x₀) (mfderiv (𝓡 k) I f x₀ w) := by
      rintro y rfl u hu; rw [TotalSpace.mk_inj.mp hu]
    exact hcast _ hgeo.base_eq _ (by rw [← curveVelocityWithin_univ]; exact hgeo.initial_eq)
  refine ⟨hγ_cd.contMDiffAt, (show γ 0 = f x₀ by simp [γ]).trans hq.symm,
    fun _ ↦ Set.mem_range_self _, ?_⟩
  rw [hvel, totalSpace_mk_tangentSpaceEqEquiv_symm]

private theorem not_disjoint_of_isClosedMinimalSubmanifold_ricci_pos_metric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [CompactSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn2 : 2 ≤ n)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor x v v)
    {S₁ S₂ : Set M}
    (hS₁ : IsClosedMinimalSubmanifold I M (n - 1) S₁)
    (hS₂ : IsClosedMinimalSubmanifold I M (n - 1) S₂) :
    (S₁ ∩ S₂).Nonempty := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  by_contra hdisj
  have hne_pts : ∀ p ∈ S₁, ∀ q ∈ S₂, p ≠ q := fun p hp q hq hpq ↦ hdisj ⟨p, hp, hpq ▸ hq⟩
  rw [isClosedMinimalSubmanifold_iff] at hS₁ hS₂
  rcases hS₁ with ⟨X₁, _, _, _, _, _, _, _, _, f₁, hf₁, hrange₁, hH₁⟩
  rcases hS₂ with ⟨X₂, _, _, _, _, _, _, _, _, f₂, hf₂, hrange₂, hH₂⟩
  have hcont_dist : Continuous (fun z : X₁ × X₂ ↦ dist (f₁ z.1) (f₂ z.2)) :=
    (hf₁.contMDiff.continuous.comp continuous_fst).dist
      (hf₂.contMDiff.continuous.comp continuous_snd)
  obtain ⟨⟨x₀, y₀⟩, -, hmin_pair⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_dist.continuousOn
  set p := f₁ x₀
  set q := f₂ y₀
  set L := dist p q
  have hpS₁ : p ∈ S₁ := hrange₁ ▸ Set.mem_range_self x₀
  have hqS₂ : q ∈ S₂ := hrange₂ ▸ Set.mem_range_self y₀
  have hL_pos : 0 < L := dist_pos.mpr (hne_pts p hpS₁ q hqS₂)
  have hdist_min : ∀ a ∈ S₁, ∀ b ∈ S₂, L ≤ dist a b := by
    rintro a ha b hb
    rw [← hrange₁] at ha; rw [← hrange₂] at hb
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
    exact hmin_pair (Set.mem_univ (x, y))
  obtain ⟨v, hv_exp, hv_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_compactSpace (I := I) p) q
  set η := maximalGeodesic I M p v
  have hη_from := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) p v
  have hη_geod : IsGeodesicCurve I η := isGeodesicCurveOn_univ.mp hη_from.isGeodesicCurveOn
  have hη_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ η := hη_geod.contMDiff_infty
  have hη0 : η 0 = p := maximalGeodesic_zero p v
  have hη1 : η 1 = q := by
    change maximalGeodesic I M p v 1 = q; rw [← riemannianExp_def]; exact hv_exp
  have hη_acc : ∀ t : ℝ, acceleration (leviCivitaConnection I M) η t = 0 := fun t ↦ by
    rw [← accelerationWithin_univ]
    exact hη_from.isGeodesicCurveOn.accelerationWithin_eq_zero t (mem_univ t)
  have hη_vel_norm : ∀ t : ℝ, ‖curveVelocity I η t‖ = L := fun t ↦ by
    have heq := hη_from.isGeodesicCurveOn.norm_curveVelocityWithin_eq
      isPreconnected_univ (mem_univ t) (mem_univ 0)
    rw [curveVelocityWithin_univ] at heq
    have hnorm0 : ‖curveVelocity I η 0‖ = ‖v‖ := by
      have hheq : HEq (curveVelocity I η 0) v := by
        rw [← curveVelocityWithin_univ]; exact hη_from.velocity_heq
      have hcast : ∀ (y : M) (hy : y = p) (w : TangentSpace I y), HEq w v → ‖w‖ = ‖v‖ := by
        rintro y rfl w hw; rw [heq_iff_eq.mp hw]
      exact hcast (η 0) hη0 _ hheq
    rw [heq, hnorm0, hv_norm]
  have hη_vel_ne : ∀ t : ℝ, curveVelocity I η t ≠ 0 := fun t h0 ↦ by
    have := hη_vel_norm t; rw [h0, norm_zero] at this; linarith
  have hη_energy : energy I η 0 1 = L ^ 2 / 2 := by
    rw [energy_def]; simp_rw [hη_vel_norm]; simp
  let e₀ := tangentSpaceEqEquiv (I := I) hη0
  let e₁ := tangentSpaceEqEquiv (I := I) hη1
  have hfirst_var : ∀ {V : ∀ t, TangentSpace I (η t)} {F : ℝ → ℝ → M},
      F 0 = η →
      (∀ t ∈ Icc (0 : ℝ) 1,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        TotalSpace.mk' E (F 0 t) (variationField I F t) = TotalSpace.mk' E (η t) (V t)) →
      (∀ᶠ s in 𝓝 (0 : ℝ), F s 0 ∈ S₁) → (∀ᶠ s in 𝓝 (0 : ℝ), F s 1 ∈ S₂) →
      inner ℝ (V 1) (curveVelocity I η 1) - inner ℝ (V 0) (curveVelocity I η 0) = 0 := by
    intro V F hF0 hF_cd hF_var hFl hFr
    have hloc := isLocalMin_energy_of_dist_min hL_pos hdist_min hη_energy hF0
      (fun t ht ↦ (hF_cd t ht).of_le (by simp)) hFl hFr
    have hdE := TauCeti.Manifold.hasDerivAt_energy (I := I) (F := F) (a := 0) (b := 1)
      (fun t ht ↦ (hF_cd t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).of_le (by simp))
    have hd0 : deriv (fun s ↦ energy I (F s) 0 1) 0 = 0 := hloc.deriv_eq_zero
    rw [hdE.deriv] at hd0
    have hFvar_eq : ∀ t ∈ Icc (0 : ℝ) 1,
        inner ℝ (variationField I F t) (curveVelocity I (F 0) t) =
          inner ℝ (V t) (curveVelocity I η t) := fun t ht ↦ by
      have hcast : ∀ (g : ℝ → M) (hg : g = η) (u : TangentSpace I (g t)),
          TotalSpace.mk' E (g t) u = TotalSpace.mk' E (η t) (V t) →
          inner ℝ u (curveVelocity I g t) = inner ℝ (V t) (curveVelocity I η t) := by
        rintro g rfl u hu; rw [TotalSpace.mk_inj.mp hu]
      exact hcast (F 0) hF0 (variationField I F t) (hF_var t ht)
    have hint0 : (∫ t in (0 : ℝ)..1,
        inner ℝ (variationField I F t) (acceleration (leviCivitaConnection I M) (F 0) t)) = 0 := by
      refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
      have hcast : ∀ (g : ℝ → M) (hg : g = η) (u : TangentSpace I (g t)),
          inner ℝ u (acceleration (leviCivitaConnection I M) g t) = 0 := by
        rintro g rfl u; rw [hη_acc t, inner_zero_right]
      exact hcast (F 0) hF0 _
    rwa [hint0, sub_zero, hFvar_eq 1 ⟨zero_le_one, le_rfl⟩,
      hFvar_eq 0 ⟨le_rfl, zero_le_one⟩] at hd0
  -- First variation: η'(0) ⊥ range(d f₁ x₀) and η'(1) ⊥ range(d f₂ y₀)
  have hη0_orth : e₀ (curveVelocity I η 0) ∈
      (LinearMap.range (mfderiv (𝓡 (n - 1)) I f₁ x₀).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
    obtain ⟨hα_cd, hα0, hαS, hαv⟩ := maximalGeodesic_comp_props hf₁.contMDiff hη0 w
    obtain ⟨W, hW0, hW_cd, -, -⟩ :=
      hη_geod.exists_parallelSection_univ 0 (e₀.symm (mfderiv (𝓡 (n - 1)) I f₁ x₀ w))
    let V : ∀ t, TangentSpace I (η t) := fun t ↦ (1 - t) • W t
    have hV_cd : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (V t)) :=
      (contMDiff_iff_contDiff.mpr (contDiff_const.sub contDiff_id)).smul_totalSpace hW_cd
    have hV0 : V 0 = e₀.symm (mfderiv (𝓡 (n - 1)) I f₁ x₀ w) := by simp [V, hW0]
    have hV1 : V 1 = 0 := by simp [V]
    obtain ⟨F, hF0, hF_cd, hF_var, hF_left, hF_right⟩ := exists_endpoint_variation hV_cd
      hα_cd hα0 (hV0 ▸ hαv) contMDiffAt_const rfl (by simp [curveVelocity_const, hV1])
    have hd0 := hfirst_var hF0 hF_cd hF_var
      (hF_left.mono fun s hs ↦ hs.symm ▸ (hrange₁ ▸ hαS s))
      (hF_right.mono fun s hs ↦ hs.symm ▸ (hη1.symm ▸ hqS₂))
    rw [hV1, inner_zero_left, zero_sub, hV0, neg_eq_zero] at hd0
    change inner ℝ (mfderiv (𝓡 (n - 1)) I f₁ x₀ w) (e₀ (curveVelocity I η 0)) = 0
    rwa [← e₀.inner_map_map, e₀.apply_symm_apply] at hd0
  have hη1_orth : e₁ (curveVelocity I η 1) ∈
      (LinearMap.range (mfderiv (𝓡 (n - 1)) I f₂ y₀).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
    obtain ⟨hβ_cd, hβ0, hβS, hβv⟩ := maximalGeodesic_comp_props hf₂.contMDiff hη1 w
    obtain ⟨W, hW1, hW_cd, -, -⟩ :=
      hη_geod.exists_parallelSection_univ 1 (e₁.symm (mfderiv (𝓡 (n - 1)) I f₂ y₀ w))
    let V : ∀ t, TangentSpace I (η t) := fun t ↦ t • W t
    have hV_cd : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (η t) (V t)) :=
      (contMDiff_iff_contDiff.mpr contDiff_id).smul_totalSpace hW_cd
    have hV0 : V 0 = 0 := by simp [V]
    have hV1 : V 1 = e₁.symm (mfderiv (𝓡 (n - 1)) I f₂ y₀ w) := by simp [V, hW1]
    obtain ⟨F, hF0, hF_cd, hF_var, hF_left, hF_right⟩ := exists_endpoint_variation hV_cd
      contMDiffAt_const rfl (by simp [curveVelocity_const, hV0]) hβ_cd hβ0 (hV1 ▸ hβv)
    have hd0 := hfirst_var hF0 hF_cd hF_var
      (hF_left.mono fun s hs ↦ hs.symm ▸ (hη0.symm ▸ hpS₁))
      (hF_right.mono fun s hs ↦ hs.symm ▸ (hrange₂ ▸ hβS s))
    rw [hV0, inner_zero_left, sub_zero, hV1] at hd0
    change inner ℝ (mfderiv (𝓡 (n - 1)) I f₂ y₀ w) (e₁ (curveVelocity I η 1)) = 0
    rwa [← e₁.inner_map_map, e₁.apply_symm_apply] at hd0
  -- Identify range(d f₂ y₀) = (ℝ ∙ e₁ η'(1))ᗮ
  have hrange_eq_orth₂ :
      LinearMap.range (mfderiv (𝓡 (n - 1)) I f₂ y₀).toLinearMap =
        (ℝ ∙ e₁ (curveVelocity I η 1))ᗮ := by
    have hsub : LinearMap.range (mfderiv (𝓡 (n - 1)) I f₂ y₀).toLinearMap ≤
        (ℝ ∙ e₁ (curveVelocity I η 1))ᗮ := by
      rintro _ ⟨w, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact (Submodule.mem_orthogonal _ _).mp hη1_orth _ (LinearMap.mem_range_self _ w)
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    have h1 := LinearMap.finrank_range_of_inj (hf₂.isIsometricImmersion.mfderiv_injective y₀)
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₁ (curveVelocity I η 1))
    have h3 : Module.finrank ℝ (ℝ ∙ e₁ (curveVelocity I η 1)) = 1 :=
      finrank_span_singleton (e₁.map_ne_zero_iff.mpr (hη_vel_ne 1))
    have h4 : Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) y₀) = n - 1 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    have h5 : Module.finrank ℝ (TangentSpace I q) = n := by
      rw [TauCeti.finrank_tangentSpace, hn]
    have h6 : Module.finrank ℝ (ℝ ∙ e₁ (curveVelocity I η 1))ᗮ = n - 1 := by
      have : 1 + Module.finrank ℝ (ℝ ∙ e₁ (curveVelocity I η 1))ᗮ = n := by
        rw [← h3, ← h5]; convert h2
      omega
    rw [h1, h4]
    exact h6.symm
  -- Construct orthonormal bases b₁, bOrth₀, b₂ linked by parallel transport along η
  let hη_Icc : IsGeodesicCurveOn I η (Icc 0 1) :=
    hη_from.isGeodesicCurveOn.mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
  let b₁ := stdOrthonormalBasis ℝ (TangentSpace (𝓡 (n - 1)) x₀)
  let df₁_li : TangentSpace (𝓡 (n - 1)) x₀ →ₗᵢ[ℝ] TangentSpace I p :=
    { toLinearMap := (mfderiv (𝓡 (n - 1)) I f₁ x₀).toLinearMap
      norm_map' := fun u ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simpa [real_inner_self_eq_norm_sq] using hf₁.inner_mfderiv x₀ u u }
  let df₂_li : TangentSpace (𝓡 (n - 1)) y₀ →ₗᵢ[ℝ] TangentSpace I q :=
    { toLinearMap := (mfderiv (𝓡 (n - 1)) I f₂ y₀).toLinearMap
      norm_map' := fun u ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simpa [real_inner_self_eq_norm_sq] using hf₂.inner_mfderiv y₀ u u }
  have hvel_Icc : ∀ t ∈ Icc (0 : ℝ) 1,
      curveVelocityWithin I η (Icc 0 1) t = curveVelocity I η t := fun t ht ↦ by
    rw [← curveVelocityWithin_univ]
    exact curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc zero_lt_one t ht)
      (hη_smooth.contMDiffAt.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hmem_orth₀ : ∀ i, e₀.symm (df₁_li (b₁ i)) ∈ (ℝ ∙ curveVelocity I η 0)ᗮ := fun i ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← e₀.inner_map_map, e₀.apply_symm_apply]
    exact (Submodule.mem_orthogonal _ _).mp hη0_orth (df₁_li (b₁ i))
      (LinearMap.mem_range_self _ (b₁ i))
  have : Nonempty (Fin (Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) x₀))) :=
    Fin.pos_iff_nonempty.mp
      (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; omega)
  let bOrth₀ : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) x₀))) ℝ
      (ℝ ∙ curveVelocityWithin I η (Icc 0 1) 0)ᗮ := by
    have hv0 : curveVelocityWithin I η (Icc 0 1) 0 = curveVelocity I η 0 :=
      hvel_Icc 0 ⟨le_rfl, zero_le_one⟩
    have horth : Orthonormal ℝ (fun i ↦
        (⟨e₀.symm (df₁_li (b₁ i)), hv0.symm ▸ hmem_orth₀ i⟩ :
          (ℝ ∙ curveVelocityWithin I η (Icc 0 1) 0)ᗮ)) :=
      ⟨fun i ↦ by
        change ‖e₀.symm (df₁_li (b₁ i))‖ = 1
        rw [e₀.symm.norm_map, df₁_li.norm_map, b₁.orthonormal.1 i],
      fun i j hij ↦ by
        change inner ℝ (e₀.symm (df₁_li (b₁ i))) (e₀.symm (df₁_li (b₁ j))) = 0
        rw [e₀.symm.inner_map_map, df₁_li.inner_map_map, b₁.orthonormal.2 hij]⟩
    have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) x₀))) =
        Module.finrank ℝ (ℝ ∙ curveVelocityWithin I η (Icc 0 1) 0)ᗮ := by
      rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ curveVelocityWithin I η (Icc 0 1) 0)
      have h2 : Module.finrank ℝ (ℝ ∙ curveVelocityWithin I η (Icc 0 1) 0) = 1 :=
        finrank_span_singleton (hv0.symm ▸ hη_vel_ne 0)
      rw [TauCeti.finrank_tangentSpace, hn] at h1; omega
    exact (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard).toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth)
  have hbOrth₀_coe : ∀ i,
      (bOrth₀ i : TangentSpace I (η 0)) = e₀.symm (df₁_li (b₁ i)) := fun i ↦ by
    dsimp only [bOrth₀]
    rw [Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  let P₁ := geodesicParallelTransport hη_Icc zero_le_one
  have hP₁_orth : ∀ i,
      e₁ (P₁ (e₀.symm (df₁_li (b₁ i)))) ∈
        LinearMap.range (mfderiv (𝓡 (n - 1)) I f₂ y₀).toLinearMap := fun i ↦ by
    rw [hrange_eq_orth₂, Submodule.mem_orthogonal_singleton_iff_inner_left, e₁.inner_map_map]
    change inner ℝ (P₁ (e₀.symm (df₁_li (b₁ i)))) (curveVelocity I η 1) = 0
    rw [geodesicParallelTransport_apply, ← hvel_Icc 1 ⟨zero_le_one, le_rfl⟩,
      inner_geodesicParallelSection_curveVelocityWithin hη_Icc zero_le_one _ ⟨zero_le_one, le_rfl⟩,
      hvel_Icc 0 ⟨le_rfl, zero_le_one⟩]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hmem_orth₀ i)
  let w₂ : Fin (Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) x₀)) →
      TangentSpace (𝓡 (n - 1)) y₀ := fun i ↦ (hP₁_orth i).choose
  have hw₂_spec : ∀ i,
      mfderiv (𝓡 (n - 1)) I f₂ y₀ (w₂ i) = e₁ (P₁ (e₀.symm (df₁_li (b₁ i)))) :=
    fun i ↦ (hP₁_orth i).choose_spec
  let b₂ : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) x₀))) ℝ
      (TangentSpace (𝓡 (n - 1)) y₀) := by
    have horth : Orthonormal ℝ w₂ :=
      ⟨fun i ↦ by
        rw [← df₂_li.norm_map (w₂ i)]
        change ‖mfderiv (𝓡 (n - 1)) I f₂ y₀ (w₂ i)‖ = 1
        rw [hw₂_spec i, e₁.norm_map, P₁.norm_map, e₀.symm.norm_map, df₁_li.norm_map,
          b₁.orthonormal.1 i],
      fun i j hij ↦ by
        dsimp only
        rw [← df₂_li.inner_map_map (w₂ i) (w₂ j)]
        change inner ℝ (mfderiv (𝓡 (n - 1)) I f₂ y₀ (w₂ i)) (mfderiv (𝓡 (n - 1)) I f₂ y₀ (w₂ j)) = 0
        rw [hw₂_spec i, hw₂_spec j, e₁.inner_map_map, P₁.inner_map_map, e₀.symm.inner_map_map,
          df₁_li.inner_map_map, b₁.orthonormal.2 hij]⟩
    have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) x₀))) =
        Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) y₀) := by
      rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
    exact (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard).toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth)
  have hb₂_apply : ∀ i, b₂ i = w₂ i := fun i ↦ by
    dsimp only [b₂]; rw [Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  let κ (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) x₀))) (t : ℝ) : ℝ :=
    ⟪(leviCivitaConnection I M).curvatureTensor (η t)
      (geodesicParallelSection hη_Icc zero_le_one (bOrth₀ i : TangentSpace I (η 0)) t)
      (curveVelocityWithin I η (Icc 0 1) t) (curveVelocityWithin I η (Icc 0 1) t),
      geodesicParallelSection hη_Icc zero_le_one (bOrth₀ i : TangentSpace I (η 0)) t⟫_ℝ
  -- Second variation for each parallel basis vector E_i
  have hsecond_each : ∀ i,
      0 ≤ -(∫ t in (0 : ℝ)..1, κ i t) +
        inner ℝ (immersionSecondFundamentalFormDiag (𝓡 (n - 1)) I f₂ y₀ (b₂ i))
          (e₁ (curveVelocity I η 1)) -
        inner ℝ (immersionSecondFundamentalFormDiag (𝓡 (n - 1)) I f₁ x₀ (b₁ i))
          (e₀ (curveVelocity I η 0)) := by
    intro i
    obtain ⟨Ei, hEi0, hEi_cd, -, hEi_eq⟩ :=
      hη_geod.exists_parallelSection_univ 0 (e₀.symm (df₁_li (b₁ i)))
    have hEi_Icc : ∀ t ∈ Icc (0 : ℝ) 1,
        Ei t = geodesicParallelSection hη_Icc zero_le_one (bOrth₀ i : TangentSpace I (η 0)) t :=
      fun t ht ↦ by rw [hbOrth₀_coe i]; exact hEi_eq zero_lt_one ht
    have hEi1 : Ei 1 = e₁.symm (mfderiv (𝓡 (n - 1)) I f₂ y₀ (b₂ i)) := by
      rw [hEi_Icc 1 ⟨zero_le_one, le_rfl⟩, hbOrth₀_coe i, hb₂_apply i, hw₂_spec i,
        e₁.symm_apply_apply]
      exact (geodesicParallelTransport_apply hη_Icc zero_le_one _).symm
    obtain ⟨hα_cd, hα0, hαS, hαv⟩ := maximalGeodesic_comp_props hf₁.contMDiff hη0 (b₁ i)
    obtain ⟨hβ_cd, hβ0, hβS, hβv⟩ := maximalGeodesic_comp_props hf₂.contMDiff hη1 (b₂ i)
    let α := f₁ ∘ maximalGeodesic (𝓡 (n - 1)) X₁ x₀ (b₁ i)
    let β := f₂ ∘ maximalGeodesic (𝓡 (n - 1)) X₂ y₀ (b₂ i)
    obtain ⟨F, hF0, hF_cd, hF_var, hF_left, hF_right⟩ := exists_endpoint_variation hEi_cd
      hα_cd hα0 (hEi0.symm ▸ hαv) hβ_cd hβ0 (hEi1.symm ▸ hβv)
    have hloc := isLocalMin_energy_of_dist_min hL_pos hdist_min hη_energy hF0
      (fun t ht ↦ (hF_cd t ht).of_le (by simp))
      (hF_left.mono fun s hs ↦ hs.symm ▸ (hrange₁ ▸ hαS s))
      (hF_right.mono fun s hs ↦ hs.symm ▸ (hrange₂ ▸ hβS s))
    have hF_cd3 : ∀ t ∈ uIcc (0 : ℝ) 1,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
      fun t ht ↦ (hF_cd t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).of_le (by simp)
    have hcont0 : ContinuousAt (fun s ↦ energy I (F s) 0 1) 0 :=
      (TauCeti.Manifold.hasDerivAt_energy (I := I) (F := F) (a := 0) (b := 1)
        (fun t ht ↦ (hF_cd3 t ht).of_le (by norm_num))).continuousAt
    have h2nd := hasDerivAt_deriv_energy_of_isGeodesicCurveOn (I := I) (F := F) (a := 0) (b := 1)
      hF_cd3 (by
        rw [hF0, uIoo_of_lt (zero_lt_one : (0 : ℝ) < 1)]
        exact hη_from.isGeodesicCurveOn.mono isOpen_Ioo.uniqueDiffOn (subset_univ _))
    have hnn := TauCeti.deriv_deriv_nonneg_of_isLocalMin hcont0 hloc
    rw [h2nd.deriv] at hnn
    have hidx : geodesicIndexForm I (F 0) (variationField I F) (variationField I F) 0 1 =
        -(∫ t in (0 : ℝ)..1, κ i t) := by
      have htot_eq : EqOn (fun t ↦ TotalSpace.mk' E (F 0 t) (variationField I F t))
          (fun t ↦ TotalSpace.mk' E (η t)
            (geodesicParallelSection hη_Icc zero_le_one (bOrth₀ i : TangentSpace I (η 0)) t))
          (uIcc 0 1) := fun t ht ↦ by
        have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht
        dsimp only; rw [hF_var t ht', hEi_Icc t ht']
      rw [geodesicIndexForm_congr_totalSpace htot_eq htot_eq, geodesicIndexForm_def,
        uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [alongCurveWithin_geodesicParallelSection hη_Icc zero_le_one _
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht), inner_zero_left, zero_sub]
    have hacc_bdy : ∀ {t : ℝ} {r : M} (hr : η t = r) {γ : ℝ → M} (hγ0 : γ 0 = r)
        (hev : (fun s ↦ F s t) =ᶠ[𝓝 (0 : ℝ)] γ),
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s t) 0)
          (curveVelocity I (F 0) t) =
        inner ℝ (tangentSpaceEqEquiv (I := I) hγ0 (acceleration (leviCivitaConnection I M) γ 0))
          (tangentSpaceEqEquiv (I := I) hr (curveVelocity I η t)) := by
      intro t r hr γ hγ0 hev
      have hcast : ∀ (g : ℝ → M) (hg : g = η) (a : TangentSpace I (g t)),
          TotalSpace.mk' E (g t) a =
            TotalSpace.mk' E (γ 0) (acceleration (leviCivitaConnection I M) γ 0) →
          inner ℝ a (curveVelocity I g t) =
            inner ℝ (tangentSpaceEqEquiv (I := I) hγ0
              (acceleration (leviCivitaConnection I M) γ 0))
              (tangentSpaceEqEquiv (I := I) hr (curveVelocity I η t)) := by
        rintro g rfl a ha
        have htot : TotalSpace.mk' E r (tangentSpaceEqEquiv (I := I) hr a) =
            TotalSpace.mk' E r (tangentSpaceEqEquiv (I := I) hγ0
              (acceleration (leviCivitaConnection I M) γ 0)) := by
          rw [totalSpace_mk_tangentSpaceEqEquiv, totalSpace_mk_tangentSpaceEqEquiv]; exact ha
        rw [← (tangentSpaceEqEquiv (I := I) hr).inner_map_map, TotalSpace.mk_inj.mp htot]
      exact hcast (F 0) hF0 _ (acceleration_eq_of_eventuallyEq (I := I) hev)
    have hacc_left := (hacc_bdy hη0 (show α 0 = p by simp [α, p]) hF_left).trans
      (inner_acceleration_maximalGeodesic_eq_immersionSecondFundamentalFormDiag
        (𝓡 (n - 1)) I f₁ x₀ (b₁ i) hη0_orth)
    have hacc_right := (hacc_bdy hη1 (show β 0 = q by simp [β, q]) hF_right).trans
      (inner_acceleration_maximalGeodesic_eq_immersionSecondFundamentalFormDiag
        (𝓡 (n - 1)) I f₂ y₀ (b₂ i) hη1_orth)
    rwa [hidx, hacc_left, hacc_right] at hnn
  -- Sum over i: boundary terms vanish by minimality, curvature trace gives -∫ Ric(η', η') < 0
  have hsum_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hsecond_each i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_nn
  have hbdy₁ : ∑ i, inner ℝ (immersionSecondFundamentalFormDiag (𝓡 (n - 1)) I f₁ x₀ (b₁ i))
      (e₀ (curveVelocity I η 0)) = 0 := by
    rw [← sum_inner, ← immersionMeanCurvature_def, hH₁ x₀, inner_zero_left]
  have hbdy₂ : ∑ i, inner ℝ (immersionSecondFundamentalFormDiag (𝓡 (n - 1)) I f₂ y₀ (b₂ i))
      (e₁ (curveVelocity I η 1)) = 0 := by
    rw [← sum_inner, sum_immersionSecondFundamentalFormDiag_eq_immersionMeanCurvature (𝓡 (n - 1)) I
      (hf₂.contMDiff.of_le (by simp)).contMDiffAt b₂, hH₂ y₀, inner_zero_left]
  rw [hbdy₁, hbdy₂, add_zero, sub_zero] at hsum_nn
  have hvel_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (η t) (curveVelocityWithin I η (Icc 0 1) t)) (Icc 0 1) :=
    hη_Icc.contMDiffOn_curveVelocityLiftWithin_infty.congr fun t _ ↦
      (curveVelocityLiftWithin_apply η (Icc 0 1) t).symm
  have hcurv_cont : ∀ i, ContinuousOn (κ i) (Icc 0 1) := fun i ↦ by
    have hsec := contMDiffOn_geodesicParallelSection hη_Icc zero_le_one
      (bOrth₀ i : TangentSpace I (η 0))
    have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M)
      hsec hvel_smooth hvel_smooth
    exact ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x)
      hR.continuousOn hsec.continuousOn
  have hsum_int :
      ∑ i, ∫ t in (0 : ℝ)..1, κ i t =
      ∫ t in (0 : ℝ)..1,
        (leviCivitaConnection I M).ricciTensor (η t)
          (curveVelocityWithin I η (Icc 0 1) t) (curveVelocityWithin I η (Icc 0 1) t) := by
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦
      (hcurv_cont i).intervalIntegrable_of_Icc zero_le_one]
    exact intervalIntegral.integral_congr fun t ht ↦
      sum_curvatureTensor_parallel_eq_ricciTensor hη_Icc bOrth₀
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
  have hsum_cont : ∀ s : Finset (Fin (Module.finrank ℝ (TangentSpace (𝓡 (n - 1)) x₀))),
      ContinuousOn (fun t ↦ ∑ i ∈ s, κ i t) (Icc 0 1) := by
    classical
    exact Finset.induction continuousOn_const fun a s ha ih ↦
      ((hcurv_cont a).add ih).congr fun t _ ↦ by simp only [Finset.sum_insert ha, Pi.add_apply]
  have hRic_cont : ContinuousOn (fun t ↦
      (leviCivitaConnection I M).ricciTensor (η t)
        (curveVelocityWithin I η (Icc 0 1) t) (curveVelocityWithin I η (Icc 0 1) t))
      (Icc 0 1) :=
    (hsum_cont Finset.univ).congr fun t ht ↦
      (sum_curvatureTensor_parallel_eq_ricciTensor hη_Icc bOrth₀ ht).symm
  have hRic_pos : 0 < ∫ t in (0 : ℝ)..1,
      (leviCivitaConnection I M).ricciTensor (η t)
        (curveVelocityWithin I η (Icc 0 1) t) (curveVelocityWithin I η (Icc 0 1) t) :=
    intervalIntegral.integral_pos zero_lt_one hRic_cont
      (fun t ht ↦ (hRic (η t) _ (hvel_Icc t ⟨ht.1.le, ht.2⟩ ▸ hη_vel_ne t)).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
        hRic (η (1 / 2)) _ (hvel_Icc (1 / 2) ⟨by norm_num, by norm_num⟩ ▸ hη_vel_ne (1 / 2))⟩
  rw [hsum_int] at hsum_nn
  linarith

/-- **Frankel's Intersection Theorem.** On a compact connected boundaryless smooth Riemannian
`n`-manifold (`n ≥ 2`) with strictly positive Ricci curvature, any two closed embedded minimal
hypersurfaces intersect. -/
theorem not_disjoint_of_isClosedMinimalSubmanifold_ricci_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn2 : 2 ≤ n)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor x v v)
    {S₁ S₂ : Set M}
    (hS₁ : IsClosedMinimalSubmanifold I M (n - 1) S₁)
    (hS₂ : IsClosedMinimalSubmanifold I M (n - 1) S₂) :
    (S₁ ∩ S₂).Nonempty := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  exact not_disjoint_of_isClosedMinimalSubmanifold_ricci_pos_metric hn hn2 hRic hS₁ hS₂

/-! ### 4. Connectedness of closed minimal hypersurfaces and focal-free metric tubes -/

/-- **Connectedness of closed minimal hypersurfaces under positive Ricci curvature.** On a compact
connected boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with strictly positive Ricci
curvature, every closed embedded minimal hypersurface is connected. -/
theorem isConnected_of_isClosedMinimalSubmanifold_ricci_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn2 : 2 ≤ n)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor x v v)
    {S : Set M} (hS : IsClosedMinimalSubmanifold I M (n - 1) S) :
    IsConnected S := by
  rw [isClosedMinimalSubmanifold_iff] at hS
  rcases hS with ⟨X, _, _, _, _, _, _, _, _, f, hf, rfl, hH⟩
  suffices hconn : PreconnectedSpace X from by
    have : ConnectedSpace X := ⟨inferInstance⟩
    exact isConnected_range hf.contMDiff.continuous
  rw [preconnectedSpace_iff_clopen]
  intro U hU
  by_contra hnot
  push Not at hnot
  obtain ⟨hU_ne, hU_ne_univ⟩ := hnot
  have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hU_ne_univ
  have hS₁ := isClosedMinimalSubmanifold_image_clopen hf hH hU hU_ne
  have hS₂ := isClosedMinimalSubmanifold_image_clopen hf hH hU.compl hUc_ne
  obtain ⟨y, ⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩ :=
    not_disjoint_of_isClosedMinimalSubmanifold_ricci_pos hn hn2 hRic hS₁ hS₂
  have hx_eq : x₁ = x₂ := hf.isSmoothEmbedding.isEmbedding.injective (hy₁.trans hy₂.symm)
  exact hx₂ (hx_eq ▸ hx₁)

/-- A focal-free open metric tube around any connected subset `S` is connected. -/
theorem isConnected_openMetricTube_of_isConnected_of_isFocalFreeTubeRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {S : Set M} {δ : ℝ} (hS : IsConnected S)
    (hff : IsFocalFreeTubeRadius I M S δ) :
    IsConnected (openMetricTube M S δ) := by
  rw [isFocalFreeTubeRadius_iff] at hff
  obtain ⟨hδ_pos, -, -, -, hff_curves⟩ := hff
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  have hS_sub : S ⊆ openMetricTube M S δ := subset_openMetricTube hδ_pos
  refine ⟨⟨p₀, hS_sub hp₀⟩, ?_⟩
  have hconn_pt : ∀ x ∈ openMetricTube M S δ,
      ∃ C : Set M, IsPreconnected C ∧ C ⊆ openMetricTube M S δ ∧ p₀ ∈ C ∧ x ∈ C := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact ⟨S, hS.isPreconnected, hS_sub, hp₀, hxS⟩
    · obtain ⟨γ, -, hγ0, hγx, hγ_cd, hγ_dist, -, -, -, -⟩ := hff_curves x ⟨hx, hxS⟩
      set r := Metric.infDist x S
      have hr_nn : 0 ≤ r := Metric.infDist_nonneg
      have hr_lt : r < δ := mem_openMetricTube.mp hx
      have hIcc_sub : Icc 0 r ⊆ Ico 0 δ := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hr_lt⟩
      have hγ_conn : IsPreconnected (γ '' Icc 0 r) :=
        isPreconnected_Icc.image γ (hγ_cd.continuousOn.mono hIcc_sub)
      have hγ_sub : γ '' Icc 0 r ⊆ openMetricTube M S δ := by
        rintro _ ⟨s, hs, rfl⟩
        rw [mem_openMetricTube, hγ_dist s (hIcc_sub hs)]
        exact hs.2.trans_lt hr_lt
      refine ⟨S ∪ γ '' Icc 0 r,
        hS.isPreconnected.union' ⟨γ 0, hγ0, ⟨0, ⟨le_rfl, hr_nn⟩, rfl⟩⟩ hγ_conn,
        Set.union_subset hS_sub hγ_sub, Or.inl hp₀,
        Or.inr ⟨r, ⟨hr_nn, le_rfl⟩, hγx⟩⟩
  have hunion : openMetricTube M S δ =
      ⋃ x : openMetricTube M S δ, (hconn_pt x.1 x.2).choose := by
    ext x; simp only [Set.mem_iUnion]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, (hconn_pt x hx).choose_spec.2.2.2⟩,
      fun ⟨y, hy⟩ ↦ (hconn_pt y.1 y.2).choose_spec.2.1 hy⟩
  rw [hunion]
  exact isPreconnected_iUnion
    ⟨p₀, Set.mem_iInter.mpr fun x ↦ (hconn_pt x.1 x.2).choose_spec.2.2.1⟩
    (fun x ↦ (hconn_pt x.1 x.2).choose_spec.1)

/-- Under strictly positive Ricci curvature on a compact connected boundaryless smooth Riemannian
`n`-manifold (`n ≥ 2`), every focal-free open metric tube around a closed embedded minimal
hypersurface is connected. -/
theorem isConnected_openMetricTube_of_isFocalFreeTubeRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn2 : 2 ≤ n)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor x v v)
    {S : Set M} (hS : IsClosedMinimalSubmanifold I M (n - 1) S)
    {δ : ℝ} (hff : IsFocalFreeTubeRadius I M S δ) :
    IsConnected (openMetricTube M S δ) :=
  isConnected_openMetricTube_of_isConnected_of_isFocalFreeTubeRadius
    (isConnected_of_isClosedMinimalSubmanifold_ricci_pos hn hn2 hRic hS) hff

/-- Under the hypotheses of `isConnected_openMetricTube_of_isFocalFreeTubeRadius`, the connected
component of any point `x₀ ∈ openMetricTube M S δ` is the entire open metric tube. -/
theorem connectedComponentIn_openMetricTube_eq_self_of_isFocalFreeTubeRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hn2 : 2 ≤ n)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor x v v)
    {S : Set M} (hS : IsClosedMinimalSubmanifold I M (n - 1) S)
    {δ : ℝ} (hff : IsFocalFreeTubeRadius I M S δ)
    {x₀ : M} (hx₀ : x₀ ∈ openMetricTube M S δ) :
    connectedComponentIn (openMetricTube M S δ) x₀ = openMetricTube M S δ :=
  Set.Subset.antisymm (connectedComponentIn_subset _ _)
    ((isConnected_openMetricTube_of_isFocalFreeTubeRadius hn hn2 hRic hS
      hff).isPreconnected.subset_connectedComponentIn hx₀ Subset.rfl)

end FrankelTheorem

/-! ### 5. Non-vacuity witness on round spheres and sharpness counterexample on flat 2-torus -/

section ConcreteWitnesses

/-- **Positive witness under standard Lean axioms on round unit spheres `S^{n+1}` (`n ≥ 1`).** Any
two equatorial
hyperspheres in `S^{n+1}` intersect, and every equatorial hypersphere is connected, witnessed via
Frankel's theorem and `isConnected_of_isClosedMinimalSubmanifold_ricci_pos`. -/
theorem equatorSet_inter_nonempty_and_isConnected {n : ℕ} (hn : 1 ≤ n)
    {v₁ v₂ : EuclideanSpace ℝ (Fin (n + 2))} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    (equatorSet v₁ ∩ equatorSet v₂).Nonempty ∧ IsConnected (equatorSet v₁) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hconn : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 2))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n + 2)
    exact isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  have hRic : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (w : TangentSpace (𝓡 (n + 1)) x), w ≠ 0 →
      0 < (leviCivitaConnection (𝓡 (n + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)).ricciTensor x w w := by
    intro x w hw
    rw [TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin (n + 2))) (n := n + 1) x w w,
      real_inner_self_eq_norm_sq]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact_mod_cast (by omega : 0 < n)
    exact mul_pos hn_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))
  have hS₁ := (isClosedConnectedMinimalSubmanifold_equatorSet hn hv₁).isClosedMinimalSubmanifold
  have hS₂ := (isClosedConnectedMinimalSubmanifold_equatorSet hn hv₂).isClosedMinimalSubmanifold
  exact ⟨not_disjoint_of_isClosedMinimalSubmanifold_ricci_pos
      (n := n + 1) finrank_euclideanSpace_fin (by omega) hRic hS₁ hS₂,
    isConnected_of_isClosedMinimalSubmanifold_ricci_pos
      (n := n + 1) finrank_euclideanSpace_fin (by omega) hRic hS₁⟩

private theorem isClosedMinimalSubmanifold_prod_slice_circle
    (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    IsClosedMinimalSubmanifold ((𝓡 1).prod (𝓡 1)) (S1 × S1) (2 - 1) ({p₀} ×ˢ Set.univ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let f : S1 → S1 × S1 := fun y ↦ (p₀, y)
  have hf_cd : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ f := contMDiff_const.prodMk contMDiff_id
  have hf_mfderiv : ∀ (y : S1) (w : TangentSpace (𝓡 1) y),
      tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) (f y)
        (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) f y w) = (0, w) := fun y w ↦ by
    have h1 := mfderiv_prodMk (I := 𝓡 1) (I' := 𝓡 1) (I'' := 𝓡 1)
      (x := y) (f := fun _ : S1 ↦ p₀) (g := id)
      (mdifferentiableAt_const (c := p₀)) mdifferentiableAt_id
    change tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) (f y)
      (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z ↦ (p₀, id z)) y w) = (0, w)
    rw [h1, tangentSpaceProdEquiv_apply, mfderiv_const, mfderiv_id]; rfl
  have hf_iso : IsIsometricImmersion (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ f := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hf_cd, fun y w₁ w₂ ↦ ?_⟩
    rw [inner_tangentSpace_prod, hf_mfderiv y w₁, hf_mfderiv y w₂, inner_zero_left, zero_add]
  have hf_emb : IsIsometricEmbedding (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ f :=
    isIsometricEmbedding_of_isIsometricImmersion_of_injective hf_iso
      (fun _ _ h ↦ congrArg Prod.snd h)
  have hrange : Set.range f = ({p₀} ×ˢ Set.univ : Set (S1 × S1)) := by
    ext ⟨a, b⟩
    simp only [f, Set.mem_range, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    exact ⟨fun ⟨y, hy⟩ ↦ (congrArg Prod.fst hy).symm, fun ha ↦ ⟨b, Prod.ext ha.symm rfl⟩⟩
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ (p₀ : EuclideanSpace ℝ (Fin 2))
  let R := K.reflection
  let Φ₁ := LinearIsometryEquiv.unitSphereRiemannianIsometry (n := 1) (k := 1) R
  let Φ := Φ₁.prodCongr (RiemannianIsometry.refl (𝓡 1) S1)
  have hΦ_apply : ∀ z : S1 × S1, Φ z = (Φ₁ z.1, z.2) := fun z ↦ by
    rw [RiemannianIsometry.prodCongr_apply, RiemannianIsometry.refl_apply]
  have hΦ₁p₀ : Φ₁ p₀ = p₀ := Subtype.ext <| by
    rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hΦ_fix : ∀ y : S1, Φ (f y) = f y := fun y ↦ by
    rw [hΦ_apply, show (f y).1 = p₀ from rfl, hΦ₁p₀]
  have hH : ∀ y : S1, immersionMeanCurvature (𝓡 1) ((𝓡 1).prod (𝓡 1)) f y = 0 := fun y ↦ by
    have hfin1 : Module.finrank ℝ (TangentSpace (𝓡 1) p₀) = 1 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    let u₀ : TangentSpace (𝓡 1) p₀ :=
      stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) p₀) ⟨0, by omega⟩
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      have h1 := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) p₀)).orthonormal.1 ⟨0, by omega⟩
      change ‖u₀‖ = 1 at h1; rw [h0, norm_zero] at h1; norm_num at h1
    let ν₀ : TangentSpace ((𝓡 1).prod (𝓡 1)) (f y) :=
      (tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) (f y)).symm (u₀, 0)
    have hν₀_ne : ν₀ ≠ 0 := fun h0 ↦ hu₀_ne <| by
      have h1 := congrArg (fun z ↦ (tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) (f y) z).1) h0
      dsimp only [ν₀] at h1
      rw [tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_symm_apply, map_zero] at h1; exact h1
    have hν₀_mem : ν₀ ∈ (LinearMap.range (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) f y).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
      change inner ℝ (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) f y w) ν₀ = 0
      rw [inner_tangentSpace_prod, hf_mfderiv y w]; dsimp only [ν₀]
      rw [tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_symm_apply]; simp
    have hΦ₁_neg : mfderiv (𝓡 1) (𝓡 1) Φ₁ p₀ u₀ = -u₀ := by
      apply injective_mvfderiv_subtypeVal_sphere p₀
      have hstep := LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv
        (n := 1) (k := 1) R p₀ u₀
      rw [← LinearIsometryEquiv.coe_unitSphereRiemannianIsometry (n := 1) (k := 1) R,
        hΦ₁p₀] at hstep
      have hu_orth : mvfderiv (𝓡 1) Subtype.val p₀ u₀ ∈ Kᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hsp := (TauCeti.sphereTangentEquiv p₀ u₀).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hsp
        rwa [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply]
      exact hstep.trans (by
        rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hu_orth, map_neg])
    have hν₀_neg : mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) Φ (f y) ν₀ = -ν₀ := by
      have hΦ_eq : (Φ : S1 × S1 → S1 × S1) = Prod.map Φ₁ id := funext hΦ_apply
      have h1 := mfderiv_prodMap_apply (I := 𝓡 1) (I' := 𝓡 1) (J := 𝓡 1) (J' := 𝓡 1)
        (f := Φ₁) (g := id) (p := (p₀, y))
        (Φ₁.mdifferentiableAt p₀) mdifferentiableAt_id (u₀, 0)
      dsimp only at h1
      change mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) Φ (p₀, y)
        ((tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) (p₀, y)).symm (u₀, 0)) = -ν₀
      rw [hΦ_eq, h1, hΦ₁_neg, hΦ₁p₀, mfderiv_id, ContinuousLinearMap.id_apply]
      change (tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓡 1) (p₀, y)).symm (-u₀, 0) = -ν₀
      rw [show (-u₀, (0 : TangentSpace (𝓡 1) y)) = -(u₀, 0) from Prod.ext rfl neg_zero.symm,
        map_neg]
    exact immersionMeanCurvature_eq_zero_of_reflection_codim_one (𝓡 1) ((𝓡 1).prod (𝓡 1))
      Φ.isLocalRiemannianIsometry (hf_emb.contMDiff.of_le (by simp)) hΦ_fix
      (hf_emb.isIsometricImmersion.mfderiv_injective y)
      (by simp [Module.finrank_prod]) hν₀_mem hν₀_ne hν₀_neg
  have hne : Nonempty S1 := ⟨p₀⟩
  exact isClosedMinimalSubmanifold_of_isIsometricEmbedding hf_emb hrange hH

/-- **Sharpness counterexample at `Ric = 0` on the flat 2-torus `S¹ × S¹`.** The compact connected
flat 2-manifold `S¹ × S¹` has identically vanishing Ricci curvature (`Ric = 0`, hence `Ric ≥ 0`)
and contains two disjoint closed embedded minimal hypersurfaces (`{p₁} × S¹` and `{p₂} × S¹`),
showing that strict Ricci positivity in Frankel's theorem cannot be weakened to `Ric ≥ 0`. -/
theorem exists_disjoint_isClosedMinimalSubmanifold_ricci_eq_zero_torus :
    let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let I2 := (𝓡 1).prod (𝓡 1)
    (∀ (p : S1 × S1) (v : TangentSpace I2 p),
      (leviCivitaConnection I2 (S1 × S1)).ricciTensor p v v = 0) ∧
    ∃ S₁ S₂ : Set (S1 × S1),
      IsClosedMinimalSubmanifold I2 (S1 × S1) (2 - 1) S₁ ∧
      IsClosedMinimalSubmanifold I2 (S1 × S1) (2 - 1) S₂ ∧
      Disjoint S₁ S₂ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let I2 := (𝓡 1).prod (𝓡 1)
  refine ⟨fun p v ↦ ?_, ?_⟩
  · rw [ricciTensor_leviCivitaConnection_prod,
      (leviCivitaConnection (𝓡 1) S1).ricciTensor_eq_zero_of_finrank_le_one p.1
        (by rw [finrank_euclideanSpace_fin]),
      (leviCivitaConnection (𝓡 1) S1).ricciTensor_eq_zero_of_finrank_le_one p.2
        (by rw [finrank_euclideanSpace_fin])]
    simp
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let p₁ : S1 := ⟨e₀, mem_sphere_zero_iff_norm.mpr (by simp [e₀])⟩
    let p₂ : S1 := ⟨-e₀, mem_sphere_zero_iff_norm.mpr (by simp [e₀])⟩
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
      have h0 := congrArg (fun z : S1 ↦ z.1.ofLp 0) h; simp [p₁, p₂, e₀] at h0; linarith
    refine ⟨{p₁} ×ˢ Set.univ, {p₂} ×ˢ Set.univ,
      isClosedMinimalSubmanifold_prod_slice_circle p₁,
      isClosedMinimalSubmanifold_prod_slice_circle p₂, ?_⟩
    rw [Set.disjoint_left]; rintro ⟨a, b⟩ ⟨ha₁, -⟩ ⟨ha₂, -⟩; exact hp₁₂ (ha₁.symm.trans ha₂)

end ConcreteWitnesses

end TauCeti.Manifold

end
