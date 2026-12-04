/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BusemannRegularity
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Ricci
import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Killing.Flow
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

/-!
# Isometric Splitting from a Parallel Unit Gradient Field

This module completes the proof of the Cheeger–Gromoll splitting theorem
(`TauCeti.cheegerGromoll_splitting_proof`): given a smooth function `b : M → ℝ` with unit-length
parallel gradient on a complete, connected, Hausdorff, boundaryless `(n + 1)`-dimensional
Riemannian manifold `(M, g)` with `Ric ≥ 0`, the flow `ψ` of the parallel Killing field `X = -∇b`
is globally defined, translates `b` at unit speed, and produces a smooth Riemannian isometry
`Φ : ℝ × N ≃ M` where `N = b⁻¹(0)` carries the pullback metric modelled on
`EuclideanSpace ℝ (Fin n)`.

## Main results
* `TauCeti.cheegerGromoll_splitting_proof`: pure-proof under standard Lean axioms of the
  Cheeger–Gromoll splitting theorem.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti

universe u

/-! ### 1. Geodesic lines, parallel unit gradient flow, and product distance helpers -/

section ProductSliceHelpers

/-- Wrapper around the zero level set `{x : M // b x = 0}` carrying the
`EuclideanSpace ℝ (Fin n)`-modelled manifold structure and pullback Riemannian metric without
conflicting with the `Fin n → ℝ`-modelled regular-level atlas on the subtype. -/
private structure ZeroLevelSlice {M : Type u} (b : M → ℝ) : Type u where
  toSubtype : {x : M // b x = 0}

private instance instTopologicalSpaceZeroLevelSlice {M : Type u} [TopologicalSpace M]
    {b : M → ℝ} : TopologicalSpace (ZeroLevelSlice b) :=
  TopologicalSpace.induced ZeroLevelSlice.toSubtype inferInstance

private def zeroLevelSliceHomeomorph {M : Type u} [TopologicalSpace M] (b : M → ℝ) :
    ZeroLevelSlice b ≃ₜ {x : M // b x = 0} where
  toFun := ZeroLevelSlice.toSubtype
  invFun := ZeroLevelSlice.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- On any Riemannian product `ℝ × N`, the slice `y ↦ (0, y)` preserves `riemannianEDist`. -/
private theorem riemannianEDist_prod_zero_mk
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] (y₁ y₂ : N) :
    riemannianEDist (𝓘(ℝ, ℝ).prod J) ((0 : ℝ), y₁) ((0 : ℝ), y₂) =
      riemannianEDist J y₁ y₂ := by
  apply le_antisymm
  · refine le_riemannianEDist_of_forall_le_pathELength fun c h0 h1 hc ↦ ?_
    let cLift : ℝ → ℝ × N := fun u ↦ ((0 : ℝ), c u)
    have hLift_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) 1 cLift (Icc 0 1) :=
      contMDiffOn_const.prodMk hc
    refine (riemannianEDist_le_pathELength (I := 𝓘(ℝ, ℝ).prod J)
      (x := ((0 : ℝ), y₁)) (y := ((0 : ℝ), y₂)) hLift_sm
      (by simp [cLift, h0]) (by simp [cLift, h1]) zero_le_one).trans_eq ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hcu : MDifferentiableAt 𝓘(ℝ, ℝ) J c u :=
      (hc.contMDiffAt (Icc_mem_nhds hu.1 hu.2)).mdifferentiableAt one_ne_zero
    have hprod := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) u).prodMk
      hcu.hasMFDerivAt
    have hpair : tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (cLift u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) cLift u (1 : TangentSpace 𝓘(ℝ, ℝ) u)) =
        ((0 : TangentSpace 𝓘(ℝ, ℝ) (cLift u).1),
          mfderiv 𝓘(ℝ, ℝ) J c u (1 : TangentSpace 𝓘(ℝ, ℝ) u)) := by
      rw [tangentSpaceProdEquiv_apply, hprod.mfderiv]
      rfl
    change ‖mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) cLift u (1 : TangentSpace 𝓘(ℝ, ℝ) u)‖ₑ =
      ‖mfderiv 𝓘(ℝ, ℝ) J c u (1 : TangentSpace 𝓘(ℝ, ℝ) u)‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, norm_eq_sqrt_real_inner, inner_tangentSpace_prod, hpair,
      inner_zero_left, zero_add, ← norm_eq_sqrt_real_inner]
  · refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    have hdist_le : riemannianEDist J y₁ y₂ ≤ pathELength J (Prod.snd ∘ γ) 0 1 :=
      riemannianEDist_le_pathELength (I := J) (x := y₁) (y := y₂)
        (contMDiff_snd.comp_contMDiffOn hγ) (by simp [h0]) (by simp [h1]) zero_le_one
    refine hdist_le.trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
    have hγu : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ u :=
      (hγ.contMDiffAt (Icc_mem_nhds hu.1 hu.2)).mdifferentiableAt one_ne_zero
    have hsnd_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) J Prod.snd (γ u) :=
      (contMDiff_snd (n := ∞)).mdifferentiable (by simp) (γ u)
    have hchain : mfderiv 𝓘(ℝ, ℝ) J (Prod.snd ∘ γ) u (1 : TangentSpace 𝓘(ℝ, ℝ) u) =
        (tangentSpaceProdEquiv (γ u)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ u (1 : TangentSpace 𝓘(ℝ, ℝ) u))).2 := by
      rw [mfderiv_comp_apply u hsnd_diff hγu, mfderiv_snd, tangentSpaceProdEquiv_apply]
      rfl
    change ‖mfderiv 𝓘(ℝ, ℝ) J (Prod.snd ∘ γ) u (1 : TangentSpace 𝓘(ℝ, ℝ) u)‖ₑ ≤
      ‖mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ u (1 : TangentSpace 𝓘(ℝ, ℝ) u)‖ₑ
    rw [hchain, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    set v := mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ u (1 : TangentSpace 𝓘(ℝ, ℝ) u)
    have hsq : ‖(tangentSpaceProdEquiv (γ u) v).2‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_tangentSpace_prod,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖(tangentSpaceProdEquiv (γ u) v).1‖]
    nlinarith [norm_nonneg (tangentSpaceProdEquiv (γ u) v).2, norm_nonneg v]

/-- If `ℝ × N` is geodesically complete, then every sequence in `N` that is Cauchy for
`riemannianEDist (𝓡 n)` converges in `N`. -/
private theorem tendsto_of_cauchy_riemannianEDist_of_prod_complete
    {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [T2Space N] [ConnectedSpace N] [IsManifold (𝓡 n) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y)]
    (hcomp : ∀ p : ℝ × N, IsGeodesicallyCompleteAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × N) p)
    (u : ℕ → N)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m ≥ K, ∀ k ≥ K,
      riemannianEDist (𝓡 n) (u m) (u k) < ENNReal.ofReal ε) :
    ∃ y : N, Tendsto u atTop (𝓝 y) := by
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  let _ : IsContinuousRiemannianBundle (ℝ × EuclideanSpace ℝ (Fin n))
      (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, ℝ).prod (𝓡 n)) (n := ∞)
  let _ : LocallyCompactSpace (ℝ × N) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓘(ℝ, ℝ).prod (𝓡 n))
  let _ : MetricSpace (ℝ × N) := MetricSpace.ofRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × N)
  obtain ⟨y₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
  have hComplete : CompleteSpace (ℝ × N) :=
    (completeSpace_iff_isGeodesicallyCompleteAt (I := 𝓘(ℝ, ℝ).prod (𝓡 n))
      ((0 : ℝ), y₀)).mpr (hcomp ((0 : ℝ), y₀))
  have hCauchy : CauchySeq (fun k : ℕ ↦ ((0 : ℝ), u k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := hu ε hε
    refine ⟨K, fun m hm k hk ↦ ?_⟩
    have hed : edist ((0 : ℝ), u m) ((0 : ℝ), u k) < ENNReal.ofReal ε := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ).prod (𝓡 n)), riemannianEDist_prod_zero_mk]
      exact hK m hm k hk
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hed
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨p.2, continuous_snd.continuousAt.tendsto.comp hp⟩

/-- Geodesic completeness of `ℝ × N` descends to geodesic completeness of `N`. -/
private theorem forall_isGeodesicallyCompleteAt_of_prod_complete
    {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [T2Space N] [ConnectedSpace N] [IsManifold (𝓡 n) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y)]
    (hcomp : ∀ p : ℝ × N, IsGeodesicallyCompleteAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × N) p) :
    ∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y := by
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  let _ : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  let _ : MetricSpace N := MetricSpace.ofRiemannianMetric (𝓡 n) N
  have hCompleteN : CompleteSpace N := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    refine tendsto_of_cauchy_riemannianEDist_of_prod_complete hcomp u fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨K, fun m hm k hk ↦ ?_⟩
    rw [← IsRiemannianManifold.out (I := 𝓡 n), edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (hK m hm k hk)
  exact fun y ↦ isGeodesicallyCompleteAt_of_completeSpace y

end ProductSliceHelpers

/-! ### 2. Parallel unit vector field flow and isometric splitting -/

section ParallelFlowSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [ConnectedSpace M] in
/-- A globally distance-minimizing curve `γ : ℝ → M` is a smooth all-time geodesic with unit speed
everywhere. -/
private theorem isGeodesicCurve_and_norm_curveVelocity_of_dist_eq_abs
    {γ : ℝ → M} (hγ : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) :
    IsGeodesicCurve I γ ∧ ∀ t₀ : ℝ, ‖curveVelocity I γ t₀‖ = 1 := by
  have hgeo : IsGeodesicCurve I γ := by
    have hloc : ∀ t₀ : ℝ, ∃ δ > 0, IsGeodesicCurveOn I γ (Ioo (t₀ - δ) (t₀ + δ)) := fun t₀ ↦ by
      let η : ℝ → M := fun s ↦ γ (t₀ + s)
      have hη_dist : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          dist (η s) (η t) = |s - t| := fun s _ t _ ↦ by
        simpa only [η, show t₀ + s - (t₀ + t) = s - t by ring] using hγ (t₀ + s) (t₀ + t)
      obtain ⟨v, -, heq⟩ := exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs
        (I := I) zero_lt_one hη_dist
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
        (Filter.eventually_and.mpr
          ⟨heq, (isOpen_geodesicInterval (I := I) (M := M)).mem_nhds
            zero_mem_geodesicInterval⟩)
      have hgeo_η : IsGeodesicCurveOn I η (Ioo (-δ) δ) := by
        have hmax := (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) (η 0)
          v).isGeodesicCurveOn
        have hsub : Ioo (-δ) δ ⊆ geodesicInterval I M (η 0) v := fun s hs ↦
          (hδ_sub (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)).2
        refine (hmax.mono (uniqueDiffOn_Ioo (-δ) δ) hsub).congr fun s hs ↦ ?_
        exact (hδ_sub (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)).1.trans
          (riemannianExp_smul (η 0) v s)
      refine ⟨δ, hδ, (hgeo_η.comp_affine 1 (-t₀) (uniqueDiffOn_Ioo (t₀ - δ) (t₀ + δ))
        fun t ht ↦ by
          simp only [one_mul, mem_Ioo] at ht ⊢
          constructor <;> linarith [ht.1, ht.2]) |>.congr fun t _ ↦ by simp [η]⟩
    rw [isGeodesicCurve_iff]
    refine ⟨fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
    · obtain ⟨δ, hδ, hgc⟩ := hloc t₀
      exact (hgc.contMDiffOn.contMDiffAt
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).contMDiffWithinAt
    · obtain ⟨δ, hδ, hgc⟩ := hloc t₀
      exact ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mp hgc).2 t₀
        ⟨by linarith, by linarith⟩
  refine ⟨hgeo, fun t₀ ↦ ?_⟩
  let η : ℝ → M := fun s ↦ γ (t₀ + s)
  have hη_dist : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, dist (η s) (η t) = |s - t| :=
    fun s _ t _ ↦ by
      simpa only [η, show t₀ + s - (t₀ + t) = s - t by ring] using hγ (t₀ + s) (t₀ + t)
  have hη_norm : ‖curveVelocity I η 0‖ = 1 :=
    norm_curveVelocity_eq_one_of_dist_eq_abs (I := I) zero_lt_one hη_dist
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t₀ + 0) :=
    ((isGeodesicCurveOn_univ.mpr hgeo).contMDiffOn.mdifferentiableOn
      (by norm_num) (t₀ + 0) (mem_univ _)).mdifferentiableAt univ_mem
  have hd : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t₀
  have hcomp : TotalSpace.mk' E (η 0) (curveVelocity I η 0) =
      TotalSpace.mk' E (γ t₀) (curveVelocity I γ t₀) := by
    change TotalSpace.mk' E ((γ ∘ fun s ↦ t₀ + s) 0)
      (curveVelocity I (γ ∘ fun s ↦ t₀ + s) 0) = _
    rw [curveVelocity_comp hd hγ_diff, one_smul, Function.comp_apply]
    exact congrArg (fun r : ℝ ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) (add_zero t₀)
  exact (congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hcomp).symm.trans hη_norm

omit [ConnectedSpace M] [IsRiemannianManifold I M] in
/-- A smooth parallel vector field on a geodesically complete manifold is complete: its integral
curve through `x` is the maximal geodesic `maximalGeodesic I M x (X x)`. -/
private theorem isCompleteVectorField_of_parallel
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {X : (x : M) → TangentSpace I x}
    (hX_sm : CMDiff ∞ (T% X))
    (hX_par : ∀ (x : M) (v : TangentSpace I x), (leviCivitaConnection I M) X x v = 0) :
    IsCompleteVectorField X := by
  refine isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦ ?_
  let η : ℝ → M := maximalGeodesic I M x (X x)
  have hdom : geodesicInterval I M x (X x) = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp x), preimage_univ]
  have hgeo_from := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x (X x)
  have hgeo_univ : IsGeodesicCurveOn I η univ := hdom ▸ hgeo_from.isGeodesicCurveOn
  have hgeo : IsGeodesicCurve I η := isGeodesicCurveOn_univ.mp hgeo_univ
  have hη_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ η := hgeo.contMDiff_infty
  have hη_diff : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I η t := fun t ↦
    (hη_sm.mdifferentiable (by simp)) t
  have hη0 : η 0 = x := maximalGeodesic_zero x (X x)
  have hvel0 : curveVelocity I η 0 = X (η 0) := by
    have hS : geodesicInterval I M x (X x) ∈ 𝓝 (0 : ℝ) :=
      isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
    have hcv : curveVelocity I η 0 = curveVelocityWithin I η (geodesicInterval I M x (X x)) 0 :=
      (curveVelocityWithin_of_mem_nhds hS).symm
    have hheq : HEq (curveVelocity I η 0) (X x) := hcv ▸ hgeo_from.velocity_heq
    have hheq' : HEq (X (η 0)) (X x) := by rw [hη0]
    exact eq_of_heq (hheq.trans hheq'.symm)
  have hvel_eq : ∀ t : ℝ, curveVelocity I η t = X (η t) := fun t ↦ by
    refine (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).eq_of_alongCurve_eq_zero
      isPreconnected_univ (fun r _ ↦ hη_diff r)
      (fun r _ ↦ differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := η)
        (hη_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ r))
      (fun r _ ↦ differentiableAt_sectionCoord η (fun s ↦ X (η s))
        ((hX_sm.mdifferentiable (by simp) (η r)).comp r (hη_diff r))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (η r)))
      (fun r _ ↦ by
        rw [← acceleration_def]
        exact (isGeodesicCurve_iff.mp hgeo).2 r)
      (fun r _ ↦ by
        rw [alongCurve_pullback (leviCivitaConnection I M) η X
          (hasMFDerivAt_curveVelocity (hη_diff r)) (hX_sm.mdifferentiable (by simp) (η r))]
        exact hX_par (η r) (curveVelocity I η r))
      (mem_univ 0) (mem_univ t) hvel0
  refine ⟨η, hη0, fun t ↦ ?_⟩
  rw [← hvel_eq t]
  exact hasMFDerivAt_curveVelocity (hη_diff t)

omit [ConnectedSpace M] [IsRiemannianManifold I M] in
/-- For a regular zero level set `b⁻¹(0)` of a smooth real-valued function `b` on an
`(n + 1)`-dimensional Riemannian manifold `(M, g)`, packages `ZeroLevelSlice b` with its smooth
`n`-dimensional Euclidean-modelled manifold structure, pullback Riemannian metric, canonical
inclusion `ι : N → M`, tangent-range identification `range (dι) = ker (db)`, and smooth lifting
property. -/
private theorem exists_zeroLevelSlice_structure
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {b : M → ℝ} (hb_sm : ContMDiff I 𝓘(ℝ) ∞ b) (hreg : IsRegularValue I 𝓘(ℝ) b 0) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (ι : N → M) (e0 : {x : M // b x = 0} ≃ N),
      (∀ y : N, ι y = (e0.symm y).1) ∧
      ContMDiff (𝓡 n) I ∞ ι ∧
      (∀ y : N, (mfderiv (𝓡 n) I ι y).range = (mfderiv I 𝓘(ℝ) b (ι y)).ker) ∧
      (∀ (y : N) (w₁ w₂ : TangentSpace (𝓡 n) y),
        inner ℝ w₁ w₂ = inner ℝ (mfderiv (𝓡 n) I ι y w₁) (mfderiv (𝓡 n) I ι y w₂)) ∧
      (∀ f : M → N, ContMDiff I I ∞ (ι ∘ f) → ContMDiff I (𝓡 n) ∞ f) := by
  have hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n := by
    rw [hdim, Module.finrank_self]
    omega
  let N₀ := {x : M // b x = 0}
  let cs₀ : ChartedSpace (Fin n → ℝ) N₀ :=
    regularLevelChartedSpace (fun x _ ↦ (hb_sm x).of_le (by simp)) hreg hn
  have him₀ : @IsManifold ℝ _ (Fin n → ℝ) _ _ (Fin n → ℝ) _ 𝓘(ℝ, Fin n → ℝ) ∞ N₀ _ cs₀ :=
    isManifold_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
  let L_euc : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  let Φ_euc : (Fin n → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ), 𝓡 n⟯ EuclideanSpace ℝ (Fin n) :=
    L_euc.toDiffeomorph
  let eWrap : ZeroLevelSlice b ≃ₜ N₀ := zeroLevelSliceHomeomorph b
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ZeroLevelSlice b) :=
    let _ := cs₀
    let _ := Φ_euc.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N₀ :=
      ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) (Fin n → ℝ) N₀
    eWrap.pullbackChartedSpace
  have hManN : IsManifold (𝓡 n) ∞ (ZeroLevelSlice b) := by
    let _ := cs₀
    have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    let _ := Φ_euc.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N₀ :=
      ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) (Fin n → ℝ) N₀
    have _ : IsManifold (𝓡 n) ∞ N₀ := Φ_euc.isManifold_chartedSpaceComp N₀
    exact eWrap.pullback_isManifold (𝓡 n) ∞
  have hT2N : T2Space (ZeroLevelSlice b) := eWrap.isEmbedding.t2Space
  have hchart_lin : ∀ p : N₀, ∀ᶠ q in 𝓝 p,
      chartAt (EuclideanSpace ℝ (Fin n)) (eWrap.symm p) (eWrap.symm q) =
        L_euc (@chartAt (Fin n → ℝ) _ N₀ _ cs₀ p q) := fun _ ↦
    Filter.Eventually.of_forall fun _ ↦ rfl
  let toSlice :=
    let _ := cs₀
    Homeomorph.toDiffeomorphOfChartAt eWrap.symm L_euc hchart_lin ∞
  let ι : ZeroLevelSlice b → M := fun y ↦ y.toSubtype.1
  have hι_eq : ι = (Subtype.val : N₀ → M) ∘ toSlice.symm := funext fun y ↦ by
    have hto : toSlice.toHomeomorph = eWrap.symm := by
      let _ := cs₀
      exact eWrap.symm.toHomeomorph_toDiffeomorphOfChartAt L_euc hchart_lin ∞
    change y.toSubtype.1 = (toSlice.toHomeomorph.symm y).1
    rw [hto]
    rfl
  have hι_sm : ContMDiff (𝓡 n) I ∞ ι := by
    let _ := cs₀
    have hval := (isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x)
      hreg hn).isImmersion.contMDiff
    rw [hι_eq]
    exact hval.comp toSlice.symm.contMDiff
  have hι_inj : ∀ y : ZeroLevelSlice b, Function.Injective (mfderiv (𝓡 n) I ι y) := by
    let _ := cs₀
    have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval_emb := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    intro y
    rw [hι_eq, mfderiv_comp y (hval_emb.isImmersion.contMDiff.mdifferentiable (by simp) _)
      (toSlice.symm.contMDiff.mdifferentiable (by simp) y)]
    have h1 : Function.Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : N₀ → M)
        (toSlice.symm y)) :=
      hval_emb.isImmersion.mfderiv_injective (by simp) (toSlice.symm y)
    have h2 : Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) toSlice.symm y) := by
      have heq : (toSlice.symm.mfderivToContinuousLinearEquiv (by simp) y).toContinuousLinearMap =
          mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) toSlice.symm y :=
        Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _
      rw [← heq]
      exact (toSlice.symm.mfderivToContinuousLinearEquiv (by simp) y).injective
    exact h1.comp h2
  have hι_range : ∀ y : ZeroLevelSlice b,
      (mfderiv (𝓡 n) I ι y).range = (mfderiv I 𝓘(ℝ) b (ι y)).ker := by
    let _ := cs₀
    have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval_emb := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    intro y
    have hsurj : Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) toSlice.symm y) := by
      have heq : (toSlice.symm.mfderivToContinuousLinearEquiv (by simp) y).toContinuousLinearMap =
          mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) toSlice.symm y :=
        Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _
      rw [← heq]
      exact (toSlice.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective
    rw [hι_eq]
    have hcomp_d : mfderiv (𝓡 n) I ((Subtype.val : N₀ → M) ∘ toSlice.symm) y =
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : N₀ → M) (toSlice.symm y)).comp
          (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) toSlice.symm y) :=
      mfderiv_comp y (hval_emb.isImmersion.contMDiff.mdifferentiable (by simp) _)
        (toSlice.symm.contMDiff.mdifferentiable (by simp) y)
    have hrng : (mfderiv (𝓡 n) I ((Subtype.val : N₀ → M) ∘ toSlice.symm) y).range =
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : N₀ → M) (toSlice.symm y)).range := by
      ext v
      rw [LinearMap.mem_range, LinearMap.mem_range, hcomp_d]
      constructor
      · rintro ⟨w, hw⟩; exact ⟨_, hw⟩
      · rintro ⟨u, hu⟩
        obtain ⟨w, rfl⟩ := hsurj u
        exact ⟨w, hu⟩
    rw [hrng]
    exact range_mfderiv_coe_regularLevel (fun x _ ↦ (hb_sm x).of_le (by simp)) hreg hn
      (toSlice.symm y)
  let gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  let gN : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : ZeroLevelSlice b ↦ TangentSpace (𝓡 n) y) :=
    gM.pullback ι (by simpa using hι_sm) hι_inj
  let _ : RiemannianBundle (fun y : ZeroLevelSlice b ↦ TangentSpace (𝓡 n) y) :=
    ⟨gN.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : ZeroLevelSlice b ↦ TangentSpace (𝓡 n) y) :=
    Bundle.instIsContMDiffRiemannianBundle gN
  have hinner_N : ∀ (y : ZeroLevelSlice b) (w₁ w₂ : TangentSpace (𝓡 n) y),
      inner ℝ w₁ w₂ = inner ℝ (mfderiv (𝓡 n) I ι y w₁) (mfderiv (𝓡 n) I ι y w₂) := by
    intro y w₁ w₂
    rw [ContMDiffRiemannianMetric.inner_riemannianBundle gN,
      ContMDiffRiemannianMetric.pullback_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
    rfl
  have hlift : ∀ f : M → ZeroLevelSlice b,
      ContMDiff I I ∞ (ι ∘ f) → ContMDiff I (𝓡 n) ∞ f := by
    intro f hf
    let _ := cs₀
    have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval_emb := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    have hf0 : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ (toSlice.symm ∘ f) := by
      rw [hval_emb.contMDiff_iff_comp]
      have heq : (Subtype.val : N₀ → M) ∘ (toSlice.symm ∘ f) = ι ∘ f := by
        rw [hι_eq]
        rfl
      rwa [heq]
    have hfeq : f = toSlice ∘ (toSlice.symm ∘ f) := funext fun x ↦ by
      simp [Function.comp_apply]
    rw [hfeq]
    exact toSlice.contMDiff.comp hf0
  exact ⟨ZeroLevelSlice b, inferInstance, inferInstance, hT2N, hManN, inferInstance,
    inferInstance, ι, eWrap.symm.toEquiv, fun _ ↦ rfl, hι_sm, hι_range, hinner_N, hlift⟩

omit [I.Boundaryless] [ConnectedSpace M] [IsRiemannianManifold I M] in
/-- Nonnegative Ricci curvature passes from `M` to the factor `N` of an isometric splitting
`Φ : ℝ × N ≃ M`. -/
private theorem ricciTensor_nonneg_of_isometry_prod_real
    {n : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [T2Space N] [IsManifold (𝓡 n) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y)]
    (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (y : N) (w : TangentSpace (𝓡 n) y) :
    0 ≤ (leviCivitaConnection (𝓡 n) N).ricciTensor y w w := by
  let u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) ((0 : ℝ), y) :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) ((0 : ℝ), y)).symm (0, w)
  have hric_eq := Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv ((0 : ℝ), y) u u
  rw [ricciTensor_leviCivitaConnection_prod] at hric_eq
  have hu1 : (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) ((0 : ℝ), y) u).1 = 0 := by
    dsimp only [u]; rw [ContinuousLinearEquiv.apply_symm_apply]
  have hu2 : (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) ((0 : ℝ), y) u).2 = w := by
    dsimp only [u]; rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hu1, hu2, map_zero, zero_add] at hric_eq
  rw [← hric_eq]
  exact hRic (Φ ((0 : ℝ), y)) _

omit [ConnectedSpace M] in
/-- A unit-speed geodesic line `γ` satisfying `b (γ t) = -t` for a smooth function `b` with
unit-norm gradient is an orbit of the global flow of `X = -∇b`. -/
private theorem globalFlow_eq_geodesicLine
    {b : M → ℝ} (hb_sm : ContMDiff I 𝓘(ℝ) ∞ b) (hb_norm : ∀ x : M, ‖mgradient I b x‖ = 1)
    {X : (x : M) → TangentSpace I x} (hX_eq : ∀ x, X x = -mgradient I b x)
    (hX_c1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hX_comp : IsCompleteVectorField X)
    {γ : ℝ → M} (hγ_dist : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|)
    (hγ_b : ∀ t : ℝ, b (γ t) = -t) (t : ℝ) :
    globalFlow X hX_c1 hX_comp t (γ 0) = γ t := by
  obtain ⟨hgeo_γ, hnorm_γ⟩ :=
    isGeodesicCurve_and_norm_curveVelocity_of_dist_eq_abs (I := I) hγ_dist
  have hγ_diff : ∀ s : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := fun s ↦
    (hgeo_γ.contMDiff_infty.mdifferentiable (by simp)) s
  have hγ_int : IsMIntegralCurve γ X := fun s ↦ by
    have hd1 : HasDerivAt (b ∘ γ) (mvfderiv I b (γ s) (curveVelocity I γ s)) s :=
      hasDerivAt_comp_curve (hb_sm.mdifferentiable (by simp) (γ s))
        (hasMFDerivAt_curveVelocity (hγ_diff s))
    have hd2 : HasDerivAt (b ∘ γ) (-1) s := by
      have hfun : b ∘ γ = fun r : ℝ ↦ -r := funext hγ_b
      rw [hfun]
      exact (hasDerivAt_id' s).neg
    have hmv : inner ℝ (mgradient I b (γ s)) (curveVelocity I γ s) = -1 := by
      rw [inner_mgradient]
      exact hd1.unique hd2
    have hsq0 : ‖curveVelocity I γ s - X (γ s)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [hX_eq, sub_neg_eq_add, inner_add_left, inner_add_right,
        real_inner_self_eq_norm_sq, hnorm_γ s, hb_norm (γ s),
        real_inner_comm (mgradient I b (γ s)), hmv]
      ring
    have hvel : curveVelocity I γ s = X (γ s) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    rw [← hvel]
    exact hasMFDerivAt_curveVelocity (hγ_diff s)
  exact globalFlow_eq_of_isMIntegralCurve hX_c1 hX_comp hγ_int t

/-- Given a smooth function `b : M → ℝ` with unit-length parallel gradient on a complete,
connected, `(n + 1)`-dimensional Riemannian manifold `(M, g)` with `Ric ≥ 0`, the flow of
`X = -∇b` splits `M` smoothly and isometrically as `ℝ × N` with `N = b⁻¹(0)` complete, connected,
`n`-dimensional, and having `Ric ≥ 0`. Moreover, any geodesic line `γ` with `b (γ t) = -t` appears
as the horizontal line `t ↦ Φ (t, y₀)`. -/
private theorem isometric_splitting_of_parallel_unit_gradient
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {b : M → ℝ} (hb_sm : ContMDiff I 𝓘(ℝ) ∞ b)
    (hb_norm : ∀ x : M, ‖mgradient I b x‖ = 1)
    (hb_par : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M) (mgradient I b) x v = 0)
    {γ : ℝ → M} (hγ_dist : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|)
    (hγ_b : ∀ t : ℝ, b (γ t) = -t) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M),
      (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
      (∀ (y : N) (w : TangentSpace (𝓡 n) y),
        0 ≤ (leviCivitaConnection (𝓡 n) N).ricciTensor y w w) ∧
      ∃ y₀ : N, ∀ t : ℝ, Φ (t, y₀) = γ t := by
  -- Step 1: The parallel unit-speed Killing field `X = -∇b` and its global flow `ψ`.
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) := by
    simpa using (inferInstance :
      IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
  let X : (x : M) → TangentSpace I x := fun x ↦ -mgradient I b x
  have hX_sm : CMDiff ∞ (T% X) := contMDiff_neg_mgradient (n := ∞) (by simpa using hb_sm)
  have hX_c1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hX_sm.of_le (by simp)
  have hX_par : ∀ (x : M) (v : TangentSpace I x), (leviCivitaConnection I M) X x v = 0 := by
    intro x v
    have hgrad_sm : CMDiff ∞ (T% (mgradient I b)) :=
      contMDiff_mgradient (n := ∞) (by simpa using hb_sm)
    have hneg : (leviCivitaConnection I M) X x =
        -((leviCivitaConnection I M) (mgradient I b) x) :=
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := univ)).neg
        (hgrad_sm.mdifferentiable (by simp) x) (mem_univ x)
    rw [hneg, neg_apply, hb_par x v, neg_zero]
  have hX_norm : ∀ x : M, ‖X x‖ = 1 := fun x ↦ by
    simp only [X, norm_neg, hb_norm x]
  have hX_db : ∀ x : M, mvfderiv I b x (X x) = -1 := fun x ↦ by
    rw [← inner_mgradient (I := I) (f := b) (X x)]
    simp only [X, inner_neg_right, real_inner_self_eq_norm_sq, hb_norm x, one_pow]
  have hX_kill : IsKillingField I X := by
    rw [(isMetricCompatible_leviCivitaConnection (I := I) (M := M)).isKillingField_iff
      (torsion_leviCivitaConnection_eq_zero I)]
    refine ⟨hX_sm, fun x u v ↦ ?_⟩
    rw [hX_par x u, hX_par x v, inner_zero_left, inner_zero_right, neg_zero]
  have hX_comp : IsCompleteVectorField X :=
    isCompleteVectorField_of_parallel hcomp hX_sm hX_par
  let ψ : Flow ℝ M := globalFlow X hX_c1 hX_comp
  have hψ_b : ∀ (t : ℝ) (x : M), b (ψ t x) = b x - t := by
    have hnonneg : ∀ (t : ℝ), 0 ≤ t → ∀ x : M, b (ψ t x) = b x - t := fun t ht x ↦
      apply_globalFlow_eq_sub hX_c1 hX_comp hb_sm.continuous isOpen_univ
        (fun y _ ↦ hX_db y) (fun _ _ _ ↦ mem_univ _) ht (le_refl _) (le_refl _)
    intro t x
    rcases le_total 0 t with ht | ht
    · exact hnonneg t ht x
    · have h1 := hnonneg (-t) (neg_nonneg.mpr ht) (ψ t x)
      rw [← ψ.map_add, neg_add_cancel, Flow.map_zero_apply] at h1
      linarith
  have hreg : IsRegularValue I 𝓘(ℝ) b 0 := by
    rw [isRegularValue_iff]
    intro x _
    rw [isRegularPoint_iff_mvfderiv_ne_zero]
    intro h0
    have h1 := hX_db x
    rw [h0, zero_apply] at h1
    norm_num at h1
  -- Step 2: Obtain the zero level slice `N` as an opaque Riemannian manifold with pullback metric.
  obtain ⟨N, _, _, hT2N, hManN, _, _, ι, e0, hι_val, hι_sm, hι_range, hinner_N, hlift⟩ :=
    exists_zeroLevelSlice_structure hdim hb_sm hreg
  have hι_e0 : ∀ p : {x : M // b x = 0}, ι (e0 p) = p.1 := fun p ↦ by
    rw [hι_val, Equiv.symm_apply_apply]
  have hb_ι : ∀ y : N, b (ι y) = 0 := fun y ↦ by
    rw [hι_val]
    exact (e0.symm y).2
  have hι_inj_val : ∀ {y₁ y₂ : N}, ι y₁ = ι y₂ → y₁ = y₂ := fun h ↦ by
    apply e0.symm.injective
    apply Subtype.ext
    rwa [← hι_val, ← hι_val]
  -- Step 3: Projection `proj : M → N`, connectedness of `N`, and splitting map `Φ`.
  let proj : M → N := fun x ↦ e0 ⟨ψ (b x) x, by rw [hψ_b, sub_self]⟩
  have hproj_sm : ContMDiff I (𝓡 n) ∞ proj := by
    refine hlift proj ?_
    have heq : ι ∘ proj = fun x ↦ ψ (b x) x := funext fun x ↦ hι_e0 _
    rw [heq]
    exact (contMDiff_globalFlow_uncurry (n := (⊤ : ℕ∞)) hX_comp le_top hX_sm).comp
      (hb_sm.prodMk contMDiff_id)
  have hConnN : ConnectedSpace N := by
    have hsurj : Function.Surjective proj := fun y ↦
      ⟨ι y, hι_inj_val <| by
        rw [hι_e0]
        change ψ (b (ι y)) (ι y) = ι y
        rw [hb_ι y, Flow.map_zero_apply]⟩
    have hne : Nonempty N := ⟨proj (Classical.arbitrary M)⟩
    have hpc : PreconnectedSpace N :=
      ⟨by
        rw [← hsurj.range_eq, ← image_univ]
        exact isPreconnected_univ.image proj hproj_sm.continuous.continuousOn⟩
    exact { toPreconnectedSpace := hpc, toNonempty := hne }
  let Φ_toFun : ℝ × N → M := fun p ↦ ψ p.1 (ι p.2)
  let Φ_invFun : M → ℝ × N := fun x ↦ (-b x, proj x)
  have hΦ_left : Function.LeftInverse Φ_invFun Φ_toFun := fun ⟨t, y⟩ ↦ by
    refine Prod.ext ?_ ?_
    · change -b (ψ t (ι y)) = t
      rw [hψ_b, hb_ι y, zero_sub, neg_neg]
    · apply hι_inj_val
      change ι (proj (ψ t (ι y))) = ι y
      rw [hι_e0]
      change ψ (b (ψ t (ι y))) (ψ t (ι y)) = ι y
      rw [hψ_b, hb_ι y, zero_sub, ← ψ.map_add, neg_add_cancel, Flow.map_zero_apply]
  have hΦ_right : Function.RightInverse Φ_invFun Φ_toFun := fun x ↦ by
    change ψ (-b x) (ι (proj x)) = x
    rw [hι_e0]
    change ψ (-b x) (ψ (b x) x) = x
    rw [← ψ.map_add, neg_add_cancel, Flow.map_zero_apply]
  have hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) I ∞ Φ_toFun :=
    (contMDiff_globalFlow_uncurry (n := (⊤ : ℕ∞)) hX_comp le_top hX_sm).comp
      (contMDiff_fst.prodMk (hι_sm.comp contMDiff_snd))
  have hΦ_inv_sm : ContMDiff I (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ Φ_invFun :=
    hb_sm.neg.prodMk hproj_sm
  -- Step 4: Compute `mfderiv Φ_toFun` on product tangent factors and verify isometry.
  have hΦ_diff : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_toFun p :=
    fun p ↦ hΦ_sm.mdifferentiable (by simp) p
  have hΦ_d_fst : ∀ (t : ℝ) (y : N) (s : TangentSpace 𝓘(ℝ, ℝ) t),
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_toFun (t, y)
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)).symm (s, 0)) =
        (NormedSpace.fromTangentSpace t s) • X (ψ t (ι y)) := by
    intro t y s
    let f₁ : ℝ → ℝ × N := fun r ↦ (r, y)
    have hf₁ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₁ t
        ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t)).prod
          (0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 n) y)) :=
      (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const y t)
    have hf₁_eq : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₁ t s =
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)).symm (s, 0) := by
      rw [hf₁.mfderiv, tangentSpaceProdEquiv_symm_apply]
      rfl
    have hcomp_eq : Φ_toFun ∘ f₁ = fun r ↦ ψ r (ι y) := rfl
    rw [← hf₁_eq, ← mfderiv_comp_apply t (hΦ_diff (t, y)) hf₁.mdifferentiableAt, hcomp_eq]
    have hint := isMIntegralCurve_globalFlow hX_c1 hX_comp (ι y) t
    rw [hint.mfderiv]
    rfl
  have hΦ_d_snd : ∀ (t : ℝ) (y : N) (w : TangentSpace (𝓡 n) y),
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_toFun (t, y)
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)).symm (0, w)) =
        mfderiv I I (ψ t) (ι y) (mfderiv (𝓡 n) I ι y w) := by
    intro t y w
    let f₂ : N → ℝ × N := fun z ↦ (t, z)
    have hf₂ : HasMFDerivAt (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₂ y
        ((0 : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t).prod
          (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) y))) :=
      (hasMFDerivAt_const t y).prodMk (hasMFDerivAt_id y)
    have hf₂_eq : mfderiv (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₂ y w =
        (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)).symm (0, w) := by
      rw [hf₂.mfderiv, tangentSpaceProdEquiv_symm_apply]
      rfl
    have hcomp_eq : Φ_toFun ∘ f₂ = (ψ t) ∘ ι := rfl
    have hψt_diff : MDifferentiableAt I I (ψ t) (ι y) :=
      (contMDiff_globalFlow_apply (n := (⊤ : ℕ∞)) hX_comp le_top hX_sm t).mdifferentiable
        (by simp) (ι y)
    rw [← hf₂_eq, ← mfderiv_comp_apply y (hΦ_diff (t, y)) hf₂.mdifferentiableAt, hcomp_eq,
      mfderiv_comp_apply y hψt_diff (hι_sm.mdifferentiable (by simp) y)]
  have hflow_inner : ∀ (t : ℝ) (p : M) (v₁ v₂ : TangentSpace I p),
      inner ℝ (mfderiv I I (ψ t) p v₁) (mfderiv I I (ψ t) p v₂) = inner ℝ v₁ v₂ := by
    intro t p v₁ v₂
    have hfeq : ψ t = flowOf X t := by
      simpa only [ψ] using (congrFun (flowOf_eq_globalFlow hX_c1 hX_comp) t).symm
    rw [hfeq]
    exact hX_kill.inner_mfderiv_flowOf (hX_comp.mem_flowDomain t p) v₁ v₂
  have horth : ∀ (t : ℝ) (y : N) (w : TangentSpace (𝓡 n) y),
      inner ℝ (X (ψ t (ι y))) (mfderiv I I (ψ t) (ι y) (mfderiv (𝓡 n) I ι y w)) = 0 := by
    intro t y w
    rw [← mfderiv_globalFlow_apply_self hX_c1 hX_comp t (ι y),
      hflow_inner t (ι y) (X (ι y)) (mfderiv (𝓡 n) I ι y w)]
    simp only [X, inner_neg_left, inner_mgradient]
    have hmem : mfderiv (𝓡 n) I ι y w ∈ (mfderiv I 𝓘(ℝ) b (ι y)).ker := by
      rw [← hι_range y]
      exact ⟨w, rfl⟩
    rw [LinearMap.mem_ker] at hmem
    change mfderiv I 𝓘(ℝ) b (ι y) (mfderiv (𝓡 n) I ι y w) = 0 at hmem
    change -mfderiv I 𝓘(ℝ) b (ι y) (mfderiv (𝓡 n) I ι y w) = 0
    rw [hmem, neg_zero]
  let Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M :=
    { toFun := Φ_toFun
      invFun := Φ_invFun
      left_inv := hΦ_left
      right_inv := hΦ_right
      contMDiff_toFun := hΦ_sm
      contMDiff_invFun := hΦ_inv_sm
      inner_mfderiv' := fun ⟨t, y⟩ v₁ v₂ ↦ by
        set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)
        set s₁ := (e v₁).1
        set w₁ := (e v₁).2
        set s₂ := (e v₂).1
        set w₂ := (e v₂).2
        have hv₁ : v₁ = e.symm (s₁, 0) + e.symm (0, w₁) := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ContinuousLinearEquiv.symm_apply_apply]
        have hv₂ : v₂ = e.symm (s₂, 0) + e.symm (0, w₂) := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ContinuousLinearEquiv.symm_apply_apply]
        change inner ℝ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_toFun (t, y) v₁)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_toFun (t, y) v₂) = inner ℝ v₁ v₂
        rw [hv₁, hv₂, map_add, map_add, hΦ_d_fst, hΦ_d_snd, hΦ_d_fst, hΦ_d_snd,
          inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hX_norm, one_pow,
          mul_one, real_inner_smul_left, horth t y w₂, mul_zero,
          real_inner_smul_right, real_inner_comm (X (ψ t (ι y))), horth t y w₁, mul_zero,
          hflow_inner t (ι y), ← hinner_N y w₁ w₂, add_zero, zero_add,
          ← hv₁, ← hv₂, inner_tangentSpace_prod]
        congr 1
        simp only [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial, mul_comm]
        rfl }
  -- Step 5: Geodesic completeness of `N`, `Ric_N ≥ 0`, and recovery of the line `γ`.
  have hcomp_N : ∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y :=
    forall_isGeodesicallyCompleteAt_of_prod_complete
      (Φ.forall_isGeodesicallyCompleteAt_iff.mpr hcomp)
  have hRic_N : ∀ (y : N) (w : TangentSpace (𝓡 n) y),
      0 ≤ (leviCivitaConnection (𝓡 n) N).ricciTensor y w w :=
    ricciTensor_nonneg_of_isometry_prod_real Φ hRic
  have hγ_line : ∃ y₀ : N, ∀ t : ℝ, Φ (t, y₀) = γ t := by
    have hb0 : b (γ 0) = 0 := by simpa using hγ_b 0
    refine ⟨e0 ⟨γ 0, hb0⟩, fun t ↦ ?_⟩
    change ψ t (ι (e0 ⟨γ 0, hb0⟩)) = γ t
    rw [hι_e0]
    exact globalFlow_eq_geodesicLine hb_sm hb_norm (fun _ ↦ rfl) hX_c1 hX_comp hγ_dist hγ_b t
  exact ⟨N, inferInstance, inferInstance, hT2N, hConnN, hManN, inferInstance,
    inferInstance, Φ, hcomp_N, hRic_N, hγ_line⟩

end ParallelFlowSplitting

/-! ### 3. Main Cheeger–Gromoll splitting proof -/

section MainSplittingProof

/-- Complete proof under standard Lean axioms of the Cheeger–Gromoll splitting theorem, taking the
exact hypotheses
of `TauCeti.cheegerGromoll_splitting`. -/
theorem cheegerGromoll_splitting_proof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} (hγ : ∀ s t : ℝ, riemannianEDist I (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M),
      (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
      (∀ (y : N) (w : TangentSpace (𝓡 n) y),
        0 ≤ (leviCivitaConnection (𝓡 n) N).ricciTensor y w w) ∧
      ∃ y₀ : N, ∀ t : ℝ, Φ (t, y₀) = γ t := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := MetricSpace.ofRiemannianMetric I M
  have hComplete : CompleteSpace M :=
    (completeSpace_iff_isGeodesicallyCompleteAt (I := I) (γ 0)).mpr (hcomp (γ 0))
  have hγ_dist : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| := fun s t ↦ by
    have h := hγ s t
    rw [← IsRiemannianManifold.out (I := I), edist_dist] at h
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _)).mp h
  obtain ⟨hb_sm, -⟩ := contMDiff_busemannFun_and_laplaceBeltrami_eq_zero (I := I) hdim hRic hγ_dist
  have hb_norm := norm_mgradient_busemannFun_eq_one (I := I) hdim hRic hγ_dist
  have hb_par := leviCivitaConnection_mgradient_busemannFun_eq_zero (I := I) hdim hRic hγ_dist
  have hγ_b : ∀ t : ℝ, busemannFun γ (γ t) = -t := busemannFun_apply_line hγ_dist
  exact isometric_splitting_of_parallel_unit_gradient hdim hcomp hRic hb_sm hb_norm hb_par
    hγ_dist hγ_b

end MainSplittingProof

end TauCeti

end
