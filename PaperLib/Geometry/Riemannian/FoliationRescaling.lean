/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.FoliationDerivatives
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Domain, Parameter, and Metric Rescaling of Level-Set Foliation Metrics

This module defines open-interval domain rescaling `scaleOpens R hR U` and two rescaling
operations on a level-set foliation metric `g = h(t) + f(x, t)² dt²` on `M × U` for `R > 0`:

1. **Combined metric and time-parameter rescaling** (`LevelSetFoliationMetric.rescaleBoth`):
   constructs `R² • {}_R h + ({}_R f)² dt²` on `M × scaleOpens R hR U` as the pullback of the
   constantly rescaled metric `R² • g` along `(x, t) ↦ (x, R⁻¹ * t)`, and derives the scalar
   curvature scaling law `(F.rescaleBoth hR).metric.scalarCurvature p = R⁻¹ ^ 2 *
   F.metric.scalarCurvature (p.1, ⟨R⁻¹ * p.2, ...⟩)`.
2. **Pure time-parameter rescaling** (`LevelSetFoliationMetric.rescaleParam`):
   constructs `{}_R h + ({}_R f)² dt²` on `M × scaleOpens R hR U` without finite-dimensionality
   hypotheses on the model space, and establishes the first- and second-order time-derivative
   scaling laws for `sliceMetricDeriv`, `sliceMetricDeriv2`, and `lapseDeriv`.

All results hold under standard Lean axioms.

## Main declarations

* `RiemannianGeometry.scaleOpens`, `RiemannianGeometry.mem_scaleOpens`: rescaled open time domain
  `{t ∈ ℝ | R⁻¹ * t ∈ U}`.
* `RiemannianGeometry.prodScaleMap`, `RiemannianGeometry.contMDiff_prodScaleMap`,
  `RiemannianGeometry.isInvertible_mfderiv_prodScaleMap`: smooth diffeomorphic coordinate
  rescaling `(x, t) ↦ (x, R⁻¹ * t)` from `M × scaleOpens R hR U` to `M × U`.
* `RiemannianGeometry.LevelSetFoliationMetric.rescaleBoth`,
  `RiemannianGeometry.LevelSetFoliationMetric.rescaleBoth_metric_eq_pullback_constRescale`,
  `RiemannianGeometry.LevelSetFoliationMetric.rescaleBoth_sliceMetric`,
  `RiemannianGeometry.LevelSetFoliationMetric.rescaleBoth_lapse`,
  `RiemannianGeometry.LevelSetFoliationMetric.scalarCurvature_rescaleBoth`: combined rescaling
  `R² • {}_R h + ({}_R f)² dt²` and scalar curvature transformation.
* `RiemannianGeometry.LevelSetFoliationMetric.rescaleParam`,
  `RiemannianGeometry.LevelSetFoliationMetric.rescaleParam_sliceMetric`,
  `RiemannianGeometry.LevelSetFoliationMetric.rescaleParam_lapse`,
  `RiemannianGeometry.LevelSetFoliationMetric.rescaleParam_sliceMetricDeriv`,
  `RiemannianGeometry.LevelSetFoliationMetric.rescaleParam_sliceMetricDeriv2`,
  `RiemannianGeometry.LevelSetFoliationMetric.rescaleParam_lapseDeriv`: parameter rescaling
  `{}_R h + ({}_R f)² dt²` and time-derivative scaling laws.
-/

public section

noncomputable section

open Bundle Manifold Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace RiemannianGeometry

/-! ### 1. Rescaled open time intervals and coordinate rescaling maps -/

section DomainRescaling

/-- Rescaling of an open subset `U ⊆ ℝ` by `R > 0`, consisting of all `t ∈ ℝ` with `R⁻¹ * t ∈ U`.
-/
def scaleOpens (R : ℝ) (_hR : 0 < R) (U : Opens ℝ) : Opens ℝ :=
  ⟨(fun t : ℝ ↦ R⁻¹ * t) ⁻¹' (U : Set ℝ),
    U.isOpen.preimage (continuous_const.mul continuous_id)⟩

/-- Membership criterion for `scaleOpens R hR U`. -/
@[simp, grind =]
theorem mem_scaleOpens {R : ℝ} (hR : 0 < R) {U : Opens ℝ} {t : ℝ} :
    t ∈ scaleOpens R hR U ↔ R⁻¹ * t ∈ U :=
  Iff.rfl

private def timeScaleMap (R : ℝ) (hR : 0 < R) (U : Opens ℝ) (t : scaleOpens R hR U) : U :=
  ⟨R⁻¹ * t, (mem_scaleOpens hR).mp t.2⟩

private def timeScaleInvMap (R : ℝ) (hR : 0 < R) (U : Opens ℝ) (s : U) : scaleOpens R hR U :=
  ⟨R * s, by
    rw [mem_scaleOpens]
    simp [inv_mul_cancel_left₀ hR.ne']⟩

private theorem timeScaleInvMap_comp_timeScaleMap {R : ℝ} (hR : 0 < R) (U : Opens ℝ) :
    timeScaleInvMap R hR U ∘ timeScaleMap R hR U = id := by
  funext t
  ext
  exact mul_inv_cancel_left₀ hR.ne' t.1

private theorem timeScaleMap_comp_timeScaleInvMap {R : ℝ} (hR : 0 < R) (U : Opens ℝ) :
    timeScaleMap R hR U ∘ timeScaleInvMap R hR U = id := by
  funext s
  ext
  exact inv_mul_cancel_left₀ hR.ne' s.1

private theorem contMDiff_timeScaleMap {n : ℕ∞ω} {R : ℝ} (hR : 0 < R) (U : Opens ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) n (timeScaleMap R hR U) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff U (timeScaleMap R hR U)).mp
    ((contDiff_const.mul contDiff_id).contMDiff.comp
      (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := scaleOpens R hR U)))

private theorem contMDiff_timeScaleInvMap {n : ℕ∞ω} {R : ℝ} (hR : 0 < R) (U : Opens ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) n (timeScaleInvMap R hR U) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (scaleOpens R hR U) (timeScaleInvMap R hR U)).mp
    ((contDiff_const.mul contDiff_id).contMDiff.comp
      (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := U)))

private theorem isInvertible_mfderiv_timeScaleMap {R : ℝ} (hR : 0 < R) (U : Opens ℝ)
    (t : scaleOpens R hR U) :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U) t).IsInvertible := by
  have hts : timeScaleInvMap R hR U (timeScaleMap R hR U t) = t :=
    congrFun (timeScaleInvMap_comp_timeScaleMap hR U) t
  set A := mfderiv 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U) t
  set B := mfderiv 𝓘(ℝ) 𝓘(ℝ) (timeScaleInvMap R hR U) (timeScaleMap R hR U t)
  have hA : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U) t :=
    (contMDiff_timeScaleMap (n := 1) hR U t).mdifferentiableAt one_ne_zero
  have hA' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U)
      (timeScaleInvMap R hR U (timeScaleMap R hR U t)) :=
    (contMDiff_timeScaleMap (n := 1) hR U _).mdifferentiableAt one_ne_zero
  have hB : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (timeScaleInvMap R hR U) (timeScaleMap R hR U t) :=
    (contMDiff_timeScaleInvMap (n := 1) hR U _).mdifferentiableAt one_ne_zero
  have hBA : B.comp A = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) t) := by
    rw [← mfderiv_comp t hB hA, timeScaleInvMap_comp_timeScaleMap, mfderiv_id]
  have hAB_raw := mfderiv_comp (timeScaleMap R hR U t) hA' hB
  rw [timeScaleMap_comp_timeScaleInvMap, mfderiv_id] at hAB_raw
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (timeScaleMap R hR U t)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := DFunLike.congr_fun hAB_raw v
    simp only [ContinuousLinearMap.id_apply] at hv ⊢
    rw [hts] at hv
    exact hv.symm
  refine ⟨{
    toLinearEquiv := LinearEquiv.ofLinearMap A.toLinearMap B.toLinearMap
      (LinearMap.ext fun y ↦ DFunLike.congr_fun hAB y)
      (LinearMap.ext fun x ↦ DFunLike.congr_fun hBA x)
    continuous_toFun := A.continuous
    continuous_invFun := B.continuous
  }, rfl⟩

private theorem openRealTangentEquiv_mfderiv_timeScaleMap {R : ℝ} (hR : 0 < R) (U : Opens ℝ)
    (t : scaleOpens R hR U) (u : TangentSpace 𝓘(ℝ) t) :
    openRealTangentEquiv (timeScaleMap R hR U t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U) t u) =
      R⁻¹ * openRealTangentEquiv t u := by
  rw [openRealTangentEquiv_apply, openRealTangentEquiv_apply]
  have hvalU : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : U → ℝ) (timeScaleMap R hR U t) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := U)).mdifferentiableAt one_ne_zero
  have ht : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U) t :=
    (contMDiff_timeScaleMap (n := 1) hR U t).mdifferentiableAt one_ne_zero
  have h1 := DFunLike.congr_fun (mvfderiv_comp t hvalU ht) u
  rw [ContinuousLinearMap.comp_apply] at h1
  rw [← h1]
  have hcomp_eq : (Subtype.val : U → ℝ) ∘ timeScaleMap R hR U =
      (fun r : ℝ ↦ R⁻¹ * r) ∘ (Subtype.val : scaleOpens R hR U → ℝ) := rfl
  rw [hcomp_eq]
  have hmul : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ R⁻¹ * r) (t : ℝ) :=
    ((contDiff_const.mul contDiff_id).contMDiff (n := 1)).mdifferentiableAt one_ne_zero
  have hvalS : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : scaleOpens R hR U → ℝ) t :=
    (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := scaleOpens R hR U)).mdifferentiableAt one_ne_zero
  have hfd : HasFDerivAt (fun r : ℝ ↦ R⁻¹ * r) (R⁻¹ • ContinuousLinearMap.id ℝ ℝ) (t : ℝ) :=
    (hasFDerivAt_id (t : ℝ)).const_mul R⁻¹
  rw [DFunLike.congr_fun (mvfderiv_comp t hmul hvalS) u, ContinuousLinearMap.comp_apply,
    mvfderiv_eq_fderiv, hfd.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Coordinate rescaling map `(x, t) ↦ (x, R⁻¹ * t)` from `M × scaleOpens R hR U` to `M × U`. -/
def prodScaleMap {M : Type*} (R : ℝ) (hR : 0 < R) (U : Opens ℝ) :
    M × scaleOpens R hR U → M × U :=
  fun p ↦ (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩)

/-- Smoothness of `prodScaleMap R hR U` for every smoothness order `n`. -/
theorem contMDiff_prodScaleMap {n : ℕ∞ω} {R : ℝ} (hR : 0 < R) (U : Opens ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) n (prodScaleMap (M := M) R hR U) :=
  contMDiff_id.prodMap (contMDiff_timeScaleMap hR U)

/-- Invertibility of the differential of `prodScaleMap R hR U` at every point. -/
theorem isInvertible_mfderiv_prodScaleMap {R : ℝ} (hR : 0 < R) (U : Opens ℝ)
    (p : M × scaleOpens R hR U) :
    (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (prodScaleMap (M := M) R hR U) p).IsInvertible :=
  TauCeti.Manifold.isInvertible_mfderiv_prodMap mdifferentiableAt_id
    ((contMDiff_timeScaleMap (n := 1) hR U p.2).mdifferentiableAt one_ne_zero)
    ⟨.refl ℝ _, by rw [mfderiv_id, ContinuousLinearEquiv.coe_refl]⟩
    (isInvertible_mfderiv_timeScaleMap hR U p.2)

end DomainRescaling

namespace LevelSetFoliationMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {U : Opens ℝ}

/-! ### 2. Combined metric and parameter rescaling (`rescaleBoth`) -/

section RescaleBoth

variable [FiniteDimensional ℝ E]

/-- Combined rescaling `R² • {}_R h + ({}_R f)² dt²` of a level-set foliation metric `F` on
`M × scaleOpens R hR U`, constructed as the pullback of `R² • F.metric` along
`prodScaleMap R hR U`. -/
def rescaleBoth (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R) :
    LevelSetFoliationMetric I M (scaleOpens R hR U) where
  metric :=
    (constRescaleMetric F.metric (R ^ 2) (sq_pos_of_pos hR)).pullback
      (prodScaleMap R hR U) (contMDiff_prodScaleMap hR U)
      (fun p ↦ (isInvertible_mfderiv_prodScaleMap hR U p).injective)
  sliceMetric t :=
    constRescaleMetric (F.sliceMetric ⟨R⁻¹ * t, (mem_scaleOpens hR).mp t.2⟩)
      (R ^ 2) (sq_pos_of_pos hR)
  lapse p := F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩)
  contMDiff_lapse := F.contMDiff_lapse.comp (contMDiff_prodScaleMap hR U)
  lapse_pos p := F.lapse_pos (prodScaleMap R hR U p)
  inner_eq p v w := by
    have ht : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U) p.2 :=
      (contMDiff_timeScaleMap (n := 1) hR U p.2).mdifferentiableAt one_ne_zero
    have hmap : prodScaleMap (M := M) R hR U = Prod.map id (timeScaleMap R hR U) := rfl
    have hdiff_v :
        tangentSpaceProdEquiv (prodScaleMap R hR U p)
            (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (prodScaleMap R hR U) p v) =
          ((tangentSpaceProdEquiv p v).1,
            mfderiv 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U) p.2 (tangentSpaceProdEquiv p v).2) := by
      conv_lhs => rw [← (tangentSpaceProdEquiv p).symm_apply_apply v, hmap]
      rw [TauCeti.Manifold.mfderiv_prodMap_apply mdifferentiableAt_id ht
        (tangentSpaceProdEquiv p v)]
      change (tangentSpaceProdEquiv (id p.1, timeScaleMap R hR U p.2))
        ((tangentSpaceProdEquiv (id p.1, timeScaleMap R hR U p.2)).symm _) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_id, ContinuousLinearMap.id_apply]
    have hdiff_w :
        tangentSpaceProdEquiv (prodScaleMap R hR U p)
            (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (prodScaleMap R hR U) p w) =
          ((tangentSpaceProdEquiv p w).1,
            mfderiv 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U) p.2 (tangentSpaceProdEquiv p w).2) := by
      conv_lhs => rw [← (tangentSpaceProdEquiv p).symm_apply_apply w, hmap]
      rw [TauCeti.Manifold.mfderiv_prodMap_apply mdifferentiableAt_id ht
        (tangentSpaceProdEquiv p w)]
      change (tangentSpaceProdEquiv (id p.1, timeScaleMap R hR U p.2))
        ((tangentSpaceProdEquiv (id p.1, timeScaleMap R hR U p.2)).symm _) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_id, ContinuousLinearMap.id_apply]
    rw [ContMDiffRiemannianMetric.pullback_inner, constRescaleMetric_inner,
      constRescaleMetric_inner, F.inner_eq, hdiff_v, hdiff_w]
    change R ^ 2 *
      ((F.sliceMetric (timeScaleMap R hR U p.2)).inner p.1
          (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        F.lapse (prodScaleMap R hR U p) ^ 2 *
          openRealTangentEquiv (timeScaleMap R hR U p.2)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U) p.2 (tangentSpaceProdEquiv p v).2) *
          openRealTangentEquiv (timeScaleMap R hR U p.2)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ) (timeScaleMap R hR U) p.2 (tangentSpaceProdEquiv p w).2)) = _
    rw [openRealTangentEquiv_mfderiv_timeScaleMap, openRealTangentEquiv_mfderiv_timeScaleMap]
    have hR_ne : R ≠ 0 := hR.ne'
    have h2 : R ^ 2 * (F.lapse (prodScaleMap R hR U p) ^ 2 *
        (R⁻¹ * openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2) *
        (R⁻¹ * openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2)) =
      F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) ^ 2 *
        openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
        openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2 := by
      change R ^ 2 * (F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) ^ 2 *
        (R⁻¹ * openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2) *
        (R⁻¹ * openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2)) = _
      field_simp [hR_ne]
    rw [mul_add, h2]
    rfl

/-- The ambient metric of `F.rescaleBoth hR` equals the pullback of `R² • F.metric` along
`prodScaleMap R hR U`. -/
theorem rescaleBoth_metric_eq_pullback_constRescale
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R) :
    (F.rescaleBoth hR).metric =
      (constRescaleMetric F.metric (R ^ 2) (sq_pos_of_pos hR)).pullback
        (prodScaleMap R hR U) (contMDiff_prodScaleMap hR U)
        (fun p ↦ (isInvertible_mfderiv_prodScaleMap hR U p).injective) := by
  rfl

/-- Slice metric of `F.rescaleBoth hR`. -/
@[simp, grind =]
theorem rescaleBoth_sliceMetric
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R) (t : scaleOpens R hR U) :
    (F.rescaleBoth hR).sliceMetric t =
      constRescaleMetric (F.sliceMetric ⟨R⁻¹ * t, (mem_scaleOpens hR).mp t.2⟩)
        (R ^ 2) (sq_pos_of_pos hR) := by
  rfl

/-- Lapse function of `F.rescaleBoth hR`. -/
@[simp, grind =]
theorem rescaleBoth_lapse
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R) (p : M × scaleOpens R hR U) :
    (F.rescaleBoth hR).lapse p =
      F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) := by
  rfl

/-- Under `rescaleBoth`, the scalar curvature scales by `R⁻¹ ^ 2` composed with parameter
rescaling. -/
theorem scalarCurvature_rescaleBoth [T2Space M]
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R)
    (p : M × scaleOpens R hR U) :
    (F.rescaleBoth hR).metric.scalarCurvature p =
      R⁻¹ ^ 2 * F.metric.scalarCurvature (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) := by
  rw [F.rescaleBoth_metric_eq_pullback_constRescale hR,
    ContMDiffRiemannianMetric.scalarCurvature_pullback_of_isInvertible _
      (contMDiff_prodScaleMap hR U) (isInvertible_mfderiv_prodScaleMap hR U) p,
    scalarCurvature_constRescale_sq F.metric hR]
  rfl

end RescaleBoth

/-! ### 3. Pure time-parameter rescaling (`rescaleParam`) and derivative scaling -/

section RescaleParam

private def paramRescaleInner (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R)
    (p : M × scaleOpens R hR U) :
    TangentSpace (I.prod 𝓘(ℝ)) p →L[ℝ] TangentSpace (I.prod 𝓘(ℝ)) p →L[ℝ] ℝ :=
  let t' : U := ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩
  let e := (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p).trans
    ((ContinuousLinearEquiv.refl ℝ (TangentSpace I p.1)).prodCongr (openRealTangentEquiv p.2))
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    ((ContinuousLinearMap.coprodEquivL (S := ℝ)).toContinuousLinearMap.comp
      (((F.sliceMetric t').inner p.1).prodMap
        (F.lapse (p.1, t') ^ 2 • ContinuousLinearMap.mul ℝ ℝ)))

private theorem paramRescaleInner_apply (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R)
    (p : M × scaleOpens R hR U) (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    paramRescaleInner F hR p v w =
      (F.sliceMetric ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩).inner p.1
          (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) ^ 2 *
          openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
          openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2 := by
  change (F.sliceMetric ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩).inner p.1
      (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
    F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) ^ 2 *
      (openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
        openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2) = _
  ring

private theorem contMDiffAt_paramRescale_slice_triv
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R)
    (p₀ : M × scaleOpens R hR U) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun q : M × scaleOpens R hR U ↦
        (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p₀.1 ⟨q.1, (F.sliceMetric ⟨R⁻¹ * q.2, (mem_scaleOpens hR).mp q.2.2⟩).inner q.1⟩).2)
      p₀ := by
  set Φ : M × scaleOpens R hR U → M × U := prodScaleMap R hR U
  have hΦ_cont : ContinuousAt Φ p₀ :=
    (contMDiff_prodScaleMap (n := 1) (I := I) (M := M) hR U p₀).continuousAt
  have hF_triv : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) ∞
      (fun q ↦ (trivializationAt (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)
        (fun y : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) y →L[ℝ]
          TangentSpace (I.prod 𝓘(ℝ)) y →L[ℝ] ℝ) (Φ p₀) ⟨Φ q, F.metric.inner (Φ q)⟩).2) p₀ :=
    ((contMDiffAt_section_iff (Φ p₀)).mp (F.metric.contMDiff (Φ p₀))).comp p₀
      (contMDiff_prodScaleMap hR U p₀)
  let P₁ : (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E × ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp (E × ℝ →L[ℝ] ℝ) (ContinuousLinearMap.inl ℝ E ℝ)
  let P₂ : (E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ E ℝ)
  let P : (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ →L[ℝ] ℝ) (E →L[ℝ] ℝ) P₂).comp P₁
  have hproj : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun q ↦ P
        ((trivializationAt (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)
          (fun y : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) y →L[ℝ]
            TangentSpace (I.prod 𝓘(ℝ)) y →L[ℝ] ℝ)
          (Φ p₀) ⟨Φ q, F.metric.inner (Φ q)⟩).2)) p₀ :=
    (P.contMDiff.contMDiffAt).comp p₀ hF_triv
  refine hproj.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I : M → Type _) p₀.1).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) p₀.1)),
    hΦ_cont.preimage_mem_nhds ((trivializationAt (E × ℝ)
      (TangentSpace (I.prod 𝓘(ℝ)) : M × U → Type _) (Φ p₀)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (E × ℝ)
        (TangentSpace (I.prod 𝓘(ℝ)) : M × U → Type _) (Φ p₀)))]
    with q hq₁ hΦq
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [P, P₁, P₂, hom_trivializationAt_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.inl_apply]
  rw [inCoordinates_apply_eq₂ hq₁ hq₁ (by simp), inCoordinates_apply_eq₂ hΦq hΦq (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hq₁, ← Trivialization.symmL_apply (R := ℝ) _ hq₁,
    ← Trivialization.symmL_apply (R := ℝ) _ hΦq, ← Trivialization.symmL_apply (R := ℝ) _ hΦq]
  have hΦq' : Φ q ∈ (chartAt (ModelProd H ℝ) (Φ p₀)).source := by simpa using hΦq
  rw [F.inner_eq,
    TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hΦq',
    TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hΦq']
  simp only [map_zero, mul_zero, add_zero]
  rfl

private theorem contMDiffAt_paramRescaleMetric
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R)
    (p₀ : M × scaleOpens R hR U) :
    ContMDiffAt (I.prod 𝓘(ℝ))
      ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ, E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)) ∞
      (fun q : M × scaleOpens R hR U ↦
        TotalSpace.mk' (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) q (paramRescaleInner F hR q))
      p₀ := by
  rw [contMDiffAt_section_iff]
  have hslice := contMDiffAt_paramRescale_slice_triv F hR p₀
  have hf₂ : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × scaleOpens R hR U ↦
      F.lapse (q.1, ⟨R⁻¹ * q.2, (mem_scaleOpens hR).mp q.2.2⟩) ^ 2) p₀ :=
    ((F.contMDiff_lapse.comp (contMDiff_prodScaleMap hR U)) p₀).pow 2
  have h := contMDiffAt_const (c := (ContinuousLinearMap.coprodEquivL ℝ :
      ((E →L[ℝ] ℝ) × (ℝ →L[ℝ] ℝ)) ≃L[ℝ] (E × ℝ →L[ℝ] ℝ)).toContinuousLinearMap)
    |>.clm_comp (hslice.clm_prodMap
      (hf₂.smul (contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℝ))))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (E × ℝ)
      (TangentSpace (I.prod 𝓘(ℝ)) : M × scaleOpens R hR U → Type _) p₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (E × ℝ)
        (TangentSpace (I.prod 𝓘(ℝ)) : M × scaleOpens R hR U → Type _) p₀),
    continuousAt_snd.eventually (eventually_symmL_trivializationAt_openReal p₀.2)]
    with q hq hsymmR
  have hq₁ : q.1 ∈ (trivializationAt E (TangentSpace I : M → Type _) p₀.1).baseSet := by
    simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢; exact hq.1
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hq hq (by simp)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap',
    ContinuousLinearEquiv.coe_coe, Prod.map_fst, Prod.map_snd,
    ContinuousLinearMap.coprodEquivL_apply_apply, Pi.smul_apply', smul_apply, smul_eq_mul,
    ContinuousLinearMap.mul_apply']
  rw [inCoordinates_apply_eq₂ hq₁ hq₁ (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, paramRescaleInner_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq,
    ← Trivialization.symmL_apply (R := ℝ) _ hq₁, ← Trivialization.symmL_apply (R := ℝ) _ hq₁]
  have hq' : q ∈ (chartAt (ModelProd H ℝ) p₀).source := by simpa using hq
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq',
    TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq',
    hsymmR v.2, hsymmR w.2, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ring

private def paramRescaleMetric (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R) :
    ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
      (fun p : M × scaleOpens R hR U ↦ TangentSpace (I.prod 𝓘(ℝ)) p) where
  inner := paramRescaleInner F hR
  symm p v w := by
    rw [paramRescaleInner_apply, paramRescaleInner_apply, (F.sliceMetric _).symm]
    ring
  pos p v hv := by
    set e := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p
    rw [paramRescaleInner_apply]
    have hev : e v ≠ 0 := e.toLinearEquiv.map_ne_zero_iff.mpr hv
    have hf2 : 0 < F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) ^ 2 :=
      F.lapse_sq_pos _
    rcases eq_or_ne (e v).1 0 with h1 | h1
    · have h2 : openRealTangentEquiv p.2 (e v).2 ≠ 0 := fun h2 ↦
        hev (Prod.ext h1 ((openRealTangentEquiv p.2).injective (h2.trans (map_zero _).symm)))
      rw [h1, map_zero, zero_add]
      have := mul_pos hf2 (mul_self_pos.mpr h2)
      linarith
    · exact add_pos_of_pos_of_nonneg ((F.sliceMetric _).pos p.1 _ h1)
        (by rw [mul_assoc]; exact mul_nonneg hf2.le (mul_self_nonneg _))
  isVonNBounded p := by
    set g_std : ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ
        (fun t : scaleOpens R hR U ↦ TangentSpace 𝓘(ℝ) t) :=
      ((riemannianMetricVectorSpace ℝ).ofLE (by simp)).pullback
        (Subtype.val : scaleOpens R hR U → ℝ)
        contMDiff_subtype_val (TauCeti.Manifold.mfderiv_subtype_val_injective (I := 𝓘(ℝ)))
    set g_prod := (F.sliceMetric ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩).prodTangentSpace g_std
    set c : ℝ := min 1 (F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) ^ 2)
    have hc : 0 < c := lt_min zero_lt_one (F.lapse_sq_pos _)
    refine ((g_prod.isVonNBounded p).image
      ((Real.sqrt c)⁻¹ • ContinuousLinearMap.id ℝ _)).subset ?_
    intro v hv
    rw [mem_ofPred_eq, paramRescaleInner_apply] at hv
    refine ⟨(Real.sqrt c) • v, ?_, ?_⟩
    · rw [mem_ofPred_eq, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Real.mul_self_sqrt hc.le]
      rw [show g_prod.inner p v v =
          (F.sliceMetric ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩).inner p.1
            (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p v).1 +
          g_std.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p v).2 from
        ContMDiffRiemannianMetric.prodTangentSpace_inner _ g_std p v v]
      have hstd : g_std.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p v).2 =
          openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
            openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 := by
        simp only [g_std, ContMDiffRiemannianMetric.pullback_inner,
          ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_real_inner,
          TauCeti.Manifold.mfderiv_subtype_val, openRealTangentEquiv_def,
          ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.coe_coe]
      rw [hstd]
      have h1 : 0 ≤ (F.sliceMetric ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩).inner p.1
          (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p v).1 := by
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(F.sliceMetric ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩).toRiemannianMetric⟩
        rw [← ContMDiffRiemannianMetric.inner_riemannianBundle]
        exact real_inner_self_nonneg
      have h2 : 0 ≤ openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
          openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 := mul_self_nonneg _
      have hc1 : c ≤ 1 := min_le_left _ _
      have hc2 : c ≤ F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) ^ 2 :=
        min_le_right _ _
      nlinarith
    · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_smul]
  contMDiff p₀ := contMDiffAt_paramRescaleMetric F hR p₀

/-- Pure time-parameter rescaling `{}_R h + ({}_R f)² dt²` of a level-set foliation metric `F` on
`M × scaleOpens R hR U`. -/
def rescaleParam (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R) :
    LevelSetFoliationMetric I M (scaleOpens R hR U) where
  metric := paramRescaleMetric F hR
  sliceMetric t := F.sliceMetric ⟨R⁻¹ * t, (mem_scaleOpens hR).mp t.2⟩
  lapse p := F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩)
  contMDiff_lapse := F.contMDiff_lapse.comp (contMDiff_prodScaleMap hR U)
  lapse_pos p := F.lapse_pos (prodScaleMap R hR U p)
  inner_eq p v w := paramRescaleInner_apply F hR p v w

/-- Slice metric of `F.rescaleParam hR`. -/
@[simp, grind =]
theorem rescaleParam_sliceMetric
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R) (t : scaleOpens R hR U) :
    (F.rescaleParam hR).sliceMetric t =
      F.sliceMetric ⟨R⁻¹ * t, (mem_scaleOpens hR).mp t.2⟩ := by
  rfl

/-- Lapse function of `F.rescaleParam hR`. -/
@[simp, grind =]
theorem rescaleParam_lapse
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R) (p : M × scaleOpens R hR U) :
    (F.rescaleParam hR).lapse p =
      F.lapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) := by
  rfl

private theorem openRealExtend_rescaleParam_sliceMetric_inner
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R)
    (x : M) (v w : TangentSpace I x) :
    openRealExtend (scaleOpens R hR U)
        (fun t : scaleOpens R hR U ↦ ((F.rescaleParam hR).sliceMetric t).inner x v w) =
      fun s : ℝ ↦ openRealExtend U
        (fun u : U ↦ (F.sliceMetric u).inner x v w) (R⁻¹ * s) := by
  funext s
  by_cases hs : s ∈ scaleOpens R hR U
  · have hs' : R⁻¹ * s ∈ U := (mem_scaleOpens hR).mp hs
    rw [openRealExtend_of_mem _ hs, rescaleParam_sliceMetric, openRealExtend_of_mem _ hs']
  · have hs' : R⁻¹ * s ∉ U := fun h ↦ hs ((mem_scaleOpens hR).mpr h)
    rw [openRealExtend_of_notMem _ hs, openRealExtend_of_notMem _ hs']

/-- Under `rescaleParam`, the first time derivative of the slice metric scales by `R⁻¹`. -/
theorem rescaleParam_sliceMetricDeriv
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R)
    (p : M × scaleOpens R hR U) (v w : TangentSpace I p.1) :
    (F.rescaleParam hR).sliceMetricDeriv p v w =
      R⁻¹ * F.sliceMetricDeriv (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) v w := by
  rw [sliceMetricDeriv_apply, sliceMetricDeriv_apply,
    openRealExtend_rescaleParam_sliceMetric_inner F hR p.1 v w, deriv_paramRescale_oneDim]

/-- Under `rescaleParam`, the second time derivative of the slice metric scales by `R⁻¹ ^ 2`. -/
theorem rescaleParam_sliceMetricDeriv2
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R)
    (p : M × scaleOpens R hR U) (v w : TangentSpace I p.1) :
    (F.rescaleParam hR).sliceMetricDeriv2 p v w =
      R⁻¹ ^ 2 * F.sliceMetricDeriv2 (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) v w := by
  rw [sliceMetricDeriv2_apply, sliceMetricDeriv2_apply,
    openRealExtend_rescaleParam_sliceMetric_inner F hR p.1 v w, deriv_deriv_paramRescale_oneDim]

/-- Under `rescaleParam`, the time derivative of the lapse scales by `R⁻¹`. -/
theorem rescaleParam_lapseDeriv
    (F : LevelSetFoliationMetric I M U) {R : ℝ} (hR : 0 < R)
    (p : M × scaleOpens R hR U) :
    (F.rescaleParam hR).lapseDeriv p =
      R⁻¹ * F.lapseDeriv (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) := by
  have hext :
      openRealExtend (scaleOpens R hR U)
          (fun t : scaleOpens R hR U ↦ (F.rescaleParam hR).lapse (p.1, t)) =
        fun s : ℝ ↦ openRealExtend U (fun u : U ↦ F.lapse (p.1, u)) (R⁻¹ * s) := by
    funext s
    by_cases hs : s ∈ scaleOpens R hR U
    · have hs' : R⁻¹ * s ∈ U := (mem_scaleOpens hR).mp hs
      rw [openRealExtend_of_mem _ hs, rescaleParam_lapse, openRealExtend_of_mem _ hs']
    · have hs' : R⁻¹ * s ∉ U := fun h ↦ hs ((mem_scaleOpens hR).mpr h)
      rw [openRealExtend_of_notMem _ hs, openRealExtend_of_notMem _ hs']
  rw [lapseDeriv_apply, lapseDeriv_apply, hext, deriv_paramRescale_oneDim]

end RescaleParam

end LevelSetFoliationMetric

end RiemannianGeometry
