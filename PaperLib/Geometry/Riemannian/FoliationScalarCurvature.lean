/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.FoliationGaussCodazzi
public import PaperLib.Geometry.Riemannian.FoliationRiccati
public import PaperLib.Geometry.Riemannian.FoliationRescaling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Concordance
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Scalar Curvature and Rescaling Asymptotics for Level-Set Foliations

This module derives the normal Ricci curvature and scalar curvature formulas for a smooth
level-set foliation metric `g = h(t) + f(x, t)² dt²` on `M × U` (`U ⊆ ℝ` open), establishes their
specialization to space-independent lapses and pure time-parameter rescalings, proves uniform
`R → ∞` asymptotic convergence and positive scalar curvature concordance corollaries under uniform
two-jet bounds, and provides concrete non-vacuity witnesses, all under standard Lean axioms.

## Main declarations

* `RiemannianGeometry.LevelSetFoliationMetric.prodOrthonormalBasis`: `F.metric`-orthonormal frame
  on `T_p (M × U)` extending an `F.sliceMetric p.2`-orthonormal frame on `T_{p.1} M` by `ν_p`.
* `RiemannianGeometry.LevelSetFoliationMetric.ricciTensor_unitNormal_unitNormal`: normal Ricci
  curvature `Ric^g_p(ν_p, ν_p)` in terms of `∂_t h`, `∂_t² h`, `∂_t f`, and `Δ_{h_t} f_t`.
* `RiemannianGeometry.LevelSetFoliationMetric.timeVariationScalarTerm`,
  `RiemannianGeometry.LevelSetFoliationMetric.scalarCurvature_eq`,
  `RiemannianGeometry.LevelSetFoliationMetric.scalarCurvature_eq_add_timeVariationScalarTerm`,
  `RiemannianGeometry.LevelSetFoliationMetric.scalarCurvature_eq_of_lapse_indep`: full and
  time-only-lapse scalar curvature decompositions.
* `RiemannianGeometry.LevelSetFoliationMetric.timeVariationScalarTerm_rescaleParam`,
  `RiemannianGeometry.LevelSetFoliationMetric.scalarCurvature_rescaleParam_sub_eq_of_lapse_indep`,
  and `scalarCurvature_rescaleParam_sub_eq_mul_sub_of_lapse_indep`:
  pure time-parameter rescaling formulas.
* `RiemannianGeometry.LevelSetFoliationMetric.HasUniformTwoJetBounds`,
  `RiemannianGeometry.LevelSetFoliationMetric.tendsto_scalarCurvature_rescaleBoth_zero`,
  `RiemannianGeometry.LevelSetFoliationMetric.tendsto_scalarCurvature_rescaleBoth_atTop`,
  `RiemannianGeometry.LevelSetFoliationMetric.tendsto_scalarCurvature_rescaleParam_sub_zero`,
  `RiemannianGeometry.LevelSetFoliationMetric.tendsto_scalarCurvature_rescaleParam_sub_atTop`,
  `RiemannianGeometry.LevelSetFoliationMetric.exists_hasPositiveScalarCurvature_rescaleParam`,
  `RiemannianGeometry.LevelSetFoliationMetric.concordant_of_foliation_psc`: uniform two-jet
  bounds, `R → ∞` rescaling asymptotics, and positive scalar curvature concordance.
* `RiemannianGeometry.levelSetFoliation_quadLapse_scalarCurvature_witness`,
  `RiemannianGeometry.levelSetFoliation_timeConformal_twoJet_witness`: concrete 0-axiom witnesses.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Set TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace RiemannianGeometry

namespace LevelSetFoliationMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {U : Opens ℝ} (F : LevelSetFoliationMetric I M U)

private abbrev prodBundle (F : LevelSetFoliationMetric I M U) :
    RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
  ⟨F.metric.toRiemannianMetric⟩

private abbrev sliceBundle (F : LevelSetFoliationMetric I M U) (t : U) :
    RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
  ⟨(F.sliceMetric t).toRiemannianMetric⟩

private abbrev sliceSmooth1 (F : LevelSetFoliationMetric I M U) (t : U) :
    let _ := F.sliceBundle t
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  let _ := F.sliceBundle t
  IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)

/-! ### 1. Product orthonormal frame -/

private def prodFrameFun (p : M × U) {ι : Type*}
    (e : ι → TangentSpace I p.1) : Option ι → TangentSpace (I.prod 𝓘(ℝ)) p
  | some i => (tangentSpaceProdEquiv p).symm (e i, 0)
  | none => F.unitNormal p

omit [FiniteDimensional ℝ E] in
private theorem orthonormal_prodFrameFun (p : M × U) {ι : Type*} [Fintype ι]
    (e : let _ := F.sliceBundle p.2; OrthonormalBasis ι ℝ (TangentSpace I p.1)) :
    let _ := F.prodBundle
    Orthonormal ℝ (F.prodFrameFun p e) := by
  dsimp only
  let _ := F.prodBundle
  have hInnerProd (u v : TangentSpace (I.prod 𝓘(ℝ)) p) :
      inner ℝ u v = F.metric.inner p u v := rfl
  have hInnerSlice (u v : TangentSpace I p.1) :
      (let _ := F.sliceBundle p.2; inner ℝ u v) = (F.sliceMetric p.2).inner p.1 u v := rfl
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · cases a with
    | none =>
      have hsq : ‖F.prodFrameFun p e none‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hInnerProd]
        exact F.inner_unitNormal_self p
      nlinarith [norm_nonneg (F.prodFrameFun p e none)]
    | some i =>
      have hsq : ‖F.prodFrameFun p e (some i)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hInnerProd]
        change F.metric.inner p ((tangentSpaceProdEquiv p).symm (e i, 0))
          ((tangentSpaceProdEquiv p).symm (e i, 0)) = 1
        rw [F.inner_eq_of_snd_zero_left
          (congrArg Prod.snd (ContinuousLinearEquiv.apply_symm_apply _ _)),
          ContinuousLinearEquiv.apply_symm_apply, ← hInnerSlice]
        let _ := F.sliceBundle p.2
        rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
      nlinarith [norm_nonneg (F.prodFrameFun p e (some i))]
  · cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some j =>
        rw [hInnerProd]
        exact F.inner_eq_zero_of_fst_zero_of_snd_zero (F.unitNormal_fst p)
          (congrArg Prod.snd (ContinuousLinearEquiv.apply_symm_apply _ _))
    | some i =>
      cases b with
      | none =>
        rw [hInnerProd, F.metric.symm]
        exact F.inner_eq_zero_of_fst_zero_of_snd_zero (F.unitNormal_fst p)
          (congrArg Prod.snd (ContinuousLinearEquiv.apply_symm_apply _ _))
      | some j =>
        have hij : i ≠ j := fun h ↦ hab (congrArg some h)
        rw [hInnerProd]
        change F.metric.inner p ((tangentSpaceProdEquiv p).symm (e i, 0))
          ((tangentSpaceProdEquiv p).symm (e j, 0)) = 0
        rw [F.inner_eq_of_snd_zero_left
          (congrArg Prod.snd (ContinuousLinearEquiv.apply_symm_apply _ _)),
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
          ← hInnerSlice]
        let _ := F.sliceBundle p.2
        exact e.orthonormal.2 hij

omit [FiniteDimensional ℝ E] in
private theorem top_le_span_prodFrameFun (p : M × U) {ι : Type*} [Fintype ι]
    (e : let _ := F.sliceBundle p.2; OrthonormalBasis ι ℝ (TangentSpace I p.1)) :
    ⊤ ≤ Submodule.span ℝ (Set.range (F.prodFrameFun p e)) := by
  intro w _
  let _ := F.sliceBundle p.2
  set w₁ : TangentSpace I p.1 := (tangentSpaceProdEquiv p w).1
  set c : ℝ := F.lapse p * openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2
  have hw_decomp : w = (tangentSpaceProdEquiv p).symm (w₁, 0) + c • F.unitNormal p := by
    apply (tangentSpaceProdEquiv p).injective
    apply Prod.ext
    · simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst,
        ContinuousLinearEquiv.apply_symm_apply, F.unitNormal_fst, smul_zero, add_zero, w₁]
    · apply (openRealTangentEquiv p.2).injective
      simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd,
        ContinuousLinearEquiv.apply_symm_apply, zero_add, F.unitNormal_snd, smul_eq_mul, c]
      have hne : F.lapse p ≠ 0 := F.lapse_ne_zero p
      field_simp [hne]
  have hw₁_eq : (tangentSpaceProdEquiv p).symm (w₁, 0) =
      ∑ i : ι, (inner ℝ (e i) w₁) • F.prodFrameFun p e (some i) := by
    apply (tangentSpaceProdEquiv p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      conv_lhs => rw [← e.sum_repr' w₁]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change inner ℝ (e i) w₁ • e i =
        (tangentSpaceProdEquiv p (inner ℝ (e i) w₁ •
          (tangentSpaceProdEquiv p).symm (e i, 0))).1
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.smul_fst]
    · rw [Prod.snd_sum]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (tangentSpaceProdEquiv p (inner ℝ (e i) w₁ •
        (tangentSpaceProdEquiv p).symm (e i, 0))).2 = 0
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.smul_snd, smul_zero]
  rw [hw_decomp, hw₁_eq]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)

/-- Given an `F.sliceMetric p.2`-orthonormal basis `e` of `T_{p.1} M`, `F.prodOrthonormalBasis p e`
is the `F.metric`-orthonormal basis of `T_p (M × U)` sending `some i ↦ (e i, 0)` and
`none ↦ F.unitNormal p`. -/
def prodOrthonormalBasis (p : M × U) {ι : Type*} [Fintype ι]
    (e : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I p.1)) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    OrthonormalBasis (Option ι) ℝ (TangentSpace (I.prod 𝓘(ℝ)) p) :=
  let _ := F.prodBundle
  OrthonormalBasis.mk (F.orthonormal_prodFrameFun p e) (F.top_le_span_prodFrameFun p e)

omit [FiniteDimensional ℝ E] in
/-- Horizontal basis vectors of `F.prodOrthonormalBasis p e`. -/
@[simp, grind =]
theorem prodOrthonormalBasis_some (p : M × U) {ι : Type*} [Fintype ι]
    (e : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I p.1))
    (i : ι) :
    F.prodOrthonormalBasis p e (some i) = (tangentSpaceProdEquiv p).symm (e i, 0) := by
  let _ := F.prodBundle
  exact congrFun (OrthonormalBasis.coe_mk (F.orthonormal_prodFrameFun p e)
    (F.top_le_span_prodFrameFun p e)) (some i)

omit [FiniteDimensional ℝ E] in
/-- Normal basis vector of `F.prodOrthonormalBasis p e`. -/
@[simp, grind =]
theorem prodOrthonormalBasis_none (p : M × U) {ι : Type*} [Fintype ι]
    (e : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I p.1)) :
    F.prodOrthonormalBasis p e none = F.unitNormal p := by
  let _ := F.prodBundle
  exact congrFun (OrthonormalBasis.coe_mk (F.orthonormal_prodFrameFun p e)
    (F.top_le_span_prodFrameFun p e)) none

/-! ### 2. Normal Ricci curvature and scalar curvature formulas -/

private theorem ricciTensor_unitNormal_aux [T2Space M] (p : M × U) {ι : Type*} [Fintype ι]
    (e : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I p.1)) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).ricciTensor p
        (F.unitNormal p) (F.unitNormal p) =
      ∑ i, (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
        ((tangentSpaceProdEquiv p).symm (e i, 0)) (F.unitNormal p) (F.unitNormal p)
        ((tangentSpaceProdEquiv p).symm (e i, 0)) := by
  dsimp only
  let _ := F.prodBundle
  have : IsManifold (I.prod 𝓘(ℝ)) 2 (M × U) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
      (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    Bundle.instIsContMDiffRiemannianBundle F.metric
  let _ : ContMDiffCovariantDerivative (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)) ∞ :=
    CovariantDerivative.instContMDiffCovariantDerivativeLeviCivitaConnection
  let b := F.prodOrthonormalBasis p e
  rw [CovariantDerivative.ricciTensor_eq_sum_riemannCurvatureTensor _ p b, Fintype.sum_option]
  have hnone : (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
      (b none) (F.unitNormal p) (F.unitNormal p) (b none) = 0 := by
    rw [F.prodOrthonormalBasis_none]
    have hanti := (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor_antisymm_first
      p (F.unitNormal p) (F.unitNormal p) (F.unitNormal p) (F.unitNormal p)
    linarith
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.prodOrthonormalBasis_some]

private theorem sum_sliceHessian_and_deriv_eq (p : M × U) {ι : Type*} [Fintype ι]
    (e : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I p.1)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    (∑ i : ι, ((1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
      ((F.lapse p)⁻¹ * F.lapseDeriv p * F.sliceMetricDeriv p (e i) (e i) -
        F.sliceMetricDeriv2 p (e i) (e i) +
        (1 / 2 : ℝ) * F.sliceMetricDeriv p (F.sliceMetricDerivOp p (e i)) (e i)) -
      (F.lapse p)⁻¹ * TauCeti.Manifold.hessian I (fun y ↦ F.lapse (y, p.2)) p.1 (e i) (e i))) =
    (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
      ((F.lapse p)⁻¹ * F.lapseDeriv p * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) -
        TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p) +
        (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
          (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p)) -
    (F.lapse p)⁻¹ * laplaceBeltrami I (fun y ↦ F.lapse (y, p.2)) p.1 := by
  dsimp only
  let _ := F.sliceBundle p.2
  let _ := F.sliceSmooth1 p.2
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← TauCeti.bilinFormTrace_eq_sum (F.sliceMetricDeriv p) e,
    ← TauCeti.bilinFormTrace_eq_sum (F.sliceMetricDeriv2 p) e,
    ← TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I (fun y ↦ F.lapse (y, p.2)) p.1 e]
  have hsq : ∑ i, F.sliceMetricDeriv p (F.sliceMetricDerivOp p (e i)) (e i) =
      LinearMap.trace ℝ (TangentSpace I p.1) (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p) := by
    rw [F.sliceMetricDerivOp_def]
    exact (trace_bilinFormOp_sq_eq_sum_apply (F.sliceMetricDeriv p) e).symm
  rw [hsq]

/-- Normal Ricci curvature formula for a level-set foliation metric `g = h(t) + f(x, t)² dt²`:
`Ric^g_p(ν_p, ν_p) = (1/2) f⁻² (f⁻¹ ḟ tr(∂_t h) - tr(∂_t² h) + (1/2) tr((∂_t h^{op})²))
- f⁻¹ Δ_{h_t} f_t`. -/
theorem ricciTensor_unitNormal_unitNormal [T2Space M] (p : M × U) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).ricciTensor p
        (F.unitNormal p) (F.unitNormal p) =
      (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
        ((F.lapse p)⁻¹ * F.lapseDeriv p * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) -
          TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p) +
          (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
            (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p)) -
      (F.lapse p)⁻¹ * laplaceBeltrami I (fun y ↦ F.lapse (y, p.2)) p.1 := by
  dsimp only
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    ⟨F.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  let e := stdOrthonormalBasis ℝ (TangentSpace I p.1)
  have h1 := F.ricciTensor_unitNormal_aux p e
  dsimp only at h1
  rw [h1]
  have hterm : ∀ i,
      (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
          ((tangentSpaceProdEquiv p).symm (e i, 0)) (F.unitNormal p) (F.unitNormal p)
          ((tangentSpaceProdEquiv p).symm (e i, 0)) =
        (1 / 2 : ℝ) * (F.lapse p ^ 2)⁻¹ *
          ((F.lapse p)⁻¹ * F.lapseDeriv p * F.sliceMetricDeriv p (e i) (e i) -
            F.sliceMetricDeriv2 p (e i) (e i) +
            (1 / 2 : ℝ) * F.sliceMetricDeriv p (F.sliceMetricDerivOp p (e i)) (e i)) -
          (F.lapse p)⁻¹ *
            TauCeti.Manifold.hessian I (fun y ↦ F.lapse (y, p.2)) p.1 (e i) (e i) :=
    fun i ↦ F.riemannCurvature_vec_unitNormal_unitNormal_vec p (e i) (e i)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  exact F.sum_sliceHessian_and_deriv_eq p e

/-- The pure time-variation scalar curvature contribution of a level-set foliation metric at `p`:
`f⁻² ((3/4) tr((∂_t h^{op})²) - (1/4) (tr ∂_t h)² - tr ∂_t² h + f⁻¹ ḟ tr ∂_t h)`. -/
def timeVariationScalarTerm (p : M × U) : ℝ :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  (F.lapse p ^ 2)⁻¹ *
    ((3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
        (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p) -
      (1 / 4 : ℝ) * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2 -
      TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p) +
      (F.lapse p)⁻¹ * F.lapseDeriv p * TauCeti.bilinFormTrace (F.sliceMetricDeriv p))

/-- Unapplied definitional formula for `timeVariationScalarTerm`. -/
theorem timeVariationScalarTerm_def :
    F.timeVariationScalarTerm = fun p ↦
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
         ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
       (F.lapse p ^ 2)⁻¹ *
         ((3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
             (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p) -
           (1 / 4 : ℝ) * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2 -
           TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p) +
           (F.lapse p)⁻¹ * F.lapseDeriv p * TauCeti.bilinFormTrace (F.sliceMetricDeriv p))) := by
  rfl

/-- Evaluation formula for `timeVariationScalarTerm`. -/
@[simp, grind =]
theorem timeVariationScalarTerm_apply (p : M × U) :
    F.timeVariationScalarTerm p =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
         ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
       (F.lapse p ^ 2)⁻¹ *
         ((3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
             (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p) -
           (1 / 4 : ℝ) * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2 -
           TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p) +
           (F.lapse p)⁻¹ * F.lapseDeriv p * TauCeti.bilinFormTrace (F.sliceMetricDeriv p))) := by
  rfl

private theorem scalarCurvature_prod_decomp [T2Space M] (p : M × U) {ι : Type*} [Fintype ι]
    (e : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I p.1)) :
    let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
      ⟨F.metric.toRiemannianMetric⟩
    F.metric.scalarCurvature p =
      2 * (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).ricciTensor p
          (F.unitNormal p) (F.unitNormal p) +
      ∑ j : ι, ∑ k : ι, (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
        ((tangentSpaceProdEquiv p).symm (e k, 0))
        ((tangentSpaceProdEquiv p).symm (e j, 0))
        ((tangentSpaceProdEquiv p).symm (e j, 0))
        ((tangentSpaceProdEquiv p).symm (e k, 0)) := by
  dsimp only
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    ⟨F.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
      (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    Bundle.instIsContMDiffRiemannianBundle F.metric
  let _ : ContMDiffCovariantDerivative (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)) ∞ :=
    CovariantDerivative.instContMDiffCovariantDerivativeLeviCivitaConnection
  let b := F.prodOrthonormalBasis p e
  rw [F.metric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl p,
    CovariantDerivative.scalarCurvature_eq_sum_riemannCurvatureTensor _ p b, Fintype.sum_option]
  have hric :
      ∑ k : Option ι, (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
          (b k) (b none) (b none) (b k) =
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).ricciTensor p
          (F.unitNormal p) (F.unitNormal p) := by
    rw [F.prodOrthonormalBasis_none,
      CovariantDerivative.ricciTensor_eq_sum_riemannCurvatureTensor _ p b]
  have hcol_none (j : ι) :
      (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
          (b none) (b (some j)) (b (some j)) (b none) =
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
          (b (some j)) (b none) (b none) (b (some j)) := by
    have hmc := isMetricCompatible_leviCivitaConnection (I.prod 𝓘(ℝ)) (M := M × U)
    rw [CovariantDerivative.riemannCurvatureTensor_antisymm_first,
      hmc.riemannCurvatureTensor_antisymm_last, neg_neg]
  have hsum_some :
      ∑ j : ι, ∑ k : Option ι, (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
          (b k) (b (some j)) (b (some j)) (b k) =
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).ricciTensor p
            (F.unitNormal p) (F.unitNormal p) +
          ∑ j : ι, ∑ k : ι, (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
            (b (some k)) (b (some j)) (b (some j)) (b (some k)) := by
    simp_rw [Fintype.sum_option, Finset.sum_add_distrib, hcol_none]
    congr 1
    rw [CovariantDerivative.ricciTensor_eq_sum_riemannCurvatureTensor _ p b, Fintype.sum_option]
    have h0 : (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
        (b none) (F.unitNormal p) (F.unitNormal p) (b none) = 0 := by
      rw [F.prodOrthonormalBasis_none]
      have hanti :=
        (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor_antisymm_first
          p (F.unitNormal p) (F.unitNormal p) (F.unitNormal p) (F.unitNormal p)
      linarith
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [F.prodOrthonormalBasis_none]
  rw [hric, hsum_some]
  simp_rw [b, F.prodOrthonormalBasis_some]
  ring

private theorem sum_horiz_riemann_eq_sliceScalar [T2Space M] (p : M × U) {ι : Type*} [Fintype ι]
    (e : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I p.1)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    (∑ j : ι, ∑ k : ι,
      (let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
         ⟨F.metric.toRiemannianMetric⟩
       (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
         ((tangentSpaceProdEquiv p).symm (e k, 0))
         ((tangentSpaceProdEquiv p).symm (e j, 0))
         ((tangentSpaceProdEquiv p).symm (e j, 0))
         ((tangentSpaceProdEquiv p).symm (e k, 0)))) =
      (F.sliceMetric p.2).scalarCurvature p.1 +
        (1 / 4 : ℝ) * (F.lapse p ^ 2)⁻¹ *
          (LinearMap.trace ℝ (TangentSpace I p.1)
              (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p) -
            TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2) := by
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle (F.sliceMetric p.2)
  let _ : ContMDiffCovariantDerivative (leviCivitaConnection I M) ∞ :=
    CovariantDerivative.instContMDiffCovariantDerivativeLeviCivitaConnection
  have hstep :
      (∑ j : ι, ∑ k : ι,
          (let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
             ⟨F.metric.toRiemannianMetric⟩
           (leviCivitaConnection (I.prod 𝓘(ℝ)) (M × U)).riemannCurvatureTensor p
             ((tangentSpaceProdEquiv p).symm (e k, 0))
             ((tangentSpaceProdEquiv p).symm (e j, 0))
             ((tangentSpaceProdEquiv p).symm (e j, 0))
             ((tangentSpaceProdEquiv p).symm (e k, 0)))) =
        ∑ j : ι, ∑ k : ι,
          ((leviCivitaConnection I M).riemannCurvatureTensor p.1 (e k) (e j) (e j) (e k) +
          (1 / 4 : ℝ) * (F.lapse p ^ 2)⁻¹ *
            (F.sliceMetricDeriv p (e k) (e j) * F.sliceMetricDeriv p (e j) (e k) -
              F.sliceMetricDeriv p (e k) (e k) * F.sliceMetricDeriv p (e j) (e j))) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      F.riemannCurvature_horiz_vec p (e k) (e j) (e j) (e k)
  rw [hstep, (F.sliceMetric p.2).scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl p.1,
    CovariantDerivative.scalarCurvature_eq_sum_riemannCurvatureTensor _ p.1 e]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1; congr 1; congr 1
  · rw [F.sliceMetricDerivOp_def, trace_bilinFormOp_sq_eq_sum_mul (F.sliceMetricDeriv p) e]
    exact Finset.sum_comm
  · rw [TauCeti.bilinFormTrace_eq_sum (F.sliceMetricDeriv p) e, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Full scalar curvature formula for a level-set foliation metric `g = h(t) + f(x, t)² dt²`:
`Scal(g)(p) = Scal(h_t)(x) + f⁻² ((3/4) tr((∂_t h^{op})²) - (1/4) (tr ∂_t h)² - tr ∂_t² h
+ f⁻¹ ḟ tr ∂_t h) - 2 f⁻¹ Δ_{h_t} f_t`. -/
theorem scalarCurvature_eq [T2Space M] (p : M × U) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
    F.metric.scalarCurvature p =
      (F.sliceMetric p.2).scalarCurvature p.1 +
        (F.lapse p ^ 2)⁻¹ *
          ((3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
              (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p) -
            (1 / 4 : ℝ) * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2 -
            TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p) +
            (F.lapse p)⁻¹ * F.lapseDeriv p * TauCeti.bilinFormTrace (F.sliceMetricDeriv p)) -
        2 * (F.lapse p)⁻¹ * laplaceBeltrami I (fun y ↦ F.lapse (y, p.2)) p.1 := by
  dsimp only
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    ⟨F.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
  let e := stdOrthonormalBasis ℝ (TangentSpace I p.1)
  have h1 := F.scalarCurvature_prod_decomp p e
  have h2 := F.sum_horiz_riemann_eq_sliceScalar p e
  dsimp only at h1 h2
  rw [h1, h2, F.ricciTensor_unitNormal_unitNormal p]
  ring

/-- Compact scalar curvature formula separating `F.timeVariationScalarTerm p`. -/
theorem scalarCurvature_eq_add_timeVariationScalarTerm [T2Space M] (p : M × U) :
    F.metric.scalarCurvature p =
      (F.sliceMetric p.2).scalarCurvature p.1 + F.timeVariationScalarTerm p -
        2 * (F.lapse p)⁻¹ *
          (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
             ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
             IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
           laplaceBeltrami I (fun y ↦ F.lapse (y, p.2)) p.1) := by
  rw [F.scalarCurvature_eq p, F.timeVariationScalarTerm_apply p]

/-- Scalar curvature formula when the lapse depends only on the time parameter `t`. -/
theorem scalarCurvature_eq_of_lapse_indep [T2Space M]
    (hlapse : ∀ (t : U) (x y : M), F.lapse (x, t) = F.lapse (y, t)) (p : M × U) :
    F.metric.scalarCurvature p =
      (F.sliceMetric p.2).scalarCurvature p.1 + F.timeVariationScalarTerm p := by
  rw [F.scalarCurvature_eq_add_timeVariationScalarTerm p]
  have hconst : (fun y : M ↦ F.lapse (y, p.2)) = fun _ : M ↦ F.lapse p :=
    funext fun y ↦ hlapse p.2 y p.1
  have hlap :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
         ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
       laplaceBeltrami I (fun y ↦ F.lapse (y, p.2)) p.1) = 0 := by
    let _ := F.sliceBundle p.2
    let _ := F.sliceSmooth1 p.2
    have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    rw [hconst, TauCeti.Manifold.laplaceBeltrami_const]
  rw [hlap, mul_zero, sub_zero]

/-! ### 3. Pure parameter-rescaling scalar curvature formula -/

omit [FiniteDimensional ℝ E] in
private theorem rescaleParam_sliceMetricDeriv_eq {R : ℝ} (hR : 0 < R)
    (p : M × scaleOpens R hR U) :
    (F.rescaleParam hR).sliceMetricDeriv p =
      R⁻¹ • F.sliceMetricDeriv (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) := by
  refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  exact F.rescaleParam_sliceMetricDeriv hR p v w

omit [FiniteDimensional ℝ E] in
private theorem rescaleParam_sliceMetricDeriv2_eq {R : ℝ} (hR : 0 < R)
    (p : M × scaleOpens R hR U) :
    (F.rescaleParam hR).sliceMetricDeriv2 p =
      (R⁻¹ ^ 2) • F.sliceMetricDeriv2 (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) := by
  refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  exact F.rescaleParam_sliceMetricDeriv2 hR p v w

private theorem rescaleParam_sliceMetricDerivOp_eq {R : ℝ} (hR : 0 < R)
    (p : M × scaleOpens R hR U) :
    (F.rescaleParam hR).sliceMetricDerivOp p =
      R⁻¹ • F.sliceMetricDerivOp (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) := by
  let q : M × U := (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric q.2).toRiemannianMetric⟩
  apply LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [ContMDiffRiemannianMetric.inner_riemannianBundle,
    ContMDiffRiemannianMetric.inner_riemannianBundle,
    LinearMap.smul_apply, map_smul, smul_apply, smul_eq_mul,
    F.sliceMetric_inner_sliceMetricDerivOp q v w]
  have h1 := (F.rescaleParam hR).sliceMetric_inner_sliceMetricDerivOp p v w
  rw [F.rescaleParam_sliceMetric hR p.2, F.rescaleParam_sliceMetricDeriv_eq hR p] at h1
  simpa only [LinearMap.smul_apply, smul_eq_mul] using h1

/-- Under pure time-parameter rescaling `rescaleParam`, `timeVariationScalarTerm` scales by
`R⁻¹ ^ 2` composed with parameter rescaling. -/
theorem timeVariationScalarTerm_rescaleParam {R : ℝ} (hR : 0 < R)
    (p : M × scaleOpens R hR U) :
    (F.rescaleParam hR).timeVariationScalarTerm p =
      R⁻¹ ^ 2 *
        F.timeVariationScalarTerm (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) := by
  have hslice_eq : ((F.rescaleParam hR).sliceBundle p.2) =
      F.sliceBundle ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩ := by
    simp only [sliceBundle, F.rescaleParam_sliceMetric]
  rw [timeVariationScalarTerm_apply, timeVariationScalarTerm_apply,
    F.rescaleParam_lapse hR p, F.rescaleParam_lapseDeriv hR p,
    F.rescaleParam_sliceMetricDeriv_eq hR p, F.rescaleParam_sliceMetricDeriv2_eq hR p,
    F.rescaleParam_sliceMetricDerivOp_eq hR p]
  dsimp only
  let q : M × U := (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩)
  change ((F.lapse q) ^ 2)⁻¹ *
      ((3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
          ((R⁻¹ • F.sliceMetricDerivOp q) * (R⁻¹ • F.sliceMetricDerivOp q)) -
        (1 / 4 : ℝ) * (let _ := (F.rescaleParam hR).sliceBundle p.2;
          TauCeti.bilinFormTrace (R⁻¹ • F.sliceMetricDeriv q)) ^ 2 -
        (let _ := (F.rescaleParam hR).sliceBundle p.2;
          TauCeti.bilinFormTrace ((R⁻¹ ^ 2) • F.sliceMetricDeriv2 q)) +
        (F.lapse q)⁻¹ * (R⁻¹ * F.lapseDeriv q) *
          (let _ := (F.rescaleParam hR).sliceBundle p.2;
            TauCeti.bilinFormTrace (R⁻¹ • F.sliceMetricDeriv q))) =
    R⁻¹ ^ 2 * ((F.lapse q ^ 2)⁻¹ *
      ((3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
          (F.sliceMetricDerivOp q * F.sliceMetricDerivOp q) -
        (1 / 4 : ℝ) * (let _ := F.sliceBundle q.2;
          TauCeti.bilinFormTrace (F.sliceMetricDeriv q)) ^ 2 -
        (let _ := F.sliceBundle q.2; TauCeti.bilinFormTrace (F.sliceMetricDeriv2 q)) +
        (F.lapse q)⁻¹ * F.lapseDeriv q *
          (let _ := F.sliceBundle q.2; TauCeti.bilinFormTrace (F.sliceMetricDeriv q))))
  rw [hslice_eq]
  let _ := F.sliceBundle q.2
  simp only [map_smul, smul_eq_mul, mul_smul_comm, smul_mul_assoc]
  ring

/-- Scalar curvature difference under pure time-parameter rescaling when the lapse depends only
on the time parameter: `Scal({}_R g)(x, t) - Scal(h(R⁻¹ t))(x) = R⁻¹ ^ 2 * T(x, R⁻¹ t)`. -/
theorem scalarCurvature_rescaleParam_sub_eq_of_lapse_indep [T2Space M]
    (hlapse : ∀ (t : U) (x y : M), F.lapse (x, t) = F.lapse (y, t))
    {R : ℝ} (hR : 0 < R) (p : M × scaleOpens R hR U) :
    (F.rescaleParam hR).metric.scalarCurvature p -
        (F.sliceMetric ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩).scalarCurvature p.1 =
      R⁻¹ ^ 2 *
        F.timeVariationScalarTerm (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) := by
  have hlapseR : ∀ (t : scaleOpens R hR U) (x y : M),
      (F.rescaleParam hR).lapse (x, t) = (F.rescaleParam hR).lapse (y, t) := fun t x y ↦ by
    rw [F.rescaleParam_lapse, F.rescaleParam_lapse]
    exact hlapse ⟨R⁻¹ * t, (mem_scaleOpens hR).mp t.2⟩ x y
  rw [(F.rescaleParam hR).scalarCurvature_eq_of_lapse_indep hlapseR p,
    F.rescaleParam_sliceMetric hR p.2, add_sub_cancel_left,
    F.timeVariationScalarTerm_rescaleParam hR p]

/-- Scalar curvature difference under pure time-parameter rescaling expressed in terms of the
unrescaled scalar curvature difference. -/
theorem scalarCurvature_rescaleParam_sub_eq_mul_sub_of_lapse_indep [T2Space M]
    (hlapse : ∀ (t : U) (x y : M), F.lapse (x, t) = F.lapse (y, t))
    {R : ℝ} (hR : 0 < R) (p : M × scaleOpens R hR U) :
    (F.rescaleParam hR).metric.scalarCurvature p -
        (F.sliceMetric ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩).scalarCurvature p.1 =
      R⁻¹ ^ 2 *
        (F.metric.scalarCurvature (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩) -
          (F.sliceMetric ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩).scalarCurvature p.1) := by
  rw [F.scalarCurvature_rescaleParam_sub_eq_of_lapse_indep hlapse hR p,
    F.scalarCurvature_eq_of_lapse_indep hlapse (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩),
    add_sub_cancel_left]

/-! ### 4. Uniform two-jet bounds, `R → ∞` asymptotics, and PSC concordance -/

/-- Uniform two-jet bounds for a level-set foliation metric `F` on `M × U`: a uniform positive
lower bound on `f` together with uniform bounds on `|∂_t f|`, `|Δ_{h_t} f_t|`, `|Scal(h_t)|`,
`|tr_{h_t}(∂_t h)|`, `|tr((∂_t h^{op})²)|`, and `|tr_{h_t}(∂_t² h)|`. -/
structure HasUniformTwoJetBounds [T2Space M] (F : LevelSetFoliationMetric I M U) : Prop where
  /-- Uniform positive lower bound on the lapse `f`. -/
  exists_pos_le_lapse : ∃ δ : ℝ, 0 < δ ∧ ∀ p : M × U, δ ≤ F.lapse p
  /-- Uniform bound on `|∂_t f|`. -/
  exists_lapseDeriv_le : ∃ C : ℝ, ∀ p : M × U, |F.lapseDeriv p| ≤ C
  /-- Uniform bound on `|Δ_{h_t} f_t|`. -/
  exists_laplaceBeltrami_lapse_le :
    ∃ C : ℝ, ∀ p : M × U,
      |(let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
        laplaceBeltrami I (fun y ↦ F.lapse (y, p.2)) p.1)| ≤ C
  /-- Uniform bound on `|Scal(h_t)|`. -/
  exists_sliceScalarCurvature_le :
    ∃ C : ℝ, ∀ p : M × U, |(F.sliceMetric p.2).scalarCurvature p.1| ≤ C
  /-- Uniform bound on `|tr_{h_t}(∂_t h)|`. -/
  exists_trace_sliceMetricDeriv_le :
    ∃ C : ℝ, ∀ p : M × U,
      |(let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
        TauCeti.bilinFormTrace (F.sliceMetricDeriv p))| ≤ C
  /-- Uniform bound on `|tr((∂_t h^{op})²)|`. -/
  exists_trace_sliceMetricDerivOp_sq_le :
    ∃ C : ℝ, ∀ p : M × U,
      |LinearMap.trace ℝ (TangentSpace I p.1)
        (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p)| ≤ C
  /-- Uniform bound on `|tr_{h_t}(∂_t² h)|`. -/
  exists_trace_sliceMetricDeriv2_le :
    ∃ C : ℝ, ∀ p : M × U,
      |(let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
        TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p))| ≤ C

/-- Uniform two-jet bounds imply a uniform bound on `|F.timeVariationScalarTerm p|`. -/
theorem HasUniformTwoJetBounds.bdd_timeVariationScalarTerm [T2Space M]
    {F : LevelSetFoliationMetric I M U} (hF : F.HasUniformTwoJetBounds) :
    ∃ C : ℝ, ∀ p : M × U, |F.timeVariationScalarTerm p| ≤ C := by
  obtain ⟨δ, hδ, hδ_le⟩ := hF.exists_pos_le_lapse
  obtain ⟨Cf', hCf'⟩ := hF.exists_lapseDeriv_le
  obtain ⟨Ch1, hCh1⟩ := hF.exists_trace_sliceMetricDeriv_le
  obtain ⟨Ch1sq, hCh1sq⟩ := hF.exists_trace_sliceMetricDerivOp_sq_le
  obtain ⟨Ch2, hCh2⟩ := hF.exists_trace_sliceMetricDeriv2_le
  set Mf' := max Cf' 0
  set Mh1 := max Ch1 0
  set Mh1sq := max Ch1sq 0
  set Mh2 := max Ch2 0
  have hMf' : 0 ≤ Mf' := le_max_right _ _
  refine ⟨δ⁻¹ ^ 2 * ((3 / 4 : ℝ) * Mh1sq + (1 / 4 : ℝ) * Mh1 ^ 2 + Mh2 + δ⁻¹ * Mf' * Mh1),
    fun p ↦ ?_⟩
  rw [F.timeVariationScalarTerm_apply p]
  let _ := F.sliceBundle p.2
  have hinv_le : (F.lapse p)⁻¹ ≤ δ⁻¹ := (inv_le_inv₀ (F.lapse_pos p) hδ).mpr (hδ_le p)
  have hinv_pos : 0 ≤ (F.lapse p)⁻¹ := inv_nonneg.mpr (F.lapse_pos p).le
  have hinv2_le : (F.lapse p ^ 2)⁻¹ ≤ δ⁻¹ ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hinv_pos hinv_le 2
  have h1 : |F.lapseDeriv p| ≤ Mf' := (hCf' p).trans (le_max_left _ _)
  have h2 : |TauCeti.bilinFormTrace (F.sliceMetricDeriv p)| ≤ Mh1 :=
    (hCh1 p).trans (le_max_left _ _)
  have h3 : |LinearMap.trace ℝ (TangentSpace I p.1)
      (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p)| ≤ Mh1sq :=
    (hCh1sq p).trans (le_max_left _ _)
  have h4 : |TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p)| ≤ Mh2 :=
    (hCh2 p).trans (le_max_left _ _)
  have h2sq : |TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2| ≤ Mh1 ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hprod : |(F.lapse p)⁻¹ * F.lapseDeriv p * TauCeti.bilinFormTrace (F.sliceMetricDeriv p)| ≤
      δ⁻¹ * Mf' * Mh1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hinv_pos]
    exact mul_le_mul (mul_le_mul hinv_le h1 (abs_nonneg _) (inv_nonneg.mpr hδ.le))
      h2 (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hδ.le) hMf')
  have hbracket :
      |(3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
            (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p) -
          (1 / 4 : ℝ) * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2 -
          TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p) +
          (F.lapse p)⁻¹ * F.lapseDeriv p * TauCeti.bilinFormTrace (F.sliceMetricDeriv p)| ≤
        (3 / 4 : ℝ) * Mh1sq + (1 / 4 : ℝ) * Mh1 ^ 2 + Mh2 + δ⁻¹ * Mf' * Mh1 := by
    have ha := abs_add_le
      ((3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
          (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p) -
        (1 / 4 : ℝ) * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2 -
        TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p))
      ((F.lapse p)⁻¹ * F.lapseDeriv p * TauCeti.bilinFormTrace (F.sliceMetricDeriv p))
    have hb := abs_sub
      ((3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
          (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p) -
        (1 / 4 : ℝ) * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2)
      (TauCeti.bilinFormTrace (F.sliceMetricDeriv2 p))
    have hc := abs_sub
      ((3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
          (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p))
      ((1 / 4 : ℝ) * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2)
    have h3' : |(3 / 4 : ℝ) * LinearMap.trace ℝ (TangentSpace I p.1)
        (F.sliceMetricDerivOp p * F.sliceMetricDerivOp p)| ≤ (3 / 4 : ℝ) * Mh1sq := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith
    have h2' : |(1 / 4 : ℝ) * TauCeti.bilinFormTrace (F.sliceMetricDeriv p) ^ 2| ≤
        (1 / 4 : ℝ) * Mh1 ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith
    linarith
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (F.lapse_sq_pos p).le)]
  exact mul_le_mul hinv2_le hbracket (abs_nonneg _) (by positivity)

/-- Uniform two-jet bounds imply a uniform bound on the ambient scalar curvature `|Scal(g)(p)|`. -/
theorem HasUniformTwoJetBounds.bdd_scalarCurvature [T2Space M]
    {F : LevelSetFoliationMetric I M U} (hF : F.HasUniformTwoJetBounds) :
    ∃ C : ℝ, ∀ p : M × U, |F.metric.scalarCurvature p| ≤ C := by
  obtain ⟨δ, hδ, hδ_le⟩ := hF.exists_pos_le_lapse
  obtain ⟨Cs, hCs⟩ := hF.exists_sliceScalarCurvature_le
  obtain ⟨CΔ, hCΔ⟩ := hF.exists_laplaceBeltrami_lapse_le
  obtain ⟨Ct, hCt⟩ := hF.bdd_timeVariationScalarTerm
  set MΔ := max CΔ 0
  refine ⟨max Cs 0 + max Ct 0 + 2 * δ⁻¹ * MΔ, fun p ↦ ?_⟩
  rw [F.scalarCurvature_eq_add_timeVariationScalarTerm p]
  have hinv_le : (F.lapse p)⁻¹ ≤ δ⁻¹ := (inv_le_inv₀ (F.lapse_pos p) hδ).mpr (hδ_le p)
  have hinv_pos : 0 ≤ (F.lapse p)⁻¹ := inv_nonneg.mpr (F.lapse_pos p).le
  have h1 := (hCs p).trans (le_max_left _ 0)
  have h2 := (hCt p).trans (le_max_left _ 0)
  have h3 := (hCΔ p).trans (le_max_left _ 0)
  have hlap_term :
      |2 * (F.lapse p)⁻¹ *
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
           IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
         laplaceBeltrami I (fun y ↦ F.lapse (y, p.2)) p.1)| ≤ 2 * δ⁻¹ * MΔ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hinv_pos]
    exact mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
  have hsub := abs_sub
    ((F.sliceMetric p.2).scalarCurvature p.1 + F.timeVariationScalarTerm p)
    (2 * (F.lapse p)⁻¹ *
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
         ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
       laplaceBeltrami I (fun y ↦ F.lapse (y, p.2)) p.1))
  have hadd := abs_add_le ((F.sliceMetric p.2).scalarCurvature p.1) (F.timeVariationScalarTerm p)
  linarith

private theorem exists_large_inv_sq_mul_lt {C ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → R⁻¹ ^ 2 * max C 0 < ε := by
  set M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨Real.sqrt (M / ε) + 1, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hgt : Real.sqrt (M / ε) < R := by linarith
  have hsq : M / ε < R ^ 2 := by
    calc M / ε = Real.sqrt (M / ε) ^ 2 := (Real.sq_sqrt (div_nonneg hM hε.le)).symm
      _ < R ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num)
  have hMlt : M < R ^ 2 * ε := (div_lt_iff₀ hε).mp hsq
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
  rw [inv_pow]
  calc (R ^ 2)⁻¹ * M < (R ^ 2)⁻¹ * (R ^ 2 * ε) := mul_lt_mul_of_pos_left hMlt (inv_pos.mpr hR2_pos)
    _ = ε := by field_simp [hR2_pos.ne']

/-- Under uniform two-jet bounds, the scalar curvature of the combined rescaling `F.rescaleBoth hR`
converges uniformly to `0` as `R → ∞`. -/
theorem tendsto_scalarCurvature_rescaleBoth_zero [T2Space M]
    (hF : F.HasUniformTwoJetBounds) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ (R : ℝ) (hR : 0 < R), R₀ ≤ R →
        ∀ p : M × scaleOpens R hR U, |(F.rescaleBoth hR).metric.scalarCurvature p| < ε := by
  obtain ⟨C, hC⟩ := hF.bdd_scalarCurvature
  intro ε hε
  obtain ⟨R₀, hR₀, hbound⟩ := exists_large_inv_sq_mul_lt (C := C) hε
  refine ⟨R₀, hR₀, fun R hR hle p ↦ ?_⟩
  rw [F.scalarCurvature_rescaleBoth hR p, abs_mul, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left C 0)) (by positivity))
    (hbound R hle)

/-- Pointwise `Filter.Tendsto` form of the `rescaleBoth` scalar curvature limit as `R → ∞`. -/
theorem tendsto_scalarCurvature_rescaleBoth_atTop [T2Space M] (p : M × U) :
    Filter.Tendsto
      (fun R : ℝ ↦ if hR : 0 < R then
        (F.rescaleBoth hR).metric.scalarCurvature
          (p.1, ⟨R * p.2, by rw [mem_scaleOpens, inv_mul_cancel_left₀ hR.ne']; exact p.2.2⟩)
        else 0)
      Filter.atTop (𝓝 0) := by
  have hlim : Filter.Tendsto (fun R : ℝ ↦ R⁻¹ ^ 2 * F.metric.scalarCurvature p)
      Filter.atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] using
      ((tendsto_inv_atTop_zero.pow 2).mul_const (F.metric.scalarCurvature p))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  split_ifs with hR'
  · rw [F.scalarCurvature_rescaleBoth hR']
    congr 2
    exact Prod.ext rfl (Subtype.ext (inv_mul_cancel_left₀ hR'.ne' p.2.1)).symm
  · exact absurd hR hR'

/-- Under uniform two-jet bounds and a space-independent lapse, the difference between the scalar
curvature of `F.rescaleParam hR` and the rescaled slice scalar curvature converges uniformly to `0`
as `R → ∞`. -/
theorem tendsto_scalarCurvature_rescaleParam_sub_zero [T2Space M]
    (hlapse : ∀ (t : U) (x y : M), F.lapse (x, t) = F.lapse (y, t))
    (hF : F.HasUniformTwoJetBounds) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ (R : ℝ) (hR : 0 < R), R₀ ≤ R →
        ∀ p : M × scaleOpens R hR U,
          |(F.rescaleParam hR).metric.scalarCurvature p -
            (F.sliceMetric ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩).scalarCurvature p.1| < ε := by
  obtain ⟨C, hC⟩ := hF.bdd_timeVariationScalarTerm
  intro ε hε
  obtain ⟨R₀, hR₀, hbound⟩ := exists_large_inv_sq_mul_lt (C := C) hε
  refine ⟨R₀, hR₀, fun R hR hle p ↦ ?_⟩
  rw [F.scalarCurvature_rescaleParam_sub_eq_of_lapse_indep hlapse hR p, abs_mul,
    abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left C 0)) (by positivity))
    (hbound R hle)

/-- Pointwise `Filter.Tendsto` form of the `rescaleParam` scalar curvature limit as `R → ∞`. -/
theorem tendsto_scalarCurvature_rescaleParam_sub_atTop [T2Space M]
    (hlapse : ∀ (t : U) (x y : M), F.lapse (x, t) = F.lapse (y, t)) (p : M × U) :
    Filter.Tendsto
      (fun R : ℝ ↦ if hR : 0 < R then
        (F.rescaleParam hR).metric.scalarCurvature
          (p.1, ⟨R * p.2, by rw [mem_scaleOpens, inv_mul_cancel_left₀ hR.ne']; exact p.2.2⟩) -
          (F.sliceMetric p.2).scalarCurvature p.1
        else 0)
      Filter.atTop (𝓝 0) := by
  have hlim : Filter.Tendsto (fun R : ℝ ↦ R⁻¹ ^ 2 * F.timeVariationScalarTerm p)
      Filter.atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] using
      ((tendsto_inv_atTop_zero.pow 2).mul_const (F.timeVariationScalarTerm p))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  split_ifs with hR'
  · have hsub := F.scalarCurvature_rescaleParam_sub_eq_of_lapse_indep hlapse hR'
      (p.1, ⟨R * p.2, by rw [mem_scaleOpens, inv_mul_cancel_left₀ hR'.ne']; exact p.2.2⟩)
    have hpt : (⟨R⁻¹ * (R * p.2), (mem_scaleOpens hR').mp
        (by rw [mem_scaleOpens, inv_mul_cancel_left₀ hR'.ne']; exact p.2.2)⟩ : U) = p.2 :=
      Subtype.ext (inv_mul_cancel_left₀ hR'.ne' p.2.1)
    rw [hpt] at hsub
    exact hsub.symm
  · exact absurd hR hR'

/-- If the lapse depends only on time, `F` satisfies uniform two-jet bounds, and the slice scalar
curvature has a uniform positive lower bound `c > 0`, then `F.rescaleParam hR` has strictly
positive scalar curvature for all sufficiently large `R`. -/
theorem exists_hasPositiveScalarCurvature_rescaleParam [T2Space M]
    (hlapse : ∀ (t : U) (x y : M), F.lapse (x, t) = F.lapse (y, t))
    (hF : F.HasUniformTwoJetBounds)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ p : M × U, c ≤ (F.sliceMetric p.2).scalarCurvature p.1) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (R : ℝ) (hR : 0 < R), R₀ ≤ R →
      (F.rescaleParam hR).metric.HasPositiveScalarCurvature := by
  obtain ⟨c, hc_pos, hc_le⟩ := hc
  obtain ⟨R₀, hR₀, hsmall⟩ := F.tendsto_scalarCurvature_rescaleParam_sub_zero hlapse hF c hc_pos
  refine ⟨R₀, hR₀, fun R hR hle ↦ (ContMDiffRiemannianMetric.hasPositiveScalarCurvature_iff _).mpr
    fun p ↦ ?_⟩
  have h1 := hsmall R hR hle p
  have h2 := hc_le (p.1, ⟨R⁻¹ * p.2, (mem_scaleOpens hR).mp p.2.2⟩)
  linarith [(abs_lt.mp h1).1]

private def toScaleTopOpens (R : ℝ) (hR : 0 < R) (t : ℝ) :
    scaleOpens R hR (⊤ : Opens ℝ) :=
  ⟨t, (mem_scaleOpens hR).mpr trivial⟩

private theorem contMDiff_toScaleTopOpens {n : ℕ∞ω} (R : ℝ) (hR : 0 < R) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) n (toScaleTopOpens R hR) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff (scaleOpens R hR (⊤ : Opens ℝ))
    (toScaleTopOpens R hR)).mp contMDiff_id

private theorem isInvertible_mfderiv_toScaleTopOpens (R : ℝ) (hR : 0 < R) (t : ℝ) :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ) (toScaleTopOpens R hR) t).IsInvertible := by
  set A := mfderiv 𝓘(ℝ) 𝓘(ℝ) (toScaleTopOpens R hR) t
  set B := mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : scaleOpens R hR (⊤ : Opens ℝ) → ℝ)
    (toScaleTopOpens R hR t)
  have hA : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (toScaleTopOpens R hR) t :=
    (contMDiff_toScaleTopOpens (n := 1) R hR t).mdifferentiableAt one_ne_zero
  have hB : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : scaleOpens R hR (⊤ : Opens ℝ) → ℝ)
      (toScaleTopOpens R hR t) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := scaleOpens R hR (⊤ : Opens ℝ))).mdifferentiableAt
      one_ne_zero
  have hBA : B.comp A = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) t) := by
    rw [← mfderiv_comp t hB hA]
    exact mfderiv_id
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (toScaleTopOpens R hR t)) := by
    have hcomp := mfderiv_comp (toScaleTopOpens R hR t) hA hB
    rw [show toScaleTopOpens R hR ∘ (Subtype.val : scaleOpens R hR (⊤ : Opens ℝ) → ℝ) = id from
      funext fun s ↦ Subtype.ext rfl, mfderiv_id] at hcomp
    exact hcomp.symm
  refine ⟨{
    toLinearEquiv := LinearEquiv.ofLinearMap A.toLinearMap B.toLinearMap
      (LinearMap.ext fun y ↦ DFunLike.congr_fun hAB y)
      (LinearMap.ext fun x ↦ DFunLike.congr_fun hBA x)
    continuous_toFun := A.continuous
    continuous_invFun := B.continuous
  }, rfl⟩

private theorem openRealTangentEquiv_mfderiv_toScaleTopOpens (R : ℝ) (hR : 0 < R)
    (t : ℝ) (u : TangentSpace 𝓘(ℝ) t) :
    openRealTangentEquiv (toScaleTopOpens R hR t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (toScaleTopOpens R hR) t u) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) t u := by
  rw [openRealTangentEquiv_apply]
  have hA : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (toScaleTopOpens R hR) t :=
    (contMDiff_toScaleTopOpens (n := 1) R hR t).mdifferentiableAt one_ne_zero
  have hB : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : scaleOpens R hR (⊤ : Opens ℝ) → ℝ)
      (toScaleTopOpens R hR t) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := scaleOpens R hR (⊤ : Opens ℝ))).mdifferentiableAt
      one_ne_zero
  have hcomp := DFunLike.congr_fun (mvfderiv_comp t hB hA) u
  rw [ContinuousLinearMap.comp_apply] at hcomp
  rw [← hcomp]
  change mvfderiv 𝓘(ℝ) id t u = _
  rw [mvfderiv_eq_fderiv, fderiv_id, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe]

/-- Foliation-rescaling positive scalar curvature concordance: if a smooth unit-lapse foliation
metric `F` on `M × (⊤ : Opens ℝ)` has uniform two-jet bounds, uniformly positive slice scalar
curvature, and agrees with `g₀` for `t ≤ a` and `g₁` for `t ≥ b`, then `g₀` and `g₁` are
concordant. -/
theorem concordant_of_foliation_psc [T2Space M]
    (F : LevelSetFoliationMetric I M (⊤ : Opens ℝ))
    (hlapse : ∀ p : M × (⊤ : Opens ℝ), F.lapse p = 1)
    (hF : F.HasUniformTwoJetBounds)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ p : M × (⊤ : Opens ℝ), c ≤ (F.sliceMetric p.2).scalarCurvature p.1)
    {g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ}
    (h₀ : ∀ t : (⊤ : Opens ℝ), (t : ℝ) ≤ a → F.sliceMetric t = g₀)
    (h₁ : ∀ t : (⊤ : Opens ℝ), b ≤ (t : ℝ) → F.sliceMetric t = g₁) :
    g₀.Concordant g₁ := by
  have hlapse_indep : ∀ (t : (⊤ : Opens ℝ)) (x y : M), F.lapse (x, t) = F.lapse (y, t) :=
    fun t x y ↦ (hlapse (x, t)).trans (hlapse (y, t)).symm
  obtain ⟨R, hR, hpsc⟩ :=
    F.exists_hasPositiveScalarCurvature_rescaleParam hlapse_indep hF hc
  have hFR : (F.rescaleParam hR).metric.HasPositiveScalarCurvature := hpsc R hR le_rfl
  let ψ : M × ℝ → M × scaleOpens R hR (⊤ : Opens ℝ) := Prod.map id (toScaleTopOpens R hR)
  have hψ : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (∞ + 1) ψ :=
    contMDiff_id.prodMap (contMDiff_toScaleTopOpens R hR)
  have hψ_inv : ∀ p : M × ℝ, (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ψ p).IsInvertible := fun p ↦
    TauCeti.Manifold.isInvertible_mfderiv_prodMap mdifferentiableAt_id
      ((contMDiff_toScaleTopOpens (n := 1) R hR p.2).mdifferentiableAt one_ne_zero)
      ⟨.refl ℝ _, by rw [mfderiv_id, ContinuousLinearEquiv.coe_refl]⟩
      (isInvertible_mfderiv_toScaleTopOpens R hR p.2)
  let G := (F.rescaleParam hR).metric.pullback ψ hψ (fun p ↦ (hψ_inv p).injective)
  have hG : G.HasPositiveScalarCurvature := hFR.pullback_of_isInvertible hψ hψ_inv
  have hG_inner (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
      G.inner p v w =
        (F.sliceMetric ⟨R⁻¹ * p.2, trivial⟩).inner p.1
            (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2 (tangentSpaceProdEquiv p v).2 *
            NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2 (tangentSpaceProdEquiv p w).2 := by
    have hdiff (u : TangentSpace (I.prod 𝓘(ℝ)) p) :
        tangentSpaceProdEquiv (ψ p) (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ψ p u) =
          ((tangentSpaceProdEquiv p u).1,
            mfderiv 𝓘(ℝ) 𝓘(ℝ) (toScaleTopOpens R hR) p.2 (tangentSpaceProdEquiv p u).2) := by
      conv_lhs => rw [← (tangentSpaceProdEquiv p).symm_apply_apply u]
      rw [TauCeti.Manifold.mfderiv_prodMap_apply mdifferentiableAt_id
        ((contMDiff_toScaleTopOpens (n := 1) R hR p.2).mdifferentiableAt one_ne_zero)
        (tangentSpaceProdEquiv p u)]
      change (tangentSpaceProdEquiv (ψ p)) ((tangentSpaceProdEquiv (ψ p)).symm _) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_id, ContinuousLinearMap.id_apply]
    rw [ContMDiffRiemannianMetric.pullback_inner, (F.rescaleParam hR).inner_eq, hdiff v, hdiff w]
    simp only [F.rescaleParam_sliceMetric, F.rescaleParam_lapse, hlapse, one_pow, one_mul]
    have hψ_snd : (ψ p).2 = toScaleTopOpens R hR p.2 := rfl
    rw [hψ_snd, openRealTangentEquiv_mfderiv_toScaleTopOpens,
      openRealTangentEquiv_mfderiv_toScaleTopOpens]
    rfl
  refine ContMDiffRiemannianMetric.concordant_of_inner_eq_cylinder hG (a := R * a) (b := R * b)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    rw [hG_inner p v w, ContMDiffRiemannianMetric.cylinder_inner]
    have hle : R⁻¹ * p.2 ≤ a := by
      have := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hR.le)
      rwa [inv_mul_cancel_left₀ hR.ne'] at this
    rw [h₀ ⟨R⁻¹ * p.2, trivial⟩ hle]
  · refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    rw [hG_inner p v w, ContMDiffRiemannianMetric.cylinder_inner]
    have hge : b ≤ R⁻¹ * p.2 := by
      have := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hR.le)
      rwa [inv_mul_cancel_left₀ hR.ne'] at this
    rw [h₁ ⟨R⁻¹ * p.2, trivial⟩ hge]

end LevelSetFoliationMetric

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete 1D scalar curvature witness on `ℝ × (⊤ : Opens ℝ)` with constant Euclidean slice
metric `h(t) = dx²` and quadratic lapse `f(x, t) = x² + 1`:
at `p₀ = (2, 0)`, `Scal(g)(p₀) = -4 / 5`, `f(p₀) = 5`, `‖∇f‖² = 16`, and `Δf = 2`;
at `p₁ = (0, 0)`, `Scal(g)(p₁) = -4`, `f(p₁) = 1`, `‖∇f‖² = 0`, and `Δf = 2`. -/
theorem levelSetFoliation_quadLapse_scalarCurvature_witness :
    let F : LevelSetFoliationMetric 𝓘(ℝ) ℝ (⊤ : Opens ℝ) :=
      LevelSetFoliationMetric.timeConformalProd
        ((riemannianMetricVectorSpace ℝ).ofLE (by simp))
        (fun _ : (⊤ : Opens ℝ) ↦ (1 : ℝ)) contMDiff_const (fun _ ↦ one_pos)
        (fun p : ℝ × (⊤ : Opens ℝ) ↦ p.1 ^ 2 + 1)
        (((contDiff_id.pow 2).add contDiff_const).contMDiff.comp contMDiff_fst)
        (fun p ↦ by positivity)
    let p₀ : ℝ × (⊤ : Opens ℝ) := (2, ⟨0, trivial⟩)
    let p₁ : ℝ × (⊤ : Opens ℝ) := (0, ⟨0, trivial⟩)
    (F.metric.scalarCurvature p₀ = (-4 / 5 : ℝ) ∧
      F.lapse p₀ = 5 ∧
      (let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
         ⟨(F.sliceMetric p₀.2).toRiemannianMetric⟩
       ‖mgradient 𝓘(ℝ) (fun y ↦ F.lapse (y, p₀.2)) p₀.1‖ ^ 2) = 16 ∧
      (let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
         ⟨(F.sliceMetric p₀.2).toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
       laplaceBeltrami 𝓘(ℝ) (fun y ↦ F.lapse (y, p₀.2)) p₀.1) = 2) ∧
    (F.metric.scalarCurvature p₁ = (-4 : ℝ) ∧
      F.lapse p₁ = 1 ∧
      (let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
         ⟨(F.sliceMetric p₁.2).toRiemannianMetric⟩
       ‖mgradient 𝓘(ℝ) (fun y ↦ F.lapse (y, p₁.2)) p₁.1‖ ^ 2) = 0 ∧
      (let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
         ⟨(F.sliceMetric p₁.2).toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
       laplaceBeltrami 𝓘(ℝ) (fun y ↦ F.lapse (y, p₁.2)) p₁.1) = 2) := by
  intro F p₀ p₁
  have hinner_eq (t : (⊤ : Opens ℝ)) :
      (F.sliceMetric t).toRiemannianMetric =
        (riemannianMetricVectorSpace ℝ).toRiemannianMetric := by
    have heq : (F.sliceMetric t).inner = (riemannianMetricVectorSpace ℝ).inner := by
      funext x
      refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
      simp [F, LevelSetFoliationMetric.timeConformalProd_sliceMetric, constRescaleMetric_inner]
    change (F.sliceMetric t).toContinuousRiemannianMetric.toRiemannianMetric =
      (riemannianMetricVectorSpace ℝ).toContinuousRiemannianMetric.toRiemannianMetric
    simp only [ContMDiffRiemannianMetric.toContinuousRiemannianMetric,
      ContinuousRiemannianMetric.toRiemannianMetric, heq]
  have hscal_slice (t : (⊤ : Opens ℝ)) (x : ℝ) : (F.sliceMetric t).scalarCurvature x = 0 := by
    have hsm : F.sliceMetric t =
        constRescaleMetric ((riemannianMetricVectorSpace ℝ).ofLE (by simp)) 1 one_pos :=
      LevelSetFoliationMetric.timeConformalProd_sliceMetric _ _ _ _ _ _ _ t
    rw [hsm, scalarCurvature_constRescale]
    have h0 : ((riemannianMetricVectorSpace ℝ).ofLE (by simp)).scalarCurvature x = 0 := by
      rw [ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection _
        (hg := (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm)]
      exact scalarCurvature_leviCivitaConnection_model_space x
    rw [h0, mul_zero]
  have htime_zero (p : ℝ × (⊤ : Opens ℝ)) : F.timeVariationScalarTerm p = 0 := by
    have hslice_ext (v w : TangentSpace 𝓘(ℝ) p.1) :
        openRealExtend (⊤ : Opens ℝ)
            (fun t : (⊤ : Opens ℝ) ↦ (F.sliceMetric t).inner p.1 v w) =
          fun _ : ℝ ↦ (riemannianMetricVectorSpace ℝ).inner p.1 v w := by
      funext s; rw [openRealExtend_of_mem _ (trivial : s ∈ (⊤ : Opens ℝ))]
      simp [F, LevelSetFoliationMetric.timeConformalProd_sliceMetric, constRescaleMetric_inner]
    have hd1 : F.sliceMetricDeriv p = 0 := by
      refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
      rw [LevelSetFoliationMetric.sliceMetricDeriv_apply, hslice_ext, deriv_const]
      rfl
    have hd2 : F.sliceMetricDeriv2 p = 0 := by
      refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
      rw [LevelSetFoliationMetric.sliceMetricDeriv2_apply, hslice_ext, deriv_const']
      simp
    have hop : F.sliceMetricDerivOp p = 0 := by
      rw [LevelSetFoliationMetric.sliceMetricDerivOp_def, hd1]
      let _ := LevelSetFoliationMetric.sliceBundle F p.2
      exact bilinFormOp_zero
    rw [F.timeVariationScalarTerm_apply p, hd1, hd2, hop]
    let _ := LevelSetFoliationMetric.sliceBundle F p.2
    simp
  have hlap_at (p : ℝ × (⊤ : Opens ℝ)) :
      (let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
         ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (n' := 1) (by simp)
       laplaceBeltrami 𝓘(ℝ) (fun y ↦ F.lapse (y, p.2)) p.1) = 2 := by
    dsimp only
    let _ := LevelSetFoliationMetric.sliceBundle F p.2
    let _ := LevelSetFoliationMetric.sliceSmooth1 F p.2
    have hfn : (fun y : ℝ ↦ F.lapse (y, p.2)) =
        (fun y : ℝ ↦ ‖y‖ ^ 2) + (fun _ : ℝ ↦ (1 : ℝ)) := by
      funext y
      simp [F, LevelSetFoliationMetric.timeConformalProd_lapse]
    have hns : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 (fun y : ℝ ↦ ‖y‖ ^ 2) :=
      ((contDiff_norm_sq ℝ (E := ℝ) (n := 2)).contMDiff)
    have hadd := laplaceBeltrami_add (I := 𝓘(ℝ)) hns (contMDiff_const (c := (1 : ℝ))) p.1
    rw [hfn, hadd, laplaceBeltrami_const, add_zero]
    have hgrad : DifferentiableAt ℝ (gradient (fun y : ℝ ↦ ‖y‖ ^ 2)) p.1 := by
      have hgf : gradient (fun y : ℝ ↦ ‖y‖ ^ 2) = fun y : ℝ ↦ (2 : ℝ) • y := by
        funext y
        have hfd : HasFDerivAt (fun z : ℝ ↦ ‖z‖ ^ 2)
            (InnerProductSpace.toDual ℝ ℝ ((2 : ℝ) • y)) y := by
          have h1 := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
          have hsq : (fun z : ℝ ↦ ⟪id z, id z⟫_ℝ) = fun z : ℝ ↦ ‖z‖ ^ 2 :=
            funext fun z ↦ real_inner_self_eq_norm_sq z
          rw [hsq] at h1
          refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
          simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
            InnerProductSpace.toDual_apply_apply, real_inner_eq_re_inner,
            RCLike.re_to_real, smul_eq_mul, id_eq, Real.inner_apply]
          ring
        exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
      rw [hgf]
      exact (differentiable_id.const_smul (2 : ℝ)).differentiableAt
    rw [laplaceBeltrami_eq_laplacian_of_eq (hinner_eq p.2) hgrad,
      ← laplaceBeltrami_eq_laplacian (contDiff_norm_sq ℝ (E := ℝ) (n := 2)) p.1,
      laplaceBeltrami_norm_sq p.1]
    simp
  have hgrad_norm (p : ℝ × (⊤ : Opens ℝ)) :
      (let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
         ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
       ‖mgradient 𝓘(ℝ) (fun y ↦ F.lapse (y, p.2)) p.1‖ ^ 2) = 4 * p.1 ^ 2 := by
    dsimp only
    let _ := LevelSetFoliationMetric.sliceBundle F p.2
    have hfn : (fun y : ℝ ↦ F.lapse (y, p.2)) = fun y : ℝ ↦ y ^ 2 + 1 := by
      funext y; simp [F, LevelSetFoliationMetric.timeConformalProd_lapse]
    have hmg : mgradient 𝓘(ℝ) (fun y ↦ F.lapse (y, p.2)) p.1 =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (2 * p.1) := by
      symm
      rw [eq_mgradient_iff]; intro v
      rw [ContMDiffRiemannianMetric.inner_riemannianBundle,
        show (F.sliceMetric p.2).inner p.1
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (2 * p.1)) v =
          (riemannianMetricVectorSpace ℝ).inner p.1
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (2 * p.1)) v from by
            simp [F, LevelSetFoliationMetric.timeConformalProd_sliceMetric,
              constRescaleMetric_inner],
        riemannianMetricVectorSpace_real_inner, ContinuousLinearEquiv.apply_symm_apply, hfn,
        mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ((hasDerivAt_pow 2 p.1).add_const (1 : ℝ)).hasFDerivAt.fderiv]
      simp [mul_comm]
    rw [← real_inner_self_eq_norm_sq, hmg, ContMDiffRiemannianMetric.inner_riemannianBundle,
      show (F.sliceMetric p.2).inner p.1
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (2 * p.1))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (2 * p.1)) =
        (riemannianMetricVectorSpace ℝ).inner p.1
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (2 * p.1))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (2 * p.1)) from by
          simp [F, LevelSetFoliationMetric.timeConformalProd_sliceMetric,
            constRescaleMetric_inner],
      riemannianMetricVectorSpace_real_inner, ContinuousLinearEquiv.apply_symm_apply]
    ring
  have hf₀ : F.lapse p₀ = 5 := by
    simp [F, p₀, LevelSetFoliationMetric.timeConformalProd_lapse]; norm_num
  have hf₁ : F.lapse p₁ = 1 := by
    simp [F, p₁, LevelSetFoliationMetric.timeConformalProd_lapse]
  refine ⟨⟨?_, hf₀, ?_, hlap_at p₀⟩, ⟨?_, hf₁, ?_, hlap_at p₁⟩⟩
  · rw [F.scalarCurvature_eq_add_timeVariationScalarTerm p₀, hscal_slice, htime_zero,
      hf₀, hlap_at p₀]
    norm_num
  · rw [hgrad_norm p₀]; simp [p₀]; norm_num
  · rw [F.scalarCurvature_eq_add_timeVariationScalarTerm p₁, hscal_slice, htime_zero,
      hf₁, hlap_at p₁]
    norm_num
  · rw [hgrad_norm p₁]; simp [p₁]

/-- Concrete non-trivial time-varying witness on `ℝ × (⊤ : Opens ℝ)` with slice metric
`h(t) = (2 + sin t) dx²` and unit lapse `f = 1`: satisfies `HasUniformTwoJetBounds`
unconditionally and has non-zero metric time derivative at `(0, 0)`. -/
theorem levelSetFoliation_timeConformal_twoJet_witness :
    let F : LevelSetFoliationMetric 𝓘(ℝ) ℝ (⊤ : Opens ℝ) :=
      LevelSetFoliationMetric.timeConformalProd
        ((riemannianMetricVectorSpace ℝ).ofLE (by simp))
        (fun t : (⊤ : Opens ℝ) ↦ 2 + Real.sin (t : ℝ))
        (contMDiff_const.add (Real.contDiff_sin.contMDiff.comp contMDiff_subtype_val))
        (fun t ↦ by linarith [Real.neg_one_le_sin (t : ℝ)])
        (fun _ : ℝ × (⊤ : Opens ℝ) ↦ (1 : ℝ)) contMDiff_const (fun _ ↦ one_pos)
    F.HasUniformTwoJetBounds ∧
      F.sliceMetricDeriv (0, ⟨0, trivial⟩)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) = 1 := by
  intro F
  have ha_ge (t : (⊤ : Opens ℝ)) : (1 : ℝ) ≤ 2 + Real.sin (t : ℝ) := by
    linarith [Real.neg_one_le_sin (t : ℝ)]
  have ha_pos (t : (⊤ : Opens ℝ)) : (0 : ℝ) < 2 + Real.sin (t : ℝ) := by
    linarith [ha_ge t]
  have hinner_ext (p : ℝ × (⊤ : Opens ℝ)) (v w : TangentSpace 𝓘(ℝ) p.1) :
      openRealExtend (⊤ : Opens ℝ) (fun t : (⊤ : Opens ℝ) ↦ (F.sliceMetric t).inner p.1 v w) =
        fun s : ℝ ↦ (2 + Real.sin s) * (riemannianMetricVectorSpace ℝ).inner p.1 v w := by
    funext s
    rw [openRealExtend_of_mem _ (trivial : s ∈ (⊤ : Opens ℝ))]
    simp [F, LevelSetFoliationMetric.timeConformalProd_sliceMetric, constRescaleMetric_inner]
  have hd1_apply (p : ℝ × (⊤ : Opens ℝ)) (v w : TangentSpace 𝓘(ℝ) p.1) :
      F.sliceMetricDeriv p v w =
        Real.cos (p.2 : ℝ) * (riemannianMetricVectorSpace ℝ).inner p.1 v w := by
    rw [LevelSetFoliationMetric.sliceMetricDeriv_apply, hinner_ext]
    have hd : HasDerivAt (fun s : ℝ ↦ (2 + Real.sin s) *
        (riemannianMetricVectorSpace ℝ).inner p.1 v w)
        ((0 + Real.cos (p.2 : ℝ)) * (riemannianMetricVectorSpace ℝ).inner p.1 v w) (p.2 : ℝ) :=
      ((hasDerivAt_const (p.2 : ℝ) (2 : ℝ)).add (Real.hasDerivAt_sin (p.2 : ℝ))).mul_const _
    simp only [zero_add] at hd
    exact hd.deriv
  have hd2_apply (p : ℝ × (⊤ : Opens ℝ)) (v w : TangentSpace 𝓘(ℝ) p.1) :
      F.sliceMetricDeriv2 p v w =
        -Real.sin (p.2 : ℝ) * (riemannianMetricVectorSpace ℝ).inner p.1 v w := by
    rw [LevelSetFoliationMetric.sliceMetricDeriv2_apply, hinner_ext]
    have hfn : deriv (fun s : ℝ ↦ (2 + Real.sin s) *
        (riemannianMetricVectorSpace ℝ).inner p.1 v w) =
        fun s : ℝ ↦ Real.cos s * (riemannianMetricVectorSpace ℝ).inner p.1 v w := by
      funext s
      have hd : HasDerivAt (fun r : ℝ ↦ (2 + Real.sin r) *
          (riemannianMetricVectorSpace ℝ).inner p.1 v w)
          ((0 + Real.cos s) * (riemannianMetricVectorSpace ℝ).inner p.1 v w) s :=
        ((hasDerivAt_const s (2 : ℝ)).add (Real.hasDerivAt_sin s)).mul_const _
      simp only [zero_add] at hd
      exact hd.deriv
    rw [hfn]
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.cos s *
        (riemannianMetricVectorSpace ℝ).inner p.1 v w)
        (-Real.sin (p.2 : ℝ) * (riemannianMetricVectorSpace ℝ).inner p.1 v w) (p.2 : ℝ) :=
      (Real.hasDerivAt_cos (p.2 : ℝ)).mul_const _
    exact hd2.deriv
  have hd1_eq (p : ℝ × (⊤ : Opens ℝ)) :
      let _ := LevelSetFoliationMetric.sliceBundle F p.2
      F.sliceMetricDeriv p =
        (Real.cos (p.2 : ℝ) / (2 + Real.sin (p.2 : ℝ))) • innerₗ (TangentSpace 𝓘(ℝ) p.1) := by
    dsimp only
    let _ := LevelSetFoliationMetric.sliceBundle F p.2
    refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
    rw [hd1_apply, LinearMap.smul_apply, LinearMap.smul_apply, innerₗ_apply_apply,
      ContMDiffRiemannianMetric.inner_riemannianBundle, smul_eq_mul]
    simp only [F, LevelSetFoliationMetric.timeConformalProd_sliceMetric, constRescaleMetric_inner,
      ContMDiffRiemannianMetric.ofLE_inner]
    have hne : 2 + Real.sin (p.2 : ℝ) ≠ 0 := (ha_pos p.2).ne'
    field_simp [hne]
  have hd2_eq (p : ℝ × (⊤ : Opens ℝ)) :
      let _ := LevelSetFoliationMetric.sliceBundle F p.2
      F.sliceMetricDeriv2 p =
        (-Real.sin (p.2 : ℝ) / (2 + Real.sin (p.2 : ℝ))) • innerₗ (TangentSpace 𝓘(ℝ) p.1) := by
    dsimp only
    let _ := LevelSetFoliationMetric.sliceBundle F p.2
    refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
    rw [hd2_apply, LinearMap.smul_apply, LinearMap.smul_apply, innerₗ_apply_apply,
      ContMDiffRiemannianMetric.inner_riemannianBundle, smul_eq_mul]
    simp only [F, LevelSetFoliationMetric.timeConformalProd_sliceMetric, constRescaleMetric_inner,
      ContMDiffRiemannianMetric.ofLE_inner]
    have hne : 2 + Real.sin (p.2 : ℝ) ≠ 0 := (ha_pos p.2).ne'
    field_simp [hne]
  have hfinrank (x : ℝ) : Module.finrank ℝ (TangentSpace 𝓘(ℝ) x) = 1 := by
    simpa using (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearEquiv.finrank_eq
  refine ⟨?_, ?_⟩
  · refine
      { exists_pos_le_lapse := ⟨1, one_pos, fun p ↦ ?_⟩
        exists_lapseDeriv_le := ⟨0, fun p ↦ ?_⟩
        exists_laplaceBeltrami_lapse_le := ⟨0, fun p ↦ ?_⟩
        exists_sliceScalarCurvature_le := ⟨0, fun p ↦ ?_⟩
        exists_trace_sliceMetricDeriv_le := ⟨1, fun p ↦ ?_⟩
        exists_trace_sliceMetricDerivOp_sq_le := ⟨1, fun p ↦ ?_⟩
        exists_trace_sliceMetricDeriv2_le := ⟨1, fun p ↦ ?_⟩ }
    · rw [LevelSetFoliationMetric.timeConformalProd_lapse]
    · have hext : openRealExtend (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ F.lapse (p.1, s)) =
          fun _ : ℝ ↦ (1 : ℝ) := by
        funext s; rw [openRealExtend_of_mem _ (trivial : s ∈ (⊤ : Opens ℝ))]
        simp [F, LevelSetFoliationMetric.timeConformalProd_lapse]
      rw [LevelSetFoliationMetric.lapseDeriv_apply, hext, deriv_const, abs_zero]
    · dsimp only
      let _ := LevelSetFoliationMetric.sliceBundle F p.2
      let _ := LevelSetFoliationMetric.sliceSmooth1 F p.2
      have hconst : (fun y : ℝ ↦ F.lapse (y, p.2)) = fun _ : ℝ ↦ (1 : ℝ) := by
        funext y; simp [F, LevelSetFoliationMetric.timeConformalProd_lapse]
      rw [hconst, laplaceBeltrami_const, abs_zero]
    · have hsm : F.sliceMetric p.2 =
          constRescaleMetric ((riemannianMetricVectorSpace ℝ).ofLE (by simp))
            (2 + Real.sin (p.2 : ℝ)) (ha_pos p.2) :=
        LevelSetFoliationMetric.timeConformalProd_sliceMetric _ _ _ _ _ _ _ p.2
      rw [hsm, scalarCurvature_constRescale]
      have h0 : ((riemannianMetricVectorSpace ℝ).ofLE (by simp)).scalarCurvature p.1 = 0 := by
        rw [ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection _
          (hg := (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm)]
        exact scalarCurvature_leviCivitaConnection_model_space p.1
      rw [h0, mul_zero, abs_zero]
    · dsimp only
      let _ := LevelSetFoliationMetric.sliceBundle F p.2
      rw [hd1_eq p, map_smul, TauCeti.bilinFormTrace_inner, hfinrank, Nat.cast_one,
        smul_eq_mul, mul_one, abs_div, abs_of_pos (ha_pos p.2)]
      exact (div_le_one (ha_pos p.2)).mpr ((Real.abs_cos_le_one _).trans (ha_ge p.2))
    · let _ := LevelSetFoliationMetric.sliceBundle F p.2
      have hop : F.sliceMetricDerivOp p =
          (Real.cos (p.2 : ℝ) / (2 + Real.sin (p.2 : ℝ))) •
            (LinearMap.id : TangentSpace 𝓘(ℝ) p.1 →ₗ[ℝ] TangentSpace 𝓘(ℝ) p.1) := by
        rw [LevelSetFoliationMetric.sliceMetricDerivOp_def, hd1_eq p, bilinFormOp_smul,
          bilinFormOp_innerₗ]
      rw [hop, mul_smul_comm, smul_mul_assoc, Module.End.mul_eq_comp, LinearMap.id_comp,
        map_smul, map_smul, LinearMap.trace_id, hfinrank, Nat.cast_one,
        smul_eq_mul, smul_eq_mul, mul_one, abs_mul]
      have hbd : |Real.cos (p.2 : ℝ) / (2 + Real.sin (p.2 : ℝ))| ≤ 1 := by
        rw [abs_div, abs_of_pos (ha_pos p.2)]
        exact (div_le_one (ha_pos p.2)).mpr ((Real.abs_cos_le_one _).trans (ha_ge p.2))
      nlinarith [abs_nonneg (Real.cos (p.2 : ℝ) / (2 + Real.sin (p.2 : ℝ)))]
    · dsimp only
      let _ := LevelSetFoliationMetric.sliceBundle F p.2
      rw [hd2_eq p, map_smul, TauCeti.bilinFormTrace_inner, hfinrank, Nat.cast_one,
        smul_eq_mul, mul_one, abs_div, abs_neg, abs_of_pos (ha_pos p.2)]
      exact (div_le_one (ha_pos p.2)).mpr ((Real.abs_sin_le_one _).trans (ha_ge p.2))
  · rw [hd1_apply, riemannianMetricVectorSpace_real_inner, ContinuousLinearEquiv.apply_symm_apply]
    simp

end Witnesses

end RiemannianGeometry
