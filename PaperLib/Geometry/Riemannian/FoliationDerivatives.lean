/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.LevelSetFoliation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Time Derivatives, Slice Operators, and Time-Conformal Foliation Metrics

This module defines the first and second time derivatives `sliceMetricDeriv` and
`sliceMetricDeriv2` of the slice metrics `h(t)` of a level-set foliation metric, the time
derivative `lapseDeriv` of the lapse function `f`, the metric-associated endomorphism
`sliceMetricDerivOp`, the slice gradient `sliceGradientLapse` (together with smoothness of its
horizontal lift), and the time-conformal product constructor `timeConformalProd`, all under
standard Lean axioms.

## Main declarations

* `RiemannianGeometry.LevelSetFoliationMetric.sliceMetricDeriv`,
  `RiemannianGeometry.LevelSetFoliationMetric.sliceMetricDeriv2`,
  `RiemannianGeometry.LevelSetFoliationMetric.lapseDeriv`: time derivatives of `h(t)` and `f`.
* `RiemannianGeometry.LevelSetFoliationMetric.sliceMetricDerivOp`: `h(t)`-self-adjoint
  endomorphism associated to `sliceMetricDeriv`.
* `RiemannianGeometry.LevelSetFoliationMetric.sliceGradientLapse`,
  `RiemannianGeometry.LevelSetFoliationMetric.contMDiff_sliceGradientLapse`: slice gradient
  `∇^{h_t} f_t` and smoothness of its horizontal lift.
* `RiemannianGeometry.LevelSetFoliationMetric.timeConformalProd`: level-set foliation metric
  `a(t) • h₀ + f(x, t)² dt²`.
-/

public section

noncomputable section

open Bundle Manifold Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace RiemannianGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace LevelSetFoliationMetric

variable [IsManifold I ∞ M] {U : Opens ℝ} (F : LevelSetFoliationMetric I M U)

private theorem contMDiffAt_sliceMetric_inner (p : M × U) (v w : TangentSpace I p.1) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : U ↦ (F.sliceMetric t).inner p.1 v w) p.2 := by
  have hV : ContMDiffAt I I.tangent ∞ (T% (FiberBundle.extend E v)) p.1 :=
    FiberBundle.contMDiffAt_extend I E v
  have hW : ContMDiffAt I I.tangent ∞ (T% (FiberBundle.extend E w)) p.1 :=
    FiberBundle.contMDiffAt_extend I E w
  have hinner := contMDiffAt_metric_inner F.metric
    (contMDiffAt_horizVecField (U := U) hV) (contMDiffAt_horizVecField (U := U) hW)
  refine (hinner.comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  change (F.sliceMetric t).inner p.1 v w =
    F.metric.inner (p.1, t) (horizVecField (FiberBundle.extend E v) (p.1, t))
      (horizVecField (FiberBundle.extend E w) (p.1, t))
  rw [F.inner_horiz_horiz, FiberBundle.extend_apply_self, FiberBundle.extend_apply_self]

private theorem contDiffAt_sliceMetric_extend (p : M × U) (v w : TangentSpace I p.1) :
    ContDiffAt ℝ ∞
      (openRealExtend U (fun t : U ↦ (F.sliceMetric t).inner p.1 v w)) (p.2 : ℝ) :=
  contDiffAt_openRealExtend (F.contMDiffAt_sliceMetric_inner p v w)

private def mkBilinFromDeriv (p : M × U)
    (b : TangentSpace I p.1 → TangentSpace I p.1 → ℝ → ℝ)
    (hadd_r : ∀ v w₁ w₂, b v (w₁ + w₂) =ᶠ[𝓝 (p.2 : ℝ)] b v w₁ + b v w₂)
    (hsmul_r : ∀ v c w, b v (c • w) =ᶠ[𝓝 (p.2 : ℝ)] fun s ↦ c * b v w s)
    (hadd_l : ∀ v₁ v₂ w, b (v₁ + v₂) w =ᶠ[𝓝 (p.2 : ℝ)] b v₁ w + b v₂ w)
    (hsmul_l : ∀ c v w, b (c • v) w =ᶠ[𝓝 (p.2 : ℝ)] fun s ↦ c * b v w s)
    (hdiff : ∀ v w, DifferentiableAt ℝ (b v w) (p.2 : ℝ)) :
    TangentSpace I p.1 →ₗ[ℝ] TangentSpace I p.1 →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w ↦ deriv (b v w) (p.2 : ℝ)
      map_add' := fun w₁ w₂ ↦
        (hadd_r v w₁ w₂).deriv_eq.trans (deriv_add (hdiff v w₁) (hdiff v w₂))
      map_smul' := fun c w ↦ (hsmul_r v c w).deriv_eq.trans
        (by rw [RingHom.id_apply, smul_eq_mul, deriv_const_mul_field]) }
  map_add' v₁ v₂ := by
    ext w; exact (hadd_l v₁ v₂ w).deriv_eq.trans (deriv_add (hdiff v₁ w) (hdiff v₂ w))
  map_smul' c v := by
    ext w; exact (hsmul_l c v w).deriv_eq.trans (deriv_const_mul_field c)

/-- The first time derivative `∂_t h(t)` of the slice metric at `p = (x, t)` as a bilinear form
on `T_x M`. -/
def sliceMetricDeriv (p : M × U) :
    TangentSpace I p.1 →ₗ[ℝ] TangentSpace I p.1 →ₗ[ℝ] ℝ :=
  mkBilinFromDeriv p
    (fun v w ↦ openRealExtend U (fun t : U ↦ (F.sliceMetric t).inner p.1 v w))
    (fun v w₁ w₂ ↦ by
      filter_upwards [U.isOpen.mem_nhds p.2.2] with s hs
      simp only [Pi.add_apply, openRealExtend_of_mem _ hs, map_add])
    (fun v c w ↦ by
      filter_upwards [U.isOpen.mem_nhds p.2.2] with s hs
      simp only [openRealExtend_of_mem _ hs, map_smul, smul_eq_mul])
    (fun v₁ v₂ w ↦ by
      filter_upwards [U.isOpen.mem_nhds p.2.2] with s hs
      simp only [Pi.add_apply, openRealExtend_of_mem _ hs, map_add, add_apply])
    (fun c v w ↦ by
      filter_upwards [U.isOpen.mem_nhds p.2.2] with s hs
      simp only [openRealExtend_of_mem _ hs, map_smul, smul_apply, smul_eq_mul])
    (fun v w ↦ (F.contDiffAt_sliceMetric_extend p v w).differentiableAt (by simp))

/-- Evaluation formula for `sliceMetricDeriv`. -/
@[simp, grind =]
theorem sliceMetricDeriv_apply (p : M × U) (v w : TangentSpace I p.1) :
    F.sliceMetricDeriv p v w =
      deriv (openRealExtend U (fun t : U ↦ (F.sliceMetric t).inner p.1 v w)) (p.2 : ℝ) := by
  rfl

/-- `sliceMetricDeriv p` is a symmetric bilinear form. -/
theorem sliceMetricDeriv_symm (p : M × U) (v w : TangentSpace I p.1) :
    F.sliceMetricDeriv p v w = F.sliceMetricDeriv p w v := by
  simp only [sliceMetricDeriv_apply]
  congr 1; funext s
  by_cases hs : s ∈ U
  · rw [openRealExtend_of_mem _ hs, openRealExtend_of_mem _ hs,
      (F.sliceMetric ⟨s, hs⟩).symm p.1 v w]
  · rw [openRealExtend_of_notMem _ hs, openRealExtend_of_notMem _ hs]

/-- Differentiating `(F.sliceMetric q.2).inner q.1 (X q.1) (Y q.1)` along `timeVecField` yields
`F.sliceMetricDeriv p (X p.1) (Y p.1)`. -/
theorem mvfderiv_timeVecField_sliceMetric_inner {X Y : Π x : M, TangentSpace I x} {p : M × U}
    (hX : MDifferentiableAt I I.tangent (T% X) p.1)
    (hY : MDifferentiableAt I I.tangent (T% Y) p.1) :
    mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × U ↦ (F.sliceMetric q.2).inner q.1 (X q.1) (Y q.1)) p
        (timeVecField p) =
      F.sliceMetricDeriv p (X p.1) (Y p.1) := by
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    ⟨F.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (I.prod 𝓘(ℝ)) 1 (E × ℝ)
      (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmdiff : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun q : M × U ↦ (F.sliceMetric q.2).inner q.1 (X q.1) (Y q.1)) p := by
    simpa only [ContMDiffRiemannianMetric.inner_riemannianBundle, F.inner_horiz_horiz] using
      TauCeti.Manifold.mdifferentiableAt_inner
        (mdifferentiableAt_horizVecField (U := U) hX) (mdifferentiableAt_horizVecField (U := U) hY)
  rw [mvfderiv_timeVecField hmdiff, sliceMetricDeriv_apply]

/-- For smooth vector fields `X, Y` on `M`, `p ↦ F.sliceMetricDeriv p (X p.1) (Y p.1)` is smooth
on `M × U`. -/
theorem contMDiff_sliceMetricDeriv_apply {X Y : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × U ↦ F.sliceMetricDeriv p (X p.1) (Y p.1)) := by
  have hinner : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : M × U ↦ (F.sliceMetric q.2).inner q.1 (X q.1) (Y q.1)) := fun p ↦ by
    simpa only [F.inner_horiz_horiz] using
      contMDiffAt_metric_inner F.metric
        (contMDiffAt_horizVecField (U := U) (hX p.1)) (contMDiffAt_horizVecField (U := U) (hY p.1))
  exact ((hinner.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp
    contMDiff_timeVecField).congr fun p ↦ (F.mvfderiv_timeVecField_sliceMetric_inner
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))).symm

/-- The second time derivative `∂_t² h(t)` of the slice metric at `p = (x, t)` as a bilinear form
on `T_x M`. -/
def sliceMetricDeriv2 (p : M × U) :
    TangentSpace I p.1 →ₗ[ℝ] TangentSpace I p.1 →ₗ[ℝ] ℝ :=
  mkBilinFromDeriv p
    (fun v w ↦ deriv (openRealExtend U (fun t : U ↦ (F.sliceMetric t).inner p.1 v w)))
    (fun v w₁ w₂ ↦ by
      filter_upwards [U.isOpen.mem_nhds p.2.2] with s hs
      exact (F.sliceMetricDeriv (p.1, ⟨s, hs⟩) v).map_add w₁ w₂)
    (fun v c w ↦ by
      filter_upwards [U.isOpen.mem_nhds p.2.2] with s hs
      exact (F.sliceMetricDeriv (p.1, ⟨s, hs⟩) v).map_smul c w)
    (fun v₁ v₂ w ↦ by
      filter_upwards [U.isOpen.mem_nhds p.2.2] with s hs
      exact congrArg (fun L : TangentSpace I p.1 →ₗ[ℝ] ℝ ↦ L w)
        ((F.sliceMetricDeriv (p.1, ⟨s, hs⟩)).map_add v₁ v₂))
    (fun c v w ↦ by
      filter_upwards [U.isOpen.mem_nhds p.2.2] with s hs
      exact congrArg (fun L : TangentSpace I p.1 →ₗ[ℝ] ℝ ↦ L w)
        ((F.sliceMetric (p.1, ⟨s, hs⟩).2 |> fun _ ↦ F.sliceMetricDeriv (p.1, ⟨s,
          hs⟩)).map_smul c v))
    (fun v w ↦ by
      have h1 : ContDiffAt ℝ 1
          (fderiv ℝ (openRealExtend U (fun t : U ↦ (F.sliceMetric t).inner p.1 v w))) (p.2 : ℝ) :=
        ((F.contDiffAt_sliceMetric_extend p v w).of_le (by simp : (1 + 1 : ℕ∞ω) ≤ ∞)).fderiv_right
          (by norm_num)
      have h2 := (h1.clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
      simpa only [fderiv_apply_one_eq_deriv] using h2)

/-- Evaluation formula for `sliceMetricDeriv2`. -/
@[simp, grind =]
theorem sliceMetricDeriv2_apply (p : M × U) (v w : TangentSpace I p.1) :
    F.sliceMetricDeriv2 p v w =
      deriv (deriv (openRealExtend U (fun t : U ↦ (F.sliceMetric t).inner p.1 v w)))
        (p.2 : ℝ) := by rfl

/-- `sliceMetricDeriv2 p` is a symmetric bilinear form. -/
theorem sliceMetricDeriv2_symm (p : M × U) (v w : TangentSpace I p.1) :
    F.sliceMetricDeriv2 p v w = F.sliceMetricDeriv2 p w v := by
  simp only [sliceMetricDeriv2_apply]
  congr 2; funext s
  by_cases hs : s ∈ U
  · rw [openRealExtend_of_mem _ hs, openRealExtend_of_mem _ hs,
      (F.sliceMetric ⟨s, hs⟩).symm p.1 v w]
  · rw [openRealExtend_of_notMem _ hs, openRealExtend_of_notMem _ hs]

/-- Differentiating `F.sliceMetricDeriv q (X q.1) (Y q.1)` along `timeVecField` yields
`F.sliceMetricDeriv2 p (X p.1) (Y p.1)`. -/
theorem mvfderiv_timeVecField_sliceMetricDeriv {X Y : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y)) (p : M × U) :
    mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × U ↦ F.sliceMetricDeriv q (X q.1) (Y q.1)) p
        (timeVecField p) =
      F.sliceMetricDeriv2 p (X p.1) (Y p.1) := by
  have hmdiff := (F.contMDiff_sliceMetricDeriv_apply hX hY).mdifferentiableAt (x := p) (by simp)
  rw [mvfderiv_timeVecField hmdiff, sliceMetricDeriv2_apply]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [U.isOpen.mem_nhds p.2.2] with s hs
  rw [openRealExtend_of_mem _ hs]
  exact sliceMetricDeriv_apply F (p.1, ⟨s, hs⟩) (X p.1) (Y p.1)

/-- The time derivative `∂_t f` of the lapse function. -/
def lapseDeriv (p : M × U) : ℝ :=
  deriv (openRealExtend U (fun s : U ↦ F.lapse (p.1, s))) (p.2 : ℝ)

/-- Definitional formula for `lapseDeriv`. -/
theorem lapseDeriv_def :
    F.lapseDeriv = fun p ↦
      deriv (openRealExtend U (fun s : U ↦ F.lapse (p.1, s))) (p.2 : ℝ) := by rfl

/-- Evaluation formula for `lapseDeriv`. -/
@[simp, grind =]
theorem lapseDeriv_apply (p : M × U) :
    F.lapseDeriv p =
      deriv (openRealExtend U (fun s : U ↦ F.lapse (p.1, s))) (p.2 : ℝ) := by rfl

/-- Differentiating the lapse function along `timeVecField` gives `lapseDeriv`. -/
theorem mvfderiv_timeVecField_lapse (p : M × U) :
    mvfderiv (I.prod 𝓘(ℝ)) F.lapse p (timeVecField p) = F.lapseDeriv p :=
  mvfderiv_timeVecField (F.contMDiff_lapse.mdifferentiableAt (by simp))

/-- Smoothness of `lapseDeriv` on `M × U`. -/
theorem contMDiff_lapseDeriv : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F.lapseDeriv :=
  ((F.contMDiff_lapse.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp
    contMDiff_timeVecField).congr fun p ↦ (F.mvfderiv_timeVecField_lapse p).symm

section FiniteDimOps

variable [FiniteDimensional ℝ E]

/-- The slice-metric endomorphism associated to `F.sliceMetricDeriv p`. -/
def sliceMetricDerivOp (p : M × U) : TangentSpace I p.1 →ₗ[ℝ] TangentSpace I p.1 :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  bilinFormOp (F.sliceMetricDeriv p)

/-- Definitional formula for `sliceMetricDerivOp`. -/
theorem sliceMetricDerivOp_def (p : M × U) :
    F.sliceMetricDerivOp p =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
       bilinFormOp (F.sliceMetricDeriv p)) := by rfl

/-- Defining inner-product characterization of `sliceMetricDerivOp`. -/
@[simp, grind =]
theorem sliceMetric_inner_sliceMetricDerivOp (p : M × U) (v w : TangentSpace I p.1) :
    (F.sliceMetric p.2).inner p.1 (F.sliceMetricDerivOp p v) w = F.sliceMetricDeriv p v w := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  rw [← ContMDiffRiemannianMetric.inner_riemannianBundle]
  exact inner_bilinFormOp (F.sliceMetricDeriv p) v w

/-- `sliceMetricDerivOp p` is self-adjoint with respect to `F.sliceMetric p.2`. -/
theorem sliceMetricDerivOp_selfAdjoint (p : M × U) (v w : TangentSpace I p.1) :
    (F.sliceMetric p.2).inner p.1 (F.sliceMetricDerivOp p v) w =
      (F.sliceMetric p.2).inner p.1 v (F.sliceMetricDerivOp p w) := by
  rw [F.sliceMetric_inner_sliceMetricDerivOp, (F.sliceMetric p.2).symm,
    F.sliceMetric_inner_sliceMetricDerivOp, F.sliceMetricDeriv_symm]

/-- The slice gradient `∇^{h_t} f(·, t)` of the lapse function at `p = (x, t)`. -/
def sliceGradientLapse (p : M × U) : TangentSpace I p.1 :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  mgradient I (fun y ↦ F.lapse (y, p.2)) p.1

/-- Definitional formula for `sliceGradientLapse`. -/
theorem sliceGradientLapse_def (p : M × U) :
    F.sliceGradientLapse p =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
       mgradient I (fun y ↦ F.lapse (y, p.2)) p.1) := by rfl

/-- Inner-product characterization of `sliceGradientLapse`. -/
@[simp, grind =]
theorem sliceMetric_inner_sliceGradientLapse (p : M × U) (v : TangentSpace I p.1) :
    (F.sliceMetric p.2).inner p.1 (F.sliceGradientLapse p) v =
      mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 v := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
  rw [← ContMDiffRiemannianMetric.inner_riemannianBundle]
  exact inner_mgradient v

/-- The horizontal lift `p ↦ (∇^{h_t} f(x, t), 0)` of the slice gradient of the lapse is a smooth
vector field on `M × U`. -/
theorem contMDiff_sliceGradientLapse :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
      (T% (fun p : M × U ↦
        (tangentSpaceProdEquiv p).symm (F.sliceGradientLapse p, (0 : TangentSpace 𝓘(ℝ) p.2)))) := by
  let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
    ⟨F.metric.toRiemannianMetric⟩
  have : IsManifold (I.prod 𝓘(ℝ)) (∞ + 1) (M × U) := IsManifold.of_le (n := ∞) (by simp)
  have hG : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞
      (T% (mgradient (I.prod 𝓘(ℝ)) F.lapse)) :=
    TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using F.contMDiff_lapse)
  have hcoeff : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : M × U ↦ -((F.lapse p)⁻¹ * F.lapseDeriv p)) :=
    ((F.contMDiff_lapse.inv₀ F.lapse_ne_zero).mul F.contMDiff_lapseDeriv).neg
  refine (hG.add_section (hcoeff.smul_section F.contMDiff_unitNormal)).congr fun p ↦ ?_
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  apply (tangentSpaceProdEquiv p).injective
  have hf := F.contMDiff_lapse.mdifferentiableAt (x := p) (by simp)
  have hG_fst : (tangentSpaceProdEquiv p (mgradient (I.prod 𝓘(ℝ)) F.lapse p)).1 =
      F.sliceGradientLapse p := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(F.sliceMetric p.2).toRiemannianMetric⟩
    rw [F.sliceGradientLapse_def, eq_mgradient_iff]; intro v
    rw [ContMDiffRiemannianMetric.inner_riemannianBundle]
    have h1 : F.metric.inner p (mgradient (I.prod 𝓘(ℝ)) F.lapse p)
        (horizVecField (FiberBundle.extend E v) p) =
        mvfderiv (I.prod 𝓘(ℝ)) F.lapse p (horizVecField (FiberBundle.extend E v) p) := by
      let _ : RiemannianBundle (fun q : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) q) :=
        ⟨F.metric.toRiemannianMetric⟩
      rw [← ContMDiffRiemannianMetric.inner_riemannianBundle]
      exact inner_mgradient (horizVecField (FiberBundle.extend E v) p)
    rwa [F.inner_eq_of_snd_zero_right (horizVecField_snd _ p), horizVecField_fst,
      mvfderiv_horizVecField hf, FiberBundle.extend_apply_self] at h1
  have hG_snd : openRealTangentEquiv p.2
      (tangentSpaceProdEquiv p (mgradient (I.prod 𝓘(ℝ)) F.lapse p)).2 =
      (F.lapse p ^ 2)⁻¹ * F.lapseDeriv p := by
    have h1 : F.metric.inner p (mgradient (I.prod 𝓘(ℝ)) F.lapse p) (timeVecField p) =
        mvfderiv (I.prod 𝓘(ℝ)) F.lapse p (timeVecField p) := by
      rw [← ContMDiffRiemannianMetric.inner_riemannianBundle]
      exact inner_mgradient (timeVecField p)
    rw [F.inner_eq, timeVecField_fst, timeVecField_snd, map_zero, zero_add, mul_one,
      F.mvfderiv_timeVecField_lapse] at h1
    have hne : F.lapse p ^ 2 ≠ 0 := (F.lapse_sq_pos p).ne'
    field_simp [hne]; linarith
  have hsmul : ((fun q ↦ -((F.lapse q)⁻¹ * F.lapseDeriv q)) • F.unitNormal) p =
      (-((F.lapse p)⁻¹ * F.lapseDeriv p)) • F.unitNormal p := rfl
  apply Prod.ext
  · simp only [Pi.add_apply, hsmul, map_add, map_smul, Prod.fst_add, Prod.smul_fst,
      ContinuousLinearEquiv.apply_symm_apply, hG_fst, F.unitNormal_fst, smul_zero, add_zero]
  · apply (openRealTangentEquiv p.2).injective
    simp only [Pi.add_apply, hsmul, map_add, map_smul, Prod.snd_add, Prod.smul_snd,
      ContinuousLinearEquiv.apply_symm_apply, map_zero, hG_snd, F.unitNormal_snd, smul_eq_mul]
    have hne : F.lapse p ≠ 0 := F.lapse_ne_zero p
    field_simp [hne]; ring

end FiniteDimOps

private def timeConformalInner {U : Opens ℝ}
    (h₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : U → ℝ) (f : M × U → ℝ) (p : M × U) :
    TangentSpace (I.prod 𝓘(ℝ)) p →L[ℝ] TangentSpace (I.prod 𝓘(ℝ)) p →L[ℝ] ℝ :=
  let e := (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p).trans
    ((ContinuousLinearEquiv.refl ℝ (TangentSpace I p.1)).prodCongr (openRealTangentEquiv p.2))
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    ((ContinuousLinearMap.coprodEquivL (S := ℝ)).toContinuousLinearMap.comp
      ((a p.2 • h₀.inner p.1).prodMap (f p ^ 2 • ContinuousLinearMap.mul ℝ ℝ)))

private theorem timeConformalInner_apply {U : Opens ℝ}
    (h₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : U → ℝ) (f : M × U → ℝ) (p : M × U)
    (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    timeConformalInner h₀ a f p v w =
      a p.2 * h₀.inner p.1 (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        f p ^ 2 * openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
          openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2 := by
  change a p.2 * h₀.inner p.1 (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
    f p ^ 2 * (openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
      openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2) = _
  ring

private def timeConformalMetric {U : Opens ℝ}
    (h₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : U → ℝ) (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t)
    (f : M × U → ℝ) (hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ f) (hf_pos : ∀ p : M × U, 0 < f p) :
    ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
      (fun p : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) p) where
  inner := timeConformalInner h₀ a f
  symm p v w := by rw [timeConformalInner_apply, timeConformalInner_apply, h₀.symm]; ring
  pos p v hv := by
    set e := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p
    rw [timeConformalInner_apply]
    have hev : e v ≠ 0 := e.toLinearEquiv.map_ne_zero_iff.mpr hv
    have hf2 : 0 < f p ^ 2 := sq_pos_of_pos (hf_pos p)
    rcases eq_or_ne (e v).1 0 with h1 | h1
    · have h2 : openRealTangentEquiv p.2 (e v).2 ≠ 0 := fun h2 ↦
        hev (Prod.ext h1 ((openRealTangentEquiv p.2).injective (h2.trans (map_zero _).symm)))
      rw [h1, map_zero, mul_zero, zero_add]
      have := mul_pos hf2 (mul_self_pos.mpr h2)
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (ha_pos p.2) (h₀.pos p.1 _ h1))
        (by rw [mul_assoc]; exact mul_nonneg hf2.le (mul_self_nonneg _))
  isVonNBounded p := by
    set g_std : ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun t : U ↦ TangentSpace 𝓘(ℝ) t) :=
      ((riemannianMetricVectorSpace ℝ).ofLE (by simp)).pullback (Subtype.val : U → ℝ)
        contMDiff_subtype_val (TauCeti.Manifold.mfderiv_subtype_val_injective (I := 𝓘(ℝ)))
    set g_prod := h₀.prodTangentSpace g_std
    set c : ℝ := min (a p.2) (f p ^ 2)
    have hc : 0 < c := lt_min (ha_pos p.2) (sq_pos_of_pos (hf_pos p))
    refine ((g_prod.isVonNBounded p).image
      ((Real.sqrt c)⁻¹ • ContinuousLinearMap.id ℝ _)).subset ?_
    intro v hv
    rw [mem_ofPred_eq, timeConformalInner_apply] at hv
    refine ⟨(Real.sqrt c) • v, ?_, ?_⟩
    · rw [mem_ofPred_eq, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Real.mul_self_sqrt hc.le]
      rw [show g_prod.inner p v v =
          h₀.inner p.1 (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p v).1 +
          g_std.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p v).2 from
        ContMDiffRiemannianMetric.prodTangentSpace_inner h₀ g_std p v v]
      have hstd : g_std.inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p v).2 =
          openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
            openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 := by
        simp only [g_std, ContMDiffRiemannianMetric.pullback_inner,
          ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_real_inner,
          TauCeti.Manifold.mfderiv_subtype_val, openRealTangentEquiv_def,
          ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.coe_coe]
      rw [hstd]
      have h1 : 0 ≤ h₀.inner p.1 (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p v).1 := by
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨h₀.toRiemannianMetric⟩
        rw [← ContMDiffRiemannianMetric.inner_riemannianBundle]
        exact real_inner_self_nonneg
      have h2 : 0 ≤ openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
          openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 := mul_self_nonneg _
      have ha_le : c ≤ a p.2 := min_le_left _ _
      have hf_le : c ≤ f p ^ 2 := min_le_right _ _
      nlinarith
    · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_smul]
  contMDiff p₀ := by
    rw [contMDiffAt_section_iff]
    have h₁ := h₀.contMDiff p₀.1; rw [contMDiffAt_section_iff] at h₁
    have ha' : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × U ↦ a q.2) p₀ :=
      (ha p₀.2).comp p₀ contMDiffAt_snd
    have hf₂ : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × U ↦ f q ^ 2) p₀ := (hf p₀).pow 2
    have h := contMDiffAt_const (c := (ContinuousLinearMap.coprodEquivL ℝ :
        ((E →L[ℝ] ℝ) × (ℝ →L[ℝ] ℝ)) ≃L[ℝ] (E × ℝ →L[ℝ] ℝ)).toContinuousLinearMap)
      |>.clm_comp ((ha'.smul (h₁.comp p₀ contMDiffAt_fst)).clm_prodMap
        (hf₂.smul (contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℝ))))
    apply h.congr_of_eventuallyEq
    filter_upwards [(trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ)) : M × U → Type _)
      p₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt (E × ℝ)
        (TangentSpace (I.prod 𝓘(ℝ)) : M × U → Type _) p₀),
      continuousAt_snd.eventually (eventually_symmL_trivializationAt_openReal p₀.2)]
      with q hq hsymmR
    have hq₁ : q.1 ∈ (trivializationAt E (TangentSpace I : M → Type _) p₀.1).baseSet := by
      simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢; exact hq.1
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hq hq (by simp)]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_prodMap', ContinuousLinearEquiv.coe_coe, Prod.map_fst, Prod.map_snd,
      ContinuousLinearMap.coprodEquivL_apply_apply, Pi.smul_apply', smul_apply, smul_eq_mul,
      ContinuousLinearMap.mul_apply']
    rw [inCoordinates_apply_eq₂ hq₁ hq₁ (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply, timeConformalInner_apply]
    rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq,
      ← Trivialization.symmL_apply (R := ℝ) _ hq₁, ← Trivialization.symmL_apply (R := ℝ) _ hq₁]
    have hq' : q ∈ (chartAt (ModelProd H ℝ) p₀).source := by simpa using hq
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq',
      TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq',
      hsymmR v.2, hsymmR w.2, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    ring

/-- Construct a level-set foliation metric `a(t) • h₀ + f(x, t)² dt²` from a base metric `h₀` on
`M`, a smooth positive time-conformal factor `a : U → ℝ`, and a smooth positive lapse
`f : M × U → ℝ`. -/
def timeConformalProd {U : Opens ℝ}
    (h₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : U → ℝ) (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t)
    (f : M × U → ℝ) (hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ f) (hf_pos : ∀ p : M × U, 0 < f p) :
    LevelSetFoliationMetric I M U where
  metric := timeConformalMetric h₀ a ha ha_pos f hf hf_pos
  sliceMetric t := constRescaleMetric h₀ (a t) (ha_pos t)
  lapse := f
  contMDiff_lapse := hf
  lapse_pos := hf_pos
  inner_eq p v w := by
    change timeConformalInner h₀ a f p v w = _
    rw [timeConformalInner_apply, constRescaleMetric_inner]

/-- Slice metric of `timeConformalProd`. -/
@[simp, grind =]
theorem timeConformalProd_sliceMetric {U : Opens ℝ}
    (h₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : U → ℝ) (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t)
    (f : M × U → ℝ) (hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ f) (hf_pos : ∀ p : M × U, 0 < f p)
    (t : U) :
    (timeConformalProd h₀ a ha ha_pos f hf hf_pos).sliceMetric t =
      constRescaleMetric h₀ (a t) (ha_pos t) := by rfl

/-- Lapse function of `timeConformalProd`. -/
@[simp, grind =]
theorem timeConformalProd_lapse {U : Opens ℝ}
    (h₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (a : U → ℝ) (ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ a) (ha_pos : ∀ t : U, 0 < a t)
    (f : M × U → ℝ) (hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ f) (hf_pos : ∀ p : M × U, 0 < f p) :
    (timeConformalProd h₀ a ha ha_pos f hf hf_pos).lapse = f := by rfl

end LevelSetFoliationMetric

end RiemannianGeometry
