/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ConstantRescaling
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Level-Set Foliation Metrics, Frames, and Lie Brackets

This module defines open-interval level-set foliation metrics `g = h(t) + f(x, t)² dt²` on a
product manifold `M × U` (`U ⊆ ℝ` open), horizontal lifts of vector fields on `M`, the coordinate
time vector field `∂_t`, and the unit normal vector field `ν = f⁻¹ ∂_t`, together with their
inner-product identities, directional derivatives, and Lie brackets under standard Lean axioms.

## Main declarations

* `RiemannianGeometry.openRealTangentEquiv`: identification `TangentSpace 𝓘(ℝ) t ≃L[ℝ] ℝ`.
* `RiemannianGeometry.openRealExtend`: zero-extension of a function on `U ⊆ ℝ` to `ℝ`.
* `RiemannianGeometry.LevelSetFoliationMetric`: smooth foliation metric `g = h(t) + f(x, t)² dt²`.
* `RiemannianGeometry.horizVecField`, `RiemannianGeometry.timeVecField`,
  `RiemannianGeometry.LevelSetFoliationMetric.unitNormal`: horizontal lifts, `∂_t`, `ν = f⁻¹ ∂_t`.
* `RiemannianGeometry.mvfderiv_horizVecField`, `RiemannianGeometry.mvfderiv_timeVecField`,
  `RiemannianGeometry.LevelSetFoliationMetric.mvfderiv_unitNormal`,
  `RiemannianGeometry.mlieBracket_horizVecField`,
  `RiemannianGeometry.mlieBracket_horizVecField_timeVecField`,
  `RiemannianGeometry.LevelSetFoliationMetric.mlieBracket_horizVecField_unitNormal`: directional
  derivatives and Lie brackets on `M × U`.
-/

public section

noncomputable section

open Bundle Manifold Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace RiemannianGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-! ### Open-interval tangent identification and manifold calculus helpers -/

section OpenRealHelpers

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Canonical identification `TangentSpace 𝓘(ℝ) t ≃L[ℝ] ℝ` for `t` in an open subset `U ⊆ ℝ`. -/
def openRealTangentEquiv {U : Opens ℝ} (t : U) : TangentSpace 𝓘(ℝ) t ≃L[ℝ] ℝ :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (t : ℝ))

/-- Definitional formula for `openRealTangentEquiv`. -/
theorem openRealTangentEquiv_def {U : Opens ℝ} (t : U) :
    openRealTangentEquiv t =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (t : ℝ)) := by rfl

/-- Evaluation of `openRealTangentEquiv` agrees with `mvfderiv 𝓘(ℝ) Subtype.val`. -/
@[simp, grind =]
theorem openRealTangentEquiv_apply {U : Opens ℝ} (t : U) (v : TangentSpace 𝓘(ℝ) t) :
    openRealTangentEquiv t v = mvfderiv 𝓘(ℝ) (Subtype.val : U → ℝ) t v := by
  rw [openRealTangentEquiv_def, ContinuousLinearEquiv.trans_apply,
    NormedSpace.fromTangentSpace_apply, tangentSpaceOpenEquiv_apply, mvfderiv_subtype_val_apply]

/-- Zero-extension of a function on an open subset `U ⊆ ℝ` to `ℝ`. -/
def openRealExtend (U : Opens ℝ) (ψ : U → ℝ) (s : ℝ) : ℝ := by
  classical exact if hs : s ∈ U then ψ ⟨s, hs⟩ else 0

/-- Evaluation of `openRealExtend` at a point of `U`. -/
@[simp]
theorem openRealExtend_of_mem {U : Opens ℝ} (ψ : U → ℝ) {s : ℝ} (hs : s ∈ U) :
    openRealExtend U ψ s = ψ ⟨s, hs⟩ := by
  classical simp [openRealExtend, hs]

/-- Evaluation of `openRealExtend` outside `U` is `0`. -/
@[simp]
theorem openRealExtend_of_notMem {U : Opens ℝ} (ψ : U → ℝ) {s : ℝ} (hs : s ∉ U) :
    openRealExtend U ψ s = 0 := by
  classical simp [openRealExtend, hs]

/-- Restricting `openRealExtend U ψ` back to `U` recovers `ψ`. -/
@[simp]
theorem openRealExtend_comp_val (U : Opens ℝ) (ψ : U → ℝ) :
    openRealExtend U ψ ∘ (Subtype.val : U → ℝ) = ψ := by
  funext t
  exact openRealExtend_of_mem ψ t.2

/-- Smoothness of `openRealExtend U ψ` at points of `U`. -/
theorem contDiffAt_openRealExtend {U : Opens ℝ} {ψ : U → ℝ} {t : U} {n : ℕ∞ω}
    (hψ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) n ψ t) :
    ContDiffAt ℝ n (openRealExtend U ψ) (t : ℝ) := by
  have hcomp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) n (openRealExtend U ψ ∘ (Subtype.val : U → ℝ)) t := by
    rwa [openRealExtend_comp_val]
  exact contMDiffAt_iff_contDiffAt.mp
    (((contDiffWithinAt_localInvariantProp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ))
      n).liftPropAt_iff_comp_subtype_val (U := U) (openRealExtend U ψ) t).2 hcomp)

/-- Differentiability of `openRealExtend U ψ` at points of `U`. -/
theorem differentiableAt_openRealExtend {U : Opens ℝ} {ψ : U → ℝ} {t : U}
    (hψ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) ψ t) :
    DifferentiableAt ℝ (openRealExtend U ψ) (t : ℝ) := by
  have hcomp : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (openRealExtend U ψ ∘ (Subtype.val : U → ℝ)) t := by
    rwa [openRealExtend_comp_val]
  exact mdifferentiableAt_iff_differentiableAt.mp
    (((differentiableWithinAt_localInvariantProp (I := 𝓘(ℝ))
      (I' := 𝓘(ℝ))).liftPropAt_iff_comp_subtype_val (U := U) (openRealExtend U ψ) t).2 hcomp)

/-- Manifold derivative along `(openRealTangentEquiv t).symm 1` equals `deriv (openRealExtend U ψ)`.
-/
theorem mvfderiv_openReal_eq_deriv {U : Opens ℝ} {ψ : U → ℝ} {t : U}
    (hψ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) ψ t) :
    mvfderiv 𝓘(ℝ) ψ t ((openRealTangentEquiv t).symm 1) = deriv (openRealExtend U ψ) (t : ℝ) := by
  have hdiff := differentiableAt_openRealExtend hψ
  have hval : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : U → ℝ) t :=
    (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := U)).mdifferentiableAt one_ne_zero
  have hcomp := DFunLike.congr_fun (mvfderiv_comp t hdiff.mdifferentiableAt hval)
    ((openRealTangentEquiv t).symm 1)
  rw [openRealExtend_comp_val] at hcomp
  rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    openRealTangentEquiv_def, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    fderiv_apply_one_eq_deriv]

/-- Local trivialization inverse on `U` agrees near `t₀` with `(openRealTangentEquiv t).symm`. -/
theorem eventually_symmL_trivializationAt_openReal {U : Opens ℝ} (t₀ : U) :
    ∀ᶠ t in 𝓝 t₀, ∀ a : ℝ,
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ) : U → Type _) t₀).symmL ℝ t a =
        (openRealTangentEquiv t).symm a := by
  filter_upwards [eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓘(ℝ)) t₀]
    with t ht a
  apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).injective
  rw [ht a, TangentBundle.symmL_model_space, openRealTangentEquiv_def,
    ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [NormedSpace.fromTangentSpace_symm_apply]
  rfl

/-- Smoothness of the unit coordinate section `t ↦ (openRealTangentEquiv t).symm 1` on `U`. -/
theorem contMDiff_constOne_openReal {U : Opens ℝ} {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent n
      (T% (fun t : U ↦ (openRealTangentEquiv t).symm 1)) := by
  intro t₀
  rw [contMDiffAt_section_iff]
  refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ) : U → Type _) t₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℝ (TangentSpace 𝓘(ℝ) : U → Type _) t₀),
    eventually_symmL_trivializationAt_openReal t₀] with t hbase hsymm
  have h1 := hsymm 1
  rw [Trivialization.symmL_apply _ hbase] at h1
  have htriv := (trivializationAt ℝ (TangentSpace 𝓘(ℝ) : U → Type _) t₀).apply_mk_symm hbase
    (1 : ℝ)
  rw [h1] at htriv
  exact congrArg Prod.snd htriv

/-- Pointwise smoothness of the metric pairing of two smooth vector fields. -/
theorem contMDiffAt_metric_inner [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {X Y : Π x : M, TangentSpace I x} {x₀ : M}
    (hX : ContMDiffAt I I.tangent ∞ (T% X) x₀) (hY : ContMDiffAt I I.tangent ∞ (T% Y) x₀) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ g.inner x (X x) (Y x)) x₀ := by
  have hg := g.contMDiff x₀; rw [contMDiffAt_section_iff] at hg hX hY
  apply ((hg.clm_apply hX).clm_apply hY).congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀)] with x hx
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hx hx (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, Trivialization.symm_apply_apply_mk _ hx]

/-- Explicit inner product of the Euclidean model metric on `ℝ`. -/
theorem riemannianMetricVectorSpace_real_inner (x : ℝ) (v w : TangentSpace 𝓘(ℝ) x) :
    (riemannianMetricVectorSpace ℝ).inner x v w =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x v * NormedSpace.fromTangentSpace (𝕜 := ℝ) x w := by
  have hsq (u : TangentSpace 𝓘(ℝ) x) :
      (riemannianMetricVectorSpace ℝ).inner x u u =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x u ^ 2 := by
    rw [← ContMDiffRiemannianMetric.inner_riemannianBundle, real_inner_self_eq_norm_sq,
      norm_tangentSpace_vectorSpace, Real.norm_eq_abs, sq_abs]
  have hadd := hsq (v + w)
  have hsub := hsq (v - w)
  simp only [map_add, map_sub, add_apply, sub_apply] at hadd hsub
  have hsym := (riemannianMetricVectorSpace ℝ).symm x w v
  nlinarith

end OpenRealHelpers

/-! ### 1. Open-interval level-set foliation metric carrier -/

/-- A smooth Riemannian metric on a product manifold `M × U` (`U ⊆ ℝ` open) splitting orthogonally
into a smooth family of slice metrics `h(t)` on `M` and a positive lapse `f(x, t)`:
`g = h(t) + f(x, t)² dt²`. -/
structure LevelSetFoliationMetric (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens ℝ) where
  /-- The ambient smooth Riemannian metric on `M × U`. -/
  metric : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
    (fun p : M × U ↦ TangentSpace (I.prod 𝓘(ℝ)) p)
  /-- The family of smooth slice metrics on `M` indexed by `t ∈ U`. -/
  sliceMetric : U → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
  /-- The positive lapse function `f : M × U → ℝ`. -/
  lapse : M × U → ℝ
  /-- Smoothness of the lapse function on `M × U`. -/
  contMDiff_lapse : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ lapse
  /-- Strict positivity of the lapse function. -/
  lapse_pos : ∀ p : M × U, 0 < lapse p
  /-- Orthogonal splitting formula `g = h(t) + f(x, t)² dt²`. -/
  inner_eq : ∀ (p : M × U) (v w : TangentSpace (I.prod 𝓘(ℝ)) p),
    metric.inner p v w =
      (sliceMetric p.2).inner p.1 (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        lapse p ^ 2 * openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
          openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2

namespace LevelSetFoliationMetric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {U : Opens ℝ} (F : LevelSetFoliationMetric I M U)

/-- The lapse function is everywhere nonzero. -/
@[simp]
theorem lapse_ne_zero (p : M × U) : F.lapse p ≠ 0 := (F.lapse_pos p).ne'

/-- The squared lapse function is everywhere strictly positive. -/
@[simp]
theorem lapse_sq_pos (p : M × U) : 0 < F.lapse p ^ 2 := sq_pos_of_pos (F.lapse_pos p)

/-- If the first tangent vector is horizontal, the ambient inner product reduces to the slice
metric. -/
theorem inner_eq_of_snd_zero_left {p : M × U} {v w : TangentSpace (I.prod 𝓘(ℝ)) p}
    (hv : (tangentSpaceProdEquiv p v).2 = 0) :
    F.metric.inner p v w =
      (F.sliceMetric p.2).inner p.1
        (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 := by
  rw [F.inner_eq, hv, map_zero, mul_zero, zero_mul, add_zero]

/-- If the second tangent vector is horizontal, the ambient inner product reduces to the slice
metric. -/
theorem inner_eq_of_snd_zero_right {p : M × U} {v w : TangentSpace (I.prod 𝓘(ℝ)) p}
    (hw : (tangentSpaceProdEquiv p w).2 = 0) :
    F.metric.inner p v w =
      (F.sliceMetric p.2).inner p.1
        (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 := by
  rw [F.inner_eq, hw, map_zero, mul_zero, add_zero]

/-- If the first tangent vector is vertical, the ambient inner product reduces to `f² v₂ w₂`. -/
theorem inner_eq_of_fst_zero {p : M × U} {v w : TangentSpace (I.prod 𝓘(ℝ)) p}
    (hv : (tangentSpaceProdEquiv p v).1 = 0) :
    F.metric.inner p v w =
      F.lapse p ^ 2 * openRealTangentEquiv p.2 (tangentSpaceProdEquiv p v).2 *
        openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2 := by
  rw [F.inner_eq, hv, map_zero, zero_apply, zero_add]

/-- A vertical vector and a horizontal vector are orthogonal. -/
theorem inner_eq_zero_of_fst_zero_of_snd_zero {p : M × U} {v w : TangentSpace (I.prod 𝓘(ℝ)) p}
    (hv : (tangentSpaceProdEquiv p v).1 = 0) (hw : (tangentSpaceProdEquiv p w).2 = 0) :
    F.metric.inner p v w = 0 := by
  rw [F.inner_eq_of_fst_zero hv, hw, map_zero, mul_zero]

end LevelSetFoliationMetric

/-! ### 2. Horizontal fields, time vector field, unit normal, and Lie brackets -/

section VectorFields

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {U : Opens ℝ}

/-- The time-independent horizontal lift of a vector field `X` on `M` to `M × U`. -/
def horizVecField (X : Π x : M, TangentSpace I x) :
    Π p : M × U, TangentSpace (I.prod 𝓘(ℝ)) p :=
  prodVectorField X (0 : Π _ : U, TangentSpace 𝓘(ℝ) _)

/-- Unapplied definitional equality for `horizVecField`. -/
theorem horizVecField_def (X : Π x : M, TangentSpace I x) :
    horizVecField (U := U) X = prodVectorField X (0 : Π _ : U, TangentSpace 𝓘(ℝ) _) := by rfl

/-- Evaluation formula for `horizVecField`. -/
@[simp, grind =]
theorem horizVecField_apply (X : Π x : M, TangentSpace I x) (p : M × U) :
    horizVecField (U := U) X p = prodVectorField X (0 : Π _ : U, TangentSpace 𝓘(ℝ) _) p := by rfl

/-- First component of `horizVecField X p`. -/
theorem horizVecField_fst (X : Π x : M, TangentSpace I x) (p : M × U) :
    (tangentSpaceProdEquiv p (horizVecField (U := U) X p)).1 = X p.1 := by
  rw [horizVecField_apply, tangentSpaceProdEquiv_prodVectorField]

/-- Second component of `horizVecField X p`. -/
theorem horizVecField_snd (X : Π x : M, TangentSpace I x) (p : M × U) :
    (tangentSpaceProdEquiv p (horizVecField (U := U) X p)).2 = 0 := by
  rw [horizVecField_apply, tangentSpaceProdEquiv_prodVectorField]; rfl

/-- Extending `X p.1` on `M` does not change the horizontal lift at `p`. -/
theorem horizVecField_extend_eq [IsManifold I 1 M] (p : M × U) (X : Π x : M, TangentSpace I x) :
    horizVecField (U := U) (FiberBundle.extend E (X p.1)) p = horizVecField (U := U) X p := by
  apply (tangentSpaceProdEquiv p).injective
  exact Prod.ext (by rw [horizVecField_fst, horizVecField_fst, FiberBundle.extend_apply_self])
    (by rw [horizVecField_snd, horizVecField_snd])

/-- Pointwise smoothness of `horizVecField X`. -/
theorem contMDiffAt_horizVecField [IsManifold I 1 M] {n : ℕ∞ω}
    {X : Π x : M, TangentSpace I x} {p : M × U}
    (hX : ContMDiffAt I I.tangent n (T% X) p.1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent n (T% (horizVecField (U := U) X)) p :=
  contMDiffAt_prodVectorField hX (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)) p.2)

/-- Global smoothness of `horizVecField X`. -/
theorem contMDiff_horizVecField [IsManifold I 1 M] {n : ℕ∞ω}
    {X : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent n (T% X)) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent n (T% (horizVecField (U := U) X)) :=
  fun p ↦ contMDiffAt_horizVecField (hX p.1)

/-- Pointwise differentiability of `horizVecField X`. -/
theorem mdifferentiableAt_horizVecField [IsManifold I 1 M]
    {X : Π x : M, TangentSpace I x} {p : M × U}
    (hX : MDifferentiableAt I I.tangent (T% X) p.1) :
    MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent (T% (horizVecField (U := U) X)) p :=
  mdifferentiableAt_prodVectorField hX
    ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)) (n := 1)).mdifferentiableAt one_ne_zero)

/-- The coordinate time vector field `∂_t` on `M × U`. -/
def timeVecField : Π p : M × U, TangentSpace (I.prod 𝓘(ℝ)) p :=
  prodVectorField (0 : Π _ : M, TangentSpace I _) (fun t : U ↦ (openRealTangentEquiv t).symm 1)

/-- Unapplied definitional equality for `timeVecField`. -/
theorem timeVecField_def :
    (timeVecField (I := I) (M := M) (U := U)) =
      prodVectorField (0 : Π _ : M, TangentSpace I _)
        (fun t : U ↦ (openRealTangentEquiv t).symm 1) := by rfl

/-- Evaluation formula for `timeVecField`. -/
@[simp, grind =]
theorem timeVecField_apply (p : M × U) :
    timeVecField (I := I) (M := M) (U := U) p =
      prodVectorField (0 : Π _ : M, TangentSpace I _)
        (fun t : U ↦ (openRealTangentEquiv t).symm 1) p := by rfl

/-- First component of `timeVecField p`. -/
theorem timeVecField_fst (p : M × U) :
    (tangentSpaceProdEquiv p (timeVecField (I := I) (M := M) (U := U) p)).1 = 0 := by
  rw [timeVecField_apply, tangentSpaceProdEquiv_prodVectorField]; rfl

/-- Second component of `timeVecField p`. -/
theorem timeVecField_snd (p : M × U) :
    openRealTangentEquiv p.2
      (tangentSpaceProdEquiv p (timeVecField (I := I) (M := M) (U := U) p)).2 = 1 := by
  rw [timeVecField_apply, tangentSpaceProdEquiv_prodVectorField,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Smoothness of `timeVecField`. -/
theorem contMDiff_timeVecField [IsManifold I 1 M] {n : ℕ∞ω} :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent n
      (T% (timeVecField (I := I) (M := M) (U := U))) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace I)) contMDiff_constOne_openReal

/-- Pointwise differentiability of `timeVecField`. -/
theorem mdifferentiableAt_timeVecField [IsManifold I 1 M] (p : M × U) :
    MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent
      (T% (timeVecField (I := I) (M := M) (U := U))) p :=
  (contMDiff_timeVecField (n := 1)).mdifferentiableAt one_ne_zero

/-- The directional derivative along `horizVecField X` restricts to the slice `M × {p.2}`. -/
theorem mvfderiv_horizVecField {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : M × U → G} {p : M × U}
    (hφ : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ, G) φ p) (X : Π x : M, TangentSpace I x) :
    mvfderiv (I.prod 𝓘(ℝ)) φ p (horizVecField (U := U) X p) =
      mvfderiv I (fun y ↦ φ (y, p.2)) p.1 (X p.1) := by
  have hmk : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun y : M ↦ (y, p.2)) p.1
      ((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prod
        (0 : TangentSpace I p.1 →L[ℝ] TangentSpace 𝓘(ℝ) p.2)) :=
    (hasMFDerivAt_id (I := I) (x := p.1)).prodMk (hasMFDerivAt_const p.2 p.1)
  have hcomp := DFunLike.congr_fun
    (mvfderiv_comp p.1 (f := fun y : M ↦ (y, p.2)) (g := φ) hφ hmk.mdifferentiableAt) (X p.1)
  have hv : (((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prod
      (0 : TangentSpace I p.1 →L[ℝ] TangentSpace 𝓘(ℝ) p.2)) (X p.1) :
        TangentSpace (I.prod 𝓘(ℝ)) p) = horizVecField (U := U) X p := by
    apply (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p).injective
    rw [horizVecField_apply, tangentSpaceProdEquiv_prodVectorField]
    exact (tangentSpaceProdEquiv_apply p _).trans rfl
  rw [hmk.mfderiv] at hcomp
  change mvfderiv I (fun y ↦ φ (y, p.2)) p.1 (X p.1) =
    mvfderiv (I.prod 𝓘(ℝ)) φ p (((ContinuousLinearMap.id ℝ (TangentSpace I p.1)).prod
      (0 : TangentSpace I p.1 →L[ℝ] TangentSpace 𝓘(ℝ) p.2)) (X p.1)) at hcomp
  rw [hv] at hcomp
  exact hcomp.symm

/-- The directional derivative along `timeVecField` equals the one-dimensional `t`-derivative
of `openRealExtend U (fun s ↦ φ (p.1, s))`. -/
theorem mvfderiv_timeVecField {φ : M × U → ℝ} {p : M × U}
    (hφ : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) φ p) :
    mvfderiv (I.prod 𝓘(ℝ)) φ p (timeVecField (I := I) (M := M) (U := U) p) =
      deriv (openRealExtend U (fun s : U ↦ φ (p.1, s))) (p.2 : ℝ) := by
  have hcurry := DFunLike.congr_fun (TauCeti.mvfderiv_curry_right p.1 p.2 hφ)
    ((openRealTangentEquiv p.2).symm 1)
  have hmdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Function.curry φ p.1) p.2 :=
    hφ.comp p.2 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hderiv := mvfderiv_openReal_eq_deriv hmdiff
  have hv : (ContinuousLinearMap.inr ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ) p.2)
      ((openRealTangentEquiv p.2).symm 1) : TangentSpace (I.prod 𝓘(ℝ)) p) =
      timeVecField (I := I) (M := M) (U := U) p := by
    apply (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p).injective
    rw [timeVecField_apply, tangentSpaceProdEquiv_prodVectorField]
    exact (tangentSpaceProdEquiv_apply p _).trans rfl
  change mvfderiv 𝓘(ℝ) (Function.curry φ p.1) p.2 ((openRealTangentEquiv p.2).symm 1) =
    mvfderiv (I.prod 𝓘(ℝ)) φ p (ContinuousLinearMap.inr ℝ (TangentSpace I p.1)
      (TangentSpace 𝓘(ℝ) p.2) ((openRealTangentEquiv p.2).symm 1)) at hcurry
  rw [hv] at hcurry
  rw [hcurry] at hderiv
  exact hderiv

/-- The Lie bracket of two horizontal lifts is the horizontal lift of the Lie bracket. -/
theorem mlieBracket_horizVecField [CompleteSpace E] [IsManifold I ∞ M]
    {X Y : Π x : M, TangentSpace I x} {p : M × U}
    (hX : MDifferentiableAt I I.tangent (T% X) p.1)
    (hY : MDifferentiableAt I I.tangent (T% Y) p.1) :
    mlieBracket (I.prod 𝓘(ℝ)) (horizVecField (U := U) X) (horizVecField (U := U) Y) p =
      horizVecField (U := U) (mlieBracket I X Y) p := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have h0 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (T% (fun t : U ↦ (0 : TangentSpace 𝓘(ℝ) t))) p.2 :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ)) (n := 1)).mdifferentiableAt one_ne_zero
  rw [horizVecField_def, horizVecField_def]
  change mlieBracket (I.prod 𝓘(ℝ)) (prodVectorField X (fun t : U ↦ (0 : TangentSpace 𝓘(ℝ) t)))
      (prodVectorField Y (fun t : U ↦ (0 : TangentSpace 𝓘(ℝ) t))) p = _
  rw [mlieBracket_prodVectorField hX hY h0 h0]
  have hbr0 : mlieBracket 𝓘(ℝ) (fun t : U ↦ (0 : TangentSpace 𝓘(ℝ) t))
      (fun t : U ↦ (0 : TangentSpace 𝓘(ℝ) t)) = 0 := mlieBracket_zero_left
  rw [hbr0, horizVecField_apply]

/-- Every horizontal lift commutes with the coordinate time vector field `∂_t`. -/
@[simp]
theorem mlieBracket_horizVecField_timeVecField [CompleteSpace E] [IsManifold I ∞ M]
    {X : Π x : M, TangentSpace I x} {p : M × U}
    (hX : MDifferentiableAt I I.tangent (T% X) p.1) :
    mlieBracket (I.prod 𝓘(ℝ)) (horizVecField (U := U) X)
      (timeVecField (I := I) (M := M) (U := U)) p = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent
      (T% (fun t : U ↦ (openRealTangentEquiv t).symm 1)) p.2 :=
    (contMDiff_constOne_openReal (n := 1)).mdifferentiableAt one_ne_zero
  rw [horizVecField_def, timeVecField_def]
  exact mlieBracket_prodVectorField_horizontal_vertical hX h1

end VectorFields

namespace LevelSetFoliationMetric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {U : Opens ℝ} (F : LevelSetFoliationMetric I M U)

/-- The unit normal vector field `ν = f⁻¹ ∂_t` to the level sets `M × {t}`. -/
def unitNormal : Π p : M × U, TangentSpace (I.prod 𝓘(ℝ)) p :=
  fun p ↦ (F.lapse p)⁻¹ • timeVecField p

/-- Unapplied definitional equality for `unitNormal`. -/
theorem unitNormal_def : F.unitNormal = fun p ↦ (F.lapse p)⁻¹ • timeVecField p := by rfl

/-- Evaluation formula for `unitNormal`. -/
@[simp, grind =]
theorem unitNormal_apply (p : M × U) : F.unitNormal p = (F.lapse p)⁻¹ • timeVecField p := by rfl

/-- First component of `unitNormal p`. -/
theorem unitNormal_fst (p : M × U) : (tangentSpaceProdEquiv p (F.unitNormal p)).1 = 0 := by
  rw [unitNormal_apply, map_smul, Prod.smul_fst, timeVecField_fst, smul_zero]

/-- Second component of `unitNormal p`. -/
theorem unitNormal_snd (p : M × U) :
    openRealTangentEquiv p.2 (tangentSpaceProdEquiv p (F.unitNormal p)).2 = (F.lapse p)⁻¹ := by
  rw [unitNormal_apply, map_smul, Prod.smul_snd, map_smul, timeVecField_snd, smul_eq_mul, mul_one]

/-- Smoothness of the unit normal vector field. -/
theorem contMDiff_unitNormal :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent ∞ (T% F.unitNormal) :=
  (F.contMDiff_lapse.inv₀ F.lapse_ne_zero).smul_section contMDiff_timeVecField

/-- Pointwise differentiability of the unit normal vector field. -/
theorem mdifferentiableAt_unitNormal (p : M × U) :
    MDifferentiableAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent (T% F.unitNormal) p :=
  F.contMDiff_unitNormal.mdifferentiableAt (by simp)

/-- Inner product of any tangent vector with `unitNormal` equals `f` times its vertical
component. -/
theorem inner_unitNormal_eq_lapse_mul_snd (p : M × U)
    (w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    F.metric.inner p w (F.unitNormal p) =
      F.lapse p * openRealTangentEquiv p.2 (tangentSpaceProdEquiv p w).2 := by
  rw [F.inner_eq, F.unitNormal_fst, F.unitNormal_snd, map_zero, zero_add]
  have hf : F.lapse p ≠ 0 := F.lapse_ne_zero p
  field_simp [hf]

/-- Inner product of two horizontal lifts reduces to the slice metric. -/
theorem inner_horiz_horiz (p : M × U) (X Y : Π x : M, TangentSpace I x) :
    F.metric.inner p (horizVecField X p) (horizVecField Y p) =
      (F.sliceMetric p.2).inner p.1 (X p.1) (Y p.1) := by
  rw [F.inner_eq_of_snd_zero_left (horizVecField_snd X p), horizVecField_fst, horizVecField_fst]

/-- Every horizontal lift is orthogonal to the unit normal. -/
theorem inner_horiz_unitNormal (p : M × U) (X : Π x : M, TangentSpace I x) :
    F.metric.inner p (horizVecField X p) (F.unitNormal p) = 0 := by
  rw [F.inner_eq_of_snd_zero_left (horizVecField_snd X p), F.unitNormal_fst, map_zero]

/-- The unit normal is orthogonal to every horizontal lift. -/
theorem inner_unitNormal_horiz (p : M × U) (X : Π x : M, TangentSpace I x) :
    F.metric.inner p (F.unitNormal p) (horizVecField X p) = 0 := by
  rw [F.metric.symm, F.inner_horiz_unitNormal]

/-- The unit normal has unit length everywhere. -/
theorem inner_unitNormal_self (p : M × U) :
    F.metric.inner p (F.unitNormal p) (F.unitNormal p) = 1 := by
  rw [F.inner_eq_of_fst_zero (F.unitNormal_fst p), F.unitNormal_snd]
  have hf : F.lapse p ≠ 0 := F.lapse_ne_zero p
  field_simp [hf]

/-- Directional derivative along the unit normal scales the `∂_t`-derivative by `f⁻¹`. -/
theorem mvfderiv_unitNormal (φ : M × U → ℝ) (p : M × U) :
    mvfderiv (I.prod 𝓘(ℝ)) φ p (F.unitNormal p) =
      (F.lapse p)⁻¹ * mvfderiv (I.prod 𝓘(ℝ)) φ p (timeVecField p) := by
  rw [F.unitNormal_apply, map_smul, smul_eq_mul]

/-- Lie bracket of a horizontal lift with the unit normal: `[X̄, ν] = -(f⁻¹ X(f)) ν`. -/
theorem mlieBracket_horizVecField_unitNormal [CompleteSpace E]
    {X : Π x : M, TangentSpace I x} {p : M × U}
    (hX : MDifferentiableAt I I.tangent (T% X) p.1) :
    mlieBracket (I.prod 𝓘(ℝ)) (horizVecField X) F.unitNormal p =
      (-(F.lapse p)⁻¹ * mvfderiv I (fun y ↦ F.lapse (y, p.2)) p.1 (X p.1)) • F.unitNormal p := by
  have hf : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) F.lapse p :=
    F.contMDiff_lapse.mdifferentiableAt (by simp)
  have hfinv : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (fun q ↦ (F.lapse q)⁻¹) p :=
    (F.contMDiff_lapse.inv₀ F.lapse_ne_zero).mdifferentiableAt (by simp)
  have hT := mdifferentiableAt_timeVecField (I := I) (M := M) (U := U) p
  have hdinv : mvfderiv (I.prod 𝓘(ℝ)) (fun q ↦ (F.lapse q)⁻¹) p (horizVecField X p) =
      -(F.lapse p ^ 2)⁻¹ * mvfderiv (I.prod 𝓘(ℝ)) F.lapse p (horizVecField X p) := by
    have hcomp := DFunLike.congr_fun
      (mvfderiv_comp p (g := Inv.inv) (f := F.lapse)
        (hasDerivAt_inv (F.lapse_ne_zero p)).differentiableAt.mdifferentiableAt hf)
      (horizVecField X p)
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
      (hasDerivAt_inv (F.lapse_ne_zero p)).hasFDerivAt.fderiv,
      ← mvfderiv_apply_eq_mfderiv_apply] at hcomp
    rw [hcomp]
    change mvfderiv (I.prod 𝓘(ℝ)) F.lapse p (horizVecField X p) • -(F.lapse p ^ 2)⁻¹ = _
    rw [smul_eq_mul, mul_comm]
  have hun : F.unitNormal = (fun q ↦ (F.lapse q)⁻¹) • timeVecField := by rfl
  rw [hun, VectorField.mlieBracket_smul_right hfinv hT, mlieBracket_horizVecField_timeVecField hX,
    smul_zero, add_zero, hdinv, mvfderiv_horizVecField hf X, ← hun, F.unitNormal_apply, smul_smul]
  congr 1
  have hne : F.lapse p ≠ 0 := F.lapse_ne_zero p
  field_simp [hne]

end LevelSetFoliationMetric

end RiemannianGeometry
