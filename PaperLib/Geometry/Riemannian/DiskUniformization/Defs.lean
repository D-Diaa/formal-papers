/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.RiemannianSurface
public import PaperLib.Geometry.Diffeomorphism.Orientation
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.Orientation.ClosedBall
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.LinearAlgebra.Complex.Orientation
import TauCeti.Geometry.Manifold.Riemannian.Circle

/-!
# Flat Riemannian Geometry, Conformal Diffeomorphisms, and Sharpness on the Closed Complex Disk

Foundations under standard Lean axioms for smooth global isothermal (conformal) coordinates up
to the boundary on compact surfaces diffeomorphic to the closed unit disk
`Metric.closedBall (0 : ℂ) 1`:

* `Manifold.flatComplexDiskMetric` and `Manifold.flatComplexDiskOrientation`: the canonical flat
  Euclidean smooth Riemannian metric and inclusion-induced orientation on
  `Metric.closedBall (0 : ℂ) 1` modeled on the closed half-plane `𝓡∂ 2`.
* `Manifold.isConformalDiffeomorph_refl`, `Manifold.isConformalDiffeomorph_trans`,
  `Manifold.isConformalDiffeomorph_symm`, and pullback/rescaling transfer equivalences
  (`isConformalDiffeomorph_pullback_left_iff`, `isConformalDiffeomorph_pullback_right_iff`,
  `isConformalDiffeomorph_rescale_left`, `isConformalDiffeomorph_rescale_right`).
* `Manifold.complexConjDiskDiffeomorph`: restriction of complex conjugation to a smooth
  conformal, globally orientation-reversing involution of `Metric.closedBall (0 : ℂ) 1`.
* Explicit base cases (`isConformalDiffeomorph_flatComplexDisk_refl`,
  `isConformalDiffeomorph_flatComplexDisk_rescale`,
  `exists_conformalDiffeomorph_flatComplexDisk_radialParaboloid`) and topological/dimensional
  hypothesis-sharpness obstructions (`not_isOrientationPreserving_complexConjDiskDiffeomorph`,
  `not_nonempty_diffeomorph_closedBall_of_boundaryless`,
  `not_nonempty_diffeomorph_closedBall_torusTwo`,
  `finrank_eq_two_of_diffeomorph_closedBall`,
  `not_nonempty_diffeomorph_closedBall_closedUnitBallThree`).

## Main declarations

* `Manifold.flatComplexDiskMetric`, `Manifold.flatComplexDiskMetric_inner`,
  `Manifold.flatComplexDiskMetric_inner_tangentEquiv`.
* `Manifold.flatComplexDiskOrientation`, `Manifold.flatComplexDiskOrientation_def`,
  `Manifold.map_orientationAt_flatComplexDiskOrientation`,
  `Manifold.connectedSpace_closedBall_complex`.
* `Manifold.injective_mfderiv_diffeomorph`, `Manifold.isConformalDiffeomorph_refl`,
  `Manifold.isConformalDiffeomorph_trans`, `Manifold.isConformalDiffeomorph_symm`,
  `Manifold.isConformalDiffeomorph_pullback_right_iff`,
  `Manifold.isConformalDiffeomorph_pullback_left_iff`,
  `Manifold.isConformalDiffeomorph_rescale_right`,
  `Manifold.isConformalDiffeomorph_rescale_left`.
* `Manifold.complexConjDiskDiffeomorph`,
  `Manifold.isConformalDiffeomorph_complexConjDiskDiffeomorph`,
  `Manifold.isOrientationReversing_complexConjDiskDiffeomorph`,
  `Manifold.not_isOrientationPreserving_complexConjDiskDiffeomorph`.
* `Manifold.isConformalDiffeomorph_flatComplexDisk_refl`,
  `Manifold.isConformalDiffeomorph_flatComplexDisk_rescale`,
  `Manifold.exists_conformalDiffeomorph_flatComplexDisk_radialParaboloid`.
* `Manifold.not_nonempty_diffeomorph_closedBall_of_boundaryless`,
  `Manifold.not_nonempty_diffeomorph_closedBall_torusTwo`,
  `Manifold.finrank_eq_two_of_diffeomorph_closedBall`,
  `Manifold.not_nonempty_diffeomorph_closedBall_closedUnitBallThree`.
-/

public section

noncomputable section

open Bundle Manifold Metric Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Manifold

/-! ### 1. Groupoid and Pullback Algebra of Smooth Conformal Diffeomorphisms -/

section ConformalAlgebra

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']

/-- Every smooth diffeomorphism has an injective manifold differential at every point. -/
theorem injective_mfderiv_diffeomorph (f : M ≃ₘ^∞⟮I, I'⟯ M') (x : M) :
    Function.Injective (mfderiv I I' f x) := by
  have he := f.mfderivToContinuousLinearEquiv_coe (by simp) (x := x)
  rw [← he]
  exact (f.mfderivToContinuousLinearEquiv (by simp) x).injective

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']
  {E'' H'' M'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' ∞ M'']

/-- The identity diffeomorphism `Diffeomorph.refl` is conformal for every smooth Riemannian
metric `g`. -/
theorem isConformalDiffeomorph_refl
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    IsConformalDiffeomorph g g (Diffeomorph.refl I M ∞) := by
  refine ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, fun x v w ↦ ?_⟩
  change g.inner x (mfderiv I I id x v) (mfderiv I I id x w) = 1 * g.inner x v w
  simp

/-- Composition (`Diffeomorph.trans`) of smooth conformal diffeomorphisms is conformal, with
conformal factor `(c₂ ∘ f) * c₁`. -/
theorem isConformalDiffeomorph_trans
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {g' : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _)}
    {g'' : ContMDiffRiemannianMetric I'' ∞ E'' (TangentSpace I'' : M'' → Type _)}
    {f : M ≃ₘ^∞⟮I, I'⟯ M'} {f' : M' ≃ₘ^∞⟮I', I''⟯ M''}
    (hf : IsConformalDiffeomorph g g' f) (hf' : IsConformalDiffeomorph g' g'' f') :
    IsConformalDiffeomorph g g'' (f.trans f') := by
  obtain ⟨c₁, hc₁, hc₁_pos, h₁⟩ := hf
  obtain ⟨c₂, hc₂, hc₂_pos, h₂⟩ := hf'
  refine ⟨fun x ↦ c₂ (f x) * c₁ x, (hc₂.comp f.contMDiff).mul hc₁,
    fun x ↦ mul_pos (hc₂_pos (f x)) (hc₁_pos x), fun x v w ↦ ?_⟩
  have hdf : MDifferentiableAt I I' f x := f.contMDiff.mdifferentiable (by simp) x
  have hdf' : MDifferentiableAt I' I'' f' (f x) := f'.contMDiff.mdifferentiable (by simp) (f x)
  have hcomp : mfderiv I I'' (⇑f' ∘ ⇑f) x =
      (mfderiv I' I'' f' (f x)).comp (mfderiv I I' f x) :=
    mfderiv_comp x hdf' hdf
  change g''.inner (f' (f x)) (mfderiv I I'' (⇑f' ∘ ⇑f) x v) (mfderiv I I'' (⇑f' ∘ ⇑f) x w) =
    (c₂ (f x) * c₁ x) * g.inner x v w
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h₂ (f x), h₁ x, mul_assoc]

/-- The inverse of a smooth conformal diffeomorphism is conformal, with conformal factor
`(c ∘ f.symm)⁻¹`. -/
theorem isConformalDiffeomorph_symm
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {g' : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _)}
    {f : M ≃ₘ^∞⟮I, I'⟯ M'} (hf : IsConformalDiffeomorph g g' f) :
    IsConformalDiffeomorph g' g f.symm := by
  obtain ⟨c, hc, hc_pos, h⟩ := hf
  refine ⟨fun y ↦ (c (f.symm y))⁻¹, (hc.comp f.symm.contMDiff).inv₀ fun y ↦
      (hc_pos (f.symm y)).ne',
    fun y ↦ inv_pos.mpr (hc_pos (f.symm y)), fun y v w ↦ ?_⟩
  have haux : ∀ (z : M') (x : M) (hx : f x = z) (u₁ u₂ : TangentSpace I x),
      (∀ u₁' u₂' : TangentSpace I x,
        g'.inner (f x) (mfderiv I I' f x u₁') (mfderiv I I' f x u₂') = c x * g.inner x u₁' u₂') →
      g'.inner z (hx ▸ mfderiv I I' f x u₁) (hx ▸ mfderiv I I' f x u₂) =
        c x * g.inner x u₁ u₂ := by
    rintro _ x rfl u₁ u₂ hx_conf
    exact hx_conf u₁ u₂
  have hinv : ∀ (z : M') (u : TangentSpace I' z),
      (f.apply_symm_apply z) ▸ mfderiv I I' f (f.symm z) (mfderiv I' I f.symm z u) = u := by
    intro z u
    have hdf : MDifferentiableAt I I' f (f.symm z) :=
      f.contMDiff.mdifferentiable (by simp) (f.symm z)
    have hdfs : MDifferentiableAt I' I f.symm z :=
      f.symm.contMDiff.mdifferentiable (by simp) z
    have hcomp := mfderiv_comp z hdf hdfs
    have hid : ∀ z', (f ∘ f.symm) z' = z' := f.apply_symm_apply
    have hgen : ∀ (p : M' → M') (hp : ∀ z', p z' = z')
        (L : TangentSpace I' z →L[ℝ] TangentSpace I' (p z))
        (_ : mfderiv I' I' p z = L),
        (hp z) ▸ L u = u := by
      intro p hp L hL
      have hp_eq : p = id := funext hp
      subst hp_eq
      have hLz : L u = u := by
        simpa using congrArg (fun T : TangentSpace I' z →L[ℝ] TangentSpace I' z ↦ T u) hL.symm
      exact hLz
    exact hgen (f ∘ f.symm) hid ((mfderiv I I' f (f.symm z)).comp (mfderiv I' I f.symm z)) hcomp
  have heval := haux y (f.symm y) (f.apply_symm_apply y)
    (mfderiv I' I f.symm y v) (mfderiv I' I f.symm y w) (h (f.symm y))
  rw [hinv y v, hinv y w] at heval
  rw [heval, inv_mul_cancel_left₀ (hc_pos (f.symm y)).ne']

/-- Conformality into a pullback metric `g''.pullback Φ` along a smooth diffeomorphism `Φ` is
equivalent to conformality of the composite `f.trans Φ` into `g''`. -/
theorem isConformalDiffeomorph_pullback_right_iff [FiniteDimensional ℝ E']
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g'' : ContMDiffRiemannianMetric I'' ∞ E'' (TangentSpace I'' : M'' → Type _))
    (Φ : M' ≃ₘ^∞⟮I', I''⟯ M'') (hΦ : ContMDiff I' I'' (∞ + 1) Φ)
    (hinj : ∀ y, Function.Injective (mfderiv I' I'' Φ y))
    (f : M ≃ₘ^∞⟮I, I'⟯ M') :
    IsConformalDiffeomorph g (g''.pullback Φ hΦ hinj) f ↔
      IsConformalDiffeomorph g g'' (f.trans Φ) := by
  refine ⟨fun ⟨c, hc, hc_pos, h⟩ ↦ ⟨c, hc, hc_pos, fun x v w ↦ ?_⟩,
    fun ⟨c, hc, hc_pos, h⟩ ↦ ⟨c, hc, hc_pos, fun x v w ↦ ?_⟩⟩
  · have hdf : MDifferentiableAt I I' f x := f.contMDiff.mdifferentiable (by simp) x
    have hdΦ : MDifferentiableAt I' I'' Φ (f x) := Φ.contMDiff.mdifferentiable (by simp) (f x)
    have hcomp : mfderiv I I'' (⇑Φ ∘ ⇑f) x =
        (mfderiv I' I'' Φ (f x)).comp (mfderiv I I' f x) :=
      mfderiv_comp x hdΦ hdf
    change g''.inner (Φ (f x)) (mfderiv I I'' (⇑Φ ∘ ⇑f) x v) (mfderiv I I'' (⇑Φ ∘ ⇑f) x w) =
      c x * g.inner x v w
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simpa only [ContMDiffRiemannianMetric.pullback_inner] using h x v w
  · have hdf : MDifferentiableAt I I' f x := f.contMDiff.mdifferentiable (by simp) x
    have hdΦ : MDifferentiableAt I' I'' Φ (f x) := Φ.contMDiff.mdifferentiable (by simp) (f x)
    have hcomp : mfderiv I I'' (⇑Φ ∘ ⇑f) x =
        (mfderiv I' I'' Φ (f x)).comp (mfderiv I I' f x) :=
      mfderiv_comp x hdΦ hdf
    rw [ContMDiffRiemannianMetric.pullback_inner]
    have hx : g''.inner (Φ (f x)) (mfderiv I I'' (⇑Φ ∘ ⇑f) x v) (mfderiv I I'' (⇑Φ ∘ ⇑f) x w) =
        c x * g.inner x v w := h x v w
    rwa [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hx

/-- Conformality out of a pullback metric `g'.pullback Φ` along a smooth diffeomorphism `Φ` is
equivalent to conformality of `Φ.symm.trans f` out of `g'`. -/
theorem isConformalDiffeomorph_pullback_left_iff [FiniteDimensional ℝ E]
    (g' : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _))
    (g'' : ContMDiffRiemannianMetric I'' ∞ E'' (TangentSpace I'' : M'' → Type _))
    (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hΦ : ContMDiff I I' (∞ + 1) Φ)
    (hinj : ∀ x, Function.Injective (mfderiv I I' Φ x))
    (f : M ≃ₘ^∞⟮I, I''⟯ M'') :
    IsConformalDiffeomorph (g'.pullback Φ hΦ hinj) g'' f ↔
      IsConformalDiffeomorph g' g'' (Φ.symm.trans f) := by
  have hΦ_conf : IsConformalDiffeomorph (g'.pullback Φ hΦ hinj) g' Φ := by
    have hrefl : IsConformalDiffeomorph (g'.pullback Φ hΦ hinj) (g'.pullback Φ hΦ hinj)
        (Diffeomorph.refl I M ∞) :=
      isConformalDiffeomorph_refl (g'.pullback Φ hΦ hinj)
    have htr := (isConformalDiffeomorph_pullback_right_iff
      (g'.pullback Φ hΦ hinj) g' Φ hΦ hinj (Diffeomorph.refl I M ∞)).mp hrefl
    have heq : (Diffeomorph.refl I M ∞).trans Φ = Φ := by ext x; rfl
    rwa [heq] at htr
  refine ⟨fun h ↦ isConformalDiffeomorph_trans (isConformalDiffeomorph_symm hΦ_conf) h, fun h ↦ ?_⟩
  have hcomp := isConformalDiffeomorph_trans hΦ_conf h
  have heq : Φ.trans (Φ.symm.trans f) = f := by ext x; simp
  rwa [heq] at hcomp

/-- Rescaling the target metric by a smooth positive factor `u` preserves conformality. -/
theorem isConformalDiffeomorph_rescale_right
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {g' : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _)}
    {f : M ≃ₘ^∞⟮I, I'⟯ M'} (hf : IsConformalDiffeomorph g g' f)
    {u : M' → ℝ} (hu : ContMDiff I' 𝓘(ℝ, ℝ) ∞ u) (hu_pos : ∀ y, 0 < u y) :
    IsConformalDiffeomorph g (g'.rescale u hu hu_pos) f := by
  obtain ⟨c, hc, hc_pos, h⟩ := hf
  refine ⟨fun x ↦ u (f x) * c x, (hu.comp f.contMDiff).mul hc,
    fun x ↦ mul_pos (hu_pos (f x)) (hc_pos x), fun x v w ↦ ?_⟩
  simp [h x v w, mul_assoc]

/-- Rescaling the source metric by a smooth positive factor `u` preserves conformality. -/
theorem isConformalDiffeomorph_rescale_left
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {g' : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _)}
    {f : M ≃ₘ^∞⟮I, I'⟯ M'} (hf : IsConformalDiffeomorph g g' f)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x) :
    IsConformalDiffeomorph (g.rescale u hu hu_pos) g' f :=
  isConformalDiffeomorph_symm
    (isConformalDiffeomorph_rescale_right (isConformalDiffeomorph_symm hf) hu hu_pos)

end ConformalAlgebra

/-! ### 2. Canonical Flat Metric, Orientation, and Conjugation on `closedBall (0 : ℂ) 1` -/

/-- The canonical flat Euclidean smooth Riemannian metric on the closed complex unit disk
`Metric.closedBall (0 : ℂ) 1`, defined as the pullback of `complexPlaneEuclideanMetric` along the
smooth inclusion `Subtype.val`. -/
def flatComplexDiskMetric :
    ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun z : Metric.closedBall (0 : ℂ) 1 ↦ TangentSpace (𝓡∂ 2) z) :=
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  complexPlaneEuclideanMetric.pullback Subtype.val
    (contMDiff_subtypeVal_closedBall (n := 2) (k := ∞ + 1))
    (fun z ↦ injective_mfderiv_subtypeVal_closedBall (n := 2) z)

/-- Fiberwise inner product of `flatComplexDiskMetric` via the inclusion differential
`mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Subtype.val`. -/
@[simp]
theorem flatComplexDiskMetric_inner (z : Metric.closedBall (0 : ℂ) 1)
    (v w : TangentSpace (𝓡∂ 2) z) :
    flatComplexDiskMetric.inner z v w =
      inner ℝ
        (NormedSpace.fromTangentSpace (z : ℂ) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Subtype.val z v))
        (NormedSpace.fromTangentSpace (z : ℂ) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Subtype.val z w)) := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  rw [flatComplexDiskMetric, ContMDiffRiemannianMetric.pullback_inner,
    complexPlaneEuclideanMetric_inner]

/-- Fiberwise inner product of `flatComplexDiskMetric` via the inclusion tangent equivalence
`subtypeValClosedBallTangentEquiv`. -/
theorem flatComplexDiskMetric_inner_tangentEquiv (z : Metric.closedBall (0 : ℂ) 1)
    (v w : TangentSpace (𝓡∂ 2) z) :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
    flatComplexDiskMetric.inner z v w =
      inner ℝ (subtypeValClosedBallTangentEquiv (n := 2) z v)
        (subtypeValClosedBallTangentEquiv (n := 2) z w) := by
  intro _
  have he := ContinuousLinearMap.ext_iff.mp
    (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 2) z)
  rw [flatComplexDiskMetric_inner]
  have hv := he v
  have hw := he w
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at hv hw
  rw [hv, hw]

/-- The canonical orientation of the closed complex unit disk `Metric.closedBall (0 : ℂ) 1`
induced by the standard complex orientation `Complex.orientation` (`1, i`) via `Subtype.val`. -/
def flatComplexDiskOrientation :
    Manifold.Orientation (𝓡∂ 2) (Metric.closedBall (0 : ℂ) 1) (Fin 2) :=
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  Manifold.Orientation.closedBall (n := 2) Complex.orientation

/-- Explicit definition of `flatComplexDiskOrientation`. -/
theorem flatComplexDiskOrientation_def :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
    flatComplexDiskOrientation =
      Manifold.Orientation.closedBall (n := 2) Complex.orientation := by
  rfl

/-- At every point `z` of the closed complex unit disk (including the unit-circle boundary), the
inclusion tangent equivalence transports `flatComplexDiskOrientation` to `Complex.orientation`. -/
@[simp]
theorem map_orientationAt_flatComplexDiskOrientation (z : Metric.closedBall (0 : ℂ) 1) :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
    _root_.Orientation.map (Fin 2)
      (subtypeValClosedBallTangentEquiv (n := 2) z).toLinearEquiv
      (flatComplexDiskOrientation.orientationAt z) = Complex.orientation := by
  intro _
  exact Manifold.Orientation.map_orientationAt_closedBall (n := 2) Complex.orientation z

/-- The closed complex unit disk is a connected topological space. -/
theorem connectedSpace_closedBall_complex :
    ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
  isConnected_iff_connectedSpace.mp
    ⟨⟨0, by simp⟩, (convex_closedBall (0 : ℂ) 1).isPreconnected⟩

private local instance instConnectedSpaceClosedBallComplexDef :
    ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
  connectedSpace_closedBall_complex

/-- Complex conjugation restricted to the closed unit disk `Metric.closedBall (0 : ℂ) 1` as a
smooth diffeomorphism of manifolds with boundary. -/
def complexConjDiskDiffeomorph :
    Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Metric.closedBall (0 : ℂ) 1 :=
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  Complex.conjLIE.unitClosedBallDiffeomorph (m := 2) (n := 2) (k := ∞)

/-- Ambient coercion of `complexConjDiskDiffeomorph`. -/
@[simp]
theorem coe_complexConjDiskDiffeomorph_apply (z : Metric.closedBall (0 : ℂ) 1) :
    (complexConjDiskDiffeomorph z : ℂ) = (starRingEnd ℂ) (z : ℂ) := by
  simp [complexConjDiskDiffeomorph]

/-- Symmetry of the involution `complexConjDiskDiffeomorph`. -/
@[simp]
theorem complexConjDiskDiffeomorph_symm :
    complexConjDiskDiffeomorph.symm = complexConjDiskDiffeomorph := by
  ext z
  simp [complexConjDiskDiffeomorph]

/-- Involution law `complexConjDiskDiffeomorph (complexConjDiskDiffeomorph z) = z`. -/
@[simp]
theorem complexConjDiskDiffeomorph_apply_apply (z : Metric.closedBall (0 : ℂ) 1) :
    complexConjDiskDiffeomorph (complexConjDiskDiffeomorph z) = z := by
  ext
  simp

/-- Intertwining of `mfderiv` of `complexConjDiskDiffeomorph` with `Complex.conjLIE` under the
ambient inclusion `Subtype.val`. -/
theorem subtypeValClosedBallTangentEquiv_mfderiv_complexConjDiskDiffeomorph
    (z : Metric.closedBall (0 : ℂ) 1) (v : TangentSpace (𝓡∂ 2) z) :
    let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
    subtypeValClosedBallTangentEquiv (n := 2) (complexConjDiskDiffeomorph z)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) complexConjDiskDiffeomorph z v) =
      Complex.conjLIE (subtypeValClosedBallTangentEquiv (n := 2) z v) := by
  intro _
  have hsub_z : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) Subtype.val z :=
    (contMDiff_subtypeVal_closedBall (n := 2) (k := 1)).mdifferentiable one_ne_zero z
  have hsub_cz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) Subtype.val (complexConjDiskDiffeomorph z) :=
    (contMDiff_subtypeVal_closedBall (n := 2) (k := 1)).mdifferentiable one_ne_zero _
  have hconj_disk : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) complexConjDiskDiffeomorph z :=
    complexConjDiskDiffeomorph.contMDiff.mdifferentiable (by simp) z
  have hconj_amb : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑Complex.conjCLE) (z : ℂ) :=
    (Complex.conjCLE.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) (z : ℂ)
  have hcomm_fun : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ∘
      ⇑complexConjDiskDiffeomorph = ⇑Complex.conjCLE ∘ Subtype.val := by
    ext w
    exact coe_complexConjDiskDiffeomorph_apply w
  have hlhs := mfderiv_comp z hsub_cz hconj_disk
  have hrhs := mfderiv_comp z hconj_amb hsub_z
  rw [hcomm_fun] at hlhs
  have heq := hlhs.symm.trans hrhs
  have he_cz := ContinuousLinearMap.ext_iff.mp
    (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 2)
      (complexConjDiskDiffeomorph z))
  have he_z := ContinuousLinearMap.ext_iff.mp
    (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := 2) z)
  have he_cz_v := he_cz (mfderiv (𝓡∂ 2) (𝓡∂ 2) complexConjDiskDiffeomorph z v)
  have he_z_v := he_z v
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply] at he_cz_v he_z_v
  change subtypeValClosedBallTangentEquiv (n := 2) (complexConjDiskDiffeomorph z)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) complexConjDiskDiffeomorph z v) =
    Complex.conjLIE (subtypeValClosedBallTangentEquiv (n := 2) z v)
  rw [he_cz_v]
  have hv :
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Subtype.val (complexConjDiskDiffeomorph z)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) complexConjDiskDiffeomorph z v) : ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑Complex.conjCLE) (z : ℂ)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Subtype.val z v) : ℂ) :=
    congrArg (fun L : TangentSpace (𝓡∂ 2) z →L[ℝ] ℂ ↦ L v) heq
  have hconj_mf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑Complex.conjCLE) (z : ℂ) =
      (NormedSpace.fromTangentSpace (Complex.conjCLE (z : ℂ))).symm.toContinuousLinearMap.comp
        (Complex.conjCLE.toContinuousLinearMap.comp
          (NormedSpace.fromTangentSpace (z : ℂ)).toContinuousLinearMap) := by
    rw [mfderiv_eq_fderiv, Complex.conjCLE.hasFDerivAt.fderiv]
  change (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Subtype.val (complexConjDiskDiffeomorph z)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) complexConjDiskDiffeomorph z v) : ℂ) =
    Complex.conjLIE (subtypeValClosedBallTangentEquiv (n := 2) z v)
  rw [hv, hconj_mf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← he_z_v]
  rfl

/-- Complex conjugation on `Metric.closedBall (0 : ℂ) 1` is a smooth conformal diffeomorphism of
`flatComplexDiskMetric` (in fact an isometry with conformal factor `1`). -/
theorem isConformalDiffeomorph_complexConjDiskDiffeomorph :
    IsConformalDiffeomorph flatComplexDiskMetric flatComplexDiskMetric
      complexConjDiskDiffeomorph := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  refine ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, fun z v w ↦ ?_⟩
  rw [flatComplexDiskMetric_inner_tangentEquiv, flatComplexDiskMetric_inner_tangentEquiv,
    subtypeValClosedBallTangentEquiv_mfderiv_complexConjDiskDiffeomorph,
    subtypeValClosedBallTangentEquiv_mfderiv_complexConjDiskDiffeomorph,
    Complex.conjLIE.inner_map_map, one_mul]

/-! ### 3. Explicit Base Cases on the Closed Unit Disk -/

/-- **Base case 1 (flat disk):** the identity diffeomorphism is a smooth
orientation-preserving conformal parameterization of `flatComplexDiskMetric`. -/
theorem isConformalDiffeomorph_flatComplexDisk_refl :
    IsConformalDiffeomorph flatComplexDiskMetric flatComplexDiskMetric
      (Diffeomorph.refl (𝓡∂ 2) (Metric.closedBall (0 : ℂ) 1) ∞) ∧
    (Diffeomorph.refl (𝓡∂ 2) (Metric.closedBall (0 : ℂ) 1) ∞).IsOrientationPreserving
      flatComplexDiskOrientation flatComplexDiskOrientation :=
  ⟨isConformalDiffeomorph_refl flatComplexDiskMetric,
    Diffeomorph.IsOrientationPreserving.refl flatComplexDiskOrientation⟩

/-- **Base case 2 (conformally flat metrics):** for every smooth strictly positive
function `u : Metric.closedBall (0 : ℂ) 1 → ℝ`, the identity diffeomorphism is a smooth
orientation-preserving conformal parameterization of `flatComplexDiskMetric.rescale u hu hu_pos`. -/
theorem isConformalDiffeomorph_flatComplexDisk_rescale
    {u : Metric.closedBall (0 : ℂ) 1 → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hu_pos : ∀ z, 0 < u z) :
    IsConformalDiffeomorph flatComplexDiskMetric
      (flatComplexDiskMetric.rescale u hu hu_pos)
      (Diffeomorph.refl (𝓡∂ 2) (Metric.closedBall (0 : ℂ) 1) ∞) ∧
    (Diffeomorph.refl (𝓡∂ 2) (Metric.closedBall (0 : ℂ) 1) ∞).IsOrientationPreserving
      flatComplexDiskOrientation flatComplexDiskOrientation :=
  ⟨isConformalDiffeomorph_rescale_right (isConformalDiffeomorph_refl flatComplexDiskMetric)
      hu hu_pos,
    Diffeomorph.IsOrientationPreserving.refl flatComplexDiskOrientation⟩

/-- Smooth radial conformal weight `z ↦ 1 + ‖(z : ℂ)‖ ^ 2` on `Metric.closedBall (0 : ℂ) 1`
(matching the stereographic spherical-cap conformal factor up to scale). -/
def radialDiskWeight (z : Metric.closedBall (0 : ℂ) 1) : ℝ :=
  1 + ‖(z : ℂ)‖ ^ 2

/-- `radialDiskWeight` is smooth (`C^∞`) up to the boundary of `Metric.closedBall (0 : ℂ) 1`. -/
theorem contMDiff_radialDiskWeight :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ radialDiskWeight := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  have hnormSq : ContDiff ℝ ∞ (fun w : ℂ ↦ 1 + ‖w‖ ^ 2) := by
    have h1 : ContDiff ℝ ∞ (fun w : ℂ ↦ inner ℝ w w) :=
      (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℂ)).contDiff.comp
        (contDiff_id.prodMk contDiff_id)
    simpa only [real_inner_self_eq_norm_sq] using
      (contDiff_const (c := (1 : ℝ))).add h1
  exact hnormSq.contMDiff.comp (contMDiff_subtypeVal_closedBall (n := 2) (k := ∞))

/-- `radialDiskWeight` is strictly positive everywhere on `Metric.closedBall (0 : ℂ) 1`. -/
theorem radialDiskWeight_pos (z : Metric.closedBall (0 : ℂ) 1) :
    0 < radialDiskWeight z := by
  rw [radialDiskWeight]
  positivity

/-- **Non-constant conformal witness:** the non-flat radially warped metric
`(1 + ‖z‖²) g_flat` on `Metric.closedBall (0 : ℂ) 1` admits a global smooth orientation-preserving
conformal parameterization under standard Lean axioms, while its conformal factor varies strictly
between `1` (at the origin) and `2` (on the boundary circle). -/
theorem exists_conformalDiffeomorph_flatComplexDisk_radialParaboloid :
    radialDiskWeight ⟨0, by simp⟩ = 1 ∧
    radialDiskWeight ⟨1, by simp⟩ = 2 ∧
    ∃ φ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Metric.closedBall (0 : ℂ) 1,
      IsConformalDiffeomorph flatComplexDiskMetric
        (flatComplexDiskMetric.rescale radialDiskWeight
          contMDiff_radialDiskWeight radialDiskWeight_pos) φ ∧
      φ.IsOrientationPreserving flatComplexDiskOrientation flatComplexDiskOrientation :=
  ⟨by simp [radialDiskWeight], by norm_num [radialDiskWeight],
    Diffeomorph.refl (𝓡∂ 2) (Metric.closedBall (0 : ℂ) 1) ∞,
    isConformalDiffeomorph_flatComplexDisk_rescale
      contMDiff_radialDiskWeight radialDiskWeight_pos⟩

/-! ### 4. Hypothesis-Sharpness Counterexamples -/

/-- **Sharpness witness 1 (orientation reversal):** complex conjugation on
`Metric.closedBall (0 : ℂ) 1` is conformal for `flatComplexDiskMetric`, yet is globally
orientation-reversing with respect to `flatComplexDiskOrientation`. -/
theorem isOrientationReversing_complexConjDiskDiffeomorph :
    complexConjDiskDiffeomorph.IsOrientationReversing
      flatComplexDiskOrientation flatComplexDiskOrientation := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  intro z
  let ez := subtypeValClosedBallTangentEquiv (n := 2) z
  let ecz := subtypeValClosedBallTangentEquiv (n := 2) (complexConjDiskDiffeomorph z)
  let df : TangentSpace (𝓡∂ 2) z ≃L[ℝ] TangentSpace (𝓡∂ 2) (complexConjDiskDiffeomorph z) :=
    ez.trans (Complex.conjLIE.toContinuousLinearEquiv.trans ecz.symm)
  have hdf_coe : (df : TangentSpace (𝓡∂ 2) z →L[ℝ]
      TangentSpace (𝓡∂ 2) (complexConjDiskDiffeomorph z)) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) complexConjDiskDiffeomorph z := by
    ext v
    apply ecz.injective
    have hmf := subtypeValClosedBallTangentEquiv_mfderiv_complexConjDiskDiffeomorph z v
    change ecz (df v) = ecz (mfderiv (𝓡∂ 2) (𝓡∂ 2) complexConjDiskDiffeomorph z v)
    rw [hmf]
    simp [df, ez, ecz]
  refine (Manifold.Orientation.isOrientationReversingAt_iff_of_coe_eq
    flatComplexDiskOrientation flatComplexDiskOrientation
    complexConjDiskDiffeomorph z df hdf_coe).mpr ?_
  let bC : Module.Basis (Fin 2) ℝ ℂ := Complex.basisOneI
  have hbC_or : bC.orientation = Complex.orientation := rfl
  let bz : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) z) := bC.map ez.symm.toLinearEquiv
  let bcz : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (complexConjDiskDiffeomorph z)) :=
    bC.map ecz.symm.toLinearEquiv
  have hbz_or : bz.orientation = flatComplexDiskOrientation.orientationAt z := by
    have h := map_orientationAt_flatComplexDiskOrientation z
    have h1 : _root_.Orientation.map (Fin 2) ez.toLinearEquiv bz.orientation =
        Complex.orientation := by
      rw [← Module.Basis.orientation_map]
      have hbm : bz.map ez.toLinearEquiv = bC := by ext i; simp [bz, ez]
      rw [hbm, hbC_or]
    exact (_root_.Orientation.map (Fin 2) ez.toLinearEquiv).injective (h1.trans h.symm)
  have hbcz_or : bcz.orientation =
      flatComplexDiskOrientation.orientationAt (complexConjDiskDiffeomorph z) := by
    have h := map_orientationAt_flatComplexDiskOrientation (complexConjDiskDiffeomorph z)
    have h1 : _root_.Orientation.map (Fin 2) ecz.toLinearEquiv bcz.orientation =
        Complex.orientation := by
      rw [← Module.Basis.orientation_map]
      have hbm : bcz.map ecz.toLinearEquiv = bC := by ext i; simp [bcz, ecz]
      rw [hbm, hbC_or]
    exact (_root_.Orientation.map (Fin 2) ecz.toLinearEquiv).injective (h1.trans h.symm)
  rw [← hbz_or, ← hbcz_or, ← Module.Basis.orientation_map]
  have hmap_eq : bz.map df.toLinearEquiv =
      (bC.map Complex.conjLIE.toLinearEquiv).map ecz.symm.toLinearEquiv := by
    ext i
    simp [bz, df, ez, ecz]
  have hconj_or : _root_.Orientation.map (Fin 2) Complex.conjLIE.toLinearEquiv
      Complex.orientation = -Complex.orientation := by
    refine (_root_.Orientation.map_eq_neg_iff_det_neg Complex.orientation
      Complex.conjLIE.toLinearEquiv (by simp [Complex.finrank_real_complex])).mpr ?_
    change LinearMap.det (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) < 0
    rw [Complex.det_conjLIE]
    norm_num
  have hbcz_map : bcz.orientation =
      _root_.Orientation.map (Fin 2) ecz.symm.toLinearEquiv Complex.orientation := by
    change (bC.map ecz.symm.toLinearEquiv).orientation = _
    rw [Module.Basis.orientation_map, hbC_or]
  rw [hmap_eq, Module.Basis.orientation_map, Module.Basis.orientation_map, hbC_or,
    hconj_or, _root_.Orientation.map_neg, hbcz_map]

/-- Complex conjugation on `Metric.closedBall (0 : ℂ) 1` is NOT orientation-preserving, proving
that conformal diffeomorphisms of the closed disk split into two non-empty orientation classes. -/
theorem not_isOrientationPreserving_complexConjDiskDiffeomorph :
    ¬ complexConjDiskDiffeomorph.IsOrientationPreserving
      flatComplexDiskOrientation flatComplexDiskOrientation :=
  (Diffeomorph.isOrientationReversing_iff_not_isOrientationPreserving
    flatComplexDiskOrientation flatComplexDiskOrientation
    complexConjDiskDiffeomorph (by simp)).mp
    isOrientationReversing_complexConjDiskDiffeomorph

/-- **Sharpness witness 2 (boundaryless topological obstruction):** no smooth boundaryless
manifold `N` (`[J.Boundaryless]`) can be smoothly diffeomorphic to `Metric.closedBall (0 : ℂ) 1`
(whose unit-circle points are manifold boundary points). -/
theorem not_nonempty_diffeomorph_closedBall_of_boundaryless
    {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] :
    ¬ Nonempty (Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, J⟯ N) := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  rintro ⟨Φ⟩
  let z₁ : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hbdry : (𝓡∂ 2).IsBoundaryPoint z₁ := by
    rw [isBoundaryPoint_closedBall_iff]
    simp [z₁]
  have hbdry' : J.IsBoundaryPoint (Φ z₁) :=
    ((Φ.isLocalDiffeomorph z₁).isBoundaryPoint_iff (by simp)).mp hbdry
  exact (J.isBoundaryPoint_iff_not_isInteriorPoint (Φ z₁)).mp hbdry'
    (BoundarylessManifold.isInteriorPoint (I := J) (x := Φ z₁))

private local instance instChartedSpaceCircleDiskUnif :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

/-- Concrete closed-surface sharpness instantiation: the smooth 2-torus `Circle × Circle` (modeled
on `(𝓡 1).prod (𝓡 1)`) admits no smooth diffeomorphism from `Metric.closedBall (0 : ℂ) 1`. -/
theorem not_nonempty_diffeomorph_closedBall_torusTwo :
    ¬ Nonempty (Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)) :=
  not_nonempty_diffeomorph_closedBall_of_boundaryless

/-- **Sharpness witness 3 (dimension obstruction):** any smooth manifold `M` diffeomorphic to
`Metric.closedBall (0 : ℂ) 1` necessarily has model dimension `Module.finrank ℝ E = 2`. -/
theorem finrank_eq_two_of_diffeomorph_closedBall
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (Φ : Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, I⟯ M) :
    Module.finrank ℝ E = 2 := by
  let _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  let z₀ : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  let df : TangentSpace (𝓡∂ 2) z₀ ≃L[ℝ] TangentSpace I (Φ z₀) :=
    Φ.mfderivToContinuousLinearEquiv (by simp) z₀
  have e : ℂ ≃ₗ[ℝ] E :=
    (subtypeValClosedBallTangentEquiv (n := 2) z₀).symm.toLinearEquiv.trans
      (df.toLinearEquiv.trans (tangentSpaceCastModel I (Φ z₀)).toLinearEquiv)
  exact e.symm.finrank_eq.trans Complex.finrank_real_complex

/-- Concrete compact-manifold-with-boundary dimension sharpness: the 3-dimensional closed unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1` (modeled on `𝓡∂ 3`, compact, contractible,
with nonempty sphere boundary) is NOT smoothly diffeomorphic to `Metric.closedBall (0 : ℂ) 1`. -/
theorem not_nonempty_diffeomorph_closedBall_closedUnitBallThree :
    ¬ Nonempty (Metric.closedBall (0 : ℂ) 1 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 3⟯
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨Φ⟩
  have hdim := finrank_eq_two_of_diffeomorph_closedBall Φ
  rw [finrank_euclideanSpace_fin] at hdim
  omega

end Manifold
