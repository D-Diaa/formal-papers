/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Hadamard.UniversalCover

import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Connected.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.IsLocalHomeomorph
import TauCeti.Topology.VectorBundle.Radius
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Unit-Tangent Dynamical Metrics, Deck Translation Lengths, and Geodesic Axes

Unit-tangent pushforwards and fiberwise lifts along smooth local Riemannian isometries, the
unit-tangent dynamical metric (`Riemannian.unitTangentDynDist`), unique nearby lifts within the
injectivity radius, deck translation lengths (`Riemannian.deckTranslationLength`), attainment on
compact quotients, and periodic geodesic axes, under standard Lean axioms.

## Main declarations

* `Riemannian.unitTangentMap`, `Riemannian.deckUnitTangentMap`, `Riemannian.unitTangentDynDist`,
  `Riemannian.tendsto_unitTangentBundle_iff_unitTangentDynDist`,
  `Riemannian.existsUnique_unitTangentLift_dynDist_eq`: dynamical metric and unique nearby lift.
* `Riemannian.deckTranslationLength`, `Riemannian.two_mul_injectivityRadius_le_dist_deck_smul`,
  `Riemannian.exists_dist_eq_deckTranslationLength`,
  `Riemannian.maximalGeodesic_add_deckTranslationLength`,
  `Riemannian.unitGeodesicFlow_deckAxis_period`: deck translation lengths and geodesic axes.
* `Riemannian.circle_universalCover_deckAxis_witness`,
  `Riemannian.circle_deckTranslationLength_one_sharpness`: circle axis and identity sharpness.

## Source correspondence

* TeX outline `CoveringDynamics.tex` (`\label{sec:cd-covering-dynamics}`):
  `\label{def:cd-dynamical-metric}`, `\label{thm:cd-dynamical-metric}`,
  `\label{thm:cd-translation-length}`, `\label{ex:cd-circle-axis-witness}`.
-/

public noncomputable section

open Bundle Filter Manifold Metric PaperLib.Geometry.Riemannian Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti
  Topology

namespace Riemannian

/-! ### 1. Unit-Tangent Pushforward, Lifting, and Dynamical Metric -/

section UnitTangentPushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [RiemannianBundle (fun y : M ↦ TangentSpace J y)]

private theorem norm_mfderiv_of_isLocalRiemannianIsometry {f : X → M}
    (hloc : IsLocalRiemannianIsometry I J f) (x : X) (u : TangentSpace I x) :
    ‖mfderiv I J f x u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hloc.inner_mfderiv x u u]

/-- Pushforward of unit tangent vectors along any smooth local Riemannian isometry `f : X → M`. -/
def unitTangentMap {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    (v : UnitTangentBundle I X) : UnitTangentBundle J M :=
  ⟨TotalSpace.mk' F (f v.1.proj) (mfderiv I J f v.1.proj v.1.2), by
    rw [mem_unitTangentSet_iff, norm_mfderiv_of_isLocalRiemannianIsometry hloc]
    exact (mem_unitTangentSet_iff I X).mp v.2⟩

/-- Definitional formula for `unitTangentMap`. -/
theorem unitTangentMap_def {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    (v : UnitTangentBundle I X) : unitTangentMap hloc v =
      ⟨TotalSpace.mk' F (f v.1.proj) (mfderiv I J f v.1.proj v.1.2), by
        rw [mem_unitTangentSet_iff, norm_mfderiv_of_isLocalRiemannianIsometry hloc]
        exact (mem_unitTangentSet_iff I X).mp v.2⟩ := by rfl

@[simp, grind =]
theorem unitTangentMap_val {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    (v : UnitTangentBundle I X) : (unitTangentMap hloc v).1 = tangentMap I J f v.1 := by rfl

/-- Basepoint projection of `unitTangentMap hloc v`. -/
@[grind =]
theorem unitTangentMap_proj {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    (v : UnitTangentBundle I X) : (unitTangentMap hloc v).1.proj = f v.1.proj := by rfl

@[simp, grind =]
theorem unitTangentMap_snd {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    (v : UnitTangentBundle I X) :
    (unitTangentMap hloc v).1.2 = mfderiv I J f v.1.proj v.1.2 := by rfl

/-- Continuity of `unitTangentMap hloc`. -/
theorem continuous_unitTangentMap [IsManifold I ∞ X] [IsManifold J ∞ M]
    {f : X → M} (hloc : IsLocalRiemannianIsometry I J f) : Continuous (unitTangentMap hloc) :=
  Continuous.subtype_mk ((hloc.contMDiff.contMDiff_tangentMap (m := 0) (by simp)).continuous.comp
      continuous_subtype_val) _

/-- `unitTangentMap` commutes with the flip involution on unit tangent bundles. -/
@[simp]
theorem unitTangentMap_flipUnitTangent {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    (v : UnitTangentBundle I X) :
    unitTangentMap hloc (flipUnitTangent I X v) = flipUnitTangent J M (unitTangentMap hloc v) := by
  apply Subtype.ext
  rw [flipUnitTangent_val, unitTangentMap_val, flipUnitTangent_val, unitTangentMap_val]
  exact TotalSpace.ext rfl (heq_of_eq (map_neg (mfderiv I J f v.1.proj) v.1.2))

/-- **Unique fiberwise unit-tangent lift.** For every `w : UnitTangentBundle J M` and every preimage
`x₀ : X` with `f x₀ = w.1.proj`, there exists a unique `v : UnitTangentBundle I X` over `x₀`
mapping to `w`. -/
theorem existsUnique_unitTangentLift_at {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    (w : UnitTangentBundle J M) {x₀ : X} (hx₀ : f x₀ = w.1.proj) :
    ∃! v : UnitTangentBundle I X, v.1.proj = x₀ ∧ unitTangentMap hloc v = w := by
  have hgen : ∀ (q : M) (hq : f x₀ = q) (w : UnitTangentBundle J M) (hw : w.1.proj = q),
      ∃! v : UnitTangentBundle I X, v.1.proj = x₀ ∧ unitTangentMap hloc v = w := by
    rintro q rfl w hw; rcases w with ⟨⟨wq, ξ⟩, hξ⟩; dsimp only at hw; subst hw
    obtain ⟨L, hL⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv x₀
    let v₀ : UnitTangentBundle I X := ⟨TotalSpace.mk' E x₀ (L.symm ξ),
      (mem_unitTangentSet_iff I X).mpr (by
        rw [LinearIsometryEquiv.norm_map]; exact (mem_unitTangentSet_iff J M).mp hξ)⟩
    have hv₀_map : unitTangentMap hloc v₀ = ⟨TotalSpace.mk' F (f x₀) ξ, hξ⟩ := by
      apply Subtype.ext
      change TotalSpace.mk' F (f x₀) (mfderiv I J f x₀ (L.symm ξ)) = TotalSpace.mk' F (f x₀) ξ
      rw [← hL (L.symm ξ), LinearIsometryEquiv.apply_symm_apply]
    refine ⟨v₀, ⟨rfl, hv₀_map⟩, fun v ⟨hv_proj, hv_map⟩ ↦ Subtype.ext ?_⟩
    have huniq : ∀ (x : X) (u : TangentSpace I x), x = x₀ →
        TotalSpace.mk' F (f x) (mfderiv I J f x u) =
          TotalSpace.mk' F (f x₀) (mfderiv I J f x₀ (L.symm ξ)) →
        TotalSpace.mk' E x u = TotalSpace.mk' E x₀ (L.symm ξ) := by
      rintro x u rfl hmk; rw [hloc.mfderiv_injective x (TotalSpace.mk_inj.mp hmk)]
    exact huniq v.1.proj v.1.2 hv_proj (congrArg Subtype.val (hv_map.trans hv₀_map.symm))
  exact hgen w.1.proj hx₀ w rfl

end UnitTangentPushforward

section GeodesicAndFlowEquivariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : M ↦ TangentSpace J y)]
  [IsRiemannianManifold J M] [CompleteSpace M]

/-- A smooth local Riemannian isometry between complete manifolds intertwines `maximalGeodesic`
globally on `ℝ`. -/
theorem comp_maximalGeodesic {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    (p : X) (u : TangentSpace I p) (t : ℝ) :
    f (maximalGeodesic I X p u t) = maximalGeodesic J M (f p) (mfderiv I J f p u) t := by
  have hγX : IsGeodesicCurveOnFrom I (maximalGeodesic I X p u) Set.univ p u :=
    geodesicInterval_eq_univ_of_completeSpace p u ▸
      isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := X) p u
  have hγX_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (maximalGeodesic I X p u) :=
    contMDiffOn_univ.mp hγX.isGeodesicCurveOn.contMDiffOn_infty
  have hfγ_from : IsGeodesicCurveOnFrom J (f ∘ maximalGeodesic I X p u) Set.univ
      (f p) (mfderiv I J f p u) := by
    refine ⟨hloc.isGeodesicCurveOn_comp hγX.isGeodesicCurveOn, mem_univ 0, ?_⟩
    have htm := tangentMap_curveVelocityLiftWithin (I := I) (J := J) (u := Set.univ)
      (hloc.mdifferentiableAt (maximalGeodesic I X p u 0))
      (hγX_sm.mdifferentiableAt (by simp)).mdifferentiableWithinAt
      uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, hγX.initial_eq] at htm
    exact htm.symm
  exact (hfγ_from.eqOn_maximalGeodesic_of_subset isPreconnected_univ
    (geodesicInterval_eq_univ_of_completeSpace (f p) (mfderiv I J f p u) ▸ Subset.rfl)
    (mem_univ t)).symm

/-- Global intertwining of `riemannianExp` along a smooth local Riemannian isometry between complete
manifolds. -/
theorem riemannianExp_mfderiv_of_completeSpace {f : X → M}
    (hloc : IsLocalRiemannianIsometry I J f) (p : X) (u : TangentSpace I p) :
    f (riemannianExp I X p u) = riemannianExp J M (f p) (mfderiv I J f p u) := by
  simpa only [riemannianExp_def] using comp_maximalGeodesic hloc p u 1

/-- `unitTangentMap` intertwines unit-speed maximal geodesics globally on `ℝ`. -/
theorem unitTangentMap_maximalGeodesic {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    (v : UnitTangentBundle I X) (t : ℝ) : f (maximalGeodesic I X v.1.proj v.1.2 t) =
      maximalGeodesic J M (unitTangentMap hloc v).1.proj (unitTangentMap hloc v).1.2 t :=
  comp_maximalGeodesic hloc v.1.proj v.1.2 t

/-- `unitTangentMap` commutes with `unitGeodesicFlow` globally on `ℝ`. -/
theorem unitTangentMap_unitGeodesicFlow {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    (t : ℝ) (v : UnitTangentBundle I X) : unitTangentMap hloc (unitGeodesicFlow I X t v) =
      unitGeodesicFlow J M t (unitTangentMap hloc v) := by
  apply Subtype.ext; have htX : t ∈ geodesicInterval I X v.1.proj v.1.2 :=
    geodesicInterval_eq_univ_of_completeSpace (I := I) (M := X) v.1.proj v.1.2 ▸ mem_univ t
  have htM : t ∈ geodesicInterval J M (unitTangentMap hloc v).1.proj
      (unitTangentMap hloc v).1.2 :=
    geodesicInterval_eq_univ_of_completeSpace (I := J) (M := M) _ _ ▸ mem_univ t
  have hγX : IsGeodesicCurveOnFrom I (maximalGeodesic I X v.1.proj v.1.2) Set.univ
      v.1.proj v.1.2 :=
    geodesicInterval_eq_univ_of_completeSpace (I := I) (M := X) v.1.proj v.1.2 ▸
      isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := X) v.1.proj v.1.2
  have hγX_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (maximalGeodesic I X v.1.proj v.1.2) :=
    contMDiffOn_univ.mp hγX.isGeodesicCurveOn.contMDiffOn_infty
  have hcomp_eq : f ∘ maximalGeodesic I X v.1.proj v.1.2 =
      maximalGeodesic J M (unitTangentMap hloc v).1.proj (unitTangentMap hloc v).1.2 :=
    funext fun s ↦ unitTangentMap_maximalGeodesic hloc v s
  have htm := tangentMap_curveVelocityLiftWithin (I := I) (J := J) (u := Set.univ) (t := t)
    (hloc.mdifferentiableAt (maximalGeodesic I X v.1.proj v.1.2 t))
    (hγX_sm.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
  rw [hcomp_eq, curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
    curveVelocityWithin_univ, curveVelocityWithin_univ] at htm
  rw [unitTangentMap_val, unitGeodesicFlow_val, unitGeodesicFlow_val,
    completeGeodesicFlow_eq_mk_curveVelocity htX, completeGeodesicFlow_eq_mk_curveVelocity htM]
  exact htm

/-- **Unique maximal-geodesic lift.** For every `q : M`, `ξ : TangentSpace J q`, and `x₀ : X` with
`f x₀ = q`, there exists a unique `u₀ : TangentSpace I x₀` whose maximal geodesic lifts
`maximalGeodesic J M q ξ`. -/
theorem existsUnique_geodesicLift_at {f : X → M} (hloc : IsLocalRiemannianIsometry I J f)
    {q : M} (ξ : TangentSpace J q) {x₀ : X} (hx₀ : f x₀ = q) : ∃! u₀ : TangentSpace I x₀, ∀ t : ℝ,
      f (maximalGeodesic I X x₀ u₀ t) = maximalGeodesic J M q ξ t := by
  have hgen : ∀ (q : M) (hq : f x₀ = q) (ξ : TangentSpace J q),
      ∃! u₀ : TangentSpace I x₀, ∀ t : ℝ,
        f (maximalGeodesic I X x₀ u₀ t) = maximalGeodesic J M q ξ t := by
    rintro q rfl ξ; obtain ⟨L, hL⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv x₀
    let u₀ : TangentSpace I x₀ := L.symm ξ
    have hu₀ (t : ℝ) : f (maximalGeodesic I X x₀ u₀ t) = maximalGeodesic J M (f x₀) ξ t := by
      rw [comp_maximalGeodesic hloc x₀ u₀ t, ← hL u₀, LinearIsometryEquiv.apply_symm_apply]
    refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
    have hcurve : maximalGeodesic J M (f x₀) (mfderiv I J f x₀ u) =
        maximalGeodesic J M (f x₀) (mfderiv I J f x₀ u₀) := funext fun t ↦ by
      rw [← comp_maximalGeodesic hloc x₀ u t, ← comp_maximalGeodesic hloc x₀ u₀ t, hu t, hu₀ t]
    have hflow0 : completeGeodesicFlow J M 0 (TotalSpace.mk' F (f x₀) (mfderiv I J f x₀ u)) =
        completeGeodesicFlow J M 0 (TotalSpace.mk' F (f x₀) (mfderiv I J f x₀ u₀)) := by
      rw [completeGeodesicFlow_eq_mk_curveVelocity
        (geodesicInterval_eq_univ_of_completeSpace (I := J) (M := M) _ _ ▸ mem_univ 0),
        completeGeodesicFlow_eq_mk_curveVelocity
        (geodesicInterval_eq_univ_of_completeSpace (I := J) (M := M) _ _ ▸ mem_univ 0)]
      dsimp only; rw [hcurve]
    rw [completeGeodesicFlow_zero, completeGeodesicFlow_zero] at hflow0
    exact hloc.mfderiv_injective x₀ (TotalSpace.mk_inj.mp hflow0)
  exact hgen q hx₀ ξ

end GeodesicAndFlowEquivariance

section DeckUnitTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem deckUnitTangent_inv {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (α β : deck pr) (hαβ : ∀ x : X, α • (β • x) = x) (v : UnitTangentBundle I X) :
    unitTangentMap (deckRiemannianIsometry hloc α).isLocalRiemannianIsometry
      (unitTangentMap (deckRiemannianIsometry hloc β).isLocalRiemannianIsometry v) = v := by
  apply Subtype.ext
  have hc := (congrArg (· v.1) (tangentMap_comp (I := I) (I' := I) (I'' := I)
    (deckRiemannianIsometry hloc α).mdifferentiable
    (deckRiemannianIsometry hloc β).mdifferentiable)).symm
  dsimp only [Function.comp_apply] at hc
  have hid : ((deckRiemannianIsometry hloc α : X → X) ∘
      (deckRiemannianIsometry hloc β : X → X)) = id :=
    funext fun x ↦ by
      rw [Function.comp_apply, deckRiemannianIsometry_apply, deckRiemannianIsometry_apply, hαβ x]
      rfl
  rw [unitTangentMap_val, unitTangentMap_val, hc, hid, tangentMap_id]; rfl

/-- Homeomorphism of `UnitTangentBundle I X` attached to a deck transformation `γ : deck pr`. -/
def deckUnitTangentMap {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) :
    UnitTangentBundle I X ≃ₜ UnitTangentBundle I X where
  toFun := unitTangentMap (deckRiemannianIsometry hloc γ).isLocalRiemannianIsometry
  invFun := unitTangentMap (deckRiemannianIsometry hloc γ⁻¹).isLocalRiemannianIsometry
  left_inv := deckUnitTangent_inv hloc γ⁻¹ γ (inv_smul_smul γ)
  right_inv := deckUnitTangent_inv hloc γ γ⁻¹ (smul_inv_smul γ)
  continuous_toFun := continuous_unitTangentMap _
  continuous_invFun := continuous_unitTangentMap _

@[simp, grind =]
theorem deckUnitTangentMap_proj {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) (v : UnitTangentBundle I X) :
    (deckUnitTangentMap hloc γ v).1.proj = γ • v.1.proj := by
  simp [deckUnitTangentMap]

@[simp, grind =]
theorem deckUnitTangentMap_snd {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) (v : UnitTangentBundle I X) : (deckUnitTangentMap hloc γ v).1.2 =
      mfderiv I I (deckRiemannianIsometry hloc γ) v.1.proj v.1.2 := by rfl

/-- `unitTangentMap` is invariant under `deckUnitTangentMap`. -/
@[simp]
theorem unitTangentMap_deckUnitTangentMap {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (γ : deck pr) (v : UnitTangentBundle I X) :
    unitTangentMap hloc (deckUnitTangentMap hloc γ v) = unitTangentMap hloc v := by
  apply Subtype.ext
  have hc := (congrArg (· v.1) (tangentMap_comp (I := I) (I' := I) (I'' := I)
    (hloc.contMDiff.mdifferentiable (by simp))
    (deckRiemannianIsometry hloc γ).mdifferentiable)).symm
  dsimp only [Function.comp_apply] at hc
  have hcomp : pr ∘ (deckRiemannianIsometry hloc γ : X → X) = pr := by
    rw [coe_deckRiemannianIsometry]; exact deck.comp_eq γ
  change tangentMap I I pr (tangentMap I I (deckRiemannianIsometry hloc γ) v.1) =
    tangentMap I I pr v.1; rw [hc, hcomp]

/-- `deckUnitTangentMap` commutes with `flipUnitTangent`. -/
@[simp]
theorem deckUnitTangentMap_flipUnitTangent {pr : X → M}
    (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) (v : UnitTangentBundle I X) :
    deckUnitTangentMap hloc γ (flipUnitTangent I X v) =
      flipUnitTangent I X (deckUnitTangentMap hloc γ v) :=
  unitTangentMap_flipUnitTangent (deckRiemannianIsometry hloc γ).isLocalRiemannianIsometry v

/-- **Fiber transitivity on `UnitTangentBundle I X`.** Two unit tangent vectors on a simply
connected cover have equal pushforwards iff a deck transformation maps one to the other. -/
theorem unitTangentMap_eq_iff_exists_deckUnitTangentMap [SimplyConnectedSpace X]
    {pr : X → M} (hcov : IsCoveringMap pr) (hloc : IsLocalRiemannianIsometry I I pr)
    {v₁ v₂ : UnitTangentBundle I X} : unitTangentMap hloc v₁ = unitTangentMap hloc v₂ ↔
      ∃ γ : deck pr, deckUnitTangentMap hloc γ v₁ = v₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨γ, hγ⟩ ↦ hγ ▸ (unitTangentMap_deckUnitTangentMap hloc γ v₁).symm⟩
  obtain ⟨γ, hγ⟩ := (proj_eq_iff_exists_deck_smul I hcov).mp
    (congrArg (fun w : UnitTangentBundle I M ↦ w.1.proj) heq)
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_unitTangentLift_at hloc (unitTangentMap hloc v₂) (x₀ := v₂.1.proj) rfl
  exact ⟨γ, (huniq (deckUnitTangentMap hloc γ v₁)
    ⟨(deckUnitTangentMap_proj hloc γ v₁).trans hγ,
      (unitTangentMap_deckUnitTangentMap hloc γ v₁).trans heq⟩).trans
    (huniq v₂ ⟨rfl, rfl⟩).symm⟩

end DeckUnitTangent

/-- `deckUnitTangentMap` commutes with `unitGeodesicFlow` on any complete manifold cover. -/
theorem deckUnitTangentMap_unitGeodesicFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
    [IsRiemannianManifold I X] [CompleteSpace X]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) (t : ℝ)
    (v : UnitTangentBundle I X) : deckUnitTangentMap hloc γ (unitGeodesicFlow I X t v) =
      unitGeodesicFlow I X t (deckUnitTangentMap hloc γ v) :=
  unitTangentMap_unitGeodesicFlow (deckRiemannianIsometry hloc γ).isLocalRiemannianIsometry t v

section DynamicalMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

section DynDefs

variable (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Unit-tangent dynamical distance** `d₁(v, w) := sup_{t ∈ [-1, 1]} dist (c_v t) (c_w t)`. -/
def unitTangentDynDist (v w : UnitTangentBundle I M) : ℝ :=
  sSup ((fun t : ℝ ↦ dist (maximalGeodesic I M v.1.proj v.1.2 t)
    (maximalGeodesic I M w.1.proj w.1.2 t)) '' Icc (-1) 1)

/-- Definitional formula for `unitTangentDynDist`. -/
theorem unitTangentDynDist_def (v w : UnitTangentBundle I M) :
    unitTangentDynDist I M v w = sSup ((fun t : ℝ ↦ dist (maximalGeodesic I M v.1.proj v.1.2 t)
        (maximalGeodesic I M w.1.proj w.1.2 t)) '' Icc (-1) 1) := by rfl

end DynDefs

section CompleteDynamicalMetric

variable {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem continuous_maximalGeodesic_of_complete (p : M) (u : TangentSpace I p) :
    Continuous (maximalGeodesic I M p u) := by
  have hγ : IsGeodesicCurveOnFrom I (maximalGeodesic I M p u) Set.univ p u :=
    geodesicInterval_eq_univ_of_completeSpace (I := I) p u ▸
      isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p u
  exact (contMDiffOn_univ.mp hγ.isGeodesicCurveOn.contMDiffOn_infty).continuous

private theorem bddAbove_dynDistImage (v w : UnitTangentBundle I M) :
    BddAbove ((fun t : ℝ ↦ dist (maximalGeodesic I M v.1.proj v.1.2 t)
      (maximalGeodesic I M w.1.proj w.1.2 t)) '' Icc (-1) 1) :=
  (isCompact_Icc.image ((continuous_maximalGeodesic_of_complete v.1.proj v.1.2).dist
    (continuous_maximalGeodesic_of_complete w.1.proj w.1.2))).bddAbove

/-- Pointwise geodesic separation for `t ∈ Icc (-1) 1` is bounded by `unitTangentDynDist`. -/
theorem dist_maximalGeodesic_le_unitTangentDynDist (v w : UnitTangentBundle I M)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    dist (maximalGeodesic I M v.1.proj v.1.2 t) (maximalGeodesic I M w.1.proj w.1.2 t) ≤
      unitTangentDynDist I M v w := le_csSup (bddAbove_dynDistImage v w) ⟨t, ht, rfl⟩

/-- Upper-bound characterization of `unitTangentDynDist`. -/
theorem unitTangentDynDist_le_iff (v w : UnitTangentBundle I M) {C : ℝ} :
    unitTangentDynDist I M v w ≤ C ↔ ∀ t ∈ Icc (-1 : ℝ) 1,
        dist (maximalGeodesic I M v.1.proj v.1.2 t) (maximalGeodesic I M w.1.proj w.1.2 t) ≤ C := by
  have hne : ((fun t : ℝ ↦ dist (maximalGeodesic I M v.1.proj v.1.2 t)
      (maximalGeodesic I M w.1.proj w.1.2 t)) '' Icc (-1) 1).Nonempty :=
    ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  exact ⟨fun h t ht ↦ (dist_maximalGeodesic_le_unitTangentDynDist v w ht).trans h,
    fun h ↦ csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)⟩

/-- Basepoint distance is bounded by `unitTangentDynDist`. -/
theorem dist_proj_le_unitTangentDynDist (v w : UnitTangentBundle I M) :
    dist v.1.proj w.1.proj ≤ unitTangentDynDist I M v w := by
  simpa only [maximalGeodesic_zero] using
    dist_maximalGeodesic_le_unitTangentDynDist v w (t := 0) ⟨by norm_num, by norm_num⟩

/-- Nonnegativity of `unitTangentDynDist`. -/
theorem unitTangentDynDist_nonneg (v w : UnitTangentBundle I M) :
    0 ≤ unitTangentDynDist I M v w := dist_nonneg.trans (dist_proj_le_unitTangentDynDist v w)

@[simp]
theorem unitTangentDynDist_self (v : UnitTangentBundle I M) : unitTangentDynDist I M v v = 0 :=
  le_antisymm ((unitTangentDynDist_le_iff v v).mpr fun _ _ ↦ by simp)
    (unitTangentDynDist_nonneg v v)

/-- `unitTangentDynDist I M v w = 0` holds if and only if `v = w`. -/
@[simp]
theorem unitTangentDynDist_eq_zero_iff {v w : UnitTangentBundle I M} :
    unitTangentDynDist I M v w = 0 ↔ v = w := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact unitTangentDynDist_self v⟩
  have hle := (unitTangentDynDist_le_iff v w).mp h0.le
  have heq_nhds : maximalGeodesic I M v.1.proj v.1.2 =ᶠ[𝓝[Set.univ] (0 : ℝ)]
      maximalGeodesic I M w.1.proj w.1.2 := by
    rw [nhdsWithin_univ]
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with t ht using dist_le_zero.mp (hle t ht)
  have hlift := heq_nhds.curveVelocityLiftWithin_eq (I := I)
    (dist_le_zero.mp (hle 0 ⟨by norm_num, by norm_num⟩))
  rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
    curveVelocityWithin_univ, curveVelocityWithin_univ] at hlift
  have hflow : completeGeodesicFlow I M 0 v.1 = completeGeodesicFlow I M 0 w.1 := by
    rw [completeGeodesicFlow_eq_mk_curveVelocity
      (geodesicInterval_eq_univ_of_completeSpace (I := I) (M := M) _ _ ▸ mem_univ 0),
      completeGeodesicFlow_eq_mk_curveVelocity
      (geodesicInterval_eq_univ_of_completeSpace (I := I) (M := M) _ _ ▸ mem_univ 0)]
    exact hlift
  rw [completeGeodesicFlow_zero, completeGeodesicFlow_zero] at hflow; exact Subtype.ext hflow

/-- Symmetry of `unitTangentDynDist`. -/
theorem unitTangentDynDist_comm (v w : UnitTangentBundle I M) :
    unitTangentDynDist I M v w = unitTangentDynDist I M w v :=
  le_antisymm ((unitTangentDynDist_le_iff v w).mpr fun t ht ↦ by
    rw [dist_comm]; exact dist_maximalGeodesic_le_unitTangentDynDist w v ht)
    ((unitTangentDynDist_le_iff w v).mpr fun t ht ↦ by
      rw [dist_comm]; exact dist_maximalGeodesic_le_unitTangentDynDist v w ht)

/-- Triangle inequality for `unitTangentDynDist`. -/
theorem unitTangentDynDist_triangle (u v w : UnitTangentBundle I M) :
    unitTangentDynDist I M u w ≤ unitTangentDynDist I M u v + unitTangentDynDist I M v w :=
  (unitTangentDynDist_le_iff u w).mpr fun t ht ↦
    (dist_triangle _ (maximalGeodesic I M v.1.proj v.1.2 t) _).trans
      (add_le_add (dist_maximalGeodesic_le_unitTangentDynDist u v ht)
        (dist_maximalGeodesic_le_unitTangentDynDist v w ht))

/-- Invariance of `unitTangentDynDist` under `flipUnitTangent`. -/
@[simp]
theorem unitTangentDynDist_flipUnitTangent (v w : UnitTangentBundle I M) :
    unitTangentDynDist I M (flipUnitTangent I M v) (flipUnitTangent I M w) =
      unitTangentDynDist I M v w := by
  have hle (a b : UnitTangentBundle I M) :
      unitTangentDynDist I M (flipUnitTangent I M a) (flipUnitTangent I M b) ≤
        unitTangentDynDist I M a b := (unitTangentDynDist_le_iff _ _).mpr fun t ht ↦ by
    rw [flipUnitTangent_val, flipUnitTangent_val]
    change dist (maximalGeodesic I M a.1.proj (-a.1.2) t)
      (maximalGeodesic I M b.1.proj (-b.1.2) t) ≤ unitTangentDynDist I M a b
    rw [maximalGeodesic_neg, maximalGeodesic_neg]
    exact dist_maximalGeodesic_le_unitTangentDynDist a b ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact le_antisymm (hle v w)
    (by simpa [flipUnitTangent_flipUnitTangent] using
      hle (flipUnitTangent I M v) (flipUnitTangent I M w))

/-- Joint continuity of `unitTangentDynDist` on `SM × SM`. -/
theorem continuous_unitTangentDynDist :
    Continuous fun p : UnitTangentBundle I M × UnitTangentBundle I M ↦
      unitTangentDynDist I M p.1 p.2 := by
  have hflow : Continuous (Function.uncurry (completeGeodesicFlow I M)) :=
    continuous_completeGeodesicFlow fun q ↦
      (completeSpace_iff_isGeodesicallyCompleteAt (I := I) q).mp inferInstance
  let Φ : (UnitTangentBundle I M × UnitTangentBundle I M) × Icc (-1 : ℝ) 1 → ℝ := fun q ↦
    dist (maximalGeodesic I M q.1.1.1.proj q.1.1.1.2 q.2.1)
      (maximalGeodesic I M q.1.2.1.proj q.1.2.1.2 q.2.1)
  have hΦ : Continuous Φ := by
    have h₁ : Continuous fun q : (UnitTangentBundle I M × UnitTangentBundle I M) × Icc (-1 : ℝ) 1 ↦
        (completeGeodesicFlow I M q.2.1 q.1.1.1).proj :=
      (FiberBundle.continuous_proj E _).comp (hflow.comp ((continuous_subtype_val.comp
        continuous_snd).prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))
    have h₂ : Continuous fun q : (UnitTangentBundle I M × UnitTangentBundle I M) × Icc (-1 : ℝ) 1 ↦
        (completeGeodesicFlow I M q.2.1 q.1.2.1).proj :=
      (FiberBundle.continuous_proj E _).comp (hflow.comp ((continuous_subtype_val.comp
        continuous_snd).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
    exact (h₁.dist h₂).congr fun q ↦ by simp [Φ, completeGeodesicFlow_proj]
  rw [continuous_iff_continuousAt]; rintro ⟨v₀, w₀⟩; rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let S : Set ((UnitTangentBundle I M × UnitTangentBundle I M) × Icc (-1 : ℝ) 1) :=
    {q | |Φ q - Φ ((v₀, w₀), q.2)| < ε / 2}
  have hS : IsOpen S :=
    isOpen_lt ((hΦ.sub (hΦ.comp (continuous_const.prodMk continuous_snd))).abs) continuous_const
  have hsub : ({(v₀, w₀)} : Set (UnitTangentBundle I M × UnitTangentBundle I M)) ×ˢ
      (Set.univ : Set (Icc (-1 : ℝ) 1)) ⊆ S := by
    rintro ⟨p, t⟩ ⟨hp, _⟩; rw [mem_singleton_iff] at hp; subst hp; simp [S, half_pos hε]
  let _ : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨U, V, hU_open, _, hv₀w₀, hV_univ, hUS⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hS hsub
  filter_upwards [hU_open.mem_nhds (hv₀w₀ rfl)] with p hp
  have hp_t (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      dist (maximalGeodesic I M p.1.1.proj p.1.1.2 t) (maximalGeodesic I M p.2.1.proj p.2.1.2 t) ≤
        unitTangentDynDist I M v₀ w₀ + ε / 2 := by
    have h1 : |Φ (p, ⟨t, ht⟩) - Φ ((v₀, w₀), ⟨t, ht⟩)| < ε / 2 :=
      hUS ⟨hp, hV_univ (mem_univ _)⟩
    linarith [(abs_lt.mp h1).2, dist_maximalGeodesic_le_unitTangentDynDist v₀ w₀ ht]
  have hv₀_t (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      dist (maximalGeodesic I M v₀.1.proj v₀.1.2 t) (maximalGeodesic I M w₀.1.proj w₀.1.2 t) ≤
        unitTangentDynDist I M p.1 p.2 + ε / 2 := by
    have h1 : |Φ (p, ⟨t, ht⟩) - Φ ((v₀, w₀), ⟨t, ht⟩)| < ε / 2 :=
      hUS ⟨hp, hV_univ (mem_univ _)⟩
    linarith [(abs_lt.mp h1).1, dist_maximalGeodesic_le_unitTangentDynDist p.1 p.2 ht]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(unitTangentDynDist_le_iff v₀ w₀).mpr hv₀_t],
    by linarith [(unitTangentDynDist_le_iff p.1 p.2).mpr hp_t]⟩

/-- **Topology-generating property of `unitTangentDynDist`**: convergence in `UnitTangentBundle I M`
is equivalent to convergence to `0` in `unitTangentDynDist`. -/
theorem tendsto_unitTangentBundle_iff_unitTangentDynDist {ι : Type*} {l : Filter ι}
    {u : ι → UnitTangentBundle I M} {v : UnitTangentBundle I M} :
    Tendsto u l (𝓝 v) ↔ Tendsto (fun i ↦ unitTangentDynDist I M (u i) v) l (𝓝 0) := by
  refine ⟨fun hu ↦ ?_, fun hd ↦ ?_⟩
  · simpa only [Function.comp_def, unitTangentDynDist_self] using
      (continuous_unitTangentDynDist.tendsto (v, v)).comp (hu.prodMk_nhds tendsto_const_nhds)
  · set p := v.1.proj
    have hloc := isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection (I := I) (M := M) p
    have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    obtain ⟨r₀, hr₀, hball⟩ := hloc.localInverse.open_target.exists_pos_forall_norm_le_subset_bundle
      hloc.localInverse_mem_target
    obtain ⟨A, hAball, hAopen, hpA⟩ := _root_.eventually_nhds_iff.mp hball
    set δ : ℝ := min (r₀ / 2) 1; have hδ_pos : 0 < δ := lt_min (half_pos hr₀) zero_lt_one
    have hδ_le_r₀ : δ ≤ r₀ := by linarith [min_le_left (r₀ / 2) 1]
    have hproj_tendsto : Tendsto (fun i ↦ (u i).1.proj) l (𝓝 p) := by
      rw [Metric.tendsto_nhds] at hd ⊢; intro ε hε; filter_upwards [hd ε hε] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitTangentDynDist_nonneg (u i) v)] at hi
      exact (dist_proj_le_unitTangentDynDist (u i) v).trans_lt hi
    have hexp_tendsto : Tendsto (fun i ↦ riemannianExp I M (u i).1.proj (δ • (u i).1.2)) l
        (𝓝 (riemannianExp I M p (δ • v.1.2))) := by
      rw [Metric.tendsto_nhds] at hd ⊢; intro ε hε; filter_upwards [hd ε hε] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitTangentDynDist_nonneg (u i) v)] at hi
      rw [riemannianExp_smul, riemannianExp_smul]
      exact (dist_maximalGeodesic_le_unitTangentDynDist (u i) v
        ⟨by linarith, min_le_right _ _⟩).trans_lt hi
    have hzv_mem : (⟨p, δ • v.1.2⟩ : TangentBundle I M) ∈ hloc.localInverse.target := by
      refine hAball p hpA (δ • v.1.2) ?_
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, (mem_unitTangentSet_iff I M).mp v.2, mul_one]
      exact hδ_le_r₀
    have hzi_ev : ∀ᶠ i in l,
        (⟨(u i).1.proj, δ • (u i).1.2⟩ : TangentBundle I M) ∈ hloc.localInverse.target := by
      filter_upwards [hproj_tendsto (hAopen.mem_nhds hpA)] with i hi
      refine hAball (u i).1.proj hi (δ • (u i).1.2) ?_
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le,
        (mem_unitTangentSet_iff I M).mp (u i).2, mul_one]; exact hδ_le_r₀
    let y := hloc.localInverse.toOpenPartialHomeomorph.symm ⟨p, δ • v.1.2⟩
    have hy_src : y ∈ hloc.localInverse.source :=
      hloc.localInverse.toOpenPartialHomeomorph.map_target hzv_mem
    have hy_eq : y = (p, riemannianExp I M p (δ • v.1.2)) := by
      have h1 := hloc.localInverse_right_inv hy_src
      have happ : hloc.localInverse.toPartialEquiv y = ⟨p, δ • v.1.2⟩ :=
        hloc.localInverse.toOpenPartialHomeomorph.right_inv hzv_mem
      rw [happ] at h1; exact h1.symm
    have hlinv_cont : ContinuousAt hloc.localInverse (p, riemannianExp I M p (δ • v.1.2)) :=
      hy_eq ▸ hloc.localInverse.toOpenPartialHomeomorph.continuousAt hy_src
    have hz_tendsto : Tendsto (fun i ↦ (⟨(u i).1.proj, δ • (u i).1.2⟩ : TangentBundle I M)) l
        (𝓝 ⟨p, δ • v.1.2⟩) := by
      rw [← hloc.localInverse_left_inv hzv_mem]
      exact (hlinv_cont.tendsto.comp (hproj_tendsto.prodMk_nhds hexp_tendsto)).congr'
        (by filter_upwards [hzi_ev] with i hi using hloc.localInverse_left_inv hi)
    have hsmul : ContMDiff I.tangent I.tangent ∞
        (fun z : TangentBundle I M ↦ TotalSpace.mk' E z.proj (δ⁻¹ • z.2)) :=
      ((contMDiff_const (I := I.tangent) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (c := δ⁻¹)).smul_totalSpace
        (contMDiff_id (I := I.tangent) (M := TangentBundle I M))).congr fun _ ↦
          TotalSpace.ext rfl (by simp)
    have hmap := (hsmul.continuous.tendsto ⟨p, δ • v.1.2⟩).comp hz_tendsto
    have hv_eq : TotalSpace.mk' E p (δ⁻¹ • (δ • v.1.2)) = v.1 := by rw [inv_smul_smul₀ hδ_pos.ne']
    rw [hv_eq] at hmap; refine tendsto_subtype_rng.mpr (hmap.congr fun i ↦ ?_)
    change TotalSpace.mk' E (u i).1.proj (δ⁻¹ • (δ • (u i).1.2)) = (u i).1
    rw [inv_smul_smul₀ hδ_pos.ne']

end CompleteDynamicalMetric

section CoveringDynamicalMetric

variable {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [MetricSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  [IsRiemannianManifold I M] [CompleteSpace M]

omit [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
/-- `unitTangentDynDist` on `UnitTangentBundle I X` is invariant under `deckUnitTangentMap`. -/
@[simp]
theorem unitTangentDynDist_deckUnitTangentMap
    {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr)
    (v w : UnitTangentBundle I X) :
    unitTangentDynDist I X (deckUnitTangentMap hloc γ v) (deckUnitTangentMap hloc γ w) =
      unitTangentDynDist I X v w := by
  have hle (α : deck pr) (a b : UnitTangentBundle I X) :
      unitTangentDynDist I X (deckUnitTangentMap hloc α a) (deckUnitTangentMap hloc α b) ≤
        unitTangentDynDist I X a b := (unitTangentDynDist_le_iff _ _).mpr fun t ht ↦ by
    change dist (maximalGeodesic I X (unitTangentMap
      (deckRiemannianIsometry hloc α).isLocalRiemannianIsometry a).1.proj
      (unitTangentMap (deckRiemannianIsometry hloc α).isLocalRiemannianIsometry a).1.2 t)
      (maximalGeodesic I X (unitTangentMap
      (deckRiemannianIsometry hloc α).isLocalRiemannianIsometry b).1.proj
      (unitTangentMap (deckRiemannianIsometry hloc α).isLocalRiemannianIsometry b).1.2 t) ≤ _
    rw [← unitTangentMap_maximalGeodesic, ← unitTangentMap_maximalGeodesic,
      deckRiemannianIsometry_apply, deckRiemannianIsometry_apply, dist_deck_smul hloc α]
    exact dist_maximalGeodesic_le_unitTangentDynDist a b ht
  have hinv (u : UnitTangentBundle I X) :
      deckUnitTangentMap hloc γ⁻¹ (deckUnitTangentMap hloc γ u) = u :=
    (deckUnitTangentMap hloc γ).left_inv u
  refine le_antisymm (hle γ v w) ?_
  simpa only [hinv] using hle γ⁻¹ (deckUnitTangentMap hloc γ v) (deckUnitTangentMap hloc γ w)

/-- `unitTangentMap` is `1`-Lipschitz for `unitTangentDynDist`. -/
theorem unitTangentDynDist_unitTangentMap_le
    {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr) (v w : UnitTangentBundle I X) :
    unitTangentDynDist I M (unitTangentMap hloc v) (unitTangentMap hloc w) ≤
      unitTangentDynDist I X v w :=
  (unitTangentDynDist_le_iff _ _).mpr fun t ht ↦ by
    rw [← unitTangentMap_maximalGeodesic hloc v t, ← unitTangentMap_maximalGeodesic hloc w t]
    exact (dist_proj_le hloc _ _).trans (dist_maximalGeodesic_le_unitTangentDynDist v w ht)

/-- **Unique nearby unit-tangent lift**: whenever `unitTangentDynDist I M w₁ w₂ < injectivityRadius`
and `v₁` lifts `w₁`, there is a unique lift `v₂` of `w₂` with equal dynamical distance from `v₁`. -/
theorem existsUnique_unitTangentLift_dynDist_eq [SimplyConnectedSpace X] [CompactSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) {pr : X → M} (hloc : IsLocalRiemannianIsometry I I pr)
    (hKX : HasNonposSectionalCurvature I X)
    {w₁ w₂ : UnitTangentBundle I M} (hw : unitTangentDynDist I M w₁ w₂ < injectivityRadius I M)
    {v₁ : UnitTangentBundle I X} (hv₁ : unitTangentMap hloc v₁ = w₁) :
    ∃! v₂ : UnitTangentBundle I X, unitTangentMap hloc v₂ = w₂ ∧
      unitTangentDynDist I X v₁ v₂ = unitTangentDynDist I M w₁ w₂ := by
  set R := injectivityRadius I M; set r := unitTangentDynDist I M w₁ w₂
  have hbase : dist (pr v₁.1.proj) w₂.1.proj < R := by
    have hp : pr v₁.1.proj = w₁.1.proj := congrArg (fun z : UnitTangentBundle I M ↦ z.1.proj) hv₁
    rw [hp]; exact (dist_proj_le_unitTangentDynDist w₁ w₂).trans_lt hw
  have hy₀_mem : w₂.1.proj ∈ pr '' Metric.ball v₁.1.proj R := by
    rw [image_proj_ball_eq hloc hKX ((dist_nonneg).trans_lt hbase)
      (isNormalDomain_ball_injectivityRadius hdim (pr v₁.1.proj))]
    exact Metric.mem_ball.mpr (by simpa [dist_comm] using hbase)
  obtain ⟨y₀, hy₀_ball, hy₀_proj⟩ := hy₀_mem
  obtain ⟨v₂, ⟨hv₂_proj, hv₂_map⟩, hv₂_uniq_at⟩ := existsUnique_unitTangentLift_at hloc w₂ hy₀_proj
  let c₁ := maximalGeodesic I X v₁.1.proj v₁.1.2; let c₂ := maximalGeodesic I X v₂.1.proj v₂.1.2
  have hc₁_proj (t : ℝ) : pr (c₁ t) = maximalGeodesic I M w₁.1.proj w₁.1.2 t := by
    rw [unitTangentMap_maximalGeodesic hloc v₁ t, hv₁]
  have hc₂_proj (t : ℝ) : pr (c₂ t) = maximalGeodesic I M w₂.1.proj w₂.1.2 t := by
    rw [unitTangentMap_maximalGeodesic hloc v₂ t, hv₂_map]
  have hcont : Continuous fun t : Icc (-1 : ℝ) 1 ↦ dist (c₁ t.1) (c₂ t.1) :=
    ((continuous_maximalGeodesic_of_complete v₁.1.proj v₁.1.2).comp continuous_subtype_val).dist
      ((continuous_maximalGeodesic_of_complete v₂.1.proj v₂.1.2).comp continuous_subtype_val)
  let A : Set (Icc (-1 : ℝ) 1) := {s | dist (c₁ s.1) (c₂ s.1) ≤ r}
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (lt_of_le_of_lt hs hw)] with t ht
    change dist (c₁ t.1) (c₂ t.1) ≤ r
    rw [← dist_proj_eq_of_dist_lt hloc hKX ((dist_nonneg).trans_lt ht)
      (isNormalDomain_ball_injectivityRadius hdim (pr (c₁ t.1))) ht, hc₁_proj t.1, hc₂_proj t.1]
    exact dist_maximalGeodesic_le_unitTangentDynDist w₁ w₂ t.2
  let _ : ConnectedSpace (Icc (-1 : ℝ) 1) :=
    Subtype.connectedSpace ((convex_Icc (-1 : ℝ) 1).isConnected ⟨0, ⟨by norm_num, by norm_num⟩⟩)
  have h0_mem : (⟨0, ⟨by norm_num, by norm_num⟩⟩ : Icc (-1 : ℝ) 1) ∈ A := by
    change dist (c₁ 0) (c₂ 0) ≤ r
    have h0R : dist (c₁ 0) (c₂ 0) < R := by
      simpa [c₁, c₂, hv₂_proj, Metric.mem_ball, dist_comm] using hy₀_ball
    rw [← dist_proj_eq_of_dist_lt hloc hKX ((dist_nonneg).trans_lt h0R)
      (isNormalDomain_ball_injectivityRadius hdim (pr (c₁ 0))) h0R, hc₁_proj 0, hc₂_proj 0]
    exact dist_maximalGeodesic_le_unitTangentDynDist w₁ w₂ ⟨by norm_num, by norm_num⟩
  have hA_univ : A = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_le hcont continuous_const, hA_open⟩ ⟨_, h0_mem⟩
  have hdyn_eq : unitTangentDynDist I X v₁ v₂ = r := le_antisymm
    ((unitTangentDynDist_le_iff _ _).mpr fun t ht ↦ (Set.ext_iff.mp hA_univ ⟨t, ht⟩).mpr trivial)
    (by have hle := unitTangentDynDist_unitTangentMap_le hloc v₁ v₂; rwa [hv₁, hv₂_map] at hle)
  refine ⟨v₂, ⟨hv₂_map, hdyn_eq⟩, fun v₂' ⟨hv₂'_map, hdyn'⟩ ↦ hv₂_uniq_at v₂' ⟨?_, hv₂'_map⟩⟩
  have hball' : v₂'.1.proj ∈ Metric.ball v₁.1.proj R := Metric.mem_ball.mpr
    (dist_comm v₂'.1.proj v₁.1.proj ▸
      (dist_proj_le_unitTangentDynDist v₁ v₂').trans_lt (hdyn'.symm ▸ hw))
  exact injOn_proj_ball hloc hKX ((dist_nonneg).trans_lt hbase)
    (isNormalDomain_ball_injectivityRadius hdim (pr v₁.1.proj)) hball' hy₀_ball
    (hy₀_proj ▸ congrArg (fun z : UnitTangentBundle I M ↦ z.1.proj) hv₂'_map)

end CoveringDynamicalMetric

end DynamicalMetric

/-! ### 2. Deck Translation Length, Attainment, and Geodesic Axes -/

section DeckTranslationLength

section BasicLength

variable {X M : Type*} [MetricSpace X] (pr : X → M)

/-- **Translation length** `|γ| := inf_{q ∈ X} dist q (γ • q)` of `γ : deck pr`. -/
def deckTranslationLength (γ : deck pr) : ℝ := ⨅ q : X, dist q (γ • q)

/-- Definitional formula for `deckTranslationLength`. -/
theorem deckTranslationLength_def (γ : deck pr) :
    deckTranslationLength pr γ = ⨅ q : X, dist q (γ • q) := by rfl

/-- Nonnegativity of `deckTranslationLength`. -/
theorem deckTranslationLength_nonneg (γ : deck pr) : 0 ≤ deckTranslationLength pr γ :=
  Real.iInf_nonneg fun _ ↦ dist_nonneg

/-- `deckTranslationLength pr γ ≤ dist q (γ • q)` for every `q : X`. -/
theorem deckTranslationLength_le_dist (γ : deck pr) (q : X) :
    deckTranslationLength pr γ ≤ dist q (γ • q) :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ q

@[simp]
theorem deckTranslationLength_one [Nonempty X] : deckTranslationLength pr 1 = 0 := by
  obtain ⟨q₀⟩ : Nonempty X := inferInstance
  exact le_antisymm ((deckTranslationLength_le_dist pr 1 q₀).trans (by simp))
    (deckTranslationLength_nonneg pr 1)

end BasicLength

section HadamardTranslationLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] [IsRiemannianManifold I M]

/-- **Sharp injectivity-radius displacement bound**: every nontrivial deck transformation `γ ≠ 1`
on a Hadamard cover of compact `M` displaces every `q : X` by at least `2 * injectivityRadius`. -/
theorem two_mul_injectivityRadius_le_dist_deck_smul [SimplyConnectedSpace X] [CompactSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) {pr : X → M} (hcov : IsCoveringMap pr)
    (hloc : IsLocalRiemannianIsometry I I pr) (hKX : HasNonposSectionalCurvature I X)
    {γ : deck pr} (hγ : γ ≠ 1) (q : X) : 2 * injectivityRadius I M ≤ dist q (γ • q) := by
  let _ : Nonempty M := ⟨pr q⟩; set R := injectivityRadius I M
  have hR : 0 < R := injectivityRadius_pos hdim; by_contra hlt; push Not at hlt
  let v := hadamardLog hKX q (γ • q); let m := maximalGeodesic I X q ((1 / 2 : ℝ) • v) 1
  have hv_norm : ‖v‖ = dist q (γ • q) := norm_hadamardLog hKX q (γ • q)
  have hmq : dist m q = dist q (γ • q) / 2 := by
    rw [show q = maximalGeodesic I X q ((1 / 2 : ℝ) • v) 0 from (maximalGeodesic_zero _ _).symm,
      dist_maximalGeodesic_eq_abs_mul_norm hKX, norm_smul, Real.norm_eq_abs, hv_norm]
    norm_num; ring
  have hmγq : dist m (γ • q) = dist q (γ • q) / 2 := by
    have h2 : γ • q = maximalGeodesic I X q ((1 / 2 : ℝ) • v) 2 := by
      rw [← riemannianExp_smul, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
        riemannianExp_hadamardLog]
    conv_lhs => rw [h2]
    rw [dist_maximalGeodesic_eq_abs_mul_norm hKX, norm_smul, Real.norm_eq_abs, hv_norm]
    norm_num; ring
  have hq_ball : q ∈ Metric.ball m R := by rw [Metric.mem_ball, dist_comm, hmq]; linarith
  have hγq_ball : γ • q ∈ Metric.ball m R := by rw [Metric.mem_ball, dist_comm, hmγq]; linarith
  exact hγ ((deck_smul_eq_self_iff hcov).mp (injOn_proj_ball hloc hKX hR
    (isNormalDomain_ball_injectivityRadius hdim (pr m)) hγq_ball hq_ball (deck.proj_smul γ q)))

/-- Every nontrivial `γ : deck pr` satisfies `2 * injectivityRadius I M ≤ deckTranslationLength`. -/
theorem two_mul_injectivityRadius_le_deckTranslationLength [SimplyConnectedSpace X] [CompactSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) {pr : X → M} (hcov : IsCoveringMap pr)
    (hloc : IsLocalRiemannianIsometry I I pr) (hKX : HasNonposSectionalCurvature I X)
    {γ : deck pr} (hγ : γ ≠ 1) : 2 * injectivityRadius I M ≤ deckTranslationLength pr γ := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  exact le_ciInf fun q ↦ two_mul_injectivityRadius_le_dist_deck_smul hdim hcov hloc hKX hγ q

/-- **Attainment of deck translation length** on any complete simply connected cover of a compact
Riemannian manifold `M`. -/
theorem exists_dist_eq_deckTranslationLength [SimplyConnectedSpace X] [CompleteSpace M]
    [CompactSpace M] {pr : X → M} (hcov : IsCoveringMap pr)
    (hloc : IsLocalRiemannianIsometry I I pr) (γ : deck pr) :
    ∃ q₀ : X, dist q₀ (γ • q₀) = deckTranslationLength pr γ := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have _ : ProperSpace X := ((TauCeti.Manifold.tfae_expDomain_eq_univ (I := I) x₀).out 3 2).mp
    (inferInstance : CompleteSpace X)
  set L := deckTranslationLength pr γ; set D := Metric.diam (Set.univ : Set M)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hfund (y : X) : ∃ α : deck pr, dist x₀ (α • y) ≤ D := by
    obtain ⟨w, hw_exp, hw_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_completeSpace (I := I) (pr x₀)) (pr y)
    obtain ⟨Liso, hLiso⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv x₀
    have hpr_z : pr (riemannianExp I X x₀ (Liso.symm w)) = pr y := by
      rw [riemannianExp_mfderiv_of_completeSpace hloc x₀ (Liso.symm w), ← hLiso (Liso.symm w),
        LinearIsometryEquiv.apply_symm_apply, hw_exp]
    obtain ⟨α, hα⟩ := (proj_eq_iff_exists_deck_smul I hcov).mp hpr_z.symm; refine ⟨α, hα ▸ ?_⟩
    exact ((dist_riemannianExp_le x₀ (Liso.symm w)).trans
      ((LinearIsometryEquiv.norm_map Liso.symm w).trans hw_norm).le).trans
      (Metric.dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ _) (mem_univ _))
  have hmin_seq (n : ℕ) : ∃ q : X, dist q (γ • q) < L + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
      (lt_add_of_pos_right L (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))); exact ⟨q, hq⟩
  choose q hq using hmin_seq; choose α hα using fun n ↦ hfund (q n)
  let γn : ℕ → deck pr := fun n ↦ α n * γ * (α n)⁻¹
  have hγn_x₀ (n : ℕ) : dist x₀ (γn n • x₀) ≤ 2 * D + L + 1 := by
    have hconj : dist (α n • q n) (γn n • (α n • q n)) = dist (q n) (γ • q n) := by
      rw [show γn n • (α n • q n) = α n • (γ • q n) by simp [γn, mul_smul], dist_deck_smul hloc]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : dist (α n • q n) (γn n • x₀) ≤ D + L + 1 := by
      have := dist_triangle (α n • q n) (γn n • (α n • q n)) (γn n • x₀)
      rw [dist_deck_smul hloc (γn n) (α n • q n) x₀, dist_comm (α n • q n) x₀] at this
      linarith [hα n, hq n]
    linarith [dist_triangle x₀ (α n • q n) (γn n • x₀), hα n]
  let F : Set X := Metric.closedBall x₀ (2 * D + L + 1) ∩ pr ⁻¹' {pr x₀}
  have _ : CompactSpace F := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall x₀ (2 * D + L + 1)).inter_right
      (isClosed_singleton.preimage hcov.continuous))
  have _ : DiscreteTopology F := discreteTopology_iff_isOpen_singleton.mpr fun ⟨y, hy_b, hy_f⟩ ↦ by
    obtain ⟨e, he_mem, he_eq⟩ := hcov.isLocalHomeomorph y
    have hy_pr : pr y = pr x₀ := hy_f
    have heq : ({⟨y, hy_b, hy_f⟩} : Set F) = Subtype.val ⁻¹' e.source :=
      Set.Subset.antisymm (Set.singleton_subset_iff.mpr he_mem) fun ⟨z, _, hz_f⟩ hzU ↦ by
        have hz_pr : pr z = pr x₀ := hz_f
        exact mem_singleton_iff.mpr (Subtype.ext (e.injOn hzU he_mem
          ((congrFun he_eq z).symm.trans (hz_pr.trans (hy_pr.symm.trans (congrFun he_eq y))))))
    rw [heq]; exact e.open_source.preimage continuous_subtype_val
  have _ : Finite F := finite_of_compact_of_discrete
  let f : ℕ → F := fun n ↦
    ⟨γn n • x₀, Metric.mem_closedBall.mpr (dist_comm (γn n • x₀) x₀ ▸ hγn_x₀ n),
      deck.proj_smul (γn n) x₀⟩
  obtain ⟨y_fib, hy_inf⟩ := Finite.exists_infinite_fiber f; obtain ⟨n₀, hn₀⟩ := hy_inf.nonempty
  let ψ : ℕ → ℕ := fun k ↦ (Nat.Subtype.orderIsoOfNat (f ⁻¹' {y_fib}) k).1
  have hψ_mono : StrictMono ψ := fun a b hab ↦
    (Nat.Subtype.orderIsoOfNat (f ⁻¹' {y_fib})).strictMono hab
  have hγ_eq (k : ℕ) : γn (ψ k) = γn n₀ := TauCeti.Deck.eq_of_smul_eq_smul hcov _ _
    (congrArg Subtype.val (((Nat.Subtype.orderIsoOfNat (f ⁻¹' {y_fib}) k).2).trans hn₀.symm))
  let r : ℕ → X := fun k ↦ ((α n₀)⁻¹ * α (ψ k)) • q (ψ k)
  have hr_ball (k : ℕ) : r k ∈ Metric.closedBall ((α n₀)⁻¹ • x₀) D := by
    rw [Metric.mem_closedBall, dist_comm,
      show r k = (α n₀)⁻¹ • (α (ψ k) • q (ψ k)) by simp [r, mul_smul], dist_deck_smul hloc]
    exact hα (ψ k)
  obtain ⟨q₀, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall ((α n₀)⁻¹ • x₀) D).tendsto_subseq hr_ball
  have hr_dist (k : ℕ) : dist (r k) (γ • r k) = dist (q (ψ k)) (γ • q (ψ k)) := by
    have h1 : α (ψ k) * γ * (α (ψ k))⁻¹ = α n₀ * γ * (α n₀)⁻¹ := hγ_eq k
    have hcomm : ((α n₀)⁻¹ * α (ψ k)) * γ = γ * ((α n₀)⁻¹ * α (ψ k)) := calc
      ((α n₀)⁻¹ * α (ψ k)) * γ = (α n₀)⁻¹ * (α (ψ k) * γ * (α (ψ k))⁻¹) * α (ψ k) := by group
      _ = (α n₀)⁻¹ * (α n₀ * γ * (α n₀)⁻¹) * α (ψ k) := by rw [h1]
      _ = γ * ((α n₀)⁻¹ * α (ψ k)) := by group
    rw [show γ • r k = ((α n₀)⁻¹ * α (ψ k)) • (γ • q (ψ k)) by
      dsimp only [r]; rw [← mul_smul, ← hcomm, mul_smul], dist_deck_smul hloc]
  have hlim_dist' : Tendsto (fun m ↦ dist (q (ψ (φ m))) (γ • q (ψ (φ m)))) atTop
      (𝓝 (dist q₀ (γ • q₀))) := by
    simpa only [Function.comp_def, hr_dist] using
      hφ_lim.dist ((continuous_const_smul γ).tendsto q₀ |>.comp hφ_lim)
  refine ⟨q₀, tendsto_nhds_unique hlim_dist' ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun m ↦ L + 1 / ((ψ (φ m) : ℝ) + 1)) ?_
    (Eventually.of_forall fun _ ↦ deckTranslationLength_le_dist pr γ _)
    (Eventually.of_forall fun m ↦ (hq (ψ (φ m))).le)
  simpa only [Function.comp_def, one_div, add_zero] using (tendsto_const_nhds (x := L)).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.comp (hψ_mono.comp hφ_mono).tendsto_atTop)))

omit [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  [IsRiemannianManifold I M] in
/-- **Geodesic axis of a deck transformation**: whenever `γ ≠ 1` attains `deckTranslationLength` at
`q₀`, `c(t) := maximalGeodesic I X q₀ (hadamardDir hKX q₀ (γ • q₀)) t` satisfies
`c (t + L) = γ • c t` for all `t : ℝ`. -/
theorem maximalGeodesic_add_deckTranslationLength [SimplyConnectedSpace X]
    {pr : X → M} (hcov : IsCoveringMap pr) (hloc : IsLocalRiemannianIsometry I I pr)
    (hKX : HasNonposSectionalCurvature I X) {γ : deck pr} (hγ : γ ≠ 1) {q₀ : X}
    (hq₀ : dist q₀ (γ • q₀) = deckTranslationLength pr γ) (t : ℝ) :
    maximalGeodesic I X q₀ (hadamardDir hKX q₀ (γ • q₀)) (t + deckTranslationLength pr γ) =
      γ • maximalGeodesic I X q₀ (hadamardDir hKX q₀ (γ • q₀)) t := by
  set L := deckTranslationLength pr γ
  have hne : q₀ ≠ γ • q₀ := fun h ↦ hγ ((deck_smul_eq_self_iff hcov).mp h.symm)
  have hL_pos : 0 < L := hq₀ ▸ dist_pos.mpr hne
  set u := hadamardDir hKX q₀ (γ • q₀); have hu : ‖u‖ = 1 := norm_hadamardDir hKX hne
  let c := maximalGeodesic I X q₀ u; have hc0 : c 0 = q₀ := maximalGeodesic_zero q₀ u
  have hcL : c L = γ • q₀ := by
    simpa only [c, u, hq₀] using maximalGeodesic_hadamardDir_dist hKX q₀ (γ • q₀)
  set m := c (L / 2); have hm_cL : dist m (c L) = L / 2 := by
    rw [isIsometricLine_maximalGeodesic_of_unit hKX hu, abs_of_nonpos (by linarith)]; ring
  have hcL_γm : dist (c L) (γ • m) = L / 2 := by
    rw [hcL, ← hc0, dist_deck_smul hloc γ (c 0) m,
      isIsometricLine_maximalGeodesic_of_unit hKX hu, abs_of_nonpos (by linarith)]; ring
  have htri : dist m (γ • m) = dist m (c L) + dist (c L) (γ • m) :=
    le_antisymm (dist_triangle m (c L) (γ • m)) (by
      rw [hm_cL, hcL_γm]; linarith [deckTranslationLength_le_dist pr γ m])
  have hm_ne : m ≠ c L := fun h ↦ by rw [h, dist_self] at hm_cL; linarith
  have hγm_ne : γ • m ≠ c L := fun h ↦ by rw [h, dist_comm, dist_self] at hcL_γm; linarith
  have hpi : hadamardAngle hKX (c L) m (γ • m) = Real.pi :=
    (hadamardAngle_eq_pi_iff hKX hm_ne hγm_ne).mpr htri
  let Φ := deckRiemannianIsometry hloc γ
  have hΦ_eq : ∀ x : X, Φ x = γ • x := deckRiemannianIsometry_apply hloc γ
  have hΦq₀ : Φ q₀ = c L := (hΦ_eq q₀).trans hcL.symm
  have hI := geodesicInterval_eq_univ_of_completeSpace (I := I) q₀ u
  have hvel_eq : ∀ (p₁ : X) (hp₁ : p₁ = c L) (hp₁' : Φ q₀ = p₁),
      (hp₁' ▸ mfderiv I I Φ q₀ u : TangentSpace I p₁) =
        curveVelocityWithin I c (geodesicInterval I X q₀ u) L := by
    rintro p₁ rfl hp₁'; set w₁ := curveVelocityWithin I c (geodesicInterval I X q₀ u) L
    set w₂ : TangentSpace I (c L) := hp₁' ▸ mfderiv I I Φ q₀ u
    have hw₁_norm : ‖w₁‖ = 1 := by
      rw [← hu]; change ‖curveVelocityWithin I (maximalGeodesic I X q₀ u)
        (geodesicInterval I X q₀ u) L‖ = ‖u‖
      rw [hI, curveVelocityWithin_univ, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
        inner_curveVelocity_maximalGeodesic_self (I := I) (M := X) (p := q₀) (v := u)
          (hI ▸ mem_univ L)]
    have hw₂_norm : ‖w₂‖ = 1 := by
      have hgen (a b : X) (hab : a = b) (ξ : TangentSpace I a) :
          ‖(hab ▸ ξ : TangentSpace I b)‖ = ‖ξ‖ := by subst hab; rfl
      rw [hgen (Φ q₀) (c L) hp₁' _, Φ.norm_mfderiv, hu]
    have hdir₁ : hadamardDir hKX (c L) m = -w₁ := by
      have hm_eq : m = maximalGeodesic I X (c L) (-w₁) (L / 2) := by
        rw [maximalGeodesic_neg, Function.comp_apply]
        have hadd := maximalGeodesic_add (I := I) (M := X) (p := q₀) (v := u)
          (hI ▸ mem_univ L) (hI ▸ mem_univ (L + -(L / 2)))
        rw [show L + -(L / 2) = L / 2 by ring] at hadd; exact hadd
      rw [hm_eq, hadamardDir_maximalGeodesic hKX (by rw [norm_neg, hw₁_norm]) (half_pos hL_pos)]
    have hdir₂ : hadamardDir hKX (c L) (γ • m) = w₂ := by
      have hgen (a b : X) (hab : a = b) (ξ : TangentSpace I a) :
          maximalGeodesic I X b (hab ▸ ξ) (L / 2) = maximalGeodesic I X a ξ (L / 2) := by
        subst hab; rfl
      rw [show γ • m = maximalGeodesic I X (c L) w₂ (L / 2) by
        rw [hgen (Φ q₀) (c L) hp₁' _, Φ.maximalGeodesic_mfderiv q₀ u (L / 2), hΦ_eq],
        hadamardDir_maximalGeodesic hKX hw₂_norm (half_pos hL_pos)]
    have hang : InnerProductGeometry.angle (-w₁) w₂ = Real.pi := by
      rw [← hdir₁, ← hdir₂, ← hadamardAngle_eq_angle_hadamardDir hKX hm_ne hγm_ne, hpi]
    obtain ⟨_, r, hr, h⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hang
    have hray : SameRay ℝ w₂ w₁ := Or.inr (Or.inr
      ⟨1, -r, zero_lt_one, neg_pos.mpr hr, by rw [one_smul, h, neg_smul, smul_neg]⟩)
    have hunit := (sameRay_iff_inv_norm_smul_eq_of_ne
      (fun h ↦ by simp [h] at hw₂_norm) (fun h ↦ by simp [h] at hw₁_norm)).mp hray
    rwa [hw₂_norm, hw₁_norm, inv_one, one_smul, one_smul] at hunit
  have hadd := maximalGeodesic_add (I := I) (M := X) (p := q₀) (v := u)
    (hI ▸ mem_univ L) (hI ▸ mem_univ (L + t))
  have hgen_geo (a b : X) (hab : a = b) (ξ : TangentSpace I a) :
      maximalGeodesic I X b (hab ▸ ξ) t = maximalGeodesic I X a ξ t := by subst hab; rfl
  rw [add_comm L t] at hadd; rw [hadd, ← hvel_eq (c L) rfl hΦq₀, hgen_geo (Φ q₀) (c L) hΦq₀ _,
    Φ.maximalGeodesic_mfderiv q₀ u t, hΦ_eq]

/-- **Periodic closed geodesic on the quotient**: the unit tangent vector on `M` induced by a
`γ`-axis is `deckTranslationLength pr γ`-periodic under `unitGeodesicFlow I M`. -/
theorem unitGeodesicFlow_deckAxis_period [SimplyConnectedSpace X] [CompleteSpace M]
    {pr : X → M} (hcov : IsCoveringMap pr) (hloc : IsLocalRiemannianIsometry I I pr)
    (hKX : HasNonposSectionalCurvature I X) {γ : deck pr} (hγ : γ ≠ 1) {q₀ : X}
    (hq₀ : dist q₀ (γ • q₀) = deckTranslationLength pr γ) :
    let v₀ : UnitTangentBundle I X :=
      ⟨TotalSpace.mk' E q₀ (hadamardDir hKX q₀ (γ • q₀)), (mem_unitTangentSet_iff I X).mpr
          (norm_hadamardDir hKX fun h ↦ hγ ((deck_smul_eq_self_iff hcov).mp h.symm))⟩
    unitGeodesicFlow I M (deckTranslationLength pr γ) (unitTangentMap hloc v₀) =
      unitTangentMap hloc v₀ := by
  intro v₀; set L := deckTranslationLength pr γ
  have hX_period : unitGeodesicFlow I X L v₀ = deckUnitTangentMap hloc γ v₀ := by
    rw [← unitTangentDynDist_eq_zero_iff]; refine le_antisymm ?_ (unitTangentDynDist_nonneg _ _)
    rw [unitTangentDynDist_le_iff]; intro t _
    have hp := congrArg (fun z : UnitTangentBundle I X ↦ z.1.proj) (unitGeodesicFlow_add (I := I)
      (M := X) (fun q ↦ (completeSpace_iff_isGeodesicallyCompleteAt (I := I) q).mp inferInstance)
      t L v₀)
    rw [unitGeodesicFlow_val, completeGeodesicFlow_proj, unitGeodesicFlow_val,
      completeGeodesicFlow_proj] at hp
    have h2 : maximalGeodesic I X (deckUnitTangentMap hloc γ v₀).1.proj
        (deckUnitTangentMap hloc γ v₀).1.2 t = γ • maximalGeodesic I X v₀.1.proj v₀.1.2 t := by
      change maximalGeodesic I X (unitTangentMap
        (deckRiemannianIsometry hloc γ).isLocalRiemannianIsometry v₀).1.proj
        (unitTangentMap (deckRiemannianIsometry hloc γ).isLocalRiemannianIsometry v₀).1.2 t = _
      rw [← unitTangentMap_maximalGeodesic, deckRiemannianIsometry_apply]
    rw [← hp, h2, maximalGeodesic_add_deckTranslationLength hcov hloc hKX hγ hq₀ t, dist_self]
  rw [← unitTangentMap_unitGeodesicFlow hloc L v₀, hX_period, unitTangentMap_deckUnitTangentMap]

end HadamardTranslationLength

end DeckTranslationLength

/-! ### 3. Concrete Circle Axis and Identity-Deck Sharpness Witnesses -/

section Witnesses

/-- **Concrete witness on the unit circle `S¹`**: `Metric.sphere (0 : ℂ) 1` has positive
injectivity radius and a Hadamard `RiemannianUniversalCover` admitting a nontrivial deck
transformation `γ ≠ 1` with a geodesic axis of translation length `≥ 2 * injectivityRadius`. -/
theorem circle_universalCover_deckAxis_witness :
    let S1 := Metric.sphere (0 : ℂ) 1
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    let _ : ConnectedSpace S1 := connectedSpace_sphere 1
    let _ : MetricSpace S1 := MetricSpace.ofRiemannianMetric (𝓡 1) S1
    let p₀ : S1 := ⟨1, by rw [mem_sphere_zero_iff_norm]; simp⟩
    let X := RiemannianUniversalCover (𝓡 1) p₀
    0 < injectivityRadius (𝓡 1) S1 ∧
      ∃ (hKX : HasNonposSectionalCurvature (𝓡 1) X)
        (γ : deck (RiemannianUniversalCover.proj (𝓡 1) p₀)) (q₀ : X), γ ≠ 1 ∧
        2 * injectivityRadius (𝓡 1) S1 ≤
          deckTranslationLength (RiemannianUniversalCover.proj (𝓡 1) p₀) γ ∧
        dist q₀ (γ • q₀) =
          deckTranslationLength (RiemannianUniversalCover.proj (𝓡 1) p₀) γ ∧
        ∀ t : ℝ,
          maximalGeodesic (𝓡 1) X q₀ (hadamardDir hKX q₀ (γ • q₀))
            (t + deckTranslationLength (RiemannianUniversalCover.proj (𝓡 1) p₀) γ) =
            γ • maximalGeodesic (𝓡 1) X q₀ (hadamardDir hKX q₀ (γ • q₀)) t := by
  intro S1 instFact instConn instMS p₀ X
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by rw [finrank_euclideanSpace_fin]
  obtain ⟨hinj, hKX, _, γ, hγ⟩ := circle_universalCover_witness
  have hcov := RiemannianUniversalCover.isCoveringMap_proj (𝓡 1) p₀
  have hloc := RiemannianUniversalCover.isLocalRiemannianIsometry_proj (𝓡 1) p₀
  obtain ⟨q₀, hq₀⟩ := exists_dist_eq_deckTranslationLength hcov hloc γ
  exact ⟨hinj, hKX, γ, q₀, hγ,
    two_mul_injectivityRadius_le_deckTranslationLength hdim hcov hloc hKX hγ, hq₀,
    fun t ↦ maximalGeodesic_add_deckTranslationLength hcov hloc hKX hγ hq₀ t⟩

/-- **Sharpness of `γ ≠ 1` in `two_mul_injectivityRadius_le_deckTranslationLength` on `S¹`:**
the identity deck transformation `1` has translation length `0 < 2 * injectivityRadius`. -/
theorem circle_deckTranslationLength_one_sharpness :
    let S1 := Metric.sphere (0 : ℂ) 1
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    let _ : ConnectedSpace S1 := connectedSpace_sphere 1
    let _ : MetricSpace S1 := MetricSpace.ofRiemannianMetric (𝓡 1) S1
    let p₀ : S1 := ⟨1, by rw [mem_sphere_zero_iff_norm]; simp⟩
    deckTranslationLength (RiemannianUniversalCover.proj (𝓡 1) p₀) 1 = 0 ∧
      ¬ (2 * injectivityRadius (𝓡 1) S1 ≤
        deckTranslationLength (RiemannianUniversalCover.proj (𝓡 1) p₀) 1) := by
  intro S1 instFact instConn instMS p₀
  obtain ⟨hinj, _, _, _⟩ := circle_universalCover_witness
  rw [deckTranslationLength_one]
  exact ⟨rfl, by linarith⟩

end Witnesses

end Riemannian

end
