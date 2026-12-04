/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.GeometricManifolds.LorentzGeometry
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Mostow
public import TauCeti.Geometry.Manifold.IsManifold.InteriorChart
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Hyperbolic Uniformization and Bi-Lipschitz Universal Cover Lift

This module provides the geometric uniformization step for the Besson–Courtois–Gallot proof of
Mostow's strong rigidity theorem:

1. **Boundaryless model reduction** (`ModelReduced`): any boundaryless smooth manifold modeled on
   an arbitrary model with corners `I : ModelWithCorners ℝ E H` with `finrank ℝ E = m + 1` is
   smoothly diffeomorphic to a smooth manifold modeled on `𝓡 (m + 1)`, pulling back hyperbolic
   metrics and transporting hyperbolic isometries verbatim.
2. **Killing–Hopf universal covering** (`hypCoverMap`): on a compact connected hyperbolic manifold
   `(M, g)` modeled on `𝓡 (m + 1)`, the exponential map composed with a linear isometry of tangent
   spaces and `(hypExpOriginDiffeo m).symm` defines a smooth local Riemannian isometry and
   universal covering map `p : HypSpace m → WithMetric g.metric`. Every deck homeomorphism is
   given by a unique element of `LorentzGroup m`.
3. **Equivariant bi-Lipschitz lift** (`exists_equivariant_bilipschitz_lift`): given two hyperbolic
   metrics `g₁, g₂` on a compact connected manifold `M` modeled on `𝓡 (m + 1)`, the identity
   diffeomorphism lifts to a smooth diffeomorphism `f̃ : HypSpace m ≃ₘ^∞ HypSpace m` intertwining
   the covering maps, conjugating the deck groups in `LorentzGroup m`, and satisfying a global
   `K`-bi-Lipschitz estimate in `hypDist`.
-/

public section

open Bundle Manifold MeasureTheory Set Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

noncomputable section

namespace TauCeti.Mostow

universe uE uH uM

/-! ### Part 1: Boundaryless Model Reduction to `𝓡 (m + 1)` -/

section ModelReduction

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H]

/-- A copy of a boundaryless smooth manifold `M` re-charted on the standard boundaryless
Euclidean model `𝓡 (m + 1)` via an ambient continuous linear equivalence `eE`. -/
@[ext]
structure ModelReduced (I : ModelWithCorners ℝ E H) (M : Type uM) (m : ℕ)
    (eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) where
  /-- The underlying point of `M`. -/
  ofModelReduced : M

namespace ModelReduced

variable (I : ModelWithCorners ℝ E H) (M : Type uM) [TopologicalSpace M] [ChartedSpace H M]
  (m : ℕ) (eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))

instance : TopologicalSpace (ModelReduced I M m eE) :=
  TopologicalSpace.induced ModelReduced.ofModelReduced ‹_›

/-- The tautological homeomorphism between `ModelReduced I M m eE` and `M`. -/
def homeomorph : ModelReduced I M m eE ≃ₜ M where
  toFun := ModelReduced.ofModelReduced
  invFun := ModelReduced.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

omit [ChartedSpace H M] in
@[simp]
theorem coe_homeomorph : ⇑(homeomorph I M m eE) = ModelReduced.ofModelReduced := (rfl)

omit [ChartedSpace H M] in
@[simp]
theorem coe_homeomorph_symm : ⇑(homeomorph I M m eE).symm = ModelReduced.mk := (rfl)

instance [CompactSpace M] : CompactSpace (ModelReduced I M m eE) :=
  (homeomorph I M m eE).symm.compactSpace

instance [ConnectedSpace M] : ConnectedSpace (ModelReduced I M m eE) :=
  (homeomorph I M m eE).connectedSpace_iff.mpr ‹ConnectedSpace M›

instance [PreconnectedSpace M] : PreconnectedSpace (ModelReduced I M m eE) :=
  ⟨by
    have h := isPreconnected_univ.image (homeomorph I M m eE).symm
      (homeomorph I M m eE).symm.continuous.continuousOn
    rwa [Set.image_univ, (homeomorph I M m eE).symm.surjective.range_eq] at h⟩

instance [T2Space M] : T2Space (ModelReduced I M m eE) :=
  (homeomorph I M m eE).symm.t2Space

instance [T3Space M] : T3Space (ModelReduced I M m eE) :=
  (homeomorph I M m eE).symm.t3Space

/-- Lift a chart `c : OpenPartialHomeomorph M H` to a chart on `ModelReduced I M m eE` valued in
`EuclideanSpace ℝ (Fin (m + 1))` by restricting to the interior of `I` and applying `eE`. -/
def liftChart (c : OpenPartialHomeomorph M H) :
    OpenPartialHomeomorph (ModelReduced I M m eE) (EuclideanSpace ℝ (Fin (m + 1))) :=
  (homeomorph I M m eE).transOpenPartialHomeomorph
    ((c.trans I.interiorChart).trans eE.toHomeomorph.toOpenPartialHomeomorph)

omit [ChartedSpace H M] in
theorem liftChart_apply (c : OpenPartialHomeomorph M H) (x : ModelReduced I M m eE) :
    liftChart I M m eE c x = eE (I (c x.ofModelReduced)) := by
  simp [liftChart, homeomorph]

omit [ChartedSpace H M] in
theorem liftChart_symm_apply (c : OpenPartialHomeomorph M H)
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (liftChart I M m eE c).symm y = ⟨c.symm (I.symm (eE.symm y))⟩ := by
  simp [liftChart, homeomorph]

instance [BoundarylessManifold I M] :
    ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) (ModelReduced I M m eE) where
  atlas := (liftChart I M m eE) '' atlas H M
  chartAt x := liftChart I M m eE (chartAt H x.ofModelReduced)
  mem_chart_source x := by
    have hint : extChartAt I x.ofModelReduced x.ofModelReduced ∈ interior (range I) :=
      BoundarylessManifold.isInteriorPoint (I := I) (x := x.ofModelReduced)
    simp only [liftChart, Homeomorph.transOpenPartialHomeomorph_source, coe_homeomorph,
      OpenPartialHomeomorph.trans_source, ModelWithCorners.interiorChart_source,
      Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
      Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨mem_chart_source H x.ofModelReduced, hint⟩
  chart_mem_atlas x := ⟨chartAt H x.ofModelReduced, chart_mem_atlas H x.ofModelReduced, rfl⟩

/-- Chart transitions between lifted charts are smooth when `M` is a smooth `I`-manifold. -/
private theorem contDiffOn_liftChart_symm_trans [IsManifold I ∞ M]
    {c₁ c₂ : OpenPartialHomeomorph M H} (hc₁ : c₁ ∈ atlas H M) (hc₂ : c₂ ∈ atlas H M) :
    ContDiffOn ℝ ∞
      ((liftChart I M m eE c₁).symm.trans (liftChart I M m eE c₂))
      ((liftChart I M m eE c₁).symm.trans (liftChart I M m eE c₂)).source := by
  have hcompat := (StructureGroupoid.compatible (contDiffGroupoid ∞ I) hc₁ hc₂).1
  change ContDiffOn ℝ ∞ (I ∘ (c₁.symm.trans c₂) ∘ I.symm)
    (I.symm ⁻¹' (c₁.symm.trans c₂).source ∩ range I) at hcompat
  have hcomp : ContDiffOn ℝ ∞
      (fun y ↦ eE ((I ∘ (c₁.symm.trans c₂) ∘ I.symm) (eE.symm y)))
      ((liftChart I M m eE c₁).symm.trans (liftChart I M m eE c₂)).source := by
    refine eE.contDiff.comp_contDiffOn ?_
    refine hcompat.comp eE.symm.contDiff.contDiffOn ?_
    intro y hy
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      liftChart, Homeomorph.transOpenPartialHomeomorph_target,
      Homeomorph.transOpenPartialHomeomorph_source, OpenPartialHomeomorph.trans_target,
      ModelWithCorners.interiorChart_target, ModelWithCorners.interiorChart_source,
      ModelWithCorners.interiorChart_coe_symm, Homeomorph.toOpenPartialHomeomorph_target,
      Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      coe_homeomorph, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_univ, true_and, Set.preimage_univ, Set.inter_univ,
      OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
      Homeomorph.transOpenPartialHomeomorph_symm_apply] at hy
    refine ⟨⟨hy.1.2, hy.2.1⟩, interior_subset hy.1.1⟩
  refine hcomp.congr fun y _ ↦ ?_
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, liftChart_apply,
    liftChart_symm_apply]

instance [BoundarylessManifold I M] [IsManifold I ∞ M] :
    IsManifold (𝓡 (m + 1)) ∞ (ModelReduced I M m eE) := by
  have _ : HasGroupoid (ModelReduced I M m eE) (contDiffGroupoid ∞ (𝓡 (m + 1))) := by
    refine ⟨?_⟩
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
        contDiffOn_liftChart_symm_trans I M m eE hc₁ hc₂
    · have hsymm : ((liftChart I M m eE c₁).symm.trans (liftChart I M m eE c₂)).symm =
          (liftChart I M m eE c₂).symm.trans (liftChart I M m eE c₁) := by
        ext x <;> simp [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
      rw [hsymm]
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
        contDiffOn_liftChart_symm_trans I M m eE hc₂ hc₁
  exact {}

/-- Smooth diffeomorphism identifying a boundaryless smooth manifold `M` with its re-charted
copy `ModelReduced I M m eE` over `𝓡 (m + 1)`. -/
def diffeo [BoundarylessManifold I M] :
    M ≃ₘ^∞⟮I, 𝓡 (m + 1)⟯ ModelReduced I M m eE where
  toEquiv := (homeomorph I M m eE).symm.toEquiv
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨(homeomorph I M m eE).symm.continuous.continuousAt, ?_⟩
    have hev : (extChartAt (𝓡 (m + 1)) (ModelReduced.mk x : ModelReduced I M m eE) ∘
        (ModelReduced.mk : M → ModelReduced I M m eE) ∘ (extChartAt I x).symm) =ᶠ[𝓝[range I]
          extChartAt I x x] eE := by
      filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
      have hrg : z ∈ range I := by simpa only [ModelWithCorners.target_eq] using hz.1
      have hsrc : I.symm z ∈ (chartAt H x).target := hz.2
      simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, id_eq]
      change liftChart I M m eE (chartAt H x) ⟨(chartAt H x).symm (I.symm z)⟩ = eE z
      rw [liftChart_apply, (chartAt H x).right_inv hsrc, I.right_inv hrg]
    refine eE.contDiff.contDiffWithinAt.congr_of_eventuallyEq hev ?_
    simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, id_eq]
    change liftChart I M m eE (chartAt H x) ⟨(chartAt H x).symm (I.symm (I (chartAt H x x)))⟩ =
      eE (I (chartAt H x x))
    rw [liftChart_apply, I.left_inv, (chartAt H x).left_inv (mem_chart_source H x)]
  contMDiff_invFun := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨(homeomorph I M m eE).continuous.continuousAt, ?_⟩
    have hev : (extChartAt I x.ofModelReduced ∘
        (ModelReduced.ofModelReduced : ModelReduced I M m eE → M) ∘
          (extChartAt (𝓡 (m + 1)) x).symm) =ᶠ[𝓝[range (𝓡 (m + 1))]
            extChartAt (𝓡 (m + 1)) x x] eE.symm := by
      filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡 (m + 1)) x] with w hw
      have hw' : w ∈ (liftChart I M m eE (chartAt H x.ofModelReduced)).target := hw.2
      simp only [liftChart, Homeomorph.transOpenPartialHomeomorph_target,
        OpenPartialHomeomorph.trans_target, ModelWithCorners.interiorChart_target,
        ModelWithCorners.interiorChart_coe_symm, Homeomorph.toOpenPartialHomeomorph_target,
        Homeomorph.toOpenPartialHomeomorph_symm_apply,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and] at hw'
      change eE.symm w ∈ interior (range I) ∧
        I.symm (eE.symm w) ∈ (chartAt H x.ofModelReduced).target at hw'
      simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe_symm, id_eq]
      change I (chartAt H x.ofModelReduced
        ((liftChart I M m eE (chartAt H x.ofModelReduced)).symm w).ofModelReduced) = eE.symm w
      rw [liftChart_symm_apply]
      dsimp only
      rw [(chartAt H x.ofModelReduced).right_inv hw'.2, I.right_inv (interior_subset hw'.1)]
    refine eE.symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq hev ?_
    simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
    change I (chartAt H x.ofModelReduced
      ((liftChart I M m eE (chartAt H x.ofModelReduced)).symm
        (liftChart I M m eE (chartAt H x.ofModelReduced) x)).ofModelReduced) =
      eE.symm (liftChart I M m eE (chartAt H x.ofModelReduced) x)
    rw [liftChart_apply, liftChart_symm_apply, eE.symm_apply_apply, I.left_inv,
      (chartAt H x.ofModelReduced).left_inv (mem_chart_source H x.ofModelReduced)]

@[simp]
theorem coe_diffeo [BoundarylessManifold I M] :
    ⇑(diffeo I M m eE) = (ModelReduced.mk : M → ModelReduced I M m eE) := (rfl)

@[simp]
theorem coe_diffeo_symm [BoundarylessManifold I M] :
    ⇑(diffeo I M m eE).symm = (ModelReduced.ofModelReduced : ModelReduced I M m eE → M) := (rfl)

/-- Pull back a hyperbolic metric on a compact boundaryless manifold `M` to `ModelReduced I M m eE`.
-/
def pullbackHyperbolicMetric [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M]
    [PreconnectedSpace M] [T3Space M] [IsManifold I ∞ M]
    (g : HyperbolicMetric (I := I) (M := M)) :
    HyperbolicMetric (I := 𝓡 (m + 1)) (M := ModelReduced I M m eE) := by
  let Φ := diffeo I M m eE
  have hΦ : ContMDiff (𝓡 (m + 1)) I (∞ + 1) Φ.symm := by simpa using Φ.symm.contMDiff
  have hinv : ∀ x, (mfderiv (𝓡 (m + 1)) I Φ.symm x).IsInvertible :=
    fun x ↦ Φ.symm.isInvertible_mfderiv (by simp) (x := x)
  refine HyperbolicMetric.ofCompactSpace (g := g.metric.pullback Φ.symm hΦ
    (fun x ↦ (hinv x).injective)) ?_
  rw [Bundle.ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
  let _ : RiemannianBundle (fun x : ModelReduced I M m eE ↦ TangentSpace (𝓡 (m + 1)) x) :=
    ⟨(g.metric.pullback Φ.symm hΦ (fun x ↦ (hinv x).injective)).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.metric.toRiemannianMetric⟩
  have hloc : IsLocalRiemannianIsometry (𝓡 (m + 1)) I (Φ.symm : ModelReduced I M m eE → M) :=
    Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_pullback_of_isInvertible
      g.metric hΦ hinv
  intro x w u v
  apply hloc.mfderiv_injective x
  rw [hloc.mfderiv_curvatureTensor, g.curvatureTensor_eq (Φ.symm x),
    hloc.inner_mfderiv x u v, hloc.inner_mfderiv x w v]
  simp only [map_smul, map_sub]

/-- Transport a hyperbolic isometry on `ModelReduced I M m eE` back to `M`. -/
def transportIsometry [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M]
    [PreconnectedSpace M] [T3Space M] [IsManifold I ∞ M]
    {g₁ g₂ : HyperbolicMetric (I := I) (M := M)}
    (Ψ : HyperbolicMetric.Isometry
      (pullbackHyperbolicMetric I M m eE g₁) (pullbackHyperbolicMetric I M m eE g₂)) :
    HyperbolicMetric.Isometry g₁ g₂ :=
  let Φ := diffeo I M m eE
  let Ψd : ModelReduced I M m eE ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ ModelReduced I M m eE :=
    @RiemannianIsometry.toDiffeomorph _ _ _ _ _ _ _ _ _ _ (𝓡 (m + 1)) (𝓡 (m + 1))
      (ModelReduced I M m eE) (ModelReduced I M m eE) _ _
      ⟨(pullbackHyperbolicMetric I M m eE g₁).metric.toRiemannianMetric⟩ _ _
      ⟨(pullbackHyperbolicMetric I M m eE g₂).metric.toRiemannianMetric⟩ Ψ
  have hΦ : ContMDiff (𝓡 (m + 1)) I (∞ + 1) Φ.symm := by simpa using Φ.symm.contMDiff
  have hinj : ∀ x, Function.Injective (mfderiv (𝓡 (m + 1)) I Φ.symm x) :=
    fun x ↦ (Φ.symm.isInvertible_mfderiv (by simp) (x := x)).injective
  @RiemannianIsometry.mk E _ _ H _ E _ _ H _ I I M M _ _
    ⟨g₁.metric.toRiemannianMetric⟩ _ _ ⟨g₂.metric.toRiemannianMetric⟩
    (Φ.trans (Ψd.trans Φ.symm))
    (fun x u v ↦ by
      have hm₁ : (pullbackHyperbolicMetric I M m eE g₁).metric =
          g₁.metric.pullback Φ.symm hΦ hinj :=
        HyperbolicMetric.metric_ofCompactSpace _
      have hm₂ : (pullbackHyperbolicMetric I M m eE g₂).metric =
          g₂.metric.pullback Φ.symm hΦ hinj :=
        HyperbolicMetric.metric_ofCompactSpace _
      let p : ModelReduced I M m eE := Φ x
      let q : ModelReduced I M m eE := Ψd p
      let u₁ : TangentSpace (𝓡 (m + 1)) p := mfderiv I (𝓡 (m + 1)) Φ x u
      let v₁ : TangentSpace (𝓡 (m + 1)) p := mfderiv I (𝓡 (m + 1)) Φ x v
      let u₂ : TangentSpace (𝓡 (m + 1)) q := mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) Ψd p u₁
      let v₂ : TangentSpace (𝓡 (m + 1)) q := mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) Ψd p v₁
      have hmf : ∀ w : TangentSpace I x,
          mfderiv I I (Φ.trans (Ψd.trans Φ.symm)) x w =
            mfderiv (𝓡 (m + 1)) I Φ.symm q
              (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) Ψd p (mfderiv I (𝓡 (m + 1)) Φ x w)) := fun w ↦ by
        have h1 : mfderiv I I ((Φ.symm ∘ Ψd) ∘ Φ) x w =
            mfderiv (𝓡 (m + 1)) I (Φ.symm ∘ Ψd) p (mfderiv I (𝓡 (m + 1)) Φ x w) :=
          mfderiv_comp_apply x
            ((Ψd.trans Φ.symm).contMDiff.mdifferentiable (by simp) p)
            (Φ.contMDiff.mdifferentiable (by simp) x) w
        have h2 : mfderiv (𝓡 (m + 1)) I (Φ.symm ∘ Ψd) p (mfderiv I (𝓡 (m + 1)) Φ x w) =
            mfderiv (𝓡 (m + 1)) I Φ.symm q
              (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) Ψd p (mfderiv I (𝓡 (m + 1)) Φ x w)) :=
          mfderiv_comp_apply p
            (Φ.symm.contMDiff.mdifferentiable (by simp) q)
            (Ψd.contMDiff.mdifferentiable (by simp) p) (mfderiv I (𝓡 (m + 1)) Φ x w)
        exact h1.trans h2
      have hback : ∀ w : TangentSpace I x,
          mfderiv (𝓡 (m + 1)) I Φ.symm p (mfderiv I (𝓡 (m + 1)) Φ x w) = w := fun w ↦
        Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x w
      have hpull₂ := g₂.metric.pullback_inner Φ.symm hΦ hinj q u₂ v₂
      have hpull₁ := g₁.metric.pullback_inner Φ.symm hΦ hinj p u₁ v₁
      have hΨ := @RiemannianIsometry.inner_mfderiv' _ _ _ _ _ _ _ _ _ _ (𝓡 (m + 1)) (𝓡 (m + 1))
        (ModelReduced I M m eE) (ModelReduced I M m eE) _ _
        ⟨(pullbackHyperbolicMetric I M m eE g₁).metric.toRiemannianMetric⟩ _ _
        ⟨(pullbackHyperbolicMetric I M m eE g₂).metric.toRiemannianMetric⟩ Ψ p u₁ v₁
      have hΨ' : (g₂.metric.pullback Φ.symm hΦ hinj).inner q u₂ v₂ =
          (g₁.metric.pullback Φ.symm hΦ hinj).inner p u₁ v₁ := by
        rw [← hm₂, ← hm₁]
        exact hΨ
      change g₂.metric.inner (Φ.symm q)
          (mfderiv I I (Φ.trans (Ψd.trans Φ.symm)) x u)
          (mfderiv I I (Φ.trans (Ψd.trans Φ.symm)) x v) =
        g₁.metric.inner x u v
      rw [hmf u, hmf v, ← hpull₂, hΨ', hpull₁]
      change g₁.metric.inner x (mfderiv (𝓡 (m + 1)) I Φ.symm p (mfderiv I (𝓡 (m + 1)) Φ x u))
          (mfderiv (𝓡 (m + 1)) I Φ.symm p (mfderiv I (𝓡 (m + 1)) Φ x v)) =
        g₁.metric.inner x u v
      rw [hback u, hback v])

end ModelReduced

end ModelReduction

/-! ### Part 2: Killing–Hopf Universal Covering `HypSpace m → WithMetric g.metric` -/

section KillingHopf

variable {m : ℕ}

/-- `HypSpace m` is locally path-connected (being homeomorphic to `EuclideanSpace`). -/
instance instLocallyPathConnectedSpaceHypSpace : LocallyPathConnectedSpace (HypSpace m) :=
  (WithMetric.homeomorph (hypMetric m)).symm.isQuotientMap.locallyPathConnectedSpace

/-- An element of `LorentzGroup m` is uniquely determined by its action on `HypSpace m`. -/
theorem LorentzGroup.eq_of_smul_eq {A B : LorentzGroup m}
    (h : ∀ x : HypSpace m, A • x = B • x) : A = B := by
  have hlift : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), A (hypLift y) = B (hypLift y) := by
    intro y
    have hxy := congrArg (fun z : HypSpace m ↦ hypLift z.ofWithMetric)
      (h (WithMetric.toWithMetric (hypMetric m) y))
    simpa [LorentzGroup.hypLift_smul] using hxy
  apply LorentzGroup.ext
  apply LinearEquiv.ext
  intro v
  change A v = B v
  have h0 : A (1, (0 : EuclideanSpace ℝ (Fin (m + 1)))) =
      B (1, (0 : EuclideanSpace ℝ (Fin (m + 1)))) := by
    simpa [hypLift_zero] using hlift 0
  have he : ∀ i : Fin (m + 1),
      A (0, EuclideanSpace.single i (1 : ℝ)) = B (0, EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i (1 : ℝ)
    have h1 := hlift e
    have hdecomp : hypLift e = hypTime e • (1, (0 : EuclideanSpace ℝ (Fin (m + 1)))) + (0, e) := by
      ext <;> simp [hypLift_fst, hypLift_snd]
    rw [hdecomp, map_add, map_add, map_smul, map_smul, h0] at h1
    exact add_left_cancel h1
  have hv_snd : ((0 : ℝ), v.2) =
      ∑ i : Fin (m + 1), v.2 i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
    · simp only [Prod.snd_sum, Prod.smul_snd]
      simpa [EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr v.2).symm
  have hv : v = v.1 • (1, (0 : EuclideanSpace ℝ (Fin (m + 1)))) + ((0 : ℝ), v.2) := by
    exact Prod.ext (by simp) (by simp)
  rw [hv, map_add, map_add, map_smul, map_smul, h0, hv_snd, map_sum, map_sum]
  refine congrArg (v.1 • B (1, (0 : EuclideanSpace ℝ (Fin (m + 1)))) + ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, he i]

/-- Exponential map on `HypSpace m` at `A.toIsom (hypOrigin m)`, computed via `A.toIsom`. -/
theorem riemannianExp_hypSpace_eq_smul (A : LorentzGroup m)
    (w : TangentSpace (𝓡 (m + 1)) (hypOrigin m)) :
    Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (A.toIsom (hypOrigin m))
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) A.toIsom (hypOrigin m) w) =
    A • hypExpOriginDiffeo m w := by
  have h := A.toIsom.riemannianExp_mfderiv (hypOrigin m) w
  rw [coe_hypExpOriginDiffeo, ← LorentzGroup.toIsom_apply]
  exact h

/-- For every point `p` of `HypSpace m`, `riemannianExp p` is a global smooth diffeomorphism
satisfying `hypDist p (riemannianExp p v) = ‖v‖`. -/
theorem exists_hypExpDiffeo (p : HypSpace m) :
    ∃ Φ : TangentSpace (𝓡 (m + 1)) p ≃ₘ^∞⟮𝓘(ℝ, TangentSpace (𝓡 (m + 1)) p), 𝓡 (m + 1)⟯
        HypSpace m,
      (∀ v, Φ v = Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) p v) ∧
      (∀ v, hypDist p (Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) p v) = ‖v‖) := by
  obtain ⟨A, hA⟩ := LorentzGroup.exists_smul_hypOrigin_eq p
  rw [← LorentzGroup.toIsom_apply] at hA
  subst hA
  let e : TangentSpace (𝓡 (m + 1)) (hypOrigin m) ≃L[ℝ]
      TangentSpace (𝓡 (m + 1)) (A.toIsom (hypOrigin m)) :=
    A.toIsom.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (x := hypOrigin m)
  let Φ : TangentSpace (𝓡 (m + 1)) (A.toIsom (hypOrigin m)) ≃ₘ^∞⟮
      𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (A.toIsom (hypOrigin m))), 𝓡 (m + 1)⟯ HypSpace m :=
    e.symm.toDiffeomorph.trans ((hypExpOriginDiffeo m).trans A.toIsom.toDiffeomorph)
  have he_apply : ∀ v, mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) A.toIsom (hypOrigin m) (e.symm v) = v := by
    intro v
    have hcoe := A.toIsom.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)
      (x := hypOrigin m)
    have h1 := DFunLike.congr_fun hcoe (e.symm v)
    exact h1.symm.trans (e.apply_symm_apply v)
  refine ⟨Φ, fun v ↦ ?_, fun v ↦ ?_⟩
  · calc Φ v = A.toIsom (hypExpOriginDiffeo m (e.symm v)) := rfl
      _ = A • hypExpOriginDiffeo m (e.symm v) := LorentzGroup.toIsom_apply A _
      _ = Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (A.toIsom (hypOrigin m))
            (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) A.toIsom (hypOrigin m) (e.symm v)) :=
          (riemannianExp_hypSpace_eq_smul A (e.symm v)).symm
      _ = Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (A.toIsom (hypOrigin m)) v := by
          rw [he_apply v]
  · have hnorm : ‖e.symm v‖ = ‖v‖ := by
      rw [← A.toIsom.norm_mfderiv (hypOrigin m) (e.symm v), he_apply v]
    have hdist : hypDist (A.toIsom (hypOrigin m))
        (Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) (A.toIsom (hypOrigin m)) v) =
        hypDist (hypOrigin m) (hypExpOriginDiffeo m (e.symm v)) := by
      conv_lhs => rw [← he_apply v]
      rw [riemannianExp_hypSpace_eq_smul, LorentzGroup.toIsom_apply, hypDist_smul]
    rw [hdist, hypDist_hypOrigin, coe_hypExpOriginDiffeo, riemannianExp_hypOrigin]
    set u : EuclideanSpace ℝ (Fin (m + 1)) :=
      tangentSpaceCastModel (𝓡 (m + 1)) (hypOrigin m) (e.symm v)
    have hunorm : ‖u‖ = ‖v‖ := by
      simpa only [u, hypSpace_norm_hypOrigin] using hnorm
    by_cases hu : u = 0
    · simp only [hu, ↓reduceIte, norm_zero, Real.arsinh_zero]
      rw [← hunorm, hu, norm_zero]
    · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      simp only [hu, ↓reduceIte, norm_smul,
        Real.norm_eq_abs, abs_div, abs_of_pos (Real.sinh_pos_iff.mpr hupos),
        abs_of_pos hupos, div_mul_cancel₀ _ hupos.ne', Real.arsinh_sinh]
      exact hunorm

/-- Generic chain-rule helper for composing a manifold map, a linear isometry equivalence between
abstract normed spaces, and a smooth map. Keeping `V, W` abstract prevents definitional unfolding
of Riemannian tangent-bundle instances. -/
private theorem mfderiv_comp_linearIsometry_comp
    {E₁ E₂ V W H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {f : W → M₂} {g : M₁ → V} (L : V ≃ₗᵢ[ℝ] W) {x : M₁}
    (hf : MDifferentiableAt 𝓘(ℝ, W) I₂ f (L (g x)))
    (hg : MDifferentiableAt I₁ 𝓘(ℝ, V) g x)
    (z : TangentSpace I₁ x) :
    mfderiv I₁ I₂ (fun y ↦ f (L (g y))) x z =
      mfderiv 𝓘(ℝ, W) I₂ f (L (g x)) (L (mfderiv I₁ 𝓘(ℝ, V) g x z)) := by
  have hL : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, W) L (g x) :=
    (L.toContinuousLinearMap.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) (g x)
  have hLmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) L (g x) = L.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact L.toContinuousLinearMap.hasFDerivAt.fderiv
  have hc1 := mfderiv_comp_apply x hf (hL.comp x hg) z
  have hc2 := mfderiv_comp_apply x hL hg z
  change mfderiv I₁ I₂ (f ∘ (L ∘ g)) x z = _
  rw [hc1, hc2, hLmf]
  rfl

/-- Helper: the exponential map at `hypOrigin m` is defined on the whole tangent space. -/
private theorem expDomain_hypOrigin_eq_univ (m : ℕ) :
    Manifold.expDomain (𝓡 (m + 1)) (HypSpace m) (hypOrigin m) = Set.univ := by
  let _ : MetricSpace (HypSpace m) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  have _ : CompleteSpace (HypSpace m) := hypSpace_completeSpace_of_riemannianMetric m
  exact Manifold.expDomain_eq_univ_of_completeSpace (hypOrigin m)

/-- Helper: a linear isometry equivalence intertwines orthogonal projections onto lines. -/
private theorem linearIsometryEquiv_starProjection_span {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V ≃ₗᵢ[ℝ] W) (v u : V) :
    (ℝ ∙ L v).starProjection (L u) = L ((ℝ ∙ v).starProjection u) := by
  have h1 : (ℝ ∙ L v).starProjection (L u) = (⟪L v, L u⟫_ℝ / ‖L v‖ ^ 2) • L v := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (Submodule.starProjection_singleton (𝕜 := ℝ) (v := L v) (L u))
  have h2 : (ℝ ∙ v).starProjection u = (⟪v, u⟫_ℝ / ‖v‖ ^ 2) • v := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (Submodule.starProjection_singleton (𝕜 := ℝ) (v := v) u)
  rw [h1, h2, L.inner_map_map, L.norm_map, map_smul]

/-- Generic constant-curvature exponential differential comparison over abstract manifolds.
Keeping the model spaces abstract prevents competing Euclidean vs Riemannian inner-product
instances during definitional reduction. -/
private theorem inner_mfderiv_riemannianExp_comp_linearIsometry
    {E₁ E₂ H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [IsManifold I₁ ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂] [IsManifold I₂ ∞ M₂]
    [RiemannianBundle (fun x : M₂ ↦ TangentSpace I₂ x)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x : M₂ ↦ TangentSpace I₂ x)]
    {p₁ : M₁} {p₂ : M₂} (L : TangentSpace I₁ p₁ ≃ₗᵢ[ℝ] TangentSpace I₂ p₂)
    {κ : ℝ} {v : TangentSpace I₁ p₁}
    (hv₁ : v ∈ Manifold.expDomain I₁ M₁ p₁)
    (hv₂ : L v ∈ Manifold.expDomain I₂ M₂ p₂)
    (hK₁ : (CovariantDerivative.leviCivitaConnection I₁ M₁).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I₁) κ)
    (hK₂ : (CovariantDerivative.leviCivitaConnection I₂ M₂).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I₂) κ)
    (u w : TangentSpace I₁ p₁) :
    ⟪mfderiv 𝓘(ℝ, TangentSpace I₂ p₂) I₂ (Manifold.riemannianExp I₂ M₂ p₂) (L v) (L u),
      mfderiv 𝓘(ℝ, TangentSpace I₂ p₂) I₂ (Manifold.riemannianExp I₂ M₂ p₂) (L v) (L w)⟫_ℝ =
    ⟪mfderiv 𝓘(ℝ, TangentSpace I₁ p₁) I₁ (Manifold.riemannianExp I₁ M₁ p₁) v u,
      mfderiv 𝓘(ℝ, TangentSpace I₁ p₁) I₁ (Manifold.riemannianExp I₁ M₁ p₁) v w⟫_ℝ := by
  rw [Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hv₂
        (fun t _ ↦ hK₂.hasSectionalCurvatureAt _),
      Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hv₁
        (fun t _ ↦ hK₁.hasSectionalCurvatureAt _),
      linearIsometryEquiv_starProjection_span, linearIsometryEquiv_starProjection_span,
      ← map_sub, ← map_sub, L.inner_map_map, L.inner_map_map, L.norm_map]

/-- Generic cancellation of `dΦ ∘ d(Φ⁻¹)` inside a Riemannian inner product over abstract
manifolds. -/
private theorem inner_mfderiv_diffeo_symm_cancel
    {E₁ E₂ H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [RiemannianBundle (fun x : M₂ ↦ TangentSpace I₂ x)]
    (Φ : M₁ ≃ₘ^∞⟮I₁, I₂⟯ M₂) (x : M₂) (u v : TangentSpace I₂ x) :
    ⟪mfderiv I₁ I₂ Φ (Φ.symm x) (mfderiv I₂ I₁ Φ.symm x u),
      mfderiv I₁ I₂ Φ (Φ.symm x) (mfderiv I₂ I₁ Φ.symm x v)⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hid : (Φ : M₁ → M₂) ∘ Φ.symm = id := funext Φ.apply_symm_apply
  have h1 : ∀ z : TangentSpace I₂ x,
      mfderiv I₁ I₂ Φ (Φ.symm x) (mfderiv I₂ I₁ Φ.symm x z) = z := by
    intro z
    have hder : mfderiv I₂ I₂ ((Φ : M₁ → M₂) ∘ Φ.symm) x z =
        mfderiv I₁ I₂ Φ (Φ.symm x) (mfderiv I₂ I₁ Φ.symm x z) :=
      mfderiv_comp_apply x (Φ.mdifferentiable (by simp) (Φ.symm x))
        (Φ.symm.mdifferentiable (by simp) x) z
    rw [hid, mfderiv_id] at hder
    exact hder.symm
  rw [h1 u, h1 v]
  have hinner : ∀ (y₁ y₂ : M₂) (_ : y₁ = y₂) (a b : E₂),
      @inner ℝ (TangentSpace I₂ y₁) _ a b = @inner ℝ (TangentSpace I₂ y₂) _ a b := by
    rintro y _ rfl a b; rfl
  exact hinner (Φ (Φ.symm x)) x (Φ.apply_symm_apply x) u v

section WithMetricHyperbolic

variable {M : Type uM} [TopologicalSpace M] [T3Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]

omit [CompactSpace M] in
/-- Constant sectional curvature `-1` transferred to `WithMetric g.metric`. -/
private theorem withMetric_hasConstantSectionalCurvature
    (g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) [T2Space (WithMetric g.metric)] :
    (CovariantDerivative.leviCivitaConnection (𝓡 (m + 1))
      (WithMetric g.metric)).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (m + 1))) (-1) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (m + 1)) x) :=
    ⟨g.metric.toRiemannianMetric⟩
  let iso : RiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) (WithMetric g.metric) M :=
    { toDiffeomorph := WithMetric.diffeomorph g.metric ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [WithMetric.coe_diffeomorph]
        exact (WithMetric.inner_def x v w).symm }
  exact (iso.hasConstantSectionalCurvature_iff (-1)).1 g.hasConstantSectionalCurvature

/-- The Killing–Hopf covering map `HypSpace m → WithMetric g.metric` determined by a basepoint
`x₀` and a linear isometry `L : T_0(HypSpace m) ≃ₗᵢ T_{x₀}(WithMetric g.metric)`. -/
def hypCoverMap (g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) (x₀ : WithMetric g.metric)
    (L : TangentSpace (𝓡 (m + 1)) (hypOrigin m) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) x₀)
    (x : HypSpace m) : WithMetric g.metric :=
  Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) x₀
    (L ((hypExpOriginDiffeo m).symm x))

omit [CompactSpace M] in
/-- Existence of a linear isometry between the tangent spaces at `hypOrigin m` and `x₀`. -/
theorem exists_tangentLinearIsometry (g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M))
    (x₀ : WithMetric g.metric) :
    Nonempty (TangentSpace (𝓡 (m + 1)) (hypOrigin m) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) x₀) := by
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (m + 1)) (hypOrigin m)) =
      Module.finrank ℝ (TangentSpace (𝓡 (m + 1)) x₀) := rfl
  exact ⟨(stdOrthonormalBasis ℝ (TangentSpace (𝓡 (m + 1)) (hypOrigin m))).equiv
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 (m + 1)) x₀)) (finCongr hdim)⟩

omit [CompactSpace M] in
/-- Helper: the differential of `hypCoverMap` preserves inner products at every point. -/
private theorem inner_mfderiv_hypCoverMap
    (g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) (x₀ : WithMetric g.metric)
    (L : TangentSpace (𝓡 (m + 1)) (hypOrigin m) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) x₀)
    [T2Space (WithMetric g.metric)]
    (hexpM : Manifold.expDomain (𝓡 (m + 1)) (WithMetric g.metric) x₀ = Set.univ)
    (hcontExp : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) x₀) (𝓡 (m + 1)) ∞
      (Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) x₀))
    (x : HypSpace m) (u v : TangentSpace (𝓡 (m + 1)) x) :
    ⟪mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCoverMap g x₀ L) x u,
      mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCoverMap g x₀ L) x v⟫_ℝ = ⟪u, v⟫_ℝ := by
  set w : TangentSpace (𝓡 (m + 1)) (hypOrigin m) := (hypExpOriginDiffeo m).symm x
  set u' : TangentSpace (𝓡 (m + 1)) (hypOrigin m) :=
    mfderiv (𝓡 (m + 1)) 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (hypOrigin m))
      (hypExpOriginDiffeo m).symm x u
  set v' : TangentSpace (𝓡 (m + 1)) (hypOrigin m) :=
    mfderiv (𝓡 (m + 1)) 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (hypOrigin m))
      (hypExpOriginDiffeo m).symm x v
  have hmf : ∀ z : TangentSpace (𝓡 (m + 1)) x,
      mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCoverMap g x₀ L) x z =
        mfderiv 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) x₀) (𝓡 (m + 1))
          (Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) x₀) (L w)
          (L (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (hypOrigin m))
            (hypExpOriginDiffeo m).symm x z)) := fun z ↦
    mfderiv_comp_linearIsometry_comp L
      (hcontExp.mdifferentiable (by simp) (L w))
      ((hypExpOriginDiffeo m).symm.mdifferentiable (by simp) x) z
  have hstep : ⟪mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCoverMap g x₀ L) x u,
      mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCoverMap g x₀ L) x v⟫_ℝ =
      ⟪mfderiv 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) x₀) (𝓡 (m + 1))
          (Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) x₀) (L w) (L u'),
        mfderiv 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) x₀) (𝓡 (m + 1))
          (Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) x₀) (L w) (L v')⟫_ℝ :=
    congrArg₂
      (fun a b : TangentSpace (𝓡 (m + 1))
        (Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) x₀ (L w)) ↦ ⟪a, b⟫_ℝ)
      (hmf u) (hmf v)
  have hcmp := inner_mfderiv_riemannianExp_comp_linearIsometry L
    (by rw [expDomain_hypOrigin_eq_univ]; exact Set.mem_univ w)
    (by rw [hexpM]; exact Set.mem_univ (L w))
    (hypSpace_hasConstantSectionalCurvature m)
    (withMetric_hasConstantSectionalCurvature g) u' v'
  rw [hstep, hcmp, ← coe_hypExpOriginDiffeo m]
  exact inner_mfderiv_diffeo_symm_cancel (hypExpOriginDiffeo m) x u v

/-- `hypCoverMap` is a smooth local Riemannian isometry from `HypSpace m` to
`WithMetric g.metric`. -/
theorem isLocalRiemannianIsometry_hypCoverMap
    (g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) (x₀ : WithMetric g.metric)
    (L : TangentSpace (𝓡 (m + 1)) (hypOrigin m) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) x₀) :
    IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCoverMap g x₀ L) := by
  have _ : T2Space (WithMetric g.metric) := (WithMetric.homeomorph g.metric).symm.t2Space
  have hexpM : Manifold.expDomain (𝓡 (m + 1)) (WithMetric g.metric) x₀ = Set.univ :=
    Manifold.expDomain_eq_univ_of_compactSpace x₀
  have hcontExp : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) x₀) (𝓡 (m + 1)) ∞
      (Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) x₀) := by
    rw [← contMDiffOn_univ, ← hexpM]
    exact Manifold.contMDiffOn_riemannianExp x₀
  have hcontL : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 (m + 1)) (hypOrigin m))
      𝓘(ℝ, TangentSpace (𝓡 (m + 1)) x₀) ∞ L :=
    L.toContinuousLinearMap.contDiff.contMDiff
  have hsmooth : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (hypCoverMap g x₀ L) :=
    hcontExp.comp (hcontL.comp (hypExpOriginDiffeo m).symm.contMDiff)
  have hinner : ∀ (x : HypSpace m) (u v : TangentSpace (𝓡 (m + 1)) x),
      ⟪mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCoverMap g x₀ L) x u,
        mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCoverMap g x₀ L) x v⟫_ℝ = ⟪u, v⟫_ℝ :=
    fun x u v ↦ inner_mfderiv_hypCoverMap g x₀ L hexpM hcontExp x u v
  refine ⟨hsmooth, fun x ↦ ?_, hinner⟩
  have hinj : Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCoverMap g x₀ L) x) := by
    intro u v huv
    have hsub : ‖u - v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← hinner x (u - v) (u - v), map_sub, huv, sub_self,
        inner_zero_left]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (m + 1)) x) =
      Module.finrank ℝ (TangentSpace (𝓡 (m + 1)) (hypCoverMap g x₀ L x)) := rfl
  exact ⟨(LinearMap.linearEquivOfInjective
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (hypCoverMap g x₀ L) x).toLinearMap hinj
      hdim).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun w ↦ LinearMap.linearEquivOfInjective_apply hinj hdim w⟩

omit [CompactSpace M] in
/-- Any local Riemannian isometry from `HypSpace m` into `WithMetric g.metric` intertwines the
exponential maps at every point. -/
theorem isLocalRiemannianIsometry_riemannianExp_comp
    {g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)} {f : HypSpace m → WithMetric g.metric}
    (hf : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) f)
    (p : HypSpace m) (v : TangentSpace (𝓡 (m + 1)) p) :
    f (Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) p v) =
      Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) (f p)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f p v) := by
  have _ : T2Space (WithMetric g.metric) := (WithMetric.homeomorph g.metric).symm.t2Space
  let _ : MetricSpace (HypSpace m) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  have _ : CompleteSpace (HypSpace m) := hypSpace_completeSpace_of_riemannianMetric m
  set γ : ℝ → HypSpace m := Manifold.maximalGeodesic (𝓡 (m + 1)) (HypSpace m) p v
  have hγ : Manifold.IsGeodesicCurveOnFrom (𝓡 (m + 1)) γ Set.univ p v :=
    Manifold.isGeodesicCurveOnFrom_maximalGeodesic_univ p v
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h1mem : (1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hγ_ioo : Manifold.IsGeodesicCurveOnFrom (𝓡 (m + 1)) γ (Set.Ioo (-1 : ℝ) 2) p v := by
    refine ⟨hγ.isGeodesicCurveOn.mono (uniqueDiffOn_Ioo (-1 : ℝ) 2) (Set.subset_univ _), h0mem, ?_⟩
    have hvel : Manifold.curveVelocityWithin (𝓡 (m + 1)) γ (Set.Ioo (-1 : ℝ) 2) 0 =
        Manifold.curveVelocityWithin (𝓡 (m + 1)) γ Set.univ 0 := by
      rw [Manifold.curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0mem),
        Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem]
    simpa only [hvel] using hγ.initial_eq
  have hfγ : Manifold.IsGeodesicCurveOnFrom (𝓡 (m + 1)) (f ∘ γ) (Set.Ioo (-1 : ℝ) 2) (f p)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f p v) := by
    refine ⟨hf.isGeodesicCurveOn_comp hγ_ioo.isGeodesicCurveOn, h0mem, ?_⟩
    have hinitial := congrArg (tangentMap (𝓡 (m + 1)) (𝓡 (m + 1)) f) hγ_ioo.initial_eq
    calc TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) ((f ∘ γ) 0)
          (Manifold.curveVelocityWithin (𝓡 (m + 1)) (f ∘ γ) (Set.Ioo (-1 : ℝ) 2) 0)
        = Manifold.curveVelocityLiftWithin (𝓡 (m + 1)) (f ∘ γ) (Set.Ioo (-1 : ℝ) 2) 0 :=
            (Manifold.curveVelocityLiftWithin_apply (I := 𝓡 (m + 1))
              (f ∘ γ) (Set.Ioo (-1 : ℝ) 2) 0).symm
      _ = tangentMap (𝓡 (m + 1)) (𝓡 (m + 1)) f
            (Manifold.curveVelocityLiftWithin (𝓡 (m + 1)) γ (Set.Ioo (-1 : ℝ) 2) 0) :=
            (Manifold.tangentMap_curveVelocityLiftWithin (hf.mdifferentiableAt (γ 0))
              (hγ_ioo.isGeodesicCurveOn.mdifferentiableOn 0 h0mem)
              (hγ_ioo.isGeodesicCurveOn.uniqueDiffOn 0 h0mem).uniqueMDiffWithinAt).symm
      _ = tangentMap (𝓡 (m + 1)) (𝓡 (m + 1)) f
            (TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) p v) := by
            simpa only [Manifold.curveVelocityLiftWithin_apply] using hinitial
      _ = TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (f p)
            (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f p v) :=
            TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)
  have heq1 := (hfγ.eqOn_maximalGeodesic h1mem).symm
  rw [Manifold.riemannianExp_def, Manifold.riemannianExp_def]
  exact heq1

/-- Helper: a hyperbolic ball of radius `s` around `p` is the exponential image of `ball 0 s`
and is open. -/
private theorem hypBall_eq_exp_image (p : HypSpace m) (s : ℝ) :
    {y : HypSpace m | hypDist p y < s} =
      Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) p '' Metric.ball 0 s ∧
    IsOpen {y : HypSpace m | hypDist p y < s} := by
  obtain ⟨Φ, hΦcoe, hΦdist⟩ := exists_hypExpDiffeo p
  have heq : {y : HypSpace m | hypDist p y < s} =
      Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) p '' Metric.ball 0 s := by
    ext y
    constructor
    · intro hy
      refine ⟨Φ.symm y, ?_, by rw [← hΦcoe, Φ.apply_symm_apply]⟩
      rw [mem_ball_zero_iff, ← hΦdist (Φ.symm y), ← hΦcoe, Φ.apply_symm_apply]
      exact hy
    · rintro ⟨v, hv, rfl⟩
      rw [Set.mem_ofPred_eq, hΦdist]
      exact mem_ball_zero_iff.mp hv
  refine ⟨heq, ?_⟩
  rw [heq, (funext hΦcoe).symm]
  exact Φ.toHomeomorph.isOpenMap _ Metric.isOpen_ball

omit [CompactSpace M] in
/-- Helper: a local Riemannian isometry `cov` maps a small hyperbolic ball around `p` bijectively
onto the normal ball around `cov p`. -/
private theorem hypBall_image_and_injOn
    {g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)} {cov : HypSpace m → WithMetric g.metric}
    (hloc : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) cov)
    {r : ℝ} (p : HypSpace m)
    (hnorm : Manifold.IsNormalDomain (𝓡 (m + 1)) (WithMetric g.metric) (cov p) (Metric.ball 0 r)) :
    cov '' {y : HypSpace m | hypDist p y < r} =
      Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) (cov p) '' Metric.ball 0 r ∧
    Set.InjOn cov {y : HypSpace m | hypDist p y < r} := by
  have hU_eq := (hypBall_eq_exp_image p r).1
  obtain ⟨e, he⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv p
  constructor
  · rw [hU_eq, Set.image_image]
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      dsimp only
      rw [isLocalRiemannianIsometry_riemannianExp_comp hloc p v]
      refine ⟨e v, ?_, by rw [he v]⟩
      rw [mem_ball_zero_iff, e.norm_map]
      exact mem_ball_zero_iff.mp hv
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e.symm w, ?_, ?_⟩
      · rw [mem_ball_zero_iff, e.symm.norm_map]
        exact mem_ball_zero_iff.mp hw
      · dsimp only
        rw [isLocalRiemannianIsometry_riemannianExp_comp hloc p (e.symm w), ← he,
          e.apply_symm_apply]
  · intro y₁ hy₁ y₂ hy₂ hEq
    rw [hU_eq] at hy₁ hy₂
    obtain ⟨v₁, hv₁, rfl⟩ := hy₁
    obtain ⟨v₂, hv₂, rfl⟩ := hy₂
    rw [isLocalRiemannianIsometry_riemannianExp_comp hloc p v₁,
      isLocalRiemannianIsometry_riemannianExp_comp hloc p v₂] at hEq
    have h1 : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov p v₁ ∈ Metric.ball 0 r := by
      rw [← he, mem_ball_zero_iff, e.norm_map]
      exact mem_ball_zero_iff.mp hv₁
    have h2 : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov p v₂ ∈ Metric.ball 0 r := by
      rw [← he, mem_ball_zero_iff, e.norm_map]
      exact mem_ball_zero_iff.mp hv₂
    rw [hloc.mfderiv_injective p (hnorm.injOn h1 h2 hEq)]

omit [CompactSpace M] in
/-- Helper: distinct preimages of `q` have disjoint `(r / 2)`-balls, and those balls exhaust
`cov ⁻¹' ball q (r / 2)`. -/
private theorem hypCoverMap_balls_disjoint_and_exhaust
    {g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)} {cov : HypSpace m → WithMetric g.metric}
    (hloc : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) cov)
    [T3Space (WithMetric g.metric)] [ConnectedSpace (WithMetric g.metric)]
    {r : ℝ} (hr : 0 < r)
    (hnorm : ∀ y : WithMetric g.metric,
      Manifold.IsNormalDomain (𝓡 (m + 1)) (WithMetric g.metric) y (Metric.ball 0 r))
    (q : WithMetric g.metric) :
    let _ : MetricSpace (WithMetric g.metric) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (WithMetric g.metric)
    Pairwise (Disjoint on fun p : cov ⁻¹' {q} ↦ {y : HypSpace m | hypDist p.1 y < r / 2}) ∧
    cov ⁻¹' Metric.ball q (r / 2) ⊆
      ⋃ p : cov ⁻¹' {q}, {y : HypSpace m | hypDist p.1 y < r / 2} := by
  let _ : MetricSpace (WithMetric g.metric) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (WithMetric g.metric)
  constructor
  · intro p₁ p₂ hne'
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne'
    ext1
    have hdist : hypDist p₁.1 p₂.1 < r := by
      have htri := hypDist_triangle p₁.1 y p₂.1
      rw [hypDist_comm y p₂.1] at htri
      linarith [show hypDist p₁.1 y < r / 2 from hy₁, show hypDist p₂.1 y < r / 2 from hy₂]
    obtain ⟨Φ, hΦcoe, hΦdist⟩ := exists_hypExpDiffeo p₁.1
    set v := Φ.symm p₂.1
    have hv_exp : Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) p₁.1 v = p₂.1 := by
      rw [← hΦcoe, Φ.apply_symm_apply]
    have hv_norm : ‖v‖ < r := by
      rw [← hΦdist v, hv_exp]
      exact hdist
    have hcovv := isLocalRiemannianIsometry_riemannianExp_comp hloc p₁.1 v
    rw [hv_exp] at hcovv
    obtain ⟨e, he⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv p₁.1
    have h0eq : Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) (cov p₁.1)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov p₁.1 v) =
        Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) (cov p₁.1) 0 := by
      rw [← hcovv, show cov p₂.1 = q from p₂.2, show cov p₁.1 = q from p₁.2,
        Manifold.riemannianExp_zero]
    have hdv_mem : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov p₁.1 v ∈ Metric.ball 0 r := by
      rw [← he, mem_ball_zero_iff, e.norm_map]
      exact hv_norm
    have hdv0 : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov p₁.1 v = 0 :=
      (hnorm (cov p₁.1)).injOn hdv_mem (Metric.mem_ball_self hr) h0eq
    have hv0 : v = 0 := hloc.mfderiv_injective p₁.1 (hdv0.trans (map_zero _).symm)
    rw [← hv_exp, hv0, Manifold.riemannianExp_zero]
  · intro y hy
    have hdist : dist (cov y) q < r / 2 := by
      simpa [Metric.mem_ball, dist_comm] using hy
    have hqmem : q ∈ Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) (cov y) ''
        Metric.ball 0 (r / 2) := by
      rw [(hnorm (cov y)).image_riemannianExp_ball (Metric.ball_subset_ball (by linarith)),
        Metric.mem_eball', edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).2 hdist
    obtain ⟨u, hu, huq⟩ := hqmem
    obtain ⟨e, he⟩ := hloc.exists_linearIsometryEquiv_eq_mfderiv y
    set v := e.symm u
    set p := Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) y v
    have hpq : cov p = q := by
      rw [isLocalRiemannianIsometry_riemannianExp_comp hloc y v, ← he, e.apply_symm_apply, huq]
    refine Set.mem_iUnion.mpr ⟨⟨p, hpq⟩, ?_⟩
    obtain ⟨_, _, hΦdist⟩ := exists_hypExpDiffeo y
    rw [Set.mem_ofPred_eq, hypDist_comm, hΦdist, show ‖v‖ = ‖u‖ from e.symm.norm_map u]
    exact mem_ball_zero_iff.mp hu

/-- The Killing–Hopf map `hypCoverMap g x₀ L` is a covering map onto `WithMetric g.metric`. -/
theorem isCoveringMap_hypCoverMap
    (g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) (x₀ : WithMetric g.metric)
    (L : TangentSpace (𝓡 (m + 1)) (hypOrigin m) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (m + 1)) x₀) :
    IsCoveringMap (hypCoverMap g x₀ L) := by
  let cov := hypCoverMap g x₀ L
  have hloc : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) cov :=
    isLocalRiemannianIsometry_hypCoverMap g x₀ L
  have _ : T3Space (WithMetric g.metric) := (WithMetric.homeomorph g.metric).symm.t3Space
  have _ : ConnectedSpace (WithMetric g.metric) :=
    (WithMetric.homeomorph g.metric).connectedSpace_iff.mpr ‹ConnectedSpace M›
  let _ : MetricSpace (WithMetric g.metric) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (WithMetric g.metric)
  have hsurj : Function.Surjective cov := by
    intro q
    obtain ⟨w, hw⟩ := Manifold.surjective_riemannianExp_of_compactSpace (I := 𝓡 (m + 1)) x₀ q
    exact ⟨hypExpOriginDiffeo m (L.symm w), by
      simp only [cov, hypCoverMap, Diffeomorph.symm_apply_apply,
        LinearIsometryEquiv.apply_symm_apply, hw]⟩
  have hlocDiffeo : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ cov :=
    isLocalDiffeomorph_of_mfderiv_eq hloc.contMDiff (by simp) fun x ↦
      hloc.isInvertible_mfderiv x
  have hopenCov : IsOpenMap cov := hlocDiffeo.isLocalHomeomorph.isOpenMap
  obtain ⟨r, hr, U, -, hUuniv, hnormU⟩ :=
    IsCompact.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := 𝓡 (m + 1))
      (M := WithMetric g.metric) isCompact_univ
  have hnorm : ∀ q ∈ (Set.univ : Set (WithMetric g.metric)),
      Manifold.IsNormalDomain (𝓡 (m + 1)) (WithMetric g.metric) q (Metric.ball 0 r) :=
    fun q hq ↦ hnormU q (hUuniv hq)
  intro q
  have hqnorm : Manifold.IsNormalDomain (𝓡 (m + 1)) (WithMetric g.metric) q (Metric.ball 0 r) :=
    hnorm q (Set.mem_univ q)
  have hqhalf : Manifold.IsNormalDomain (𝓡 (m + 1)) (WithMetric g.metric) q
      (Metric.ball 0 (r / 2)) :=
    hqnorm.ball (Metric.ball_subset_ball (by linarith)) (half_pos hr)
  set V : Set (WithMetric g.metric) := Metric.ball q (r / 2)
  have hV_eq : V = Manifold.riemannianExp (𝓡 (m + 1)) (WithMetric g.metric) q ''
      Metric.ball 0 (r / 2) := by
    rw [hqnorm.image_riemannianExp_ball (Metric.ball_subset_ball (by linarith))]
    ext y
    simp only [V, Metric.mem_ball, Metric.mem_eball', edist_dist]
    rw [dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).symm
  have _ : Nonempty (cov ⁻¹' {q}) := by
    obtain ⟨p, hp⟩ := hsurj q
    exact ⟨⟨p, hp⟩⟩
  have _ : Nonempty (WithMetric g.metric → HypSpace m) := ⟨fun _ ↦ hypOrigin m⟩
  have _ : DiscreteTopology (cov ⁻¹' {q}) :=
    (IsDiscrete.of_openPartialHomeomorph cov subset_rfl fun p _ ↦ by
      obtain ⟨e, he1, he2⟩ := hlocDiffeo.isLocalHomeomorph p
      exact ⟨e, he1, he2.symm⟩).1
  set U : (cov ⁻¹' {q}) → Set (HypSpace m) := fun p ↦ {y : HypSpace m | hypDist p.1 y < r / 2}
  have hU_open : ∀ p : cov ⁻¹' {q}, IsOpen (U p) := fun p ↦ (hypBall_eq_exp_image p.1 (r / 2)).2
  have hU_im_inj : ∀ p : cov ⁻¹' {q}, cov '' U p = V ∧ (U p).InjOn cov := by
    rintro ⟨p, hp⟩
    have hpq : cov p = q := hp
    have hphalf : Manifold.IsNormalDomain (𝓡 (m + 1)) (WithMetric g.metric) (cov p)
        (Metric.ball 0 (r / 2)) := by
      rw [hpq]; exact hqhalf
    obtain ⟨him, hinj⟩ := hypBall_image_and_injOn hloc p hphalf
    refine ⟨?_, hinj⟩
    rw [him, hpq, ← hV_eq]
  obtain ⟨hdisj, hexh⟩ := hypCoverMap_balls_disjoint_and_exhaust hloc hr
    (fun y ↦ hnorm y (Set.mem_univ y)) q
  refine IsEvenlyCovered.of_trivialization (t := Metric.isOpen_ball.trivializationDiscrete U V
    (fun p W hWV ↦ ⟨fun hW ↦ (hW.preimage hloc.contMDiff.continuous).inter (hU_open p), fun hW ↦ by
      have hIm : cov '' (cov ⁻¹' W ∩ U p) = W := by
        rw [Set.image_preimage_inter, (hU_im_inj p).1, Set.inter_eq_left.mpr hWV]
      rw [← hIm]
      exact hopenCov _ hW⟩)
    (fun p ↦ (hU_im_inj p).2)
    (fun p ↦ by rw [← (hU_im_inj p).1]; exact Set.surjOn_image cov (U p))
    hdisj hexh) (Metric.mem_ball_self (half_pos hr))

omit [CompactSpace M] in
/-- Every deck homeomorphism of a local Riemannian isometry `HypSpace m → WithMetric g.metric`
is the action of a unique element of `LorentzGroup m`. -/
theorem existsUnique_lorentzGroup_of_deck
    {g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)} {cov : HypSpace m → WithMetric g.metric}
    (hcov : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) cov)
    (γ : HypSpace m ≃ₜ HypSpace m) (hγ : cov ∘ γ = cov) :
    ∃! A : LorentzGroup m, ∀ x : HypSpace m, γ x = A • x := by
  have hlocCov : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ cov :=
    isLocalDiffeomorph_of_mfderiv_eq hcov.contMDiff (by simp) fun x ↦ hcov.isInvertible_mfderiv x
  have hγsymm : cov ∘ γ.symm = cov := by
    funext x
    have := congrFun hγ (γ.symm x)
    simpa using this.symm
  have hcont_γ : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ γ := fun x ↦
    ((hγ ▸ hlocCov x).of_comp_left (hlocCov (γ x)) γ.continuous.continuousAt).contMDiffAt
  have hcont_symm : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ γ.symm := fun x ↦
    ((hγsymm ▸ hlocCov x).of_comp_left (hlocCov (γ.symm x))
      γ.symm.continuous.continuousAt).contMDiffAt
  let γd : HypSpace m ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ HypSpace m :=
    { toEquiv := γ.toEquiv
      contMDiff_toFun := hcont_γ
      contMDiff_invFun := hcont_symm }
  let γiso : RiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) (HypSpace m) (HypSpace m) :=
    { toDiffeomorph := γd
      inner_mfderiv' := fun x u v ↦ by
        have hcomp : ∀ w, mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov (γ x)
            (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) γ x w) =
            mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov x w := by
          intro w
          have hc := mfderiv_comp_apply x (hcov.mdifferentiableAt (γ x))
            (hcont_γ.mdifferentiable (by simp) x) w
          rw [hγ] at hc
          exact hc.symm
        have hinner_tr : ∀ (y₁ y₂ : WithMetric g.metric) (_ : y₁ = y₂)
            (a b : EuclideanSpace ℝ (Fin (m + 1))),
            @inner ℝ (TangentSpace (𝓡 (m + 1)) y₁) _ a b =
              @inner ℝ (TangentSpace (𝓡 (m + 1)) y₂) _ a b := by
          rintro y _ rfl _ _; rfl
        calc ⟪mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) γd x u,
                mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) γd x v⟫_ℝ
            = ⟪mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov (γ x)
                (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) γ x u),
                mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov (γ x)
                (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) γ x v)⟫_ℝ :=
                (hcov.inner_mfderiv (γ x) _ _).symm
          _ = ⟪mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov x u,
                mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) cov x v⟫_ℝ :=
                (congrArg₂
                  (fun a b : TangentSpace (𝓡 (m + 1)) (cov (γ x)) ↦ ⟪a, b⟫_ℝ)
                  (hcomp u) (hcomp v)).trans
                  (hinner_tr (cov (γ x)) (cov x) (congrFun hγ x) _ _)
          _ = ⟪u, v⟫_ℝ := hcov.inner_mfderiv x u v }
  have hdist : ∀ x y : HypSpace m, hypDist (γ x) (γ y) = hypDist x y := by
    intro x y
    have hed_le : ∀ (Φ : RiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) (HypSpace m) (HypSpace m))
        (a b : HypSpace m),
        Manifold.riemannianEDist (𝓡 (m + 1)) (Φ a) (Φ b) ≤
          Manifold.riemannianEDist (𝓡 (m + 1)) a b := by
      intro Φ a b
      apply Manifold.le_riemannianEDist_of_forall_le_pathELength
      intro c hc0 hc1 hc
      have hc' : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 (Φ ∘ c) (Set.Icc 0 1) :=
        (Φ.toDiffeomorph.contMDiff.of_le (by simp)).comp_contMDiffOn hc
      calc Manifold.riemannianEDist (𝓡 (m + 1)) (Φ a) (Φ b)
          ≤ Manifold.pathELength (𝓡 (m + 1)) (Φ ∘ c) 0 1 :=
              Manifold.riemannianEDist_le_pathELength hc'
                (by rw [Function.comp_apply, hc0]) (by rw [Function.comp_apply, hc1]) zero_le_one
        _ = Manifold.pathELength (𝓡 (m + 1)) c 0 1 := Φ.pathELength_comp
    have hed : Manifold.riemannianEDist (𝓡 (m + 1)) (γ x) (γ y) =
        Manifold.riemannianEDist (𝓡 (m + 1)) x y :=
      le_antisymm (hed_le γiso x y) (by
        have h' := hed_le γiso.symm (γ x) (γ y)
        have h1 : γiso.symm (γ x) = x := γiso.symm_apply_apply x
        have h2 : γiso.symm (γ y) = y := γiso.symm_apply_apply y
        rw [h1, h2] at h'
        exact h')
    rw [riemannianEDist_eq_ofReal_hypDist, riemannianEDist_eq_ofReal_hypDist] at hed
    exact (ENNReal.ofReal_eq_ofReal_iff (hypDist_nonneg _ _) (hypDist_nonneg _ _)).mp hed
  obtain ⟨A, hA⟩ := exists_lorentzGroup_of_hypDist_eq γ hdist
  exact ⟨A, hA, fun B hB ↦ LorentzGroup.eq_of_smul_eq fun x ↦ (hB x).symm.trans (hA x)⟩

/-- Cocompactness of the universal covering: there exists `R₀ > 0` such that every point of
`HypSpace m` can be moved by a deck transformation in `LorentzGroup m` into the closed ball of
radius `R₀` around `hypOrigin m`. -/
theorem exists_fundamental_radius
    {g : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)} {cov : HypSpace m → WithMetric g.metric}
    (hloc : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) cov) (hcov : IsCoveringMap cov) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : HypSpace m, ∃ A : LorentzGroup m,
      (∀ z : HypSpace m, cov (A • z) = cov z) ∧ hypDist (A • x) (hypOrigin m) ≤ R₀ := by
  have hopen : IsOpenMap cov := hcov.isOpenMap
  have hsurj : Function.Surjective cov := by
    have _ : ConnectedSpace (WithMetric g.metric) :=
      (WithMetric.homeomorph g.metric).connectedSpace_iff.mpr ‹ConnectedSpace M›
    have hclopen : IsClopen (Set.range cov) := by
      refine ⟨?_, hopen.isOpen_range⟩
      rw [← isOpen_compl_iff]
      rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨_, U, hyU, hU, _, hTriv, hproj⟩ := hcov y
      have hdisj : Disjoint U (Set.range cov) := by
        rw [Set.disjoint_left]
        rintro z hzU ⟨e, rfl⟩
        have hmem : e ∈ cov ⁻¹' U := hzU
        set pt := hTriv ⟨e, hmem⟩
        set e' := (hTriv.symm (⟨y, hyU⟩, pt.2)).1
        have he' : cov e' = y := by
          have := hproj (hTriv.symm (⟨y, hyU⟩, pt.2))
          simpa using this.symm
        exact hy ⟨e', he'⟩
      exact Filter.mem_of_superset (hU.mem_nhds hyU) hdisj.subset_compl_right
    exact Set.range_eq_univ.mp (hclopen.eq_univ ⟨cov (hypOrigin m), Set.mem_range_self _⟩)
  let B : ℕ → Set (HypSpace m) := fun n ↦ {z : HypSpace m | hypDist (hypOrigin m) z < n + 1}
  have hB_open : ∀ n, IsOpen (B n) := fun n ↦ (hypBall_eq_exp_image (hypOrigin m) (n + 1)).2
  have hcover : (Set.univ : Set (WithMetric g.metric)) ⊆ ⋃ n : ℕ, cov '' B n := by
    intro y _
    obtain ⟨z, rfl⟩ := hsurj y
    refine Set.mem_iUnion.mpr ⟨Nat.floor (hypDist (hypOrigin m) z), z, ?_, rfl⟩
    exact Nat.lt_floor_add_one (hypDist (hypOrigin m) z)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun n ↦ cov '' B n)
    (fun n ↦ hopen _ (hB_open n)) hcover
  let N : ℕ := s.sup id
  refine ⟨(N : ℝ) + 1, by positivity, fun x ↦ ?_⟩
  have hmem := hs (Set.mem_univ (cov x))
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨n, hns, z, hzB, hcovz⟩ := hmem
  obtain ⟨γ, hγx, hγcov⟩ :=
    IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace hcov hcov rfl hcovz
  obtain ⟨A, hA, -⟩ := existsUnique_lorentzGroup_of_deck hloc γ hγcov
  refine ⟨A, fun w ↦ by rw [← hA w]; exact congrFun hγcov w, ?_⟩
  rw [← hA x, hγx, hypDist_comm]
  have hnN : n ≤ N := Finset.le_sup (f := id) hns
  have hzlt : hypDist (hypOrigin m) z < (n : ℝ) + 1 := hzB
  have hle : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnN 1
  linarith

/-! ### Part 3: Equivariant Bi-Lipschitz Lift Between Two Hyperbolic Metrics -/

/-- Bundled data of a smooth equivariant bi-Lipschitz lift between universal covers of two
hyperbolic metrics on a compact connected manifold `M` modeled on `𝓡 (m + 1)`. -/
structure EquivariantLift (g₁ g₂ : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) where
  /-- Universal covering map for `g₁`. -/
  cov₁ : HypSpace m → WithMetric g₁.metric
  /-- Universal covering map for `g₂`. -/
  cov₂ : HypSpace m → WithMetric g₂.metric
  /-- `cov₁` is a local Riemannian isometry. -/
  isLocalIso₁ : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) cov₁
  /-- `cov₂` is a local Riemannian isometry. -/
  isLocalIso₂ : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) cov₂
  /-- `cov₁` is a covering map. -/
  isCov₁ : IsCoveringMap cov₁
  /-- `cov₂` is a covering map. -/
  isCov₂ : IsCoveringMap cov₂
  /-- Smooth diffeomorphism lifting `id : (M, g₁) → (M, g₂)`. -/
  lift : HypSpace m ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ HypSpace m
  /-- The lift covers the tautological diffeomorphism `WithMetric g₁.metric → WithMetric g₂.metric`.
  -/
  covers : ∀ x : HypSpace m,
    cov₂ (lift x) = WithMetric.diffeomorphWithMetric g₁.metric g₂.metric ∞ (cov₁ x)
  /-- Conjugation homomorphism on deck transformations (forward). -/
  deckMap : ∀ A : LorentzGroup m, (∀ x, cov₁ (A • x) = cov₁ x) →
    ∃ B : LorentzGroup m, (∀ y, cov₂ (B • y) = cov₂ y) ∧ ∀ x, lift (A • x) = B • lift x
  /-- Conjugation homomorphism on deck transformations (backward). -/
  deckMapSymm : ∀ B : LorentzGroup m, (∀ y, cov₂ (B • y) = cov₂ y) →
    ∃ A : LorentzGroup m, (∀ x, cov₁ (A • x) = cov₁ x) ∧ ∀ y, lift.symm (B • y) = A • lift.symm y
  /-- Global bi-Lipschitz constant `K ≥ 1`. -/
  lipConst : ℝ
  /-- `1 ≤ lipConst`. -/
  one_le_lipConst : 1 ≤ lipConst
  /-- Upper Lipschitz bound for `lift`. -/
  dist_lift_le : ∀ x y : HypSpace m, hypDist (lift x) (lift y) ≤ lipConst * hypDist x y
  /-- Upper Lipschitz bound for `lift.symm`. -/
  dist_liftSymm_le : ∀ x y : HypSpace m,
    hypDist (lift.symm x) (lift.symm y) ≤ lipConst * hypDist x y

/-- Helper: a smooth map `f : HypSpace m → HypSpace m` with uniformly bounded differential
`‖df_x v‖ ≤ K ‖v‖` is `K`-Lipschitz for `hypDist`. -/
private theorem hypDist_le_of_norm_mfderiv_le {f : HypSpace m → HypSpace m}
    (hf : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ f) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ (x : HypSpace m) (v : TangentSpace (𝓡 (m + 1)) x),
      ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f x v‖ ≤ K * ‖v‖)
    (x y : HypSpace m) :
    hypDist (f x) (f y) ≤ K * hypDist x y := by
  obtain ⟨Φ, hΦcoe, hΦdist⟩ := exists_hypExpDiffeo x
  set v := Φ.symm y
  have hv_exp : Manifold.riemannianExp (𝓡 (m + 1)) (HypSpace m) x v = y := by
    rw [← hΦcoe, Φ.apply_symm_apply]
  have hv_norm : ‖v‖ = hypDist x y := by
    rw [← hΦdist v, hv_exp]
  let _ : MetricSpace (HypSpace m) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (HypSpace m)
  have _ : CompleteSpace (HypSpace m) := hypSpace_completeSpace_of_riemannianMetric m
  set γ : ℝ → HypSpace m := Manifold.maximalGeodesic (𝓡 (m + 1)) (HypSpace m) x v
  have hγ : Manifold.IsGeodesicCurveOnFrom (𝓡 (m + 1)) γ Set.univ x v :=
    Manifold.isGeodesicCurveOnFrom_maximalGeodesic_univ x v
  have hγ0 : γ 0 = x := hγ.base_eq
  have hγ1 : γ 1 = y := by
    change Manifold.maximalGeodesic (𝓡 (m + 1)) (HypSpace m) x v 1 = y
    rw [← Manifold.riemannianExp_def]
    exact hv_exp
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 γ (Set.Icc 0 1) :=
    (hγ.isGeodesicCurveOn.contMDiffOn.mono (Set.subset_univ _)).of_le (by norm_num)
  have hfγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 (f ∘ γ) (Set.Icc 0 1) :=
    (hf.of_le (by simp)).comp_contMDiffOn hγ_smooth
  have hvel_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (f ∘ γ) t 1‖ₑ ≤ ENNReal.ofReal (K * hypDist x y) := by
    intro t _
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t :=
      (hγ.isGeodesicCurveOn.contMDiffOn.contMDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ t))).mdifferentiableAt (by norm_num)
    have hf_md : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) f (γ t) :=
      hf.mdifferentiable (by simp) (γ t)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (f ∘ γ) t 1 =
        mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1) :=
      mfderiv_comp_apply t hf_md hγ_md 1
    rw [← ofReal_norm]
    have hnorm_eq : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (f ∘ γ) t 1‖ =
        ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1)‖ :=
      congrArg norm hcomp
    rw [hnorm_eq]
    apply ENNReal.ofReal_le_ofReal
    refine (hbound (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1)).trans ?_
    have hspeed : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1‖ = ‖v‖ := by
      have hsp := hγ.isGeodesicCurveOn.norm_curveVelocityWithin_eq isPreconnected_univ
        (Set.mem_univ t) (Set.mem_univ 0)
      rw [Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem,
        Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem] at hsp
      have hcast : ∀ (a b : HypSpace m) (h : a = b) (u : TangentSpace (𝓡 (m + 1)) a),
          ‖cast (congrArg (TangentSpace (𝓡 (m + 1))) h) u‖ = ‖u‖ := by
        rintro a _ rfl u
        rfl
      have h0norm : ‖Manifold.curveVelocity (𝓡 (m + 1)) γ 0‖ = ‖v‖ := by
        rw [← hγ.velocity_eq, hcast _ _ hγ.base_eq,
          Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem]
      have ht_eq : Manifold.curveVelocity (𝓡 (m + 1)) γ t =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1 :=
        Manifold.curveVelocity_apply
      rw [← ht_eq]
      exact hsp.trans h0norm
    rw [hspeed, hv_norm]
  have hed : Manifold.riemannianEDist (𝓡 (m + 1)) (f x) (f y) ≤
      ENNReal.ofReal (K * hypDist x y) := by
    calc Manifold.riemannianEDist (𝓡 (m + 1)) (f x) (f y)
        ≤ Manifold.pathELength (𝓡 (m + 1)) (f ∘ γ) 0 1 :=
            Manifold.riemannianEDist_le_pathELength hfγ_smooth
              (by rw [Function.comp_apply, hγ0]) (by rw [Function.comp_apply, hγ1]) zero_le_one
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (f ∘ γ) t 1‖ₑ :=
            Manifold.pathELength_eq_lintegral_mfderiv_Ioo
      _ ≤ ∫⁻ _t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (K * hypDist x y) :=
            MeasureTheory.setLIntegral_mono' measurableSet_Ioo hvel_const
      _ = ENNReal.ofReal (K * hypDist x y) := by
            rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo]
            norm_num
  rw [riemannianEDist_eq_ofReal_hypDist] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (hypDist_nonneg x y))).mp hed

/-- Helper: a smooth `HypSpace m → HypSpace m` map that is equivariant with respect to a
cocompact deck group in `LorentzGroup m` has uniformly bounded differential. -/
private theorem exists_norm_mfderiv_le_of_equivariant
    {f : HypSpace m → HypSpace m} (hf : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ f)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (heq : ∀ x : HypSpace m, ∃ A B : LorentzGroup m,
      hypDist (A • x) (hypOrigin m) ≤ R₀ ∧ ∀ z : HypSpace m, f (A • z) = B • f z) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : HypSpace m) (v : TangentSpace (𝓡 (m + 1)) x),
      ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f x v‖ ≤ K * ‖v‖ := by
  let gE : EuclideanSpace ℝ (Fin (m + 1)) → HypSpace m :=
    f ∘ WithMetric.toWithMetric (hypMetric m)
  have hgE : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡 (m + 1)) ∞ gE Set.univ :=
    (hf.comp WithMetric.contMDiff_toWithMetric).contMDiffOn
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡 (m + 1)) gE p.1 p.2‖) := by
    rw [← continuousOn_univ, ← Set.univ_prod_univ]
    exact hgE.continuousOn_norm_mfderiv_apply (by simp) isOpen_univ
  let S : Set (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
    Metric.closedBall 0 (Real.sinh R₀) ×ˢ Metric.closedBall 0 (Real.cosh R₀)
  have hS_compact : IsCompact S :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hS_nonempty : S.Nonempty :=
    ⟨(0, 0), Metric.mem_closedBall_self (Real.sinh_nonneg_iff.mpr hR₀.le),
      Metric.mem_closedBall_self (Real.cosh_pos R₀).le⟩
  obtain ⟨p₀, _, hp₀⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont.continuousOn
  set M₁ : ℝ := ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡 (m + 1)) gE p₀.1 p₀.2‖
  refine ⟨max 1 M₁, le_max_left 1 M₁, fun x v ↦ ?_⟩
  obtain ⟨A, B, hAx, hAB⟩ := heq x
  set y : HypSpace m := A.toIsom x
  have hy_eq : y = A • x := LorentzGroup.toIsom_apply A x
  set w : TangentSpace (𝓡 (m + 1)) y := mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) A.toIsom x v
  have hwnorm : ‖w‖ = ‖v‖ := A.toIsom.norm_mfderiv x v
  have hfeq : f ∘ (A.toIsom : HypSpace m → HypSpace m) =
      (B.toIsom : HypSpace m → HypSpace m) ∘ f := by
    funext z
    simpa only [Function.comp_apply, LorentzGroup.toIsom_apply] using hAB z
  have hfnorm : ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f x v‖ =
      ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f y w‖ := by
    have hL : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (f ∘ (A.toIsom : HypSpace m → HypSpace m)) x v =
        mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f y w :=
      mfderiv_comp_apply x (hf.mdifferentiable (by simp) y) (A.toIsom.mdifferentiableAt x) v
    have hR : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) ((B.toIsom : HypSpace m → HypSpace m) ∘ f) x v =
        mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) B.toIsom (f x)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f x v) :=
      mfderiv_comp_apply x (B.toIsom.mdifferentiableAt (f x)) (hf.mdifferentiable (by simp) x) v
    have hcongr := congrArg
      (fun h : HypSpace m → HypSpace m ↦ ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) h x v‖) hfeq
    rw [hL, hR, B.toIsom.norm_mfderiv] at hcongr
    exact hcongr.symm
  rw [hfnorm, ← hwnorm]
  by_cases hw0 : ‖w‖ = 0
  · have hwz : w = 0 := norm_eq_zero.mp hw0
    simp [hwz]
  have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
  set u : TangentSpace (𝓡 (m + 1)) y := (‖w‖⁻¹) • w
  have hunorm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos), inv_mul_cancel₀ hw0]
  have hy_euclid : ‖y.ofWithMetric‖ ≤ Real.sinh R₀ := by
    have hd : Real.arsinh ‖y.ofWithMetric‖ ≤ R₀ := by
      rw [← hypDist_hypOrigin y, hypDist_comm, hy_eq]
      exact hAx
    calc ‖y.ofWithMetric‖ = Real.sinh (Real.arsinh ‖y.ofWithMetric‖) := (Real.sinh_arsinh _).symm
      _ ≤ Real.sinh R₀ := Real.sinh_le_sinh.mpr hd
  have hy_time : hypTime y.ofWithMetric ≤ Real.cosh R₀ := by
    have hsq : hypTime y.ofWithMetric ^ 2 ≤ Real.cosh R₀ ^ 2 := by
      rw [hypTime_sq, Real.cosh_sq]
      nlinarith [norm_nonneg y.ofWithMetric, Real.sinh_nonneg_iff.mpr hR₀.le]
    nlinarith [hypTime_pos y.ofWithMetric, Real.cosh_pos R₀]
  set uE : EuclideanSpace ℝ (Fin (m + 1)) := tangentSpaceCastModel (𝓡 (m + 1)) y u
  have hu_euclid : ‖uE‖ ≤ Real.cosh R₀ := by
    have h1 := euclid_norm_div_hypTime_le_hypSpace_norm y u
    rw [hunorm] at h1
    have h2 : ‖uE‖ ≤ hypTime y.ofWithMetric := (div_le_one (hypTime_pos y.ofWithMetric)).mp h1
    exact h2.trans hy_time
  have hmemS : (y.ofWithMetric, uE) ∈ S :=
    ⟨mem_closedBall_zero_iff.mpr hy_euclid, mem_closedBall_zero_iff.mpr hu_euclid⟩
  have hmf_eq : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f y u =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡 (m + 1)) gE y.ofWithMetric uE := by
    have hc := mfderiv_comp_apply y.ofWithMetric
      (hf.mdifferentiable (by simp) (WithMetric.toWithMetric (hypMetric m) y.ofWithMetric))
      (WithMetric.hasMFDerivAt_toWithMetric y.ofWithMetric).mdifferentiableAt uE
    have hto : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (WithMetric.toWithMetric (hypMetric m))
        y.ofWithMetric uE = u := by
      rw [show (uE : TangentSpace (𝓡 (m + 1)) y.ofWithMetric) =
          mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) WithMetric.ofWithMetric y u from
        (WithMetric.mfderiv_ofWithMetric_apply y u).symm]
      exact WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric y u
    rw [hto] at hc
    exact hc.symm
  have hbound_u : ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f y u‖ ≤ max 1 M₁ := by
    rw [hmf_eq]
    exact (hp₀ hmemS).trans (le_max_right 1 M₁)
  have hscale : w = ‖w‖ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hw0, one_smul]
  calc ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f y w‖
      = ‖w‖ * ‖mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) f y u‖ := by
          conv_lhs => rw [hscale, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hwpos]
    _ ≤ ‖w‖ * max 1 M₁ := mul_le_mul_of_nonneg_left hbound_u hwpos.le
    _ = max 1 M₁ * ‖w‖ := mul_comm _ _

/-- **Existence of an equivariant bi-Lipschitz lift.** Given any two hyperbolic metrics `g₁, g₂`
on a compact connected smooth manifold `M` modeled on `𝓡 (m + 1)`, there exist universal covering
maps `cov₁, cov₂` from `HypSpace m` and a smooth equivariant bi-Lipschitz diffeomorphism
`lift : HypSpace m ≃ₘ^∞ HypSpace m` covering the identity on `M`. -/
theorem exists_equivariant_bilipschitz_lift
    (g₁ g₂ : HyperbolicMetric (I := 𝓡 (m + 1)) (M := M)) :
    Nonempty (EquivariantLift g₁ g₂) := by
  have _ : T2Space (WithMetric g₁.metric) := (WithMetric.homeomorph g₁.metric).symm.t2Space
  have _ : T2Space (WithMetric g₂.metric) := (WithMetric.homeomorph g₂.metric).symm.t2Space
  let x₀ : M := Classical.arbitrary M
  let x₁ : WithMetric g₁.metric := WithMetric.toWithMetric g₁.metric x₀
  let x₂ : WithMetric g₂.metric := WithMetric.toWithMetric g₂.metric x₀
  obtain ⟨L₁⟩ := exists_tangentLinearIsometry g₁ x₁
  obtain ⟨L₂⟩ := exists_tangentLinearIsometry g₂ x₂
  let cov₁ := hypCoverMap g₁ x₁ L₁
  let cov₂ := hypCoverMap g₂ x₂ L₂
  have hloc₁ : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) cov₁ :=
    isLocalRiemannianIsometry_hypCoverMap g₁ x₁ L₁
  have hloc₂ : IsLocalRiemannianIsometry (𝓡 (m + 1)) (𝓡 (m + 1)) cov₂ :=
    isLocalRiemannianIsometry_hypCoverMap g₂ x₂ L₂
  have hcov₁ : IsCoveringMap cov₁ := isCoveringMap_hypCoverMap g₁ x₁ L₁
  have hcov₂ : IsCoveringMap cov₂ := isCoveringMap_hypCoverMap g₂ x₂ L₂
  let ι : WithMetric g₁.metric ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ WithMetric g₂.metric :=
    WithMetric.diffeomorphWithMetric g₁.metric g₂.metric ∞
  have hcov₁' : IsCoveringMap (ι ∘ cov₁) := hcov₁.homeomorph_comp ι.toHomeomorph
  have h0 : (hypExpOriginDiffeo m).symm (hypOrigin m) = 0 := by
    apply (hypExpOriginDiffeo m).injective
    change hypExpOriginDiffeo m ((hypExpOriginDiffeo m).symm (hypOrigin m)) =
      hypExpOriginDiffeo m 0
    rw [(hypExpOriginDiffeo m).apply_symm_apply, coe_hypExpOriginDiffeo,
      Manifold.riemannianExp_zero]
  have hcov₁0 : (ι ∘ cov₁) (hypOrigin m) = x₂ := by
    simp only [Function.comp_apply, cov₁, hypCoverMap, h0, map_zero, Manifold.riemannianExp_zero,
      ι, WithMetric.diffeomorphWithMetric_apply, x₁, x₂]
  have hcov₂0 : cov₂ (hypOrigin m) = x₂ := by
    simp only [cov₂, hypCoverMap, h0, map_zero, Manifold.riemannianExp_zero]
  obtain ⟨hhomeo, _, hcomp⟩ :=
    IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace hcov₁' hcov₂ hcov₁0 hcov₂0
  have hlocD₁ : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ cov₁ :=
    isLocalDiffeomorph_of_mfderiv_eq hloc₁.contMDiff (by simp) fun x ↦ hloc₁.isInvertible_mfderiv x
  have hlocD₂ : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ cov₂ :=
    isLocalDiffeomorph_of_mfderiv_eq hloc₂.contMDiff (by simp) fun x ↦ hloc₂.isInvertible_mfderiv x
  have hlocD₁' : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (ι ∘ cov₁) :=
    fun x ↦ (hlocD₁ x).comp (hg := ι.isLocalDiffeomorph (cov₁ x))
  have hcomp_symm : (ι ∘ cov₁) ∘ hhomeo.symm = cov₂ := by
    funext y
    have := congrFun hcomp (hhomeo.symm y)
    simpa using this.symm
  have hcont_lift : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ hhomeo := fun x ↦
    ((hcomp ▸ hlocD₁' x).of_comp_left (hlocD₂ (hhomeo x))
      hhomeo.continuous.continuousAt).contMDiffAt
  have hcont_symm : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ hhomeo.symm := fun y ↦
    ((hcomp_symm ▸ hlocD₂ y).of_comp_left (hlocD₁' (hhomeo.symm y))
      hhomeo.symm.continuous.continuousAt).contMDiffAt
  let lift : HypSpace m ≃ₘ^∞⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ HypSpace m :=
    { toEquiv := hhomeo.toEquiv
      contMDiff_toFun := hcont_lift
      contMDiff_invFun := hcont_symm }
  have hcovers : ∀ x, cov₂ (lift x) = ι (cov₁ x) := fun x ↦ congrFun hcomp x
  have hdeckMap : ∀ A : LorentzGroup m, (∀ x, cov₁ (A • x) = cov₁ x) →
      ∃ B : LorentzGroup m, (∀ y, cov₂ (B • y) = cov₂ y) ∧ ∀ x, lift (A • x) = B • lift x := by
    intro A hA
    let γ : HypSpace m ≃ₜ HypSpace m :=
      hhomeo.symm.trans (A.toIsom.toDiffeomorph.toHomeomorph.trans hhomeo)
    have hγ_apply : ∀ y, γ y = lift (A • lift.symm y) := fun y ↦ by
      change hhomeo (A.toIsom (hhomeo.symm y)) = hhomeo (A • hhomeo.symm y)
      rw [LorentzGroup.toIsom_apply]
    have hγcov : cov₂ ∘ γ = cov₂ := by
      funext y
      rw [Function.comp_apply, hγ_apply y, hcovers, hA, ← hcovers, lift.apply_symm_apply]
    obtain ⟨B, hB, -⟩ := existsUnique_lorentzGroup_of_deck hloc₂ γ hγcov
    refine ⟨B, fun y ↦ by rw [← hB y]; exact congrFun hγcov y, fun x ↦ ?_⟩
    have := hB (lift x)
    rw [hγ_apply (lift x), lift.symm_apply_apply] at this
    exact this
  have hdeckMapSymm : ∀ B : LorentzGroup m, (∀ y, cov₂ (B • y) = cov₂ y) →
      ∃ A : LorentzGroup m, (∀ x, cov₁ (A • x) = cov₁ x) ∧
        ∀ y, lift.symm (B • y) = A • lift.symm y := by
    intro B hB
    let γ : HypSpace m ≃ₜ HypSpace m :=
      hhomeo.trans (B.toIsom.toDiffeomorph.toHomeomorph.trans hhomeo.symm)
    have hγ_apply : ∀ x, γ x = lift.symm (B • lift x) := fun x ↦ by
      change hhomeo.symm (B.toIsom (hhomeo x)) = hhomeo.symm (B • hhomeo x)
      rw [LorentzGroup.toIsom_apply]
    have hγcov : cov₁ ∘ γ = cov₁ := by
      funext x
      apply ι.injective
      change ι (cov₁ (γ x)) = ι (cov₁ x)
      rw [hγ_apply x, ← hcovers, lift.apply_symm_apply, hB, hcovers]
    obtain ⟨A, hA, -⟩ := existsUnique_lorentzGroup_of_deck hloc₁ γ hγcov
    refine ⟨A, fun x ↦ by rw [← hA x]; exact congrFun hγcov x, fun y ↦ ?_⟩
    have := hA (lift.symm y)
    rw [hγ_apply (lift.symm y), lift.apply_symm_apply] at this
    exact this
  obtain ⟨R₁, hR₁, hfund₁⟩ := exists_fundamental_radius hloc₁ hcov₁
  obtain ⟨R₂, hR₂, hfund₂⟩ := exists_fundamental_radius hloc₂ hcov₂
  obtain ⟨K₁, hK₁, hbd₁⟩ := exists_norm_mfderiv_le_of_equivariant lift.contMDiff hR₁ fun x ↦ by
    obtain ⟨A, hAcov, hAx⟩ := hfund₁ x
    obtain ⟨B, _, hAB⟩ := hdeckMap A hAcov
    exact ⟨A, B, hAx, hAB⟩
  obtain ⟨K₂, hK₂, hbd₂⟩ := exists_norm_mfderiv_le_of_equivariant lift.symm.contMDiff hR₂ fun y ↦ by
    obtain ⟨B, hBcov, hBy⟩ := hfund₂ y
    obtain ⟨A, _, hBA⟩ := hdeckMapSymm B hBcov
    exact ⟨B, A, hBy, hBA⟩
  set K : ℝ := max K₁ K₂
  have h1K : 1 ≤ K := hK₁.trans (le_max_left K₁ K₂)
  refine ⟨{
    cov₁ := cov₁
    cov₂ := cov₂
    isLocalIso₁ := hloc₁
    isLocalIso₂ := hloc₂
    isCov₁ := hcov₁
    isCov₂ := hcov₂
    lift := lift
    covers := hcovers
    deckMap := hdeckMap
    deckMapSymm := hdeckMapSymm
    lipConst := K
    one_le_lipConst := h1K
    dist_lift_le := fun x y ↦
      (hypDist_le_of_norm_mfderiv_le lift.contMDiff (by linarith) hbd₁ x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (hypDist_nonneg x y))
    dist_liftSymm_le := fun x y ↦
      (hypDist_le_of_norm_mfderiv_le lift.symm.contMDiff (by linarith) hbd₂ x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (hypDist_nonneg x y))
  }⟩

end WithMetricHyperbolic

end KillingHopf

end TauCeti.Mostow

end
