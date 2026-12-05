/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryGeometry
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.Riemannian.Boundary

import PaperLib.Geometry.Riemannian.BoundaryGreenSobolev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Canonical Induced Boundary Surface Measure and Local Half-Space Divergence Helpers

Foundations (under standard Lean axioms) for `riemannianBoundaryVolume` and the local
chart-supported
Riemannian
divergence identity with boundary flux on `C²` manifolds with boundary endowed with a `C¹` metric:
1. Canonical induced boundary surface measure `riemannianBoundaryVolume` via
   `restrictBoundaryTangentSpace` (local finiteness, open positivity, compact finiteness).
2. Local half-space and partition-of-unity divergence helpers: continuity of `⟪X, ν⟫` along `∂M`,
   `C¹` partitions of unity subordinate to half-space charts, the half-space frame Gram-determinant
   identity, and `integral_divergence_eq_boundary_of_tsupport_subset`.

## Main declarations

* `lindelofSpace_boundary`, `Bundle.ContMDiffRiemannianMetric.riemannianBoundaryVolume`,
  `Bundle.ContMDiffRiemannianMetric.riemannianBoundaryVolume_def`
* `TauCeti.Manifold.riemannianBoundaryVolume`, `TauCeti.Manifold.riemannianBoundaryVolume_def`,
  `TauCeti.Manifold.riemannianBoundaryVolume_eq_of_riemannianBundle`,
  `TauCeti.Manifold.isLocallyFiniteMeasure_riemannianBoundaryVolume`,
  `TauCeti.Manifold.isOpenPosMeasure_riemannianBoundaryVolume`,
  `TauCeti.Manifold.isFiniteMeasure_riemannianBoundaryVolume`,
  `TauCeti.Manifold.riemannianBoundaryVolume_univ_lt_top`,
  `TauCeti.Manifold.riemannianBoundaryVolume_of_isEmpty`
* `TauCeti.Manifold.continuous_inner_unitOutwardNormal`,
  `TauCeti.Manifold.exists_contMDiff_one_partitionOfUnity_boundary`,
  `TauCeti.Manifold.integral_divergence_eq_boundary_of_tsupport_subset`
-/

public section

noncomputable section

universe u

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal

/-! ### 1. Canonical Induced Boundary Surface Measure -/

/-- The closed boundary `(𝓡∂ (n + 1)).boundary M` of a Lindelöf manifold with boundary is
Lindelöf. -/
theorem lindelofSpace_boundary {n : ℕ} (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    [LindelofSpace M] : LindelofSpace ((𝓡∂ (n + 1)).boundary M) :=
  isLindelof_univ_iff.mp <| by
    have hc : IsClosed ((𝓡∂ (n + 1)).boundary M) := (𝓡∂ (n + 1)).isClosed_boundary one_ne_zero
    refine hc.isClosedEmbedding_subtypeVal.isLindelof_iff.mpr ?_
    simpa only [Subtype.coe_image_univ, Set.preimage_univ, Set.univ_inter] using
      (isLindelof_univ_iff.mpr (inferInstance : LindelofSpace M)).inter_right hc

namespace Bundle.ContMDiffRiemannianMetric

variable {n : ℕ} {k : ℕ∞ω} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) (k + 1) M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Ambient `C^1` manifold instance extracted from `IsManifold (𝓡∂ (n + 1)) (k + 1) M`. -/
abbrev ambOne : IsManifold (𝓡∂ (n + 1)) 1 M :=
  IsManifold.of_le (n := k + 1) (ENat.one_le_iff_ne_zero_withTop.2 (by simp))

/-- Boundary `C^(k + 1)` manifold instance induced from `IsManifold (𝓡∂ (n + 1)) (k + 1) M`. -/
abbrev bdyMan [IsManifold (𝓡∂ (n + 1)) 1 M] :
    IsManifold (𝓡 n) (k + 1) ((𝓡∂ (n + 1)).boundary M) :=
  TauCeti.isManifold_boundary (n := n) (k := k + 1) M

/-- Boundary `C^1` manifold instance induced from `IsManifold (𝓡∂ (n + 1)) (k + 1) M`. -/
abbrev bdyOne [IsManifold (𝓡∂ (n + 1)) 1 M] :
    IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary M) :=
  let _ := bdyMan (n := n) (k := k) (M := M)
  IsManifold.of_le (n := k + 1) (ENat.one_le_iff_ne_zero_withTop.2 (by simp))

/-- The canonical boundary Riemannian surface measure induced on `(𝓡∂ (n + 1)).boundary M` by an
explicit `C^k` Riemannian metric `g` on a `C^(k + 1)` manifold with boundary `M`. -/
def riemannianBoundaryVolume
    (g : let _ := ambOne (n := n) (k := k) (M := M)
      ContMDiffRiemannianMetric (𝓡∂ (n + 1)) k (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)) :
    Measure ((𝓡∂ (n + 1)).boundary M) :=
  let _ := ambOne (n := n) (k := k) (M := M); let _ := bdyMan (n := n) (k := k) (M := M)
  let _ := bdyOne (n := n) (k := k) (M := M)
  let _ : LindelofSpace ((𝓡∂ (n + 1)).boundary M) := lindelofSpace_boundary M
  let _ : RiemannianBundle (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x) :=
    ⟨g.restrictBoundaryTangentSpace.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x) :=
    (Bundle.instIsContMDiffRiemannianBundle
      g.restrictBoundaryTangentSpace).toIsContinuousRiemannianBundle
  TauCeti.riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M)

/-- Definitional unfolding of `Bundle.ContMDiffRiemannianMetric.riemannianBoundaryVolume`. -/
theorem riemannianBoundaryVolume_def
    (g : let _ := ambOne (n := n) (k := k) (M := M)
      ContMDiffRiemannianMetric (𝓡∂ (n + 1)) k (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)) :
    g.riemannianBoundaryVolume =
      let _ := ambOne (n := n) (k := k) (M := M); let _ := bdyMan (n := n) (k := k) (M := M)
      let _ := bdyOne (n := n) (k := k) (M := M)
      let _ : LindelofSpace ((𝓡∂ (n + 1)).boundary M) := lindelofSpace_boundary M
      let _ : RiemannianBundle (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x) :=
        ⟨g.restrictBoundaryTangentSpace.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
          (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x) :=
        (Bundle.instIsContMDiffRiemannianBundle
          g.restrictBoundaryTangentSpace).toIsContinuousRiemannianBundle
      TauCeti.riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) := by rw [riemannianBoundaryVolume]

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

section BoundaryVolume

variable (n : ℕ) (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Ambient `C^(0 + 1)` manifold instance from `IsManifold (𝓡∂ (n + 1)) 1 M`. -/
abbrev amb01 : IsManifold (𝓡∂ (n + 1)) (0 + 1) M := by
  simpa only [zero_add] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 1 M)

/-- Canonical `C^0` Riemannian metric induced on `(𝓡∂ (n + 1)).boundary M`. -/
def bdyMetric0 :=
  let _ := amb01 n M
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := 0)
    (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)).restrictBoundaryTangentSpace (k := 0)

/-- The **canonical induced Riemannian boundary surface measure** `dσ_g` on
`(𝓡∂ (n + 1)).boundary M`, defined as `TauCeti.riemannianVolume` for the induced metric
`Bundle.ContMDiffRiemannianMetric.restrictBoundaryTangentSpace`. -/
def riemannianBoundaryVolume : Measure ((𝓡∂ (n + 1)).boundary M) :=
  let _ := amb01 n M
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := 0)
    (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)).riemannianBoundaryVolume

/-- Definitional unfolding of `riemannianBoundaryVolume` as `TauCeti.riemannianVolume` for the
restricted boundary metric. -/
theorem riemannianBoundaryVolume_def :
    riemannianBoundaryVolume n M =
      let _ := amb01 n M
      let _ : IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary M) :=
        TauCeti.isManifold_boundary (n := n) (k := 1) M
      let _ : LindelofSpace ((𝓡∂ (n + 1)).boundary M) := lindelofSpace_boundary M
      let _ : RiemannianBundle (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x) :=
        ⟨(bdyMetric0 n M).toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
          (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x) :=
        (Bundle.instIsContMDiffRiemannianBundle (bdyMetric0 n M)).toIsContinuousRiemannianBundle
      TauCeti.riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M) := by
  let _ := amb01 n M
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  rw [riemannianBoundaryVolume, Bundle.ContMDiffRiemannianMetric.riemannianBoundaryVolume_def]
  rfl

private lemma riemannianVolume_congr_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    [MeasurableSpace N] [BorelSpace N] [LindelofSpace N] {k : ℕ∞ω}
    (g₁ : ContMDiffRiemannianMetric I 0 E (fun x : N ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric I k E (fun x : N ↦ TangentSpace I x))
    (hinner : ∀ x v w, g₁.inner x v w = g₂.inner x v w) :
    (let _ : RiemannianBundle (fun x : N ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
     let _ : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
       (Bundle.instIsContMDiffRiemannianBundle g₁).toIsContinuousRiemannianBundle
     TauCeti.riemannianVolume I N) =
      (let _ : RiemannianBundle (fun x : N ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
       let _ : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
         (Bundle.instIsContMDiffRiemannianBundle g₂).toIsContinuousRiemannianBundle
       TauCeti.riemannianVolume I N) := by
  let _ := extChartAtMeasurableSpaceE (E := E); let _ := extChartAtBorelSpaceE (E := E)
  let ν : Measure N :=
    let _ : RiemannianBundle (fun x : N ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
      (Bundle.instIsContMDiffRiemannianBundle g₁).toIsContinuousRiemannianBundle
    TauCeti.riemannianVolume I N
  have hν : ∀ (α : N) (s : Set N), MeasurableSet s → ν.restrict (chartAt H α).source s =
      ∫⁻ y in extChartAt I α '' (s ∩ (extChartAt I α).source),
        ENNReal.ofReal (Real.sqrt (Matrix.det (Matrix.of fun i j ↦
          g₁.inner ((extChartAt I α).symm y) (chartLocalFrame (I := I) α i _)
            (chartLocalFrame (I := I) α j _)))) ∂(Module.finBasis ℝ E).addHaar := by
    let _ : RiemannianBundle (fun x : N ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
      (Bundle.instIsContMDiffRiemannianBundle g₁).toIsContinuousRiemannianBundle
    intro α s hs
    rw [TauCeti.riemannianVolume_restrict_source, TauCeti.chartRiemannianVolume_apply α hs]
    refine setLIntegral_congr_fun (MeasurableSet.image_extChartAt (I := I)
      (hs.inter (isOpen_extChartAt_source (I := I) α).measurableSet) α inter_subset_right)
      fun y _ ↦ ?_
    rw [TauCeti.chartVolumeDensity_def]; congr 3; ext i j; rw [chartGramMatrix_apply]; rfl
  let _ : RiemannianBundle (fun x : N ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
    (Bundle.instIsContMDiffRiemannianBundle g₂).toIsContinuousRiemannianBundle
  change ν = TauCeti.riemannianVolume I N; rw [TauCeti.eq_riemannianVolume_iff]
  intro α; ext s hs; rw [hν α s hs, TauCeti.chartRiemannianVolume_apply α hs]
  refine setLIntegral_congr_fun (MeasurableSet.image_extChartAt (I := I)
    (hs.inter (isOpen_extChartAt_source (I := I) α).measurableSet) α inter_subset_right)
    fun y _ ↦ ?_
  rw [TauCeti.chartVolumeDensity_def]; congr 3; ext i j
  rw [chartGramMatrix_apply]; exact hinner _ _ _

private lemma riemannianBoundaryVolume_with_instances
    (P : Measure ((𝓡∂ (n + 1)).boundary M) → Prop)
    (hP : ∀ [IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary M)]
      [LindelofSpace ((𝓡∂ (n + 1)).boundary M)]
      [RiemannianBundle (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x)]
      [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x)],
      (∀ (p : (𝓡∂ (n + 1)).boundary M) (u w : TangentSpace (𝓡 n) p),
        inner ℝ u w = (bdyMetric0 n M).inner p u w) →
      P (TauCeti.riemannianVolume (𝓡 n) ((𝓡∂ (n + 1)).boundary M))) :
    P (riemannianBoundaryVolume n M) := by
  let _ := amb01 n M
  let _ : IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary M) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) M
  let _ : LindelofSpace ((𝓡∂ (n + 1)).boundary M) := lindelofSpace_boundary (n := n) M
  let _ : RiemannianBundle (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x) :=
    ⟨(bdyMetric0 n M).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x) :=
    (Bundle.instIsContMDiffRiemannianBundle (bdyMetric0 n M)).toIsContinuousRiemannianBundle
  rw [riemannianBoundaryVolume_def]
  exact hP fun _ _ _ ↦ rfl

/-- `riemannianBoundaryVolume n M` is locally finite. -/
instance isLocallyFiniteMeasure_riemannianBoundaryVolume :
    IsLocallyFiniteMeasure (riemannianBoundaryVolume n M) :=
  riemannianBoundaryVolume_with_instances n M IsLocallyFiniteMeasure fun _ ↦ inferInstance

/-- `riemannianBoundaryVolume n M` assigns strictly positive measure to nonempty open subsets of
`(𝓡∂ (n + 1)).boundary M`. -/
instance isOpenPosMeasure_riemannianBoundaryVolume :
    Measure.IsOpenPosMeasure (riemannianBoundaryVolume n M) :=
  riemannianBoundaryVolume_with_instances n M Measure.IsOpenPosMeasure
    fun _ ↦ isOpenPosMeasure_riemannianVolume

/-- On an empty manifold with boundary `M`, the boundary measure `riemannianBoundaryVolume n M` is
zero. -/
@[simp]
theorem riemannianBoundaryVolume_of_isEmpty [IsEmpty M] :
    riemannianBoundaryVolume n M = 0 :=
  Measure.eq_zero_of_isEmpty _

end BoundaryVolume

section BoundaryVolumeOfMetric

variable (n : ℕ) (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {k : ℕ∞ω} [IsManifold (𝓡∂ (n + 1)) (k + 1) M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- `riemannianBoundaryVolume` agrees with `g.riemannianBoundaryVolume` whenever the ambient
`RiemannianBundle` instance is given by `g.toRiemannianMetric`. -/
theorem riemannianBoundaryVolume_eq_of_riemannianBundle :
    let _ := Bundle.ContMDiffRiemannianMetric.ambOne (n := n) (k := k) (M := M)
    ∀ [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
      (g : ContMDiffRiemannianMetric (𝓡∂ (n + 1)) k (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)),
      (inferInstance : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)).g =
        g.toRiemannianMetric →
      riemannianBoundaryVolume n M = g.riemannianBoundaryVolume := by
  intro _ _ g hg
  let _ := Bundle.ContMDiffRiemannianMetric.ambOne (n := n) (k := k) (M := M)
  let _ := amb01 n M
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  let _ : IsManifold (𝓡 n) (k + 1) ((𝓡∂ (n + 1)).boundary M) :=
    TauCeti.isManifold_boundary (n := n) (k := k + 1) M
  let _ : IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary M) :=
    TauCeti.isManifold_boundary (n := n) (k := 1) M
  let _ : LindelofSpace ((𝓡∂ (n + 1)).boundary M) := lindelofSpace_boundary M
  rw [riemannianBoundaryVolume_def, g.riemannianBoundaryVolume_def]
  refine riemannianVolume_congr_contMDiff (𝓡 n) (bdyMetric0 n M) g.restrictBoundaryTangentSpace
    fun x v w ↦ ?_
  dsimp only [bdyMetric0]
  rw [Bundle.ContMDiffRiemannianMetric.restrictBoundaryTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.restrictBoundaryTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  change (inferInstance : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)).g.inner
    _ _ _ = _
  rw [hg]; rfl

end BoundaryVolumeOfMetric

section BoundaryVolumeCompact

variable (n : ℕ) (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- On a compact manifold with boundary `M`, `riemannianBoundaryVolume n M` is a finite measure. -/
instance isFiniteMeasure_riemannianBoundaryVolume :
    IsFiniteMeasure (riemannianBoundaryVolume n M) := by
  have : CompactSpace ((𝓡∂ (n + 1)).boundary M) :=
    isCompact_iff_compactSpace.mp ((𝓡∂ (n + 1)).isClosed_boundary one_ne_zero).isCompact
  infer_instance

/-- On a compact manifold with boundary `M`, the total boundary surface area is finite. -/
theorem riemannianBoundaryVolume_univ_lt_top :
    riemannianBoundaryVolume n M Set.univ < ⊤ :=
  measure_lt_top (riemannianBoundaryVolume n M) Set.univ

end BoundaryVolumeCompact

/-! ### 2. Local Half-Space and Partition-of-Unity Divergence Helpers -/

section UnitOutwardNormalContinuity

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma continuousLinearMapAt_eq_tangentCoordChange {α y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source)
    (v : TangentSpace (𝓡∂ (n + 1)) y) :
    (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) α).continuousLinearMapAt ℝ y v =
      tangentCoordChange (𝓡∂ (n + 1)) y α y v := by
  rw [(trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
    (TangentSpace (𝓡∂ (n + 1))) α).continuousLinearMapAt_apply_of_mem ℝ (by simpa using hy)]
  rfl

/-- For any continuous vector field `X` on a `C^1` manifold with boundary endowed with a continuous
Riemannian metric, the boundary flux density `b ↦ ⟪X(b), ν(b)⟫` is continuous on `∂M`. -/
theorem continuous_inner_unitOutwardNormal {X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0 (T% X)) :
    Continuous (fun b : (𝓡∂ (n + 1)).boundary M ↦ inner ℝ (X b.1) (unitOutwardNormal b.2)) := by
  rw [continuous_iff_continuousAt]; intro b₀
  let E := EuclideanSpace ℝ (Fin (n + 1)); let α : M := b₀.1; let bE := Module.finBasis ℝ E
  let tr := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) α
  let Φ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y →L[ℝ] ℝ :=
    fun y ↦ -(EuclideanSpace.proj (0 : Fin (n + 1))).comp (tr.continuousLinearMapAt ℝ y)
  let u : (y : M) → TangentSpace (𝓡∂ (n + 1)) y :=
    fun y ↦ Riemannian.Tensor.rieszDual (I := 𝓡∂ (n + 1)) y (Φ y)
  let _ : IsManifold (𝓡∂ (n + 1)) (0 + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 1 M)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 E
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  have hu_cm : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0 (T% u)
      (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    refine Riemannian.Tensor.contMDiffOn_rieszDual (I := 𝓡∂ (n + 1)) (n := 0) α fun j ↦ ?_
    refine (contMDiffOn_const (c := -(bE j 0))).congr fun y hy ↦ ?_
    have hy' : y ∈ tr.baseSet := by simpa only [tr, TangentBundle.trivializationAt_baseSet] using hy
    have hcl : tr.continuousLinearMapAt ℝ y (chartLocalFrame (I := 𝓡∂ (n + 1)) α j y) = bE j := by
      rw [chartLocalFrame_eq_symmL, tr.continuousLinearMapAt_symmL hy']
    simp [Φ, hcl]
  have hu_ne : ∀ y ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source, u y ≠ 0 := by
    intro y hy hu0
    have hy' : y ∈ tr.baseSet := by simpa only [tr, TangentBundle.trivializationAt_baseSet] using hy
    let v₀ : TangentSpace (𝓡∂ (n + 1)) y := tr.symmL ℝ y (EuclideanSpace.single 0 1)
    have hcl : tr.continuousLinearMapAt ℝ y (tr.symmL ℝ y (EuclideanSpace.single 0 1)) =
        EuclideanSpace.single 0 1 := tr.continuousLinearMapAt_symmL hy' _
    have hΦv : Φ y v₀ = -1 := by simp [Φ, v₀, hcl]
    have h0 := congrArg (fun w ↦ inner ℝ w v₀) hu0
    rw [inner_zero_left, Riemannian.Tensor.inner_rieszDual, hΦv] at h0; linarith
  have hfn_cont : ContinuousOn (fun y ↦ (Real.sqrt (inner ℝ (u y) (u y)))⁻¹ * inner ℝ (X y) (u y))
      (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    have hXu := (ContMDiffOn.inner_bundle (IB := 𝓡∂ (n + 1)) (F := E)
      (E := fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y) (b := id) hX.contMDiffOn hu_cm).continuousOn
    have huu := (ContMDiffOn.inner_bundle (IB := 𝓡∂ (n + 1)) (F := E)
      (E := fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y) (b := id) hu_cm hu_cm).continuousOn
    refine ((huu.sqrt).inv₀ fun y hy ↦ ?_).mul hXu
    rw [real_inner_self_eq_norm_sq]
    exact (Real.sqrt_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hu_ne y hy)))).ne'
  refine ((hfn_cont.continuousAt ((chartAt (EuclideanHalfSpace (n + 1)) α).open_source.mem_nhds
    (mem_chart_source _ α))).comp continuous_subtype_val.continuousAt).congr ?_
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    ((chartAt (EuclideanHalfSpace (n + 1)) α).open_source.mem_nhds
      (mem_chart_source _ α))] with b hb
  have hnu : unitOutwardNormal b.2 = ‖u b.1‖⁻¹ • u b.1 := by
    refine (eq_unitOutwardNormal_of_isUnitOutwardNormal b.2 ((isUnitOutwardNormal_iff b.2 _).mpr
      ⟨?_, ?_, ?_⟩)).symm
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hu_ne b.1 hb))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne b.1 hb))]
    · rw [TauCeti.isOutwardPointing_iff_tangentCoordChange b.2 (by rwa [extChartAt_source])]
      rw [← continuousLinearMapAt_eq_tangentCoordChange hb, map_smul, PiLp.smul_apply, smul_eq_mul]
      have hneg : (tr.continuousLinearMapAt ℝ b.1 (u b.1)) 0 = -(‖u b.1‖ ^ 2) := by
        have h1 := Riemannian.Tensor.inner_rieszDual (I := 𝓡∂ (n + 1)) (Φ b.1) (u b.1)
        change inner ℝ (u b.1) (u b.1) = -(tr.continuousLinearMapAt ℝ b.1 (u b.1) 0) at h1
        rw [real_inner_self_eq_norm_sq] at h1; linarith
      rw [hneg]; exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (hu_ne b.1 hb)))
        (neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hu_ne b.1 hb))))
    · intro v
      rw [real_inner_smul_left, Riemannian.Tensor.inner_rieszDual]
      let w : TangentSpace (𝓡∂ (n + 1)) b.1 := mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val b v
      let vE : EuclideanSpace ℝ (Fin n) := v
      have hmf : (w : E) = TauCeti.euclideanHalfSpaceBoundaryParam n vE :=
        DFunLike.congr_fun (TauCeti.mfderiv_subtypeVal_boundary b) v
      obtain ⟨a, -, ha⟩ := TauCeti.tangentCoordChange_normal_pos b.2 (mem_extChartAt_source b.1)
        (by rwa [extChartAt_source])
      have h0 : (tr.continuousLinearMapAt ℝ b.1 w) 0 = 0 := by
        rw [continuousLinearMapAt_eq_tangentCoordChange hb w, hmf, ha]
        change a * (TauCeti.euclideanHalfSpaceBoundaryParam n vE) 0 = 0
        rw [TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero, mul_zero]
      change _ * (-(tr.continuousLinearMapAt ℝ b.1 w 0)) = 0; rw [h0, neg_zero, mul_zero]
  rw [hnu, real_inner_smul_right, norm_eq_sqrt_real_inner]; rfl

end UnitOutwardNormalContinuity

section HalfSpacePartitionOfUnity

private lemma contMDiff_smoothBumpFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
    {c : M} (f : SmoothBumpFunction I c) : ContMDiff I 𝓘(ℝ) 1 f :=
  contMDiff_of_tsupport fun _ hx ↦
    let hs := f.tsupport_subset_chartAt_source hx
    ContMDiffAt.congr_of_eventuallyEq
      ((f.contDiffAt.of_le (mod_cast le_top)).contMDiffAt.comp _ (contMDiffAt_extChartAt' hs)) <|
      f.eqOn_source.eventuallyEq_of_mem <| (chartAt H c).open_source.mem_nhds hs

/-- Existence of a `C^1` partition of unity on a Hausdorff `σ`-compact `C^1` manifold with
boundary subordinate to half-space charts such that each patch is centered on `∂M` or has
support disjoint from `∂M`. -/
theorem exists_contMDiff_one_partitionOfUnity_boundary {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M] :
    ∃ (ι : Type u) (ρ : PartitionOfUnity ι M Set.univ) (c : ι → M),
      (∀ i, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (ρ i)) ∧
      (∀ i, tsupport (ρ i) ⊆ (chartAt (EuclideanHalfSpace (n + 1)) (c i)).source) ∧
      (∀ i, c i ∉ (𝓡∂ (n + 1)).boundary M →
        Disjoint (tsupport (ρ i)) ((𝓡∂ (n + 1)).boundary M)) := by
  classical
  have hclosed : IsClosed ((𝓡∂ (n + 1)).boundary M) := (𝓡∂ (n + 1)).isClosed_boundary one_ne_zero
  let U : M → Set M := fun x ↦
    if x ∈ (𝓡∂ (n + 1)).boundary M then (chartAt (EuclideanHalfSpace (n + 1)) x).source
    else (chartAt (EuclideanHalfSpace (n + 1)) x).source \ (𝓡∂ (n + 1)).boundary M
  have hU : ∀ x ∈ (Set.univ : Set M), U x ∈ 𝓝 x := fun x _ ↦ by
    dsimp only [U]; split_ifs
    · exact (chartAt (EuclideanHalfSpace (n + 1)) x).open_source.mem_nhds (mem_chart_source _ x)
    · exact ((chartAt (EuclideanHalfSpace (n + 1)) x).open_source.sdiff hclosed).mem_nhds
        ⟨mem_chart_source _ x, ‹_›⟩
  obtain ⟨ι, fs, hfs⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡∂ (n + 1)) isClosed_univ hU
  let bc : BumpCovering ι M Set.univ :=
    { toFun := fun i ↦ ⟨fs i, (contMDiff_smoothBumpFunction (fs i)).continuous⟩
      locallyFinite' := fs.locallyFinite, nonneg' := fun i _ ↦ (fs i).nonneg
      le_one' := fun i _ ↦ (fs i).le_one, eventuallyEq_one' := fs.eventuallyEq_one' }
  refine ⟨ι, bc.toPartitionOfUnity, fs.c, fun i ↦ ?_, fun i ↦ ?_, fun i hni ↦ ?_⟩
  · have hf : ∀ j, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (bc j) := fun j ↦
      contMDiff_smoothBumpFunction (fs j)
    refine (hf i).mul <| (contMDiff_finprod_cond fun j _ ↦ contMDiff_const.sub (hf j)) ?_
    simpa only [Function.mulSupport_one_sub] using bc.locallyFinite
  · refine (closure_mono (bc.support_toPartitionOfUnity_subset i)).trans ((hfs i).trans ?_)
    dsimp only [U]; split_ifs <;> simp [Set.sdiff_subset]
  · have hsubU : tsupport (fs i) ⊆
        (chartAt (EuclideanHalfSpace (n + 1)) (fs.c i)).source \ (𝓡∂ (n + 1)).boundary M := by
      have hi := hfs i; dsimp only [U] at hi; simpa [hni] using hi
    exact Set.disjoint_left.mpr fun x hx hxb ↦
      (hsubU (closure_mono (bc.support_toPartitionOfUnity_subset i) hx)).2 hxb

end HalfSpacePartitionOfUnity

section PohozaevSchoenHelpers

variable {n : ℕ}

private local instance (priority := high) :
    MeasurableSpace (EuclideanSpace ℝ (Fin (n + 1))) := extChartAtMeasurableSpaceE

private local instance (priority := high) : BorelSpace (EuclideanSpace ℝ (Fin (n + 1))) :=
  extChartAtBorelSpaceE

private local instance (priority := high) : MeasurableSpace (EuclideanSpace ℝ (Fin n)) :=
  extChartAtMeasurableSpaceE

private local instance (priority := high) : BorelSpace (EuclideanSpace ℝ (Fin n)) :=
  extChartAtBorelSpaceE

private def finSumFin1Equiv (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) where
  toFun | Sum.inl i => i.succ | Sum.inr _ => 0
  invFun := Fin.cases (Sum.inr 0) Sum.inl
  left_inv x := by cases x with | inl i => simp | inr j => simp [Fin.eq_zero j]
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

private noncomputable def boundaryNormalBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  let bbdy := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex
    (finCongr finrank_euclideanSpace_fin)
  ((bbdy.prod (Module.Basis.singleton (Fin 1) ℝ)).map
    (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n).toLinearEquiv).reindex (finSumFin1Equiv n)

private lemma boundaryNormalBasis_zero (n : ℕ) :
    boundaryNormalBasis n 0 = EuclideanSpace.single 0 (1 : ℝ) := by
  dsimp only [boundaryNormalBasis]
  rw [Module.Basis.reindex_apply, show (finSumFin1Equiv n).symm 0 = Sum.inr 0 from rfl,
    Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, Module.Basis.prod_apply]
  simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, Module.Basis.singleton_apply]
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;>
    simp [TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero,
      TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_succ]

private lemma boundaryNormalBasis_succ (n : ℕ) (i : Fin n) :
    boundaryNormalBasis n i.succ = TauCeti.euclideanHalfSpaceBoundaryParam n
      (((Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex
        (finCongr finrank_euclideanSpace_fin)) i) := by
  dsimp only [boundaryNormalBasis]
  rw [Module.Basis.reindex_apply, show (finSumFin1Equiv n).symm i.succ = Sum.inl i from rfl,
    Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, Module.Basis.prod_apply]
  simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
  exact TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero_eq_boundaryParam n _

private lemma addHaar_finBasis_eq_smul (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let b := (Module.finBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin)
    let o := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (Module.finBasis ℝ E).addHaar = ENNReal.ofReal |b.det o| • o.addHaar := by
  intro E b o
  have hdet : |(o.det b)⁻¹| = |b.det o| :=
    congrArg abs (eq_inv_of_mul_eq_one_right (by
      simpa only [Module.Basis.det_self] using Module.Basis.det_mul_det o b o)).symm
  have h := Module.Basis.addHaar_eq_smul_of_basis o b
  rwa [hdet, Module.Basis.addHaar_reindex] at h

private lemma det_boundaryNormalBasis_eq (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (n + 1)); let Ebdy := EuclideanSpace ℝ (Fin n)
    let bE := (Module.finBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin)
    let bbdy := (Module.finBasis ℝ Ebdy).reindex (finCongr finrank_euclideanSpace_fin)
    let oE := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    let obdy := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    |bE.det (boundaryNormalBasis n)| * |bbdy.det obdy| = |bE.det oE| := by
  intro E Ebdy bE bbdy oE obdy
  let Φ := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n
  have hoE_eq : ((obdy.prod (Module.Basis.singleton (Fin 1) ℝ)).map Φ.toLinearEquiv).reindex
      (finSumFin1Equiv n) = oE := by
    apply Module.Basis.eq_of_apply_eq; intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Module.Basis.reindex_apply, show (finSumFin1Equiv n).symm 0 = Sum.inr 0 from rfl,
        Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, Module.Basis.prod_apply]
      simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
        Module.Basis.singleton_apply]
      ext k; refine Fin.cases ?_ (fun l ↦ ?_) k <;> simp [Φ, oE, EuclideanSpace.basisFun_apply]
    · rw [Module.Basis.reindex_apply, show (finSumFin1Equiv n).symm j.succ = Sum.inl j from rfl,
        Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, Module.Basis.prod_apply]
      simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
      ext k; refine Fin.cases ?_ (fun l ↦ ?_) k <;>
        simp [Φ, oE, obdy, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hoE_addHaar : oE.addHaar = Measure.map Φ (obdy.addHaar.prod (volume : Measure ℝ)) := by
    rw [← hoE_eq, Module.Basis.addHaar_reindex, ← Module.Basis.map_addHaar,
      Module.Basis.prod_addHaar, Module.Basis.addHaar_singleton]
  have hbn : (boundaryNormalBasis n).addHaar = ENNReal.ofReal |bbdy.det obdy| • oE.addHaar := by
    have h1 : (boundaryNormalBasis n).addHaar =
        Measure.map Φ ((Module.finBasis ℝ Ebdy).addHaar.prod (volume : Measure ℝ)) := by
      dsimp only [boundaryNormalBasis]
      rw [Module.Basis.addHaar_reindex, ← Module.Basis.map_addHaar, Module.Basis.prod_addHaar,
        Module.Basis.addHaar_reindex, Module.Basis.addHaar_singleton]
    rw [h1, addHaar_finBasis_eq_smul n, Measure.prod_smul_left,
      Measure.map_smul _ Φ.continuous.measurable.aemeasurable, ← hoE_addHaar]
  have hdet_inv : |(Module.Basis.det (boundaryNormalBasis n) bE)⁻¹| =
      |bE.det (boundaryNormalBasis n)| :=
    congrArg abs (eq_inv_of_mul_eq_one_right (by
      simpa only [Module.Basis.det_self] using
        Module.Basis.det_mul_det (boundaryNormalBasis n) bE (boundaryNormalBasis n))).symm
  have hμE1 : (Module.finBasis ℝ E).addHaar =
      ENNReal.ofReal (|bE.det (boundaryNormalBasis n)| * |bbdy.det obdy|) • oE.addHaar := by
    have h := Module.Basis.addHaar_eq_smul_of_basis (boundaryNormalBasis n) bE
    rw [hdet_inv, Module.Basis.addHaar_reindex] at h
    rw [show (Module.finBasis ℝ E).addHaar = _ from h, hbn, smul_smul,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
  have heval := congrArg (fun ν : Measure E ↦ ν (_root_.parallelepiped oE))
    (hμE1.symm.trans (addHaar_finBasis_eq_smul (n + 1)))
  simp only [oE, smul_apply, smul_eq_mul, Module.Basis.addHaar_self, mul_one] at heval
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg _)).mp heval

private lemma integral_trace_fderiv_halfSpace_eq_boundary
    {V : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hVc : Continuous V) (hVcs : HasCompactSupport V)
    (hVd : ContDiffOn ℝ 1 V {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0})
    (hVint : IntegrableOn
      (fun z ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (fderiv ℝ V z).toLinearMap)
      {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0}
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).addHaar) :
    let E := EuclideanSpace ℝ (Fin (n + 1)); let Ebdy := EuclideanSpace ℝ (Fin n)
    let bE := (Module.finBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin)
    let Φ := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n
    ∫ z in {z : E | 0 < z 0}, LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap
        ∂(Module.finBasis ℝ E).addHaar =
      -|bE.det (boundaryNormalBasis n)| *
        ∫ z' : Ebdy, (V (Φ (z', 0))) 0 ∂(Module.finBasis ℝ Ebdy).addHaar := by
  intro E Ebdy bE Φ
  let bbdy := (Module.finBasis ℝ Ebdy).reindex (finCongr finrank_euclideanSpace_fin)
  let oE := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let obdy := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let e := EuclideanSpace.equiv (Fin (n + 1)) ℝ; let ebdy := EuclideanSpace.equiv (Fin n) ℝ
  have he_map : Measure.map e.symm (volume : Measure (Fin (n + 1) → ℝ)) = oE.addHaar := by
    have hmap : (Pi.basisFun ℝ (Fin (n + 1))).map e.symm.toLinearEquiv = oE := by ext i; rfl
    rw [show (volume : Measure (Fin (n + 1) → ℝ)) = (Pi.basisFun ℝ (Fin (n + 1))).addHaar from
      (Module.Basis.addHaar_basisFun _).symm, Module.Basis.map_addHaar, hmap]
  have hebdy_map : Measure.map ebdy.symm (volume : Measure (Fin n → ℝ)) = obdy.addHaar := by
    have hmap : (Pi.basisFun ℝ (Fin n)).map ebdy.symm.toLinearEquiv = obdy := by ext i; rfl
    rw [show (volume : Measure (Fin n → ℝ)) = (Pi.basisFun ℝ (Fin n)).addHaar from
      (Module.Basis.addHaar_basisFun _).symm, Module.Basis.map_addHaar, hmap]
  have hdet_posE : 0 < |bE.det oE| := abs_pos.mpr (bE.isUnit_det oE).ne_zero
  have hdet_posb : 0 < |bbdy.det obdy| := abs_pos.mpr (bbdy.isUnit_det obdy).ne_zero
  let g : (Fin (n + 1) → ℝ) → E := V ∘ e.symm; let H : Set (Fin (n + 1) → ℝ) := {x | 0 < x 0}
  have hH_open : IsOpen H := isOpen_lt continuous_const (continuous_apply 0)
  have hpos_open : IsOpen {z : E | 0 < z 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have he_emb : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  have hebdy_emb : MeasurableEmbedding ebdy.symm := ebdy.symm.toHomeomorph.measurableEmbedding
  have htr_eq {x : Fin (n + 1) → ℝ} (hx : 0 < x 0) :
      LinearMap.trace ℝ E (fderiv ℝ V (e.symm x)).toLinearMap =
        ∑ i : Fin (n + 1), (fderiv ℝ g x (Pi.single i 1)) i := by
    have hdz := (hVd.contDiffAt (hpos_open.mem_nhds hx)).differentiableAt one_ne_zero
    rw [LinearMap.trace_eq_matrix_trace ℝ oE]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hoEi : oE i = e.symm (Pi.single i 1) := by ext j; simp [oE, e]
    have hdg : fderiv ℝ g x = (fderiv ℝ V (e.symm x)).comp e.symm.toContinuousLinearMap :=
      (hdz.hasFDerivAt.comp x e.symm.hasFDerivAt).fderiv
    rw [hdg, ContinuousLinearMap.comp_apply, hoEi]; simp [oE]
  have hresE : ((volume : Measure (Fin (n + 1) → ℝ)).restrict H).map e.symm =
      oE.addHaar.restrict {z : E | 0 < z 0} := by
    rw [show H = e.symm ⁻¹' {z : E | 0 < z 0} by ext; rfl,
      ← Measure.restrict_map e.symm.continuous.measurable hpos_open.measurableSet, he_map]
  have hg_intH : IntegrableOn (fun x ↦ ∑ i : Fin (n + 1), (fderiv ℝ g x (Pi.single i 1)) i) H
      (volume : Measure (Fin (n + 1) → ℝ)) := by
    have h := hVint
    rw [IntegrableOn, addHaar_finBasis_eq_smul (n + 1), Measure.restrict_smul] at h
    have h1 := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hdet_posE).ne'
      ENNReal.ofReal_ne_top).mp h
    rw [← hresE, he_emb.integrable_map_iff] at h1
    exact h1.congr ((ae_restrict_mem hH_open.measurableSet).mono fun x hx ↦ htr_eq hx)
  obtain ⟨R, hR, hbd⟩ := (hVcs.comp_homeomorph e.symm.toHomeomorph).isBounded.exists_pos_norm_lt
  let a : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then 0 else -R
  let b : Fin (n + 1) → ℝ := fun _ ↦ R
  have hab : a ≤ b := fun i ↦ by dsimp only [a, b]; split_ifs <;> linarith
  have hIcc_ae : (Icc a b : Set (Fin (n + 1) → ℝ)) =ᵐ[volume] Icc a b ∩ H := by
    have h0 : (volume : Measure (Fin (n + 1) → ℝ)) {x : Fin (n + 1) → ℝ | x 0 = 0} = 0 :=
      Measure.addHaar_submodule volume
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0)) fun h ↦ by
          have := h.symm ▸ (Submodule.mem_top : Pi.single (0 : Fin (n + 1)) (1 : ℝ) ∈ ⊤)
          simp at this
    exact (show (Icc a b \ (Icc a b \ (Icc a b ∩ H)) : Set (Fin (n + 1) → ℝ)) = Icc a b ∩ H by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto) ▸ (sdiff_ae_eq_self.mpr
        (measure_mono_null (inter_subset_right.trans fun x (hx : x ∈ Icc a b \ (Icc a b ∩ H)) ↦
          le_antisymm (not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩)
            (by simpa [a] using hx.1.1 0)) h0)).symm
  let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i x ↦ (g x) i
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab f
    (fun i x ↦ (EuclideanSpace.proj i).comp (fderiv ℝ g x)) ∅ countable_empty
    (fun i ↦ ((EuclideanSpace.proj i).continuous.comp (hVc.comp e.symm.continuous)).continuousOn)
    (fun x hx i ↦ by
      have hdz := (hVd.contDiffAt (hpos_open.mem_nhds (by
        simpa [a] using (hx.1 0 (mem_univ 0)).1))).differentiableAt one_ne_zero
      have hcomp : HasFDerivAt g (fderiv ℝ g x) x := by
        have hc := hdz.hasFDerivAt.comp x e.symm.hasFDerivAt; rwa [← hc.fderiv] at hc
      exact (EuclideanSpace.proj i).hasFDerivAt.comp x hcomp)
    ((hg_intH.mono_set inter_subset_right).congr_set_ae hIcc_ae)
  have hg_zero_front (i : Fin (n + 1)) (y : Fin n → ℝ) : g (i.insertNth (b i) y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx ↦ by
      have := (norm_le_pi_norm (i.insertNth (α := fun _ ↦ ℝ) (b i) y) i).trans_lt (hbd _ hx)
      simp [b, abs_of_pos hR] at this
  have hg_zero_back (j : Fin n) (y : Fin n → ℝ) : g (j.succ.insertNth (a j.succ) y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx ↦ by
      have := (norm_le_pi_norm (j.succ.insertNth (α := fun _ ↦ ℝ) (a j.succ) y) j.succ).trans_lt
        (hbd _ hx)
      simp [a, abs_of_pos hR] at this
  have hH_eq : ∫ x in H, (∑ i : Fin (n + 1), (fderiv ℝ g x (Pi.single i 1)) i) ∂volume =
      ∫ x in Icc a b, (∑ i : Fin (n + 1), (fderiv ℝ g x (Pi.single i 1)) i) ∂volume := by
    rw [setIntegral_congr_set hIcc_ae]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hH_open.measurableSet.nullMeasurableSet
      inter_subset_right (Eventually.of_forall fun x hx ↦ ?_)
    have hx_not : x ∉ tsupport g := fun hxs ↦ hx.2 ⟨⟨fun i ↦ by
      dsimp only [a]; split_ifs with hi
      · exact hi ▸ hx.1.le
      · exact (abs_lt.mp ((norm_le_pi_norm x i).trans_lt (hbd x hxs))).1.le,
      fun i ↦ (abs_lt.mp ((norm_le_pi_norm x i).trans_lt (hbd x hxs))).2.le⟩, hx.1⟩
    rw [fderiv_of_notMem_tsupport ℝ hx_not]; simp
  have hsum_faces : ∑ i : Fin (n + 1),
      ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (b i) y)) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (a i) y)) =
      -∫ y : Fin n → ℝ, f 0 (Fin.insertNth 0 0 y) := by
    rw [Fin.sum_univ_succ]
    have hfront0 : ∫ y in Icc (a ∘ (0 : Fin (n + 1)).succAbove) (b ∘ (0 : Fin (n + 1)).succAbove),
        f 0 ((0 : Fin (n + 1)).insertNth (b 0) y) = 0 := by
      simp only [f, hg_zero_front, PiLp.zero_apply, integral_zero]
    have hsucc : ∑ j : Fin n,
        ((∫ y in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
            f j.succ (j.succ.insertNth (b j.succ) y)) -
          ∫ y in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
            f j.succ (j.succ.insertNth (a j.succ) y)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [f, hg_zero_front, hg_zero_back, PiLp.zero_apply, integral_zero, sub_self]
    rw [hfront0, hsucc, add_zero, zero_sub]; congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    have hny : Fin.insertNth 0 (0 : ℝ) y ∉ tsupport g := fun hmem ↦ by
      have hmem' : Fin.insertNth (0 : Fin (n + 1)) (0 : ℝ) y ∈
          tsupport (V ∘ ⇑e.symm.toHomeomorph) := hmem
      have h1 (j : Fin n) : |y j| < R := by
        have hlt := (norm_le_pi_norm (Fin.insertNth (0 : Fin (n + 1)) (0 : ℝ) y) j.succ).trans_lt
          (hbd _ hmem')
        have h2 := Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (0 : Fin (n + 1)) (0 : ℝ) y j
        simp only [Fin.succAbove_zero] at h2; rwa [h2] at hlt
      exact hy ⟨fun j ↦ by simpa [a] using (abs_lt.mp (h1 j)).1.le,
        fun j ↦ by simpa [b] using (abs_lt.mp (h1 j)).2.le⟩
    simpa [f, a] using congrArg (fun z : E ↦ z 0) (image_eq_zero_of_notMem_tsupport hny)
  have hoE_int : ∫ z in {z : E | 0 < z 0}, LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap
        ∂oE.addHaar = -∫ z' : Ebdy, (V (Φ (z', 0))) 0 ∂obdy.addHaar := by
    have hL : ∫ z in {z : E | 0 < z 0}, LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap ∂oE.addHaar =
        ∫ x in H, (∑ i : Fin (n + 1), (fderiv ℝ g x (Pi.single i 1)) i) := by
      rw [show {z : E | 0 < z 0} = e.symm '' H by
          ext z; exact ⟨fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩, fun ⟨x, hx, h⟩ ↦ h ▸ hx⟩,
        ← he_map, he_emb.setIntegral_map, he_emb.injective.preimage_image]
      exact setIntegral_congr_fun hH_open.measurableSet fun x hx ↦ htr_eq hx
    have hR : ∫ y : Fin n → ℝ, f 0 (Fin.insertNth 0 0 y) =
        ∫ z' : Ebdy, (V (Φ (z', 0))) 0 ∂obdy.addHaar := by
      rw [← hebdy_map, hebdy_emb.integral_map]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have harg : e.symm (Fin.insertNth 0 0 y) = Φ (ebdy.symm y, 0) := by
        ext k; refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [e, ebdy, Φ]
      simp only [f, g, Function.comp_apply, harg]
    rw [hL, hH_eq]; exact (hdiv.trans hsum_faces).trans (congrArg Neg.neg hR)
  rw [addHaar_finBasis_eq_smul (n + 1), Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal hdet_posE.le, smul_eq_mul, hoE_int, addHaar_finBasis_eq_smul n,
    integral_smul_measure, ENNReal.toReal_ofReal hdet_posb.le, smul_eq_mul,
    ← det_boundaryNormalBasis_eq n]
  ring

private lemma basisAt_boundaryNormal_det {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    {α : M} {b : (𝓡∂ (n + 1)).boundary M}
    (hb : b.1 ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) α).baseSet) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let bE := (Module.finBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin)
    let w : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) b.1 :=
      fun k ↦ (trivializationAt E (TangentSpace (𝓡∂ (n + 1))) α).symmL ℝ b.1
        (boundaryNormalBasis n k)
    Real.sqrt (Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦ inner ℝ (w i) (w j))) =
      |bE.det (boundaryNormalBasis n)| * chartVolumeDensity (I := 𝓡∂ (n + 1)) α b.1 := by
  intro E bE w
  let e := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) α
  let b_chart := e.basisAt (Module.finBasis ℝ E) hb
  let b_chart' := b_chart.reindex (finCongr finrank_euclideanSpace_fin)
  let b_norm := e.basisAt (boundaryNormalBasis n) hb
  have hw_eq : ∀ k, w k = b_norm k := fun k ↦ by
    change (e.symmL ℝ b.1) (boundaryNormalBasis n k) = _; rw [TauCeti.Manifold.basisAt_apply]
  have hgram_w : Matrix.of (fun i j : Fin (n + 1) ↦ inner ℝ (w i) (w j)) =
      LinearMap.BilinForm.toMatrix b_norm (innerₗ (TangentSpace (𝓡∂ (n + 1)) b.1)) := by
    ext i j; simp [hw_eq]
  have hmat_eq : b_chart'.toMatrix b_norm = bE.toMatrix (boundaryNormalBasis n) := by
    ext i j; rw [Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply, ← hw_eq j]
    have hrep : w j = ∑ k : Fin (n + 1), bE.repr (boundaryNormalBasis n j) k • b_chart' k := by
      conv_lhs => change e.symmL ℝ b.1 (boundaryNormalBasis n j)
      conv_lhs => rw [← bE.sum_repr (boundaryNormalBasis n j), map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]; congr 1; rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply,
        TauCeti.Manifold.basisAt_apply]
    rw [hrep, map_sum]; simp
  have hgram_chart : (LinearMap.BilinForm.toMatrix b_chart'
      (innerₗ (TangentSpace (𝓡∂ (n + 1)) b.1))).det =
      (chartGramMatrix (I := 𝓡∂ (n + 1)) α b.1).det := by
    have hre : LinearMap.BilinForm.toMatrix b_chart' (innerₗ (TangentSpace (𝓡∂ (n + 1)) b.1)) =
        (chartGramMatrix (I := 𝓡∂ (n + 1)) α b.1).submatrix
          (finCongr finrank_euclideanSpace_fin).symm
          (finCongr finrank_euclideanSpace_fin).symm := by
      ext i j; rw [chartGramMatrix_eq_toMatrix α hb]
      simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.submatrix_apply, b_chart',
        Module.Basis.reindex_apply]; rfl
    rw [hre, Matrix.det_submatrix_equiv_self]
  rw [hgram_w, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b_chart' b_norm
    (innerₗ (TangentSpace (𝓡∂ (n + 1)) b.1)), Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hmat_eq, hgram_chart, ← Module.Basis.det_apply,
    show bE.det (boundaryNormalBasis n) * (chartGramMatrix (I := 𝓡∂ (n + 1)) α b.1).det *
      bE.det (boundaryNormalBasis n) = (bE.det (boundaryNormalBasis n)) ^ 2 *
      (chartGramMatrix (I := 𝓡∂ (n + 1)) α b.1).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, chartVolumeDensity_def]

private lemma boundary_flux_chart_density_identity {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    [IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary M)]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [RiemannianBundle (fun x : (𝓡∂ (n + 1)).boundary M ↦ TangentSpace (𝓡 n) x)]
    (hbdy_inner : ∀ (p : (𝓡∂ (n + 1)).boundary M) (u w : TangentSpace (𝓡 n) p),
      inner ℝ u w = inner ℝ (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val p u)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val p w))
    (b₀ b : (𝓡∂ (n + 1)).boundary M)
    (hb : b ∈ (chartAt (EuclideanSpace ℝ (Fin n)) b₀).source)
    (v : TangentSpace (𝓡∂ (n + 1)) b.1) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let bE := (Module.finBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin)
    let v0 := ((trivializationAt E (TangentSpace (𝓡∂ (n + 1))) b₀.1).continuousLinearMapAt
      ℝ b.1 v) 0;
    -|bE.det (boundaryNormalBasis n)| * chartVolumeDensity (I := 𝓡∂ (n + 1)) b₀.1 b.1 * v0 =
      chartVolumeDensity (I := 𝓡 n) b₀ b * inner ℝ v (unitOutwardNormal b.2) := by
  intro E bE v0
  let Ebdy := EuclideanSpace ℝ (Fin n)
  let eA := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) b₀.1
  let eB := trivializationAt Ebdy (TangentSpace (𝓡 n)) b₀
  have hbA : b.1 ∈ (chartAt (EuclideanHalfSpace (n + 1)) b₀.1).source := by
    simpa only [TauCeti.boundaryChartedSpace_chartAt_source, Set.mem_preimage] using hb
  have hbA' : b.1 ∈ eA.baseSet := by
    simpa only [eA, TangentBundle.trivializationAt_baseSet] using hbA
  have hbB' : b ∈ eB.baseSet := by simpa only [eB, TangentBundle.trivializationAt_baseSet] using hb
  let bbdy := (Module.finBasis ℝ Ebdy).reindex (finCongr finrank_euclideanSpace_fin)
  let w : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) b.1 :=
    fun k ↦ eA.symmL ℝ b.1 (boundaryNormalBasis n k)
  let b_norm := eA.basisAt (boundaryNormalBasis n) hbA'
  have hw_eq : ∀ k, w k = b_norm k := fun k ↦ by
    change (eA.symmL ℝ b.1) (boundaryNormalBasis n k) = _; rw [TauCeti.Manifold.basisAt_apply]
  have hw_succ : ∀ j : Fin n,
      w j.succ = mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val b (eB.symmL ℝ b (bbdy j)) := fun j ↦ by
    let u : TangentSpace (𝓡 n) b := eB.symmL ℝ b (bbdy j); let uE : Ebdy := u
    let mfu : TangentSpace (𝓡∂ (n + 1)) b.1 := mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val b u
    have heu : eB.continuousLinearMapAt ℝ b u = bbdy j := eB.continuousLinearMapAt_symmL hbB' _
    have htrB : eB.continuousLinearMapAt ℝ b u = tangentCoordChange (𝓡 n) b b₀ b u := by
      rw [eB.continuousLinearMapAt_apply_of_mem ℝ hbB']; rfl
    have hmf : (mfu : E) = TauCeti.euclideanHalfSpaceBoundaryParam n uE :=
      DFunLike.congr_fun (TauCeti.mfderiv_subtypeVal_boundary b) u
    have htrA : eA.continuousLinearMapAt ℝ b.1 mfu =
        tangentCoordChange (𝓡∂ (n + 1)) b.1 b₀.1 b.1
          (TauCeti.euclideanHalfSpaceBoundaryParam n uE) := by
      rw [eA.continuousLinearMapAt_apply_of_mem ℝ hbA']
      exact congrArg (tangentCoordChange (𝓡∂ (n + 1)) b.1 b₀.1 b.1) hmf
    have hcomm := TauCeti.tangentCoordChange_boundaryParam (mem_extChartAt_source b)
      (by rwa [extChartAt_source])
    have hcl_mfu : eA.continuousLinearMapAt ℝ b.1 mfu = boundaryNormalBasis n j.succ := by
      rw [htrA, boundaryNormalBasis_succ]
      have := congrArg (fun L : Ebdy →L[ℝ] E ↦ L uE) hcomm
      simp only [ContinuousLinearMap.comp_apply] at this; rw [this, ← htrB, heu]
    exact (eA.symmL_continuousLinearMapAt hbA' mfu).symm.trans
      (congrArg (eA.symmL ℝ b.1) hcl_mfu) |>.symm
  let ν : TangentSpace (𝓡∂ (n + 1)) b.1 := unitOutwardNormal b.2
  have hν_orth : ∀ j : Fin n, inner ℝ (w j.succ) ν = 0 := fun j ↦ by
    rw [hw_succ j, real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent b.2 _
  let c : Fin (n + 1) → ℝ := fun k ↦ b_norm.repr ν k
  have hcoord0 (z : TangentSpace (𝓡∂ (n + 1)) b.1) :
      (eA.continuousLinearMapAt ℝ b.1 z) 0 = b_norm.repr z 0 := by
    have hsum : eA.continuousLinearMapAt ℝ b.1 z =
        b_norm.repr z 0 • boundaryNormalBasis n 0 +
          ∑ j : Fin n, b_norm.repr z j.succ • boundaryNormalBasis n j.succ := by
      conv_lhs => rw [← b_norm.sum_repr z, Fin.sum_univ_succ, map_add, map_smul, map_sum]
      congr 1
      · rw [← hw_eq 0]; exact congrArg (b_norm.repr z 0 • ·) (eA.continuousLinearMapAt_symmL hbA' _)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, ← hw_eq j.succ]
        exact congrArg (b_norm.repr z j.succ • ·) (eA.continuousLinearMapAt_symmL hbA' _)
    have heval := congrArg (fun x : E ↦ x 0) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, boundaryNormalBasis_zero,
      PiLp.single_apply, ↓reduceIte, mul_one, boundaryNormalBasis_succ] at heval
    have hzero : (∑ j : Fin n, b_norm.repr z j.succ •
        TauCeti.euclideanHalfSpaceBoundaryParam n (bbdy j)) 0 = 0 := by
      have hcoe : (∑ j : Fin n, b_norm.repr z j.succ •
          TauCeti.euclideanHalfSpaceBoundaryParam n (bbdy j)).ofLp =
          ∑ j : Fin n, b_norm.repr z j.succ •
            (TauCeti.euclideanHalfSpaceBoundaryParam n (bbdy j)).ofLp := by
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
      rw [show (∑ j : Fin n, b_norm.repr z j.succ •
          TauCeti.euclideanHalfSpaceBoundaryParam n (bbdy j)) 0 = _ from congrFun hcoe 0,
        Finset.sum_apply]
      simp [TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero]
    rw [heval, hzero, add_zero]
  have hc0_lt : c 0 < 0 := by
    have hout := isOutwardPointing_unitOutwardNormal b.2
    rw [TauCeti.isOutwardPointing_iff_tangentCoordChange b.2 (by rwa [extChartAt_source])] at hout
    change (tangentCoordChange (𝓡∂ (n + 1)) b.1 b₀.1 b.1 ν) 0 < 0 at hout
    rw [← continuousLinearMapAt_eq_tangentCoordChange hbA ν] at hout
    exact (hcoord0 ν).symm.trans_lt hout
  have hν_expand : ν = c 0 • w 0 + ∑ j : Fin n, c j.succ • w j.succ := by
    have hrep := (b_norm.sum_repr ν).symm; rw [Fin.sum_univ_succ] at hrep
    simpa only [c, hw_eq] using hrep
  have hinner_w0_ν : inner ℝ (w 0) ν = (c 0)⁻¹ := by
    have h1 : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, norm_unitOutwardNormal, one_pow]
    conv_lhs at h1 => lhs; rw [hν_expand]
    rw [inner_add_left, real_inner_smul_left, sum_inner,
      Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_smul_left, hν_orth j, mul_zero],
      add_zero] at h1
    exact eq_inv_of_mul_eq_one_right h1
  let u₀ : TangentSpace (𝓡∂ (n + 1)) b.1 := (c 0)⁻¹ • ν
  have hw0_eq : w 0 = u₀ - ∑ j : Fin n, ((c 0)⁻¹ * c j.succ) • w j.succ := by
    have hs := congrArg (fun z ↦ (c 0)⁻¹ • z) hν_expand
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc0_lt.ne, one_smul, Finset.smul_sum] at hs
    exact eq_sub_of_add_eq hs.symm
  let u : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) b.1 := Fin.cons u₀ (fun j ↦ w j.succ)
  let Gw : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦ inner ℝ (w i) (w j)
  let Gu : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦ inner ℝ (u i) (u j)
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -((c 0)⁻¹ * c i) else 0
  have hT_det : T.det = 1 := by
    have hT_upper : Tᵀ.BlockTriangular id := fun i j hij ↦ by
      have hi0 : i ≠ 0 := fun h ↦ by subst h; exact (Fin.zero_le j).not_gt hij
      have hne : j ≠ i := ne_of_lt hij
      simp [T, hne, hi0]
    rw [← Matrix.det_transpose T, hT_upper.det_fintype]
    simp_rw [Matrix.det_toSquareBlock_id]; simp [T]
  have hw_from_u : ∀ j : Fin (n + 1), w j = ∑ k : Fin (n + 1), T k j • u k := fun j ↦ by
    refine Fin.cases ?_ (fun m ↦ ?_) j
    · rw [Fin.sum_univ_succ]
      simp only [T, Matrix.of_apply, ↓reduceIte, one_smul, Fin.succ_ne_zero, u, Fin.cons_zero,
        Fin.cons_succ]
      rw [hw0_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg (u₀ + ·) (Finset.sum_congr rfl fun m _ ↦ by rw [← neg_smul])
    · rw [Finset.sum_eq_single m.succ]
      · simp [T, u]
      · intro k _ hk; simp [T, hk, Fin.succ_ne_zero m]
      · intro hm; exact absurd (Finset.mem_univ m.succ) hm
  have hGw_eq : Gw = Tᵀ * Gu * T := by
    ext i j; simp only [Gw, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Gu]
    conv_lhs => rw [hw_from_u i, hw_from_u j, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hGu_det : Gu.det = (c 0)⁻¹ ^ 2 * (chartGramMatrix (I := 𝓡 n) b₀ b).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hGu00 : Gu 0 0 = (c 0)⁻¹ ^ 2 := by
      dsimp only [Gu, u, u₀]
      rw [Matrix.of_apply, Fin.cons_zero, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_unitOutwardNormal]; ring
    have hGu0s : ∀ j : Fin n, Gu 0 j.succ = 0 := fun j ↦ by
      dsimp only [Gu, u, u₀]
      rw [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, real_inner_smul_left, real_inner_comm,
        hν_orth j, mul_zero]
    have hsub : (Gu.submatrix Fin.succ Fin.succ).det = (chartGramMatrix (I := 𝓡 n) b₀ b).det := by
      have hsub_eq : Gu.submatrix Fin.succ Fin.succ =
          (chartGramMatrix (I := 𝓡 n) b₀ b).submatrix
            (finCongr finrank_euclideanSpace_fin).symm
            (finCongr finrank_euclideanSpace_fin).symm := by
        ext i j; simp only [Gu, Matrix.submatrix_apply, Matrix.of_apply, u, Fin.cons_succ, hw_succ]
        rw [← hbdy_inner, chartGramMatrix_apply, chartLocalFrame_eq_symmL,
          chartLocalFrame_eq_symmL]
        simp only [bbdy, Module.Basis.reindex_apply]; rfl
      rw [hsub_eq, Matrix.det_submatrix_equiv_self]
    simp only [hGu00, hGu0s, Fin.succAbove_zero, hsub, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero, Fin.val_zero, pow_zero, one_mul]
  have hdet_eq : Gw.det = (c 0)⁻¹ ^ 2 * (chartGramMatrix (I := 𝓡 n) b₀ b).det := by
    rw [hGw_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hT_det, mul_one, one_mul,
      hGu_det]
  have hsqrt_Gw := basisAt_boundaryNormal_det hbA'
  have hsqrt_Gu : Real.sqrt Gw.det = (-(c 0))⁻¹ * chartVolumeDensity (I := 𝓡 n) b₀ b := by
    rw [hdet_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_inv, abs_of_neg hc0_lt,
      chartVolumeDensity_def]
  have hdens_rel :
      |bE.det (boundaryNormalBasis n)| * chartVolumeDensity (I := 𝓡∂ (n + 1)) b₀.1 b.1 * (-c 0) =
        chartVolumeDensity (I := 𝓡 n) b₀ b := by
    calc |bE.det (boundaryNormalBasis n)| * chartVolumeDensity (I := 𝓡∂ (n + 1)) b₀.1 b.1 * (-c 0)
        = ((-(c 0))⁻¹ * chartVolumeDensity (I := 𝓡 n) b₀ b) * (-c 0) := by rw [← hsqrt_Gw, hsqrt_Gu]
      _ = ((-(c 0))⁻¹ * (-c 0)) * chartVolumeDensity (I := 𝓡 n) b₀ b := by ring
      _ = chartVolumeDensity (I := 𝓡 n) b₀ b := by
            rw [inv_mul_cancel₀ (neg_ne_zero.mpr hc0_lt.ne), one_mul]
  have hinner_vν : inner ℝ v ν = v0 * (c 0)⁻¹ := by
    have hv_expand : v =
        (b_norm.repr v 0) • w 0 + ∑ j : Fin n, (b_norm.repr v j.succ) • w j.succ := by
      have hrep := (b_norm.sum_repr v).symm; rw [Fin.sum_univ_succ] at hrep
      simpa only [hw_eq] using hrep
    conv_lhs => rw [hv_expand, (hcoord0 v).symm]
    rw [inner_add_left, real_inner_smul_left, hinner_w0_ν, sum_inner,
      Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_smul_left, hν_orth j, mul_zero], add_zero]
  rw [← hdens_rel, hinner_vν]; field_simp [hc0_lt.ne]

private lemma mem_boundary_iff_extChartAt_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    (α : M) {x : M} (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) :
    x ∈ (𝓡∂ (n + 1)).boundary M ↔ (extChartAt (𝓡∂ (n + 1)) α x) 0 = 0 := by
  simpa [extChartAt_coe, modelWithCornersEuclideanHalfSpace_toFun] using
    TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
      (e := chartAt (EuclideanHalfSpace (n + 1)) α) (by rwa [← extChartAt_source (I := 𝓡∂ (n + 1))])

private lemma isOpen_extChartAt_target_inter_pos {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M] (α : M) :
    IsOpen ((extChartAt (𝓡∂ (n + 1)) α).target ∩
      {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z 0}) := by
  rw [isOpen_iff_mem_nhds]; rintro z ⟨ht, hz0⟩
  set y := (extChartAt (𝓡∂ (n + 1)) α).symm z
  have hy_ext := (extChartAt (𝓡∂ (n + 1)) α).map_target ht
  have hzy : extChartAt (𝓡∂ (n + 1)) α y = z := (extChartAt _ α).right_inv ht
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint y := by
    rw [TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
      (e := chartAt (EuclideanHalfSpace (n + 1)) α)
      (by rwa [← extChartAt_source (I := 𝓡∂ (n + 1))])]
    exact (congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w 0) hzy).symm ▸ mem_ofPred.mp hz0
  exact Filter.inter_mem (hzy ▸
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := 1) one_ne_zero α hy_ext hint)
    ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).mem_nhds hz0)

private lemma mvfderiv_chartLocalFrame_of_pos {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    (α : M) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) (hz0 : 0 < z 0) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f ((extChartAt (𝓡∂ (n + 1)) α).symm z))
    (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :
    mvfderiv (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) α).symm z)
      (chartLocalFrame (I := 𝓡∂ (n + 1)) α k ((extChartAt (𝓡∂ (n + 1)) α).symm z)) =
      fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm) z
        (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))) k) := by
  have hy : (extChartAt (𝓡∂ (n + 1)) α).symm z ∈
      (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact (extChartAt _ α).map_target hz
  have hr : range (𝓡∂ (n + 1)) ∈ 𝓝 z := Filter.mem_of_superset
    ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).mem_nhds hz0)
    fun _ hw ↦ (range_modelWithCornersEuclideanHalfSpace (n + 1)).symm ▸ le_of_lt (mem_ofPred.mp hw)
  have h := mvfderiv_comp_apply_of_eq (g := f) z hf
    ((mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ (n + 1)) hz).mdifferentiableAt hr) rfl
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))) k)
  rw [mvfderiv_eq_fderiv] at h
  rw [chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hy,
    (extChartAt _ α).right_inv hz, mfderivWithin_of_mem_nhds hr]
  exact h.symm

/-- **Chart-supported Riemannian divergence theorem with boundary flux**: if `Y` is continuous on
`M`, `C^1` at every interior point, has compact support inside a single half-space chart centered at
`α` (where either `α ∈ ∂M` or `tsupport Y` is disjoint from `∂M`), and `div Y` is integrable against
`dV_g`, then `∫_M div Y dV_g = ∫_∂M ⟪Y, ν⟫ dσ_g`. -/
theorem integral_divergence_eq_boundary_of_tsupport_subset
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (α : M) {Y : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hYc : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 0 (T% Y))
    (hYint_d : ∀ x ∉ (𝓡∂ (n + 1)).boundary M,
      ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% Y) x)
    (hY_supp : IsCompact (tsupport (α := EuclideanSpace ℝ (Fin (n + 1))) Y))
    (hY_sub : tsupport (α := EuclideanSpace ℝ (Fin (n + 1))) Y ⊆
      (chartAt (EuclideanHalfSpace (n + 1)) α).source)
    (hY_bdy : α ∈ (𝓡∂ (n + 1)).boundary M ∨
      Disjoint (tsupport (α := EuclideanSpace ℝ (Fin (n + 1))) Y) ((𝓡∂ (n + 1)).boundary M))
    (hY_integrable : Integrable (divergence (𝓡∂ (n + 1)) Y)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    ∫ x, divergence (𝓡∂ (n + 1)) Y x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ b : (𝓡∂ (n + 1)).boundary M,
        inner ℝ (Y b.1) (unitOutwardNormal b.2) ∂riemannianBoundaryVolume n M := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1)); let Ebdy := EuclideanSpace ℝ (Fin n)
  let φ := extChartAt (𝓡∂ (n + 1)) α
  let eA := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) α
  let bE := (Module.finBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin)
  let Φ := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n
  let projHalf : E → E := fun z ↦ Φ ((Φ.symm z).1, max 0 ((Φ.symm z).2))
  let ψ : ℝ → ℝ := fun t ↦ max 0 (min 1 (1 + t))
  let rawV : E → E := fun z ↦ if z ∈ φ.target then
    chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) •
      (eA.continuousLinearMapAt ℝ (φ.symm z) (Y (φ.symm z))) else 0
  let V : E → E := fun z ↦ ψ (z 0) • rawV (projHalf z)
  have hproj_cont : Continuous projHalf :=
    Φ.continuous.comp ((Continuous.fst Φ.symm.continuous).prodMk
      (continuous_const.max (Continuous.snd Φ.symm.continuous)))
  have hproj_zero_le {z : E} (hz : 0 ≤ z 0) : projHalf z = z := by
    dsimp only [projHalf]
    rw [TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_snd n z, max_eq_right hz,
      ← TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_snd n z, Φ.apply_symm_apply]
  have hproj_mem_range (z : E) : projHalf z ∈ range (𝓡∂ (n + 1)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]; change 0 ≤ (projHalf z) 0
    dsimp only [projHalf]; rw [TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]
    exact le_max_left _ _
  have hψ_one {t : ℝ} (ht : 0 ≤ t) : ψ t = 1 := by
    dsimp only [ψ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hψ_zero {t : ℝ} (ht : t ≤ -1) : ψ t = 0 := by
    dsimp only [ψ]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hψ_cont : Continuous ψ :=
    continuous_const.max (continuous_const.min (continuous_const.add continuous_id))
  have hK_sub : tsupport (α := E) Y ⊆ φ.source := by simpa only [φ, extChartAt_source] using hY_sub
  have hK' : IsCompact (φ '' tsupport (α := E) Y) :=
    hY_supp.image_of_continuousOn ((continuousOn_extChartAt α).mono hK_sub)
  have hK'_sub : φ '' tsupport (α := E) Y ⊆ φ.target := (φ.mapsTo.mono_left hK_sub).image_subset
  have hraw_zero {w : E} (hw : w ∉ φ '' tsupport (α := E) Y) : rawV w = 0 := by
    dsimp only [rawV]; split_ifs with hwt
    · have hY0 : Y (φ.symm w) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hw ⟨_, hmem, φ.right_inv hwt⟩
      rw [hY0, map_zero, smul_zero]
    · rfl
  let _ : IsManifold (𝓡∂ (n + 1)) ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 2 M)
  let _ : IsManifold (𝓡∂ (n + 1)) (0 + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 1 M)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 E
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  have hraw_cont : ContinuousOn rawV φ.target := by
    have hdens : ContinuousOn (chartVolumeDensity (I := 𝓡∂ (n + 1)) α) φ.source := by
      simpa only [φ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := 0) α).continuousOn
    have hcl : ContinuousOn (fun y ↦ eA.continuousLinearMapAt ℝ y (Y y)) φ.source := by
      have hsub : φ.source ⊆ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) ⁻¹' eA.source :=
        fun y hy ↦ by
          simp only [Set.mem_preimage, Trivialization.mem_source]
          simpa only [eA, φ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
      refine ((continuous_snd.comp_continuousOn eA.continuousOn).comp
        hYc.continuous.continuousOn hsub).congr fun y hy ↦ ?_
      have hy' : y ∈ eA.baseSet := by
        simpa only [eA, φ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
      exact eA.continuousLinearMapAt_apply_of_mem ℝ hy' (Y y)
    exact ((hdens.comp (continuousOn_extChartAt_symm α) φ.mapsTo_symm).smul
      (hcl.comp (continuousOn_extChartAt_symm α) φ.mapsTo_symm)).congr fun z hz ↦ by
        dsimp only [rawV]; rw [ite_eq_left hz]; rfl
  have hV_cont : Continuous V := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : projHalf z ∈ φ '' tsupport (α := E) Y
    · have hpre : projHalf ⁻¹' φ.target = (fun w ↦ (𝓡∂ (n + 1)).symm (projHalf w)) ⁻¹'
          (chartAt (EuclideanHalfSpace (n + 1)) α).target := by
        ext w; simp only [Set.mem_preimage, φ, extChartAt_target, Set.mem_inter_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hproj_mem_range w⟩⟩
      have hU_open : IsOpen (projHalf ⁻¹' φ.target) :=
        hpre ▸ (chartAt (EuclideanHalfSpace (n + 1)) α).open_target.preimage
          ((𝓡∂ (n + 1)).continuous_symm.comp hproj_cont)
      exact ((hψ_cont.comp (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).continuousAt).smul
        (((hraw_cont (projHalf z) (hK'_sub hz)).comp hproj_cont.continuousWithinAt
          (Set.mapsTo_preimage projHalf φ.target)).continuousAt (hU_open.mem_nhds (hK'_sub hz)))
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [(hK'.isClosed.isOpen_compl.preimage hproj_cont).mem_nhds hz] with w hw
      dsimp only [V]; rw [hraw_zero hw, smul_zero]
  have hV_supp : HasCompactSupport V := by
    obtain ⟨R, _, hRbd⟩ := (Φ.toHomeomorph.isCompact_preimage.mpr hK').isBounded.exists_pos_norm_lt
    refine HasCompactSupport.intro (((isCompact_closedBall (0 : Ebdy) R).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := R))).image Φ.continuous) fun z hz ↦ ?_
    by_cases hz0 : z 0 ≤ -1
    · simp [V, hψ_zero hz0]
    · have hproj_not : projHalf z ∉ φ '' tsupport (α := E) Y := fun hmem ↦ by
        have hnorm := hRbd (Φ.symm (projHalf z)) (by
          simpa only [Set.mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph,
            Φ.apply_symm_apply] using hmem)
        rw [Φ.symm_apply_apply] at hnorm
        exact hz ⟨Φ.symm z, ⟨mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hnorm.le),
          by rw [TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_snd]; linarith,
          (le_max_right 0 _).trans ((le_abs_self _).trans ((le_max_right _ _).trans hnorm.le))⟩,
          Φ.apply_symm_apply z⟩
      simp [V, hraw_zero hproj_not]
  have hpos_open : IsOpen {z : E | 0 < z 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have hV_eq_pos {z : E} (hz0 : 0 < z 0) : V z = rawV z := by
    dsimp only [V]; rw [hψ_one hz0.le, one_smul, hproj_zero_le hz0.le]
  let coeff (k : Fin (Module.finrank ℝ E)) : E → ℝ := fun w ↦
    chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm w) *
      eA.localFrameCoeff (𝓡∂ (n + 1)) (Module.finBasis ℝ E) k (φ.symm w) (Y (φ.symm w))
  have hV_rep {z : E} (hzt : z ∈ φ.target) (hz0 : 0 < z 0) :
      V =ᶠ[𝓝 z] fun w ↦ ∑ k, coeff k w • Module.finBasis ℝ E k := by
    filter_upwards [(isOpen_extChartAt_target_inter_pos α).mem_nhds ⟨hzt, hz0⟩] with w ⟨hwt, hw0⟩
    have hw_src : φ.symm w ∈ eA.baseSet := by
      simpa only [eA, φ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        φ.map_target hwt
    rw [hV_eq_pos hw0]; dsimp only [rawV]; rw [ite_eq_left hwt]
    conv_lhs => rw [← (eA.basisAt (Module.finBasis ℝ E) hw_src).sum_repr (Y (φ.symm w)),
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, TauCeti.Manifold.basisAt_apply, eA.continuousLinearMapAt_symmL hw_src,
      smul_smul, ← eA.localFrameCoeff_apply_of_mem_baseSet (I := 𝓡∂ (n + 1))
        (Module.finBasis ℝ E) hw_src Y k]
  have hy_int_of {z : E} (hzt : z ∈ φ.target) (hz0 : 0 < z 0) :
      φ.symm z ∉ (𝓡∂ (n + 1)).boundary M := fun hxb ↦ by
    have h0 := (mem_boundary_iff_extChartAt_zero α (φ.map_target hzt)).mp hxb
    change (φ (φ.symm z)) 0 = 0 at h0; rw [φ.right_inv hzt] at h0; linarith [mem_ofPred.mp hz0]
  have hzero_off {z : E} (hz0 : 0 < z 0) (hz : z ∉ φ '' tsupport (α := E) Y) : V =ᶠ[𝓝 z] 0 := by
    filter_upwards [(hpos_open.sdiff hK'.isClosed).mem_nhds ⟨hz0, hz⟩] with w ⟨hw0, hwn⟩
    rw [hV_eq_pos hw0, hraw_zero hwn]; rfl
  have hV_cd : ContDiffOn ℝ 1 V {z : E | 0 < z 0} := fun z hz0 ↦ by
    by_cases hz : z ∈ φ '' tsupport (α := E) Y
    · have hzt : z ∈ φ.target := hK'_sub hz
      have hy_base : φ.symm z ∈ eA.baseSet := by
        simpa only [eA, φ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
          φ.map_target hzt
      have hsymm_nhd : φ.target ∈ 𝓝 z := Filter.mem_of_superset
        ((isOpen_extChartAt_target_inter_pos α).mem_nhds ⟨hzt, hz0⟩) inter_subset_left
      have hsymm_cd : ContMDiffAt 𝓘(ℝ, E) (𝓡∂ (n + 1)) 1 φ.symm z :=
        ((contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := 1) α z hzt).contMDiffAt
          hsymm_nhd).of_le le_rfl
      have hdens_at := (contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := 1) α).contMDiffAt
        (eA.open_baseSet.mem_nhds hy_base)
      have hcoeff_at (k : Fin (Module.finrank ℝ E)) :=
        contMDiffAt_localFrameCoeff (Module.finBasis ℝ E) hy_base (hYint_d _ (hy_int_of hzt hz0)) k
      have hsum_cd : ContDiffAt ℝ 1 (fun w ↦ ∑ k, coeff k w • Module.finBasis ℝ E k) z :=
        ContDiffAt.sum fun k _ ↦ (contMDiffAt_iff_contDiffAt.mp
          ((hdens_at.comp z hsymm_cd).mul ((hcoeff_at k).comp z hsymm_cd))).smul contDiffAt_const
      exact (hsum_cd.congr_of_eventuallyEq (hV_rep hzt hz0)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hzero_off hz0 hz)).contDiffWithinAt
  have htr_V {z : E} (hz0 : 0 < z 0) : LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap =
      if z ∈ φ.target then chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) *
        divergence (𝓡∂ (n + 1)) Y (φ.symm z) else 0 := by
    by_cases hz : z ∈ φ '' tsupport (α := E) Y
    · have hzt : z ∈ φ.target := hK'_sub hz
      simp only [hzt, ↓reduceIte]
      have hy_base : φ.symm z ∈ eA.baseSet := by
        simpa only [eA, φ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
          φ.map_target hzt
      have hY_at := hYint_d _ (hy_int_of hzt hz0)
      have hdens_at : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ)
          (chartVolumeDensity (I := 𝓡∂ (n + 1)) α) (φ.symm z) :=
        ((contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := 1) α).contMDiffAt
          (eA.open_baseSet.mem_nhds hy_base)).mdifferentiableAt one_ne_zero
      have hcoeff_at (k : Fin (Module.finrank ℝ E)) : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ)
          (fun y ↦ eA.localFrameCoeff (𝓡∂ (n + 1)) (Module.finBasis ℝ E) k y (Y y)) (φ.symm z) :=
        (contMDiffAt_localFrameCoeff (Module.finBasis ℝ E) hy_base hY_at k).mdifferentiableAt
          one_ne_zero
      have hsymm_nhd : φ.target ∈ 𝓝 z := Filter.mem_of_superset
        ((isOpen_extChartAt_target_inter_pos α).mem_nhds ⟨hzt, hz0⟩) inter_subset_left
      have hcoeff_diff (k : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ (coeff k) z :=
        ((hdens_at.mul (hcoeff_at k)).comp z (((contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1))
          (n := 1) α z hzt).contMDiffAt hsymm_nhd).mdifferentiableAt one_ne_zero)).differentiableAt
      have hfd : fderiv ℝ V z = ∑ k, (fderiv ℝ (coeff k) z).smulRight (Module.finBasis ℝ E k) := by
        rw [(hV_rep hzt hz0).fderiv_eq, fderiv_fun_sum fun k _ ↦ (hcoeff_diff k).smul_const _]
        exact Finset.sum_congr rfl fun k _ ↦ fderiv_smul_const (hcoeff_diff k) _
      rw [hfd, LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E),
        TauCeti.chartVolumeDensity_mul_divergence α hy_base (hY_at.mdifferentiableAt one_ne_zero)]
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, sum_apply, ContinuousLinearMap.smulRight_apply, map_sum,
        map_smul, Module.Basis.repr_self]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finsupp.applyAddHom_apply, map_sum]
      simp only [Finsupp.applyAddHom_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      dsimp only [coeff, φ, eA]
      exact (mvfderiv_chartLocalFrame_of_pos α hzt hz0 (hdens_at.mul (hcoeff_at k)) k).symm
    · rw [(hzero_off hz0 hz).fderiv_eq]
      change LinearMap.trace ℝ E (fderiv ℝ (fun _ : E ↦ (0 : E)) z).toLinearMap = _
      rw [fderiv_const_apply]; simp only [ContinuousLinearMap.toLinearMap_zero, map_zero]
      split_ifs with hzt
      · rw [TauCeti.Manifold.divergence_eq_zero_of_notMem_tsupport (𝓡∂ (n + 1))
          fun hmem ↦ hz ⟨_, hmem, φ.right_inv hzt⟩, mul_zero]
      · rfl
  let S : Set E := φ.target ∩ {z : E | 0 < z 0}
  let s₀ : Set M := φ.source ∩ φ ⁻¹' {z : E | 0 < z 0}
  have hs₀_sub : s₀ ⊆ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact inter_subset_left
  have hs₀_meas : MeasurableSet s₀ := (isOpen_extChartAt_preimage' α hpos_open).measurableSet
  have himg : φ '' s₀ = S := by
    ext z
    refine ⟨fun ⟨x, ⟨hxs, hxz⟩, hx⟩ ↦ ⟨hx ▸ φ.map_source hxs, hx ▸ hxz⟩,
      fun ⟨hzt, hz0⟩ ↦ ⟨φ.symm z, ⟨φ.map_target hzt, ?_⟩, φ.right_inv hzt⟩⟩
    change (φ (φ.symm z)) 0 > 0; rwa [φ.right_inv hzt]
  have hS_open : IsOpen S := isOpen_extChartAt_target_inter_pos α
  have hLHS_int : IntegrableOn (fun z ↦ chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) *
        divergence (𝓡∂ (n + 1)) Y (φ.symm z)) S (Module.finBasis ℝ E).addHaar ∧
      ∫ z in S, chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) *
          divergence (𝓡∂ (n + 1)) Y (φ.symm z) ∂(Module.finBasis ℝ E).addHaar =
        ∫ x, divergence (𝓡∂ (n + 1)) Y x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
    have hset_int := TauCeti.setIntegral_riemannianVolume_of_subset
      (I := 𝓡∂ (n + 1)) hs₀_sub hs₀_meas (divergence (𝓡∂ (n + 1)) Y)
    rw [himg] at hset_int; simp_rw [smul_eq_mul] at hset_int
    have hdiff_null : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M (φ.source \ s₀) = 0 := by
      refine measure_mono_null (fun x ⟨hxs, hxnot⟩ ↦ ?_)
        (riemannianVolume_boundary_eq_zero (n := n) (M := M))
      rw [mem_boundary_iff_extChartAt_zero α hxs]
      have h0le : 0 ≤ (φ x) 0 := by
        have hm := extChartAt_target_subset_range α (φ.map_source hxs)
        rwa [range_modelWithCornersEuclideanHalfSpace] at hm
      exact le_antisymm (not_lt.mp fun hlt ↦ hxnot ⟨hxs, hlt⟩) h0le
    have hs₀_ae : s₀ =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] φ.source :=
      (show φ.source \ (φ.source \ s₀) = s₀ by ext x; simp only [Set.mem_sdiff]; tauto) ▸
        sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hdiff_null)
    have hM_eq : ∫ x in s₀, divergence (𝓡∂ (n + 1)) Y x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
        ∫ x, divergence (𝓡∂ (n + 1)) Y x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
      rw [setIntegral_congr_set hs₀_ae,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          TauCeti.Manifold.divergence_eq_zero_of_notMem_tsupport (𝓡∂ (n + 1)) fun hm ↦
            hx (hK_sub hm)]
    have htr_cont : ContinuousOn (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap) S :=
      ((LinearMap.trace ℝ E).comp
        (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional.comp_continuousOn
        ((hV_cd.continuousOn_fderiv_of_isOpen hpos_open le_rfl).mono inter_subset_right)
    have haesm : AEStronglyMeasurable
        (fun z ↦ chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) *
          divergence (𝓡∂ (n + 1)) Y (φ.symm z)) ((Module.finBasis ℝ E).addHaar.restrict S) :=
      (htr_cont.aestronglyMeasurable hS_open.measurableSet).congr
        ((ae_restrict_mem hS_open.measurableSet).mono fun z hz ↦ by
          dsimp only; rw [htr_V hz.2]; simp only [hz.1, ↓reduceIte])
    have hfin : HasFiniteIntegral (fun z ↦ chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) *
          divergence (𝓡∂ (n + 1)) Y (φ.symm z)) ((Module.finBasis ℝ E).addHaar.restrict S) := by
      have hl := TauCeti.setLIntegral_riemannianVolume_of_subset (I := 𝓡∂ (n + 1))
        hs₀_sub hs₀_meas (fun x ↦ ‖divergence (𝓡∂ (n + 1)) Y x‖ₑ)
      rw [himg] at hl
      have hl_eq : ∫⁻ z in S, ‖chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) *
            divergence (𝓡∂ (n + 1)) Y (φ.symm z)‖ₑ ∂(Module.finBasis ℝ E).addHaar =
          ∫⁻ x in s₀, ‖divergence (𝓡∂ (n + 1)) Y x‖ₑ ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
        rw [hl]; refine setLIntegral_congr_fun hS_open.measurableSet fun z _ ↦ ?_
        rw [eNorm_mul,
          Real.eNorm_of_nonneg (TauCeti.chartVolumeDensity_nonneg (I := 𝓡∂ (n + 1)) α _)]
      rw [HasFiniteIntegral, hl_eq]
      exact (MeasureTheory.setLIntegral_le_lintegral _ _).trans_lt hY_integrable.hasFiniteIntegral
    exact ⟨⟨haesm, hfin⟩, hset_int.symm.trans hM_eq⟩
  have hVint : IntegrableOn (fun z ↦ LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap)
      {z : E | 0 < z 0} (Module.finBasis ℝ E).addHaar := by
    refine ((hLHS_int.1.integrable_indicator hS_open.measurableSet).integrableOn).congr_fun
      (fun z hz0 ↦ ?_) hpos_open.measurableSet
    rw [htr_V hz0]; by_cases hzt : z ∈ φ.target <;> simp [S, hzt, hz0]
  have hdiv_V := integral_trace_fderiv_halfSpace_eq_boundary hV_cont hV_supp hV_cd hVint
  dsimp only at hdiv_V
  have hL_eq : ∫ z in {z : E | 0 < z 0}, LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap
        ∂(Module.finBasis ℝ E).addHaar =
      ∫ x, divergence (𝓡∂ (n + 1)) Y x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
    rw [← hLHS_int.2, ← integral_indicator hpos_open.measurableSet,
      ← integral_indicator hS_open.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz0 : 0 < z 0
    · rw [indicator_of_mem hz0, htr_V hz0]; by_cases hzt : z ∈ φ.target
      · rw [ite_eq_left hzt, indicator_of_mem (s := S) ⟨hzt, hz0⟩]
      · rw [ite_eq_right hzt, indicator_of_notMem (s := S) (fun h ↦ hzt h.1)]
    · rw [indicator_of_notMem hz0, indicator_of_notMem (s := S) fun h ↦ hz0 h.2]
  rw [hL_eq] at hdiv_V; rw [hdiv_V]
  rcases hY_bdy with hα | hdisj
  · let b₀ : (𝓡∂ (n + 1)).boundary M := ⟨α, hα⟩
    refine riemannianBoundaryVolume_with_instances n M
      (fun μ ↦ -|bE.det (boundaryNormalBasis n)| *
          ∫ z' : Ebdy, (V (Φ (z', 0))) 0 ∂(Module.finBasis ℝ Ebdy).addHaar =
        ∫ b : (𝓡∂ (n + 1)).boundary M, inner ℝ (Y b.1) (unitOutwardNormal b.2) ∂μ)
      fun hinner_bdy ↦ ?_
    have hV_bdy : ∀ z' : Ebdy, -|bE.det (boundaryNormalBasis n)| * (V (Φ (z', 0))) 0 =
        (extChartAt (𝓡 n) b₀).target.indicator (fun z' ↦
          chartVolumeDensity (I := 𝓡 n) b₀ ((extChartAt (𝓡 n) b₀).symm z') *
            inner ℝ (Y ((extChartAt (𝓡 n) b₀).symm z').1)
              (unitOutwardNormal ((extChartAt (𝓡 n) b₀).symm z').2)) z' := fun z' ↦ by
      have harg := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero_eq_boundaryParam n z'
      have hz0 : (Φ (z', 0)) 0 = 0 := by
        rw [harg, TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero]
      have hV0 : V (Φ (z', 0)) = rawV (Φ (z', 0)) := by
        dsimp only [V]; rw [hψ_one hz0.ge, one_smul, hproj_zero_le hz0.ge]
      have htarg_iff : Φ (z', 0) ∈ φ.target ↔ z' ∈ (extChartAt (𝓡 n) b₀).target := by
        dsimp only [φ]; rw [harg]; exact TauCeti.boundaryParam_mem_extChartAt_target_iff b₀ z'
      rw [hV0]
      by_cases hzt : Φ (z', 0) ∈ φ.target
      · have hz' := htarg_iff.mp hzt
        dsimp only [rawV]; simp only [hzt, ↓reduceIte, indicator_of_mem hz']
        set b := (extChartAt (𝓡 n) b₀).symm z'
        have hb_src : b ∈ (chartAt Ebdy b₀).source := by
          rw [← extChartAt_source (I := 𝓡 n)]; exact (extChartAt (𝓡 n) b₀).map_target hz'
        have hb1 : b.1 = φ.symm (Φ (z', 0)) := by
          rw [harg]; dsimp only [b, φ]
          rw [extChartAt_coe_symm, extChartAt_coe_symm, Function.comp_apply, Function.comp_apply,
            modelWithCornersSelf_coe_symm, id_eq,
            EuclideanHalfSpace.modelWithCornersEuclideanHalfSpace_symm_boundaryParam]
          exact TauCeti.boundaryChartedSpace_chartAt_symm_apply M b₀ (by
            simpa [TauCeti.boundaryChartedSpace_chartAt_target] using hz')
        have hdens := boundary_flux_chart_density_identity (fun p u w ↦ (hinner_bdy p u w).trans (by
          dsimp only [bdyMetric0]
          rw [Bundle.ContMDiffRiemannianMetric.restrictBoundaryTangentSpace_inner,
            Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl))
          b₀ b hb_src (Y b.1)
        dsimp only at hdens; rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, ← hb1]; exact hdens
      · simp only [rawV, hzt, ↓reduceIte, PiLp.zero_apply, mul_zero,
          indicator_of_notMem (mt htarg_iff.mpr hzt)]
    rw [← integral_const_mul, integral_congr_ae (Eventually.of_forall hV_bdy),
      integral_indicator (isOpen_extChartAt_target (I := 𝓡 n) b₀).measurableSet,
      ← (extChartAt (𝓡 n) b₀).image_source_eq_target, extChartAt_source]
    have hset_b := TauCeti.setIntegral_riemannianVolume_of_subset (I := 𝓡 n)
      (M := (𝓡∂ (n + 1)).boundary M) (α := b₀) (s := (chartAt Ebdy b₀).source)
      Subset.rfl (chartAt Ebdy b₀).open_source.measurableSet
      (fun b ↦ inner ℝ (Y b.1) (unitOutwardNormal b.2))
    simp_rw [smul_eq_mul] at hset_b; rw [← hset_b]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb ↦ ?_
    have hYb0 : Y b.1 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hb (by
      dsimp only [b₀]; rw [TauCeti.boundaryChartedSpace_chartAt_source]; exact hY_sub hm)
    rw [hYb0, inner_zero_left]
  · have hYb0 : ∀ b : (𝓡∂ (n + 1)).boundary M, Y b.1 = 0 := fun b ↦
      image_eq_zero_of_notMem_tsupport (hdisj.notMem_of_mem_right b.2)
    have hLHS0 : ∫ z' : Ebdy, (V (Φ (z', 0))) 0 ∂(Module.finBasis ℝ Ebdy).addHaar = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z' ↦ ?_)
      have hz0 : (Φ (z', 0)) 0 = 0 := by
        rw [TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero_eq_boundaryParam,
          TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero]
      have hV0 : V (Φ (z', 0)) = rawV (Φ (z', 0)) := by
        dsimp only [V]; rw [hψ_one hz0.ge, one_smul, hproj_zero_le hz0.ge]
      dsimp only; rw [hV0]; dsimp only [rawV]; split_ifs with hzt
      · simp [hYb0 ⟨_, (mem_boundary_iff_extChartAt_zero α (φ.map_target hzt)).mpr
          (by change (φ (φ.symm (Φ (z', 0)))) 0 = 0; rw [φ.right_inv hzt, hz0])⟩]
      · rfl
    rw [hLHS0, mul_zero]; symm
    exact integral_eq_zero_of_ae (Eventually.of_forall fun b ↦ by simp [hYb0 b])

end PohozaevSchoenHelpers

end TauCeti.Manifold
