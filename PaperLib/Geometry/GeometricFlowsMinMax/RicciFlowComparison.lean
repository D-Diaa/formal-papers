/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.GeometricFlowsMinMax.LocalVolumeChain
public import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowVolume
public import PaperLib.Geometry.Riemannian.TwoNonnegCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Intrinsic Metric Distance, Bishop–Gromov Volume Comparison, and Gaussian Tails for Ricci Flow

This module provides the shared Layer 3 (under standard Lean axioms) infrastructure for intrinsic
Riemannian distance,
metric curvature interfaces, Bishop–Gromov geodesic ball volume comparison, and Gaussian tail
decay along Ricci flow on compact connected boundaryless smooth manifolds:

1. **Canonical intrinsic metric distance & curvature interfaces**: `metricDist`, `metricDistBall`,
   `withMetricSpace`, `withMetricSpaceOfT3`, `wmDist`, `wmBall`, `metricDist_eq_wmDist`,
   `HasMetricNonnegSectionalCurvature`, `HasMetricTwoNonnegCurvatureOperator`, `metricRmNormSq`,
   `metricRmNorm`, `metricScalarCurvature_ge_finrank_mul_ricci`, and the upper distance distortion
   bound `metricDist_le_exp_mul` under `Ric_{g(τ)} ≥ κ g(τ)`.
2. **standard Lean axioms Bishop–Gromov bridge**: bridges `ContMDiffRiemannianMetric` to
   `WithMetric g` to
   derive `metricRiemannianVolume_ball_div_modelBallVolume_antitoneOn`,
   `metricRiemannianVolume_ball_le_modelBallVolume`, `modelBallVolume_nonpos_ge_euclidean`, and
   the uniform geodesic ball volume lower bounds `exists_ball_volume_lower_bounds_of_diam` from a
   uniform diameter bound along Ricci flow.
3. **Model-space exponential bounds and Gaussian tail decay**: `modelSine_le_mul_exp`,
   `modelBallVolume_le_mul_exp`, `gaussianTailConst`, and the uniform Gaussian complement tail
   estimate `integral_compl_metricDistBall_exp_neg_dist_sq_le`.
4. **Concrete witness under standard Lean axioms**:
   `sphereTwo_bishopGromov_and_gaussianTail_witness` verifying the
   hypotheses and conclusions on the round unit `2`-sphere.

## Main declarations

* `TauCeti.Manifold.metricDist`, `TauCeti.Manifold.metricDistBall`,
  `TauCeti.Manifold.metricDistBall_eq_metricBall`,
  `TauCeti.Manifold.withMetricSpace`, `TauCeti.Manifold.withMetricSpaceOfT3`,
  `TauCeti.Manifold.wmDist`, `TauCeti.Manifold.wmBall`, `TauCeti.Manifold.metricDist_eq_wmDist`
* `TauCeti.Manifold.HasMetricNonnegSectionalCurvature`,
  `TauCeti.Manifold.HasMetricTwoNonnegCurvatureOperator`,
  `TauCeti.Manifold.metricRmNormSq`, `TauCeti.Manifold.metricRmNorm`,
  `TauCeti.Manifold.metricScalarCurvature_ge_finrank_mul_ricci`,
  `TauCeti.Manifold.metricDist_le_exp_mul`
* `TauCeti.Manifold.metricRiemannianVolume_ball_div_modelBallVolume_antitoneOn`,
  `TauCeti.Manifold.metricRiemannianVolume_ball_le_modelBallVolume`,
  `TauCeti.Manifold.modelBallVolume_nonpos_ge_euclidean`,
  `TauCeti.Manifold.exists_ball_volume_lower_bounds_of_diam`
* `TauCeti.Manifold.modelSine_le_mul_exp`, `TauCeti.Manifold.modelBallVolume_le_mul_exp`,
  `TauCeti.Manifold.gaussianTailConst`,
  `TauCeti.Manifold.integral_compl_metricDistBall_exp_neg_dist_sq_le`
* `TauCeti.Manifold.sphereTwo_bishopGromov_and_gaussianTail_witness`
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function LinearMap.BilinForm Manifold MeasureTheory
  Metric Module Riemannian.Tensor Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Intrinsic Metric Distance, `WithMetric` Bridge, and Curvature Interfaces -/

section MetricDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Intrinsic Riemannian distance `d_g(x, y)` induced by a smooth Riemannian metric `g`. -/
def metricDist
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) : ℝ :=
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  (Manifold.riemannianEDist I x y).toReal

/-- Unfolding lemma for `metricDist`. -/
theorem metricDist_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    metricDist I g x y =
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      (Manifold.riemannianEDist I x y).toReal := by rw [metricDist]

/-- Intrinsic open geodesic ball `B_g(x, r) = {y | d_g(x, y) < r}` for a smooth metric `g`. -/
def metricDistBall
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) (r : ℝ) :
    Set M :=
  {y : M | metricDist I g x y < r}

/-- Unfolding lemma for `metricDistBall`. -/
theorem metricDistBall_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) (r : ℝ) :
    metricDistBall I g x r = {y : M | metricDist I g x y < r} := by rw [metricDistBall]

@[simp, grind =]
theorem mem_metricDistBall_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) (r : ℝ) :
    y ∈ metricDistBall I g x r ↔ metricDist I g x y < r := by rw [metricDistBall_def]; rfl

/-- Bridge identifying single-metric `metricDistBall I g x r` with time-family
`metricBall (fun _ ↦ g) 0 x r` on preconnected manifolds when `0 < r`. -/
@[simp]
theorem metricDistBall_eq_metricBall [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) {r : ℝ} (hr : 0 < r) :
    metricDistBall I g x r = metricBall (fun _ : ℝ ↦ g) 0 x r := by
  ext y
  rw [mem_metricDistBall_iff, mem_metricBall_iff, metricDist_def,
    Bundle.ContMDiffRiemannianMetric.edist_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hne := TauCeti.Manifold.riemannianEDist_ne_top I x y
  constructor
  · intro hy
    calc (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
          Manifold.riemannianEDist I x y)
        = ENNReal.ofReal (Manifold.riemannianEDist I x y).toReal := (ENNReal.ofReal_toReal hne).symm
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr).mpr hy
  · intro hy
    exact ENNReal.toReal_lt_of_lt_ofReal hy

/-- Intrinsic Riemannian distance is nonnegative. -/
theorem metricDist_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    0 ≤ metricDist I g x y := by rw [metricDist_def]; exact ENNReal.toReal_nonneg

/-- Intrinsic Riemannian distance from a point to itself is zero. -/
@[simp]
theorem metricDist_self
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricDist I g x x = 0 := by rw [metricDist_def]; simp [Manifold.riemannianEDist_self]

/-- Intrinsic Riemannian distance is symmetric. -/
theorem metricDist_comm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    metricDist I g x y = metricDist I g y x := by
  rw [metricDist_def, metricDist_def]; dsimp only
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  exact congrArg ENNReal.toReal (Manifold.riemannianEDist_comm (I := I))

/-- Triangle inequality for intrinsic Riemannian distance on a preconnected manifold. -/
theorem metricDist_triangle [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y z : M) :
    metricDist I g x z ≤ metricDist I g x y + metricDist I g y z := by
  rw [metricDist_def, metricDist_def, metricDist_def]
  let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun w : M ↦ TangentSpace I w) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have h1 := TauCeti.Manifold.riemannianEDist_ne_top I x y
  have h2 := TauCeti.Manifold.riemannianEDist_ne_top I y z
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (Manifold.riemannianEDist_triangle (I := I))

/-- Joint continuity of `metricDist I g` on `M × M`. -/
theorem continuous_metricDist [T3Space M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    Continuous (uncurry (metricDist I g)) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have hEq : uncurry (metricDist I g) = fun p : M × M ↦ dist p.1 p.2 := by
    ext ⟨x, y⟩
    rw [uncurry_apply_pair, metricDist_def,
      TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I x y]
  rw [hEq]; exact continuous_dist

/-- Openness of intrinsic geodesic balls `metricDistBall I g x r`. -/
theorem isOpen_metricDistBall [T3Space M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) (r : ℝ) :
    IsOpen (metricDistBall I g x r) := by
  have hcont : Continuous (fun y : M ↦ metricDist I g x y) :=
    (continuous_metricDist I g).comp (continuous_const.prodMk continuous_id)
  rw [metricDistBall_def]; exact isOpen_lt hcont continuous_const

/-- Measurability of intrinsic geodesic balls `metricDistBall I g x r` in the Borel `σ`-algebra. -/
theorem measurableSet_metricDistBall [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) (r : ℝ) :
    MeasurableSet (metricDistBall I g x r) :=
  (isOpen_metricDistBall I g x r).measurableSet

/-- On a compact preconnected Hausdorff manifold, `metricDist I g` is bounded above. -/
theorem metricDist_bddAbove [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    BddAbove (Set.range (uncurry (metricDist I g))) := by
  rw [← Set.image_univ]; exact (isCompact_univ.image (continuous_metricDist I g)).bddAbove

end MetricDistance

section WithMetricInterface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Intrinsic Riemannian `MetricSpace` on `TauCeti.WithMetric g` for a compact preconnected
Hausdorff smooth manifold `M`. -/
@[expose, instance_reducible]
def withMetricSpace [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    MetricSpace (WithMetric g) :=
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).isEmbedding.t2Space
  let _ : NormalSpace (WithMetric g) := inferInstance
  let _ : PreconnectedSpace (WithMetric g) :=
    preconnectedSpace_iff_univ.mpr <| by
      rw [← (WithMetric.homeomorph g).symm.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _ (WithMetric.homeomorph g).symm.continuous.continuousOn
  TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g)

/-- Unfolding lemma for `withMetricSpace`. -/
theorem withMetricSpace_def [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    withMetricSpace g =
      (let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).isEmbedding.t2Space
       let _ : NormalSpace (WithMetric g) := inferInstance
       let _ : PreconnectedSpace (WithMetric g) :=
         preconnectedSpace_iff_univ.mpr <| by
           rw [← (WithMetric.homeomorph g).symm.surjective.range_eq, ← Set.image_univ]
           exact isPreconnected_univ.image _
             (WithMetric.homeomorph g).symm.continuous.continuousOn
       TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g)) := rfl

/-- Intrinsic Riemannian distance on `M` induced by `WithMetric g` for a compact preconnected
smooth manifold `M`. -/
def wmDist [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) : ℝ :=
  let _ := withMetricSpace g
  dist (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g y)

/-- Unfolding lemma for `wmDist`. -/
theorem wmDist_def [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    wmDist g x y =
      (let _ := withMetricSpace g
       dist (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g y)) := by rw [wmDist]

/-- `wmDist g x x = 0`. -/
theorem wmDist_self [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    wmDist g x x = 0 := by
  rw [wmDist_def]; let _ := withMetricSpace g; exact dist_self _

/-- Symmetry of `wmDist`. -/
theorem wmDist_comm [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    wmDist g x y = wmDist g y x := by
  rw [wmDist_def, wmDist_def]
  let _ := withMetricSpace g
  exact dist_comm _ _

/-- Triangle inequality for `wmDist`. -/
theorem wmDist_triangle [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y z : M) :
    wmDist g x z ≤ wmDist g x y + wmDist g y z := by
  rw [wmDist_def, wmDist_def, wmDist_def]
  let _ := withMetricSpace g
  exact dist_triangle _ _ _

/-- Nonnegativity of `wmDist`. -/
theorem wmDist_nonneg [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    0 ≤ wmDist g x y := by
  rw [wmDist_def]
  let _ := withMetricSpace g
  exact dist_nonneg

/-- Zero `wmDist` implies equality of points. -/
theorem eq_of_wmDist_eq_zero [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {x y : M}
    (h : wmDist g x y = 0) : x = y := by
  rw [wmDist_def] at h
  let _ := withMetricSpace g
  exact WithMetric.toWithMetric_injective g (dist_eq_zero.mp h)

/-- Open geodesic ball `B_g(m, r)` in `M` via `WithMetric g`. -/
def wmBall [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (m : M) (r : ℝ) :
    Set M :=
  let _ := withMetricSpace g
  WithMetric.ofWithMetric (g := g) '' Metric.ball (WithMetric.toWithMetric g m) r

/-- Unfolding lemma for `wmBall`. -/
theorem wmBall_def [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (m : M) (r : ℝ) :
    wmBall g m r =
      (let _ := withMetricSpace g
       WithMetric.ofWithMetric (g := g) '' Metric.ball (WithMetric.toWithMetric g m) r) := by
  rw [wmBall]

/-- A `wmBall` of radius larger than the diameter of `WithMetric g` equals `Set.univ`. -/
theorem wmBall_eq_univ_of_diam_lt [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {R : ℝ} (hR : @Metric.diam (WithMetric g) (withMetricSpace g).toPseudoMetricSpace Set.univ < R)
    (m : M) : wmBall g m R = Set.univ := by
  rw [wmBall_def]
  let _ := withMetricSpace g
  ext x
  simp only [mem_image, mem_univ, iff_true]
  refine ⟨WithMetric.toWithMetric g x, ?_, rfl⟩
  rw [Metric.mem_ball]
  have hle := Metric.dist_le_diam_of_mem (CompactSpace.isCompact_univ).isBounded
    (mem_univ (WithMetric.toWithMetric g x)) (mem_univ (WithMetric.toWithMetric g m))
  exact hle.trans_lt hR

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma riemannianEDist_map_le {A B : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [RiemannianBundle (fun z : A ↦ TangentSpace I z)] [TopologicalSpace B] [ChartedSpace H B]
    [RiemannianBundle (fun z : B ↦ TangentSpace I z)]
    (f : A → B) (hf : ContMDiff I I 1 f)
    (hiso : ∀ z (v : TangentSpace I z), ‖mfderiv I I f z v‖ = ‖v‖) (a b : A) :
    Manifold.riemannianEDist I (f a) (f b) ≤ Manifold.riemannianEDist I a b := by
  have huniq : UniqueMDiffOn 𝓘(ℝ) (Icc (0 : ℝ) 1) := fun t ht ↦
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht)
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  refine (Manifold.riemannianEDist_le_pathELength (hf.comp_contMDiffOn hγ)
    (by simp [h0]) (by simp [h1]) zero_le_one).trans_eq ?_
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
    Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have hv := DFunLike.congr_fun (mfderiv_comp_mfderivWithin t
    ((hf (γ t)).mdifferentiableAt one_ne_zero)
    (hγ.mdifferentiableOn one_ne_zero t ht) (huniq t ht)) 1
  simp [eNorm, nnNorm, hv, hiso]

omit [T2Space M] in
private lemma riemannianEDist_eq_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
     Manifold.riemannianEDist I x y) =
      Manifold.riemannianEDist I (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g y) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  refine le_antisymm ?_ ?_
  · simpa using riemannianEDist_map_le (WithMetric.ofWithMetric : WithMetric g → M)
      (WithMetric.contMDiff_ofWithMetric (k := 1)) (fun z v ↦ by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, WithMetric.inner_def]; rfl)
      (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g y)
  · exact riemannianEDist_map_le (WithMetric.toWithMetric g : M → WithMetric g)
      (WithMetric.contMDiff_toWithMetric (k := 1)) (fun z v ↦ by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, WithMetric.inner_def,
          WithMetric.ofWithMetric_toWithMetric,
          WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl) x y

/-- `metricDist I g` agrees with `wmDist g` on compact preconnected Hausdorff manifolds. -/
theorem metricDist_eq_wmDist [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    metricDist I g x y = wmDist g x y := by
  rw [metricDist_def, wmDist_def]
  let _ := withMetricSpace g
  rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I
    (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g y)]
  exact congrArg ENNReal.toReal (riemannianEDist_eq_withMetric g x y)

end WithMetricInterface

section T3MetricInterface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [IsManifold I ∞ M]

/-- Intrinsic Riemannian `MetricSpace` on `TauCeti.WithMetric g` for a `T3Space` preconnected
smooth manifold `M`. -/
@[expose, instance_reducible]
def withMetricSpaceOfT3 [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    MetricSpace (WithMetric g) :=
  let _ : T3Space (WithMetric g) := (WithMetric.homeomorph g).isEmbedding.t3Space
  let _ : PreconnectedSpace (WithMetric g) :=
    preconnectedSpace_iff_univ.mpr <| by
      rw [← (WithMetric.homeomorph g).symm.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _ (WithMetric.homeomorph g).symm.continuous.continuousOn
  TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g)

/-- Unfolding lemma for `withMetricSpaceOfT3`. -/
theorem withMetricSpaceOfT3_def [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    withMetricSpaceOfT3 g =
      (let _ : T3Space (WithMetric g) := (WithMetric.homeomorph g).isEmbedding.t3Space
       let _ : PreconnectedSpace (WithMetric g) :=
         preconnectedSpace_iff_univ.mpr <| by
           rw [← (WithMetric.homeomorph g).symm.surjective.range_eq, ← Set.image_univ]
           exact isPreconnected_univ.image _
             (WithMetric.homeomorph g).symm.continuous.continuousOn
       TauCeti.MetricSpace.ofRiemannianMetric I (WithMetric g)) := by rw [withMetricSpaceOfT3]

end T3MetricInterface

section CurvatureInterfaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Nonnegative sectional curvature of a smooth Riemannian metric `g` on `M`. -/
def HasMetricNonnegSectionalCurvature
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : Prop :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
    0 ≤ (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v

/-- Unfolding lemma for `HasMetricNonnegSectionalCurvature`. -/
theorem hasMetricNonnegSectionalCurvature_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    HasMetricNonnegSectionalCurvature g =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
         Bundle.instIsContMDiffRiemannianBundle g
       ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
         0 ≤ (leviCivitaConnection I M).sectionalCurvature
           (isMetricCompatible_leviCivitaConnection I) x u v) := by
  rw [HasMetricNonnegSectionalCurvature]

@[simp, grind =]
theorem hasMetricNonnegSectionalCurvature_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    HasMetricNonnegSectionalCurvature g ↔
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
         Bundle.instIsContMDiffRiemannianBundle g
       ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
         0 ≤ (leviCivitaConnection I M).sectionalCurvature
           (isMetricCompatible_leviCivitaConnection I) x u v) := by
  rw [hasMetricNonnegSectionalCurvature_def]

/-- Two-nonnegative curvature operator of a smooth Riemannian metric `g` on `M`. -/
def HasMetricTwoNonnegCurvatureOperator
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : Prop :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  (leviCivitaConnection I M).IsTwoNonnegCurvatureOperator
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)

/-- Unfolding lemma for `HasMetricTwoNonnegCurvatureOperator`. -/
theorem hasMetricTwoNonnegCurvatureOperator_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    HasMetricTwoNonnegCurvatureOperator g =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
         Bundle.instIsContMDiffRiemannianBundle g
       (leviCivitaConnection I M).IsTwoNonnegCurvatureOperator
         (isMetricCompatible_leviCivitaConnection I)
         (torsion_leviCivitaConnection_eq_zero I)) := by rw [HasMetricTwoNonnegCurvatureOperator]

@[simp, grind =]
theorem hasMetricTwoNonnegCurvatureOperator_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    HasMetricTwoNonnegCurvatureOperator g ↔
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
         Bundle.instIsContMDiffRiemannianBundle g
       (leviCivitaConnection I M).IsTwoNonnegCurvatureOperator
         (isMetricCompatible_leviCivitaConnection I)
         (torsion_leviCivitaConnection_eq_zero I)) := by
  rw [hasMetricTwoNonnegCurvatureOperator_def]

/-- Squared Frobenius norm `|Rm_g|²` of the Riemann curvature tensor of `g` at `x : M`. -/
def metricRmNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  quadHilbertSchmidtNormSq ((leviCivitaConnection I M).riemannCurvatureTensor x)

/-- Unfolding lemma for `metricRmNormSq`. -/
theorem metricRmNormSq_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricRmNormSq g x =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
       quadHilbertSchmidtNormSq
         ((leviCivitaConnection I M).riemannCurvatureTensor x)) := by rw [metricRmNormSq]

/-- Nonnegativity of `metricRmNormSq`. -/
theorem metricRmNormSq_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    0 ≤ metricRmNormSq g x := by
  rw [metricRmNormSq_def]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact quadHilbertSchmidtNormSq_nonneg _

/-- Frobenius norm `|Rm_g|` of the Riemann curvature tensor of `g` at `x : M`. -/
def metricRmNorm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  Real.sqrt (metricRmNormSq g x)

@[simp]
theorem metricRmNorm_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricRmNorm g x = Real.sqrt (metricRmNormSq g x) := by rw [metricRmNorm]

/-- Nonnegativity of `metricRmNorm`. -/
theorem metricRmNorm_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    0 ≤ metricRmNorm g x :=
  Real.sqrt_nonneg _

/-- Pointwise scalar curvature lower bound `n κ ≤ R_g(x)` from `Ric_g ≥ κ g`. -/
theorem metricScalarCurvature_ge_finrank_mul_ricci
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {κ : ℝ}
    (hric : ∀ (x : M) (v : TangentSpace I x), κ * g.inner x v v ≤ metricRicciCLM g x v v)
    (x : M) : (finrank ℝ E : ℝ) * κ ≤ metricScalarCurvature g x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) x,
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  calc (finrank ℝ E : ℝ) * κ
      = ∑ _ : Fin (finrank ℝ (TangentSpace I x)), κ := by
          simp [TauCeti.finrank_tangentSpace, mul_comm]
    _ ≤ ∑ i, (leviCivitaConnection I M).ricciTensor x (b i) (b i) :=
        Finset.sum_le_sum fun i _ ↦ by
          have h1 := hric x (b i)
          have h2 : g.inner x (b i) (b i) = 1 := by
            change inner ℝ (b i) (b i) = 1
            rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
          rwa [h2, mul_one, metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x,
            ricciTensorCLM_apply] at h1

end CurvatureInterfaces

section DistanceDistortion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Upper distance distortion under Ricci lower bound along Ricci flow**:
if `∂_t g = -2 Ric` and `Ric_{g(τ)} ≥ κ g(τ)` on `[s, t]`, then
`d_{g(t)}(x, y) ≤ exp(κ (s - t)) d_{g(s)}(x, y)`. -/
theorem metricDist_le_exp_mul [PreconnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hg : IsSmoothRicciFlowOn g U)
    {s t κ : ℝ} (hst : s ≤ t) (hsub : Icc s t ⊆ U)
    (hric : ∀ τ ∈ Icc s t, ∀ (x : M) (v : TangentSpace I x),
      κ * (g τ).inner x v v ≤ metricRicciCLM (g τ) x v v)
    (x y : M) :
    metricDist I (g t) x y ≤ Real.exp (κ * (s - t)) * metricDist I (g s) x y := by
  have hinner_le : ∀ (z : M) (v : TangentSpace I z),
      (g t).inner z v v ≤ Real.exp (2 * κ * (s - t)) * (g s).inner z v v := by
    intro z v
    let φ : ℝ → ℝ := fun τ ↦ Real.exp (2 * κ * (τ - s)) * (g τ).inner z v v
    have hderiv : ∀ τ ∈ Icc s t, HasDerivAt φ
        (Real.exp (2 * κ * (τ - s)) *
          (2 * κ * (g τ).inner z v v - 2 * metricRicciCLM (g τ) z v v)) τ := fun τ hτ ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (2 * κ * (r - s)))
          (Real.exp (2 * κ * (τ - s)) * (2 * κ)) τ :=
        (((hasDerivAt_id' τ).sub_const s).const_mul (2 * κ)).exp.congr_deriv (by ring)
      have hg_deriv : HasDerivAt (fun r ↦ (g r).inner z v v)
          (-2 * metricRicciCLM (g τ) z v v) τ := by
        let _ : T2Space (WithMetric (g τ)) := (WithMetric.homeomorph (g τ)).symm.t2Space
        refine (hg.flow τ (hsub hτ) z v v).congr_deriv ?_
        rw [metricRicciCLM_eq_toNondegenerateMetric,
          ricciTensor_toNondegenerateMetric_eq_withMetric]
      exact (hexp.mul hg_deriv).congr_deriv (by ring)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [hric τ (interior_subset hτ) z v]))
    have hle := hanti (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
    dsimp only [φ] at hle
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
    calc (g t).inner z v v
        = Real.exp (2 * κ * (s - t)) * (Real.exp (2 * κ * (t - s)) * (g t).inner z v v) := by
          rw [← mul_assoc, ← Real.exp_add, show 2 * κ * (s - t) + 2 * κ * (t - s) = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (2 * κ * (s - t)) * (g s).inner z v v :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  have hed_le :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
       Manifold.riemannianEDist I x y) ≤
      ENNReal.ofReal (Real.exp (κ * (s - t))) *
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
         Manifold.riemannianEDist I x y) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
      Bundle.instIsContinuousRiemannianBundle (g s).toContinuousRiemannianMetric
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hexp_pos : 0 < Real.exp (κ * (s - t)) := Real.exp_pos _
    have hexp_ne : ENNReal.ofReal (Real.exp (κ * (s - t))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hexp_pos).ne'
    have hdiv_lt : Manifold.riemannianEDist I x y <
        c / ENNReal.ofReal (Real.exp (κ * (s - t))) := by
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hexp_ne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    obtain ⟨γ, hγ0, hγ1, hγ, hlen_s⟩ := Manifold.exists_lt_of_riemannianEDist_lt hdiv_lt
    have hlen_t :
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
         Manifold.pathELength I γ 0 1) ≤
        ENNReal.ofReal (Real.exp (κ * (s - t))) * Manifold.pathELength I γ 0 1 := by
      have h1 : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
            ⟨(g t).toRiemannianMetric⟩
          Manifold.pathELength I γ 0 1) =
          ∫⁻ τ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (Real.sqrt ((g t).inner (γ τ) (mfderiv 𝓘(ℝ, ℝ) I γ τ 1)
              (mfderiv 𝓘(ℝ, ℝ) I γ τ 1))) := by
        let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
        rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_norm,
          ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]; rfl
      have h2 : Manifold.pathELength I γ 0 1 =
          ∫⁻ τ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (Real.sqrt ((g s).inner (γ τ) (mfderiv 𝓘(ℝ, ℝ) I γ τ 1)
              (mfderiv 𝓘(ℝ, ℝ) I γ τ 1))) := by
        rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_norm,
          ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]; rfl
      rw [h1, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun τ _ ↦ ?_
      rw [← ENNReal.ofReal_mul hexp_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsqrt_le := Real.sqrt_le_sqrt
        (hinner_le (γ τ) (mfderiv 𝓘(ℝ, ℝ) I γ τ 1))
      rw [Real.sqrt_mul (Real.exp_pos _).le] at hsqrt_le
      have hexp_sqrt : Real.sqrt (Real.exp (2 * κ * (s - t))) = Real.exp (κ * (s - t)) := by
        rw [show 2 * κ * (s - t) = ((2 : ℕ) : ℝ) * (κ * (s - t)) by push_cast; ring,
          Real.exp_nat_mul, Real.sqrt_sq hexp_pos.le]
      rwa [hexp_sqrt] at hsqrt_le
    have hdt_le : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
          ⟨(g t).toRiemannianMetric⟩
        Manifold.riemannianEDist I x y) ≤ c := by
      have hpath : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
            ⟨(g t).toRiemannianMetric⟩
          Manifold.riemannianEDist I x y) ≤
          (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
           Manifold.pathELength I γ 0 1) := by
        let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
        exact Manifold.riemannianEDist_le_pathELength hγ hγ0 hγ1 zero_le_one
      have hmul_lt :
          ENNReal.ofReal (Real.exp (κ * (s - t))) * Manifold.pathELength I γ 0 1 < c := by
        have hlt' := (ENNReal.lt_div_iff_mul_lt
          (Or.inl hexp_ne) (Or.inl ENNReal.ofReal_ne_top)).mp hlen_s
        rwa [mul_comm] at hlt'
      exact (hpath.trans hlen_t).trans hmul_lt.le
    exact (hdt_le.trans_lt hc2).false
  rw [metricDist_def, metricDist_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContinuousRiemannianBundle (g s).toContinuousRiemannianMetric
  have hne_s : Manifold.riemannianEDist I x y ≠ ⊤ := TauCeti.Manifold.riemannianEDist_ne_top I x y
  have hmul_ne : ENNReal.ofReal (Real.exp (κ * (s - t))) * Manifold.riemannianEDist I x y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_s
  have htoReal := ENNReal.toReal_mono hmul_ne hed_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoReal

end DistanceDistortion

/-! ### 2. Bishop–Gromov Bridge to `WithMetric` and Ball Volume Lower Bounds -/

section BishopGromovBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private lemma metricRiemannianVolume_metricDistBall_eq_withMetric
    [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : M) (R : ℝ) :
    let _ := withMetricSpace g
    (metricRiemannianVolume I M g).real (metricDistBall I g p R) =
      (TauCeti.riemannianVolume I (WithMetric g)).real
        (Metric.ball (WithMetric.toWithMetric g p) R) := by
  let _ := withMetricSpace g
  have hpre : WithMetric.ofWithMetric ⁻¹' (metricDistBall I g p R) =
      Metric.ball (WithMetric.toWithMetric g p) R := by
    ext x
    simp only [Set.mem_preimage, mem_metricDistBall_iff, Metric.mem_ball, dist_comm
      (x := x) (y := WithMetric.toWithMetric g p)]
    rw [metricDist_eq_wmDist, wmDist_def, WithMetric.toWithMetric_ofWithMetric]
  have hmeas : NullMeasurableSet (metricDistBall I g p R)
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
       TauCeti.riemannianVolume I M) :=
    (measurableSet_metricDistBall I g p R).nullMeasurableSet
  have hmp := (WithMetric.measurePreserving_ofWithMetric g).measure_preimage hmeas
  change ((metricRiemannianVolume I M g) (metricDistBall I g p R)).toReal =
    ((TauCeti.riemannianVolume I (WithMetric g))
      (Metric.ball (WithMetric.toWithMetric g p) R)).toReal
  rw [metricRiemannianVolume_def]
  refine congrArg ENNReal.toReal ?_
  rw [← hpre]
  exact hmp.symm

private lemma withMetric_ricciTensor_ge
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    [T2Space (WithMetric g)] {K : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * g.inner x v v ≤ metricRicciCLM g x v v) :
    ∀ (x : WithMetric g) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I (WithMetric g)).ricciTensor x w w := by
  intro x w
  let wM : TangentSpace I x.ofWithMetric := mfderiv I I WithMetric.ofWithMetric x w
  have hnorm : ‖w‖ ^ 2 = g.inner x.ofWithMetric wM wM := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def]
  have hric_eq : metricRicciCLM g x.ofWithMetric wM wM =
      (leviCivitaConnection I (WithMetric g)).ricciTensor x w w := by
    rw [metricRicciCLM_eq_toNondegenerateMetric, ricciTensor_toNondegenerateMetric_eq_withMetric]
    simp only [wM, WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric]
  rw [hnorm, ← hric_eq]
  exact hRic x.ofWithMetric wM

/-- **Bishop–Gromov volume ratio monotonicity** for a smooth metric `g` on a compact connected
boundaryless manifold of dimension `n ≥ 2` satisfying `Ric_g ≥ (n - 1) K g`:
`R ↦ Vol_g(B_g(p, R)) / V_K(R)` is nonincreasing on `(0, ∞)`. -/
theorem metricRiemannianVolume_ball_div_modelBallVolume_antitoneOn
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {K : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * g.inner x v v ≤ metricRicciCLM g x v v)
    (p : M) :
    AntitoneOn (fun R ↦ (metricRiemannianVolume I M g).real (metricDistBall I g p R) /
      modelBallVolume (Module.finrank ℝ E) K R) (Ioi 0) := by
  let _ := withMetricSpace g
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  have hanti := riemannianVolume_ball_div_modelBallVolume_antitoneOn (I := I) (M := WithMetric g)
    hdim (withMetric_ricciTensor_ge g hRic) (WithMetric.toWithMetric g p)
  intro r hr R hR hrR
  have h1 := hanti hr hR hrR
  dsimp only at h1 ⊢
  rwa [← metricRiemannianVolume_metricDistBall_eq_withMetric g p r,
    ← metricRiemannianVolume_metricDistBall_eq_withMetric g p R] at h1

/-- **Bishop–Gromov volume upper bound** for a smooth metric `g` on a compact connected
boundaryless manifold of dimension `n ≥ 2` satisfying `Ric_g ≥ (n - 1) K g`:
`Vol_g(B_g(p, R)) ≤ V_K(R)` for all `R ≥ 0`. -/
theorem metricRiemannianVolume_ball_le_modelBallVolume
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {K : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * g.inner x v v ≤ metricRicciCLM g x v v)
    (p : M) {R : ℝ} (hR : 0 ≤ R) :
    (metricRiemannianVolume I M g).real (metricDistBall I g p R) ≤
      modelBallVolume (Module.finrank ℝ E) K R := by
  let _ := withMetricSpace g
  let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  rw [metricRiemannianVolume_metricDistBall_eq_withMetric]
  exact riemannianVolume_ball_le_modelBallVolume (I := I) (M := WithMetric g)
    hdim (withMetric_ricciTensor_ge g hRic) (WithMetric.toWithMetric g p) hR

/-- For nonpositive model curvature `K ≤ 0` and `1 ≤ n`, the model ball volume bounds the
Euclidean ball volume from below: `(unitSphereVolume n / n) * r ^ n ≤ modelBallVolume n K r`
for all `0 ≤ r`. -/
theorem modelBallVolume_nonpos_ge_euclidean {n : ℕ} (hn : 1 ≤ n) {K r : ℝ}
    (hK : K ≤ 0) (hr : 0 ≤ r) :
    (unitSphereVolume n / n) * r ^ n ≤ modelBallVolume n K r := by
  rw [modelBallVolume_def, modelBallRadius_of_nonpos hK hr]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hint_pow : ∫ u in (0 : ℝ)..r, u ^ (n - 1) = r ^ n / n := by
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hn
    rw [integral_pow, zero_pow (Nat.sub_add_cancel hn ▸ Nat.succ_ne_zero _), sub_zero,
      Nat.sub_add_cancel hn, hcast]
  have hint_le : ∫ u in (0 : ℝ)..r, u ^ (n - 1) ≤
      ∫ u in (0 : ℝ)..r, (modelSine K u) ^ (n - 1) := by
    refine intervalIntegral.integral_mono_on hr
      ((continuous_id.pow _).intervalIntegrable _ _)
      (((continuous_modelSine K).pow _).intervalIntegrable _ _) fun u hu ↦ ?_
    refine pow_le_pow_left₀ hu.1 ?_ _
    rcases hK.eq_or_lt with rfl | hKneg
    · rw [modelSine_zero_left]
    · have hk : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hKneg)
      rw [modelSine_of_neg hKneg, le_div_iff₀ hk, mul_comm]
      exact Real.self_le_sinh_iff.mpr (mul_nonneg hk.le hu.1)
  calc (unitSphereVolume n / n) * r ^ n
      = unitSphereVolume n * (r ^ n / n) := by ring
    _ = unitSphereVolume n * ∫ u in (0 : ℝ)..r, u ^ (n - 1) := by rw [hint_pow]
    _ ≤ unitSphereVolume n * ∫ u in (0 : ℝ)..r, (modelSine K u) ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hint_le (unitSphereVolume_nonneg n)

private lemma rpow_sqrt_nat_eq {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt t ^ n = t ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht, one_div,
    mul_comm, ← div_eq_mul_inv]

/-- **Uniform geodesic ball volume lower bounds (Lemma 3.4 `(3.5)`)**:
on a compact connected boundaryless smooth manifold of dimension `n ≥ 2`, if `(g(t))` is a
smooth Ricci flow on `U ⊇ (0, T]` (`0 < T`) with `Ric_{g(t)} ≥ κ g(t)` and uniform diameter
bound `d_{g(t)}(x, y) ≤ D₀`, then there exist `v₀, A' > 0` such that for all `t ∈ (0, T]` and
`x : M`, `v₀ ≤ Vol_{g(t)}(B_{g(t)}(x, 1))` and `A' t^{n/2} < Vol_{g(t)}(B_{g(t)}(x, √t))`. -/
theorem exists_ball_volume_lower_bounds_of_diam
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {T κ D₀ : ℝ} (hT : 0 < T) (hsub : Ioc 0 T ⊆ U)
    (hric : ∀ τ ∈ Ioc 0 T, ∀ (x : M) (v : TangentSpace I x),
      κ * (g τ).inner x v v ≤ metricRicciCLM (g τ) x v v)
    (hdiam : ∀ t ∈ Ioc 0 T, ∀ x y : M, metricDist I (g t) x y ≤ D₀) :
    ∃ v₀ A' : ℝ, 0 < v₀ ∧ 0 < A' ∧ ∀ t ∈ Ioc 0 T, ∀ x : M,
      v₀ ≤ (metricRiemannianVolume I M (g t)).real (metricDistBall I (g t) x 1) ∧
      A' * t ^ ((finrank ℝ E : ℝ) / 2) <
        (metricRiemannianVolume I M (g t)).real (metricDistBall I (g t) x (Real.sqrt t)) := by
  by_cases hM : Nonempty M
  · set n : ℕ := finrank ℝ E
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hdim
      linarith
    set K_neg : ℝ := min (κ / ((n : ℝ) - 1)) 0
    have hK_nonpos : K_neg ≤ 0 := min_le_right _ _
    have hRic_K : ∀ t ∈ Ioc 0 T, ∀ (x : M) (v : TangentSpace I x),
        ((n : ℝ) - 1) * K_neg * (g t).inner x v v ≤ metricRicciCLM (g t) x v v := by
      intro t ht x v
      have hK_le : ((n : ℝ) - 1) * K_neg ≤ κ :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hn_sub_pos.le).trans_eq
          (mul_div_cancel₀ _ hn_sub_pos.ne')
      have hinner_nn : 0 ≤ (g t).inner x v v := by
        let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
        exact real_inner_self_nonneg (x := v)
      exact (mul_le_mul_of_nonneg_right hK_le hinner_nn).trans (hric t ht x v)
    set R₀ : ℝ := max (D₀ + 1) (max 1 (Real.sqrt T))
    have hR₀_pos : 0 < R₀ :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hT) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hR₀_gt_D₀ : D₀ < R₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hone_le_R₀ : (1 : ℝ) ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hsqrt_le_R₀ : ∀ t ∈ Ioc 0 T, Real.sqrt t ≤ R₀ := fun t ht ↦
      (Real.sqrt_le_sqrt ht.2).trans (le_trans (le_max_right _ _) (le_max_right _ _))
    have hball_univ : ∀ t ∈ Ioc 0 T, ∀ x : M, metricDistBall I (g t) x R₀ = Set.univ := by
      intro t ht x; ext y
      simp only [mem_metricDistBall_iff, mem_univ, iff_true]
      exact (hdiam t ht x y).trans_lt hR₀_gt_D₀
    have hV_T_pos : 0 < metricTotalVolume I M (g T) := metricTotalVolume_pos (g T)
    set c_exp : ℝ := min 1 (Real.exp ((n : ℝ) * κ * T))
    have hc_exp_pos : 0 < c_exp := lt_min zero_lt_one (Real.exp_pos _)
    have hvol_t_ge : ∀ t ∈ Ioc 0 T,
        c_exp * metricTotalVolume I M (g T) ≤ metricTotalVolume I M (g t) := by
      intro t ht
      have hge := hg.metricTotalVolume_ge_exp_mul hU ht.2
        ((Icc_subset_Ioc_iff ht.2).mpr ⟨ht.1, le_rfl⟩ |>.trans hsub)
        (fun τ hτ ↦ hric τ ⟨ht.1.trans_le hτ.1, hτ.2⟩)
      have hexp_ge : c_exp ≤ Real.exp ((finrank ℝ E : ℝ) * κ * (T - t)) := by
        rcases le_total κ 0 with hκ | hκ
        · refine (min_le_right _ _).trans (Real.exp_le_exp.mpr ?_)
          have hnk_np : (finrank ℝ E : ℝ) * κ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hκ
          exact mul_le_mul_of_nonpos_left (sub_le_self T ht.1.le) hnk_np
        · refine (min_le_left _ _).trans (Real.one_le_exp ?_)
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hκ) (sub_nonneg.mpr ht.2)
      exact (mul_le_mul_of_nonneg_right hexp_ge hV_T_pos.le).trans hge
    set V_low : ℝ := c_exp * metricTotalVolume I M (g T)
    have hV_low_pos : 0 < V_low := mul_pos hc_exp_pos hV_T_pos
    have hmod_R₀_pos : 0 < modelBallVolume n K_neg R₀ := modelBallVolume_pos hn1 hR₀_pos
    have hmod_1_pos : 0 < modelBallVolume n K_neg 1 := modelBallVolume_pos hn1 zero_lt_one
    set v₀ : ℝ := V_low * (modelBallVolume n K_neg 1 / modelBallVolume n K_neg R₀)
    have hv₀_pos : 0 < v₀ := mul_pos hV_low_pos (div_pos hmod_1_pos hmod_R₀_pos)
    set A' : ℝ := ((V_low / modelBallVolume n K_neg R₀) * (unitSphereVolume n / n)) / 2
    have hsph_pos : 0 < unitSphereVolume n := unitSphereVolume_pos hn1
    have hA'_pos : 0 < A' := by positivity
    refine ⟨v₀, A', hv₀_pos, hA'_pos, fun t ht x ↦ ⟨?_, ?_⟩⟩
    · have hbg1 := metricRiemannianVolume_ball_div_modelBallVolume_antitoneOn hdim (g t)
        (hRic_K t ht) x zero_lt_one hR₀_pos hone_le_R₀
      dsimp only at hbg1
      rw [hball_univ t ht x, ← metricTotalVolume_def] at hbg1
      have h1 : V_low / modelBallVolume n K_neg R₀ ≤
          metricTotalVolume I M (g t) / modelBallVolume n K_neg R₀ :=
        div_le_div_of_nonneg_right (hvol_t_ge t ht) hmod_R₀_pos.le
      have h2 := (le_div_iff₀ hmod_1_pos).mp (h1.trans hbg1)
      calc v₀ = (V_low / modelBallVolume n K_neg R₀) * modelBallVolume n K_neg 1 := by
            dsimp only [v₀]; ring
        _ ≤ (metricRiemannianVolume I M (g t)).real (metricDistBall I (g t) x 1) := h2
    · have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
      have hmod_sqrt_pos : 0 < modelBallVolume n K_neg (Real.sqrt t) :=
        modelBallVolume_pos hn1 hsqrt_pos
      have hbg2 := metricRiemannianVolume_ball_div_modelBallVolume_antitoneOn hdim (g t)
        (hRic_K t ht) x hsqrt_pos hR₀_pos (hsqrt_le_R₀ t ht)
      dsimp only at hbg2
      rw [hball_univ t ht x, ← metricTotalVolume_def] at hbg2
      have h1 : V_low / modelBallVolume n K_neg R₀ ≤
          metricTotalVolume I M (g t) / modelBallVolume n K_neg R₀ :=
        div_le_div_of_nonneg_right (hvol_t_ge t ht) hmod_R₀_pos.le
      have h2 := (le_div_iff₀ hmod_sqrt_pos).mp (h1.trans hbg2)
      have hrpow_pos : 0 < t ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos ht.1 _
      have hpos_prod :
          0 < (V_low / modelBallVolume n K_neg R₀) * (unitSphereVolume n / n) *
            t ^ ((n : ℝ) / 2) := by positivity
      have hstrict : A' * t ^ ((n : ℝ) / 2) <
          (V_low / modelBallVolume n K_neg R₀) *
            ((unitSphereVolume n / n) * t ^ ((n : ℝ) / 2)) := by
        calc A' * t ^ ((n : ℝ) / 2)
            = ((V_low / modelBallVolume n K_neg R₀) * (unitSphereVolume n / n) *
                t ^ ((n : ℝ) / 2)) / 2 := by dsimp [A']; ring
          _ < (V_low / modelBallVolume n K_neg R₀) * (unitSphereVolume n / n) *
                t ^ ((n : ℝ) / 2) := half_lt_self hpos_prod
          _ = (V_low / modelBallVolume n K_neg R₀) *
                ((unitSphereVolume n / n) * t ^ ((n : ℝ) / 2)) := by ring
      have hmod_ge : (unitSphereVolume n / n) * t ^ ((n : ℝ) / 2) ≤
          modelBallVolume n K_neg (Real.sqrt t) := by
        rw [← rpow_sqrt_nat_eq ht.1.le]
        exact modelBallVolume_nonpos_ge_euclidean hn1 hK_nonpos hsqrt_pos.le
      have hle_mod : (V_low / modelBallVolume n K_neg R₀) *
            ((unitSphereVolume n / n) * t ^ ((n : ℝ) / 2)) ≤
          (V_low / modelBallVolume n K_neg R₀) *
            modelBallVolume n K_neg (Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hmod_ge (div_nonneg hV_low_pos.le hmod_R₀_pos.le)
      exact hstrict.trans_le (hle_mod.trans h2)
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ x ↦ False.elim (hM ⟨x⟩)⟩

end BishopGromovBridge

/-! ### 3. Model-Space Exponential Growth and Gaussian Tail Integral Bound `(3.20)` -/

section GaussianTail

private lemma sinh_le_mul_exp (x : ℝ) : Real.sinh x ≤ x * Real.exp x := by
  rw [Real.sinh_eq]
  have h2 := mul_le_mul_of_nonneg_right
    (show 1 - 2 * x ≤ Real.exp (-2 * x) by linarith [Real.add_one_le_exp (-2 * x)])
    (Real.exp_pos x).le
  rw [← Real.exp_add, show -2 * x + x = -x by ring] at h2
  linarith

/-- For nonpositive model curvature `K ≤ 0`, `modelSine K r ≤ r * exp (√(-K) * r)`. -/
theorem modelSine_le_mul_exp {K : ℝ} (hK : K ≤ 0) (r : ℝ) :
    modelSine K r ≤ r * Real.exp (Real.sqrt (-K) * r) := by
  rcases hK.eq_or_lt with rfl | hKneg
  · simp
  · have hk : 0 < Real.sqrt (-K) := Real.sqrt_pos.mpr (neg_pos.mpr hKneg)
    rw [modelSine_of_neg hKneg, div_le_iff₀ hk]
    linarith [sinh_le_mul_exp (Real.sqrt (-K) * r)]

/-- For `1 ≤ n`, `K ≤ 0`, and `0 ≤ R`,
`modelBallVolume n K R ≤ unitSphereVolume n * R ^ n * exp (n * √(-K) * R)`. -/
theorem modelBallVolume_le_mul_exp {n : ℕ} (hn : 1 ≤ n) {K R : ℝ}
    (hK : K ≤ 0) (hR : 0 ≤ R) :
    modelBallVolume n K R ≤
      unitSphereVolume n * R ^ n * Real.exp ((n : ℝ) * Real.sqrt (-K) * R) := by
  rw [modelBallVolume_def, modelBallRadius_of_nonpos hK hR]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let E_R : ℝ := Real.exp (Real.sqrt (-K) * R)
  have hint_le : ∫ r in (0 : ℝ)..R, (modelSine K r) ^ (n - 1) ≤
      ∫ r in (0 : ℝ)..R, r ^ (n - 1) * E_R ^ (n - 1) := by
    refine intervalIntegral.integral_mono_on hR
      (((continuous_modelSine K).pow _).intervalIntegrable _ _)
      (((continuous_id.pow _).mul continuous_const).intervalIntegrable _ _) fun r hr ↦ ?_
    have hr_mod : r ≤ modelBallRadius K R := by rw [modelBallRadius_of_nonpos hK hR]; exact hr.2
    have hs_nn : 0 ≤ modelSine K r := modelSine_nonneg_of_le_modelBallRadius hr.1 hr_mod
    have hs_le : modelSine K r ≤ r * E_R := by
      refine (modelSine_le_mul_exp hK r).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr.1
      exact mul_le_mul_of_nonneg_left hr.2 (Real.sqrt_nonneg _)
    rw [← mul_pow]; exact pow_le_pow_left₀ hs_nn hs_le _
  have hint_pow : ∫ r in (0 : ℝ)..R, r ^ (n - 1) * E_R ^ (n - 1) =
      (R ^ n / n) * E_R ^ (n - 1) := by
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    rw [intervalIntegral.integral_mul_const, integral_pow,
      zero_pow (Nat.sub_add_cancel hn ▸ Nat.succ_ne_zero _), sub_zero,
      Nat.sub_add_cancel hn, hcast]
  have hRn_le : R ^ n / n ≤ R ^ n := div_le_self (pow_nonneg hR n) hn_ge_one
  have hE_eq : E_R ^ (n - 1) = Real.exp (((n - 1 : ℕ) : ℝ) * Real.sqrt (-K) * R) := by
    dsimp only [E_R]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hE_le : E_R ^ (n - 1) ≤ Real.exp ((n : ℝ) * Real.sqrt (-K) * R) := by
    rw [hE_eq]
    refine Real.exp_le_exp.mpr ?_
    have hcast_le : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcast_le (Real.sqrt_nonneg _)) hR
  calc unitSphereVolume n * ∫ r in (0 : ℝ)..R, (modelSine K r) ^ (n - 1)
      ≤ unitSphereVolume n * ((R ^ n / n) * E_R ^ (n - 1)) := by
        rw [← hint_pow]
        exact mul_le_mul_of_nonneg_left hint_le (unitSphereVolume_nonneg n)
    _ ≤ unitSphereVolume n * (R ^ n * Real.exp ((n : ℝ) * Real.sqrt (-K) * R)) := by
        refine mul_le_mul_of_nonneg_left ?_ (unitSphereVolume_nonneg n)
        exact mul_le_mul hRn_le hE_le (pow_nonneg (Real.exp_pos _).le _) (pow_nonneg hR n)
    _ = unitSphereVolume n * R ^ n * Real.exp ((n : ℝ) * Real.sqrt (-K) * R) := by ring

/-- Explicit uniform constant `C_tail(n, κ, c_dist, C_hk)` for the Gaussian complement tail
estimate `(3.20)`, depending only on `(n, κ, c_dist, C_hk)` and independent of the manifold and
metrics. -/
def gaussianTailConst (n : ℕ) (κ c_dist C_hk : ℝ) : ℝ :=
  let K_neg := min (κ / ((n : ℝ) - 1)) 0
  let a := (n : ℝ) * Real.sqrt (-K_neg)
  let b := c_dist ^ 2 / C_hk
  unitSphereVolume n * (n : ℝ) ^ n * Real.exp ((a + 1 + 2 * b) ^ 2 / (3 * b))

/-- Unfolding lemma for `gaussianTailConst`. -/
theorem gaussianTailConst_def (n : ℕ) (κ c_dist C_hk : ℝ) :
    gaussianTailConst n κ c_dist C_hk =
      let K_neg := min (κ / ((n : ℝ) - 1)) 0
      let a := (n : ℝ) * Real.sqrt (-K_neg)
      let b := c_dist ^ 2 / C_hk
      unitSphereVolume n * (n : ℝ) ^ n *
        Real.exp ((a + 1 + 2 * b) ^ 2 / (3 * b)) := by rw [gaussianTailConst]

/-- Positivity of `gaussianTailConst` for `1 ≤ n`. -/
theorem gaussianTailConst_pos {n : ℕ} (hn : 1 ≤ n) (κ c_dist C_hk : ℝ) :
    0 < gaussianTailConst n κ c_dist C_hk := by
  rw [gaussianTailConst_def]
  have hsph : 0 < unitSphereVolume n := unitSphereVolume_pos hn
  have hnn : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (by exact_mod_cast hn) n
  exact mul_pos (mul_pos hsph hnn) (Real.exp_pos _)

private lemma pow_le_nat_pow_mul_exp (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ n ≤ (n : ℝ) ^ n * Real.exp r := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using Real.one_le_exp hr
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hdiv : r / n ≤ Real.exp (r / n) := by linarith [Real.add_one_le_exp (r / n)]
    have hpow := pow_le_pow_left₀ (div_nonneg hr hn_pos.le) hdiv n
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne',
      div_le_iff₀ (pow_pos hn_pos n)] at hpow
    linarith

private lemma real_pow_mul_exp_tail_le (n : ℕ) {a b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    r ^ n * Real.exp (a * r - b * (r - 1) ^ 2) ≤
      (n : ℝ) ^ n * Real.exp ((a + 1 + 2 * b) ^ 2 / (3 * b)) *
        Real.exp (-(b / 4) * r ^ 2) := by
  set q : ℝ := a + 1 + 2 * b
  have hquad : r + a * r - b * (r - 1) ^ 2 ≤ q ^ 2 / (3 * b) - (b / 4) * r ^ 2 := by
    have hsq : 0 ≤ (3 * b / 4) * (r - q / (3 * b / 2)) ^ 2 + b := by positivity
    have hid : q ^ 2 / (3 * b) - (b / 4) * r ^ 2 - (r + a * r - b * (r - 1) ^ 2) =
        (3 * b / 4) * (r - q / (3 * b / 2)) ^ 2 + b := by
      dsimp only [q]; field_simp [hb.ne']; ring
    linarith
  calc r ^ n * Real.exp (a * r - b * (r - 1) ^ 2)
      ≤ ((n : ℝ) ^ n * Real.exp r) * Real.exp (a * r - b * (r - 1) ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_nat_pow_mul_exp n hr) (Real.exp_pos _).le
    _ = (n : ℝ) ^ n * Real.exp (r + a * r - b * (r - 1) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (n : ℝ) ^ n * Real.exp (q ^ 2 / (3 * b) - (b / 4) * r ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
    _ = (n : ℝ) ^ n * Real.exp (q ^ 2 / (3 * b)) * Real.exp (-(b / 4) * r ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add, mul_assoc, neg_mul]

private lemma diff_eq_biUnion_annuli {α : Type*} (B : ℕ → Set α)
    (hmono : ∀ k, B k ⊆ B (k + 1)) (N : ℕ) :
    B N \ B 0 = ⋃ k ∈ Finset.range N, (B (k + 1) \ B k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hB0_N : B 0 ⊆ B N := by
      clear ih
      induction N with
      | zero => exact Subset.rfl
      | succ k hk => exact hk.trans (hmono k)
    rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm, ← ih]
    ext x
    simp only [Set.mem_sdiff, mem_union]
    constructor
    · rintro ⟨hxN1, hx0⟩
      by_cases hxN : x ∈ B N
      · exact Or.inl ⟨hxN, hx0⟩
      · exact Or.inr ⟨hxN1, hxN⟩
    · rintro (⟨hxN, hx0⟩ | ⟨hxN1, _⟩)
      · exact ⟨hmono N hxN, hx0⟩
      · exact ⟨hxN1, fun hx0 ↦ absurd (hB0_N hx0) (by assumption)⟩

private lemma pairwise_disjoint_annuli {α : Type*} (B : ℕ → Set α)
    (hmono : ∀ k, B k ⊆ B (k + 1)) :
    Pairwise (Disjoint on fun k ↦ B (k + 1) \ B k) := by
  have hB_le : ∀ {j k : ℕ}, j ≤ k → B j ⊆ B k := by
    intro j k hjk
    induction k with
    | zero => rw [Nat.le_zero.mp hjk]
    | succ k ih =>
      rcases Nat.le_succ_iff.mp hjk with h | rfl
      · exact (ih h).trans (hmono k)
      · exact Subset.rfl
  intro j k hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hxj hxk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hxk.2 (hB_le (Nat.succ_le_of_lt hlt) hxj.1)
  · exact hxj.2 (hB_le (Nat.succ_le_of_lt hgt) hxk.1)

private lemma sum_intervalIntegral_shift {f : ℝ → ℝ}
    (hf : Continuous f) (L : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∫ u in (L + (k : ℝ))..(L + (k : ℝ) + 1), f u =
      ∫ u in L..(L + (N : ℝ)), f u := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self, ih, add_comm]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) L (L + (N : ℝ)))
      (hf.intervalIntegrable (μ := volume) (L + (N : ℝ)) (L + (N : ℝ) + 1))
    simpa [Nat.cast_succ, add_assoc] using hsplit

end GaussianTail

section GaussianTailMain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private lemma gaussianTail_annulus_le
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (g_hat g_s : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {κ c_dist C_hk : ℝ} (hc_dist : 0 < c_dist) (hC_hk : 0 < C_hk)
    (hric : ∀ (x : M) (v : TangentSpace I x),
      κ * g_hat.inner x v v ≤ metricRicciCLM g_hat x v v)
    (hdist : ∀ x y : M, c_dist * metricDist I g_hat x y ≤ metricDist I g_s x y)
    {t_hat : ℝ} (ht : t_hat ∈ Ioc 0 1) (y : M) {L : ℝ} (hL : 1 ≤ L)
    (hf_int : Integrable (fun x ↦ t_hat ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-metricDist I g_s x y ^ 2 / (C_hk * t_hat)))
      (metricRiemannianVolume I M g_hat))
    (k : ℕ) :
    ∫ x in (metricDistBall I g_hat y ((L + ((k + 1 : ℕ) : ℝ)) * Real.sqrt t_hat) \
        metricDistBall I g_hat y ((L + (k : ℝ)) * Real.sqrt t_hat)),
      t_hat ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-metricDist I g_s x y ^ 2 / (C_hk * t_hat))
      ∂metricRiemannianVolume I M g_hat ≤
      gaussianTailConst (Module.finrank ℝ E) κ c_dist C_hk *
        ∫ u in Ioc (L + (k : ℝ)) (L + (k : ℝ) + 1),
          Real.exp (-(c_dist ^ 2 / (4 * C_hk)) * u ^ 2) := by
  set n : ℕ := Module.finrank ℝ E
  set μ : Measure M := metricRiemannianVolume I M g_hat
  let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) g_hat
  set K_neg : ℝ := min (κ / ((n : ℝ) - 1)) 0
  have hK_nonpos : K_neg ≤ 0 := min_le_right _ _
  have hRic_K : ∀ (x : M) (v : TangentSpace I x),
      ((n : ℝ) - 1) * K_neg * g_hat.inner x v v ≤ metricRicciCLM g_hat x v v := by
    intro x v
    have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hdim
      linarith
    have hK_le : ((n : ℝ) - 1) * K_neg ≤ κ := by
      calc ((n : ℝ) - 1) * K_neg
          ≤ ((n : ℝ) - 1) * (κ / ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hn_sub_pos.le
        _ = κ := mul_div_cancel₀ _ hn_sub_pos.ne'
    have hinner_nn : 0 ≤ g_hat.inner x v v := by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g_hat.toRiemannianMetric⟩
      exact real_inner_self_nonneg (x := v)
    exact (mul_le_mul_of_nonneg_right hK_le hinner_nn).trans (hric x v)
  set a : ℝ := (n : ℝ) * Real.sqrt (-K_neg)
  set b : ℝ := c_dist ^ 2 / C_hk
  set c_tail : ℝ := c_dist ^ 2 / (4 * C_hk)
  have hb_pos : 0 < b := by positivity
  have hc_tail_pos : 0 < c_tail := by positivity
  have hc_tail_eq : c_tail = b / 4 := by dsimp [c_tail, b]; ring
  set B_hi : Set M := metricDistBall I g_hat y ((L + ((k + 1 : ℕ) : ℝ)) * Real.sqrt t_hat)
  set B_lo : Set M := metricDistBall I g_hat y ((L + (k : ℝ)) * Real.sqrt t_hat)
  set f : M → ℝ := fun x ↦ t_hat ^ (-(n : ℝ) / 2) *
    Real.exp (-metricDist I g_s x y ^ 2 / (C_hk * t_hat))
  have hk_nn : 0 ≤ L + (k : ℝ) := by positivity
  have hk1_nn : 0 ≤ L + (k : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt t_hat := Real.sqrt_pos.mpr ht.1
  have hsqrt_le_one : Real.sqrt t_hat ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
  have hA_meas : MeasurableSet (B_hi \ B_lo) :=
    (measurableSet_metricDistBall I g_hat y _).diff (measurableSet_metricDistBall I g_hat y _)
  have hf_le_on : ∀ x ∈ B_hi \ B_lo,
      f x ≤ t_hat ^ (-(n : ℝ) / 2) * Real.exp (-b * (L + (k : ℝ)) ^ 2) := by
    intro x hx
    have hnot : ¬ metricDist I g_hat y x < (L + (k : ℝ)) * Real.sqrt t_hat := by
      simpa [B_lo, mem_metricDistBall_iff] using hx.2
    have hdx : (L + (k : ℝ)) * Real.sqrt t_hat ≤ metricDist I g_hat x y := by
      rw [metricDist_comm]; exact le_of_not_gt hnot
    have hds : c_dist * ((L + (k : ℝ)) * Real.sqrt t_hat) ≤ metricDist I g_s x y :=
      (mul_le_mul_of_nonneg_left hdx hc_dist.le).trans (hdist x y)
    have hds_sq : (c_dist * ((L + (k : ℝ)) * Real.sqrt t_hat)) ^ 2 ≤
        metricDist I g_s x y ^ 2 :=
      pow_le_pow_left₀ (by positivity) hds 2
    have hsq_eq : (c_dist * ((L + (k : ℝ)) * Real.sqrt t_hat)) ^ 2 / (C_hk * t_hat) =
        b * (L + (k : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht.1.le]
      dsimp only [b]; field_simp [hC_hk.ne', ht.1.ne']
    have hdiv_le : b * (L + (k : ℝ)) ^ 2 ≤ metricDist I g_s x y ^ 2 / (C_hk * t_hat) := by
      rw [← hsq_eq]
      exact div_le_div_of_nonneg_right hds_sq (mul_pos hC_hk ht.1).le
    have hexp_le : Real.exp (-metricDist I g_s x y ^ 2 / (C_hk * t_hat)) ≤
        Real.exp (-b * (L + (k : ℝ)) ^ 2) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    exact mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg ht.1.le _)
  have hint_ann : ∫ x in B_hi \ B_lo, f x ∂μ ≤
      μ.real (B_hi \ B_lo) *
        (t_hat ^ (-(n : ℝ) / 2) * Real.exp (-b * (L + (k : ℝ)) ^ 2)) := by
    have hc := setIntegral_const (μ := μ) (s := B_hi \ B_lo)
      (t_hat ^ (-(n : ℝ) / 2) * Real.exp (-b * (L + (k : ℝ)) ^ 2))
    rw [smul_eq_mul] at hc; rw [← hc]
    exact setIntegral_mono_on hf_int.integrableOn
      (integrableOn_const (hs := measure_ne_top μ _)) hA_meas hf_le_on
  have hk_eq : (L + ((k + 1 : ℕ) : ℝ)) * Real.sqrt t_hat =
      (L + (k : ℝ) + 1) * Real.sqrt t_hat := by
    push_cast; ring
  have hmeas_le : μ.real (B_hi \ B_lo) ≤
      modelBallVolume n K_neg ((L + (k : ℝ) + 1) * Real.sqrt t_hat) := by
    have hsub_vol : μ.real (B_hi \ B_lo) ≤
        μ.real (metricDistBall I g_hat y ((L + (k : ℝ) + 1) * Real.sqrt t_hat)) := by
      refine (measureReal_mono Set.sdiff_subset (measure_ne_top μ _)).trans_eq ?_
      dsimp only [B_hi]; rw [hk_eq]
    have hbg := metricRiemannianVolume_ball_le_modelBallVolume hdim g_hat hRic_K y
      (R := (L + (k : ℝ) + 1) * Real.sqrt t_hat) (by positivity)
    exact hsub_vol.trans hbg
  have hmod_le : modelBallVolume n K_neg ((L + (k : ℝ) + 1) * Real.sqrt t_hat) ≤
      unitSphereVolume n * (L + (k : ℝ) + 1) ^ n * t_hat ^ ((n : ℝ) / 2) *
        Real.exp (a * (L + (k : ℝ) + 1)) := by
    have h1 := modelBallVolume_le_mul_exp (by omega : 1 ≤ n) hK_nonpos
      (R := (L + (k : ℝ) + 1) * Real.sqrt t_hat) (by positivity)
    have hpow_eq : ((L + (k : ℝ) + 1) * Real.sqrt t_hat) ^ n =
        (L + (k : ℝ) + 1) ^ n * t_hat ^ ((n : ℝ) / 2) := by
      rw [mul_pow, rpow_sqrt_nat_eq ht.1.le]
    have hexp_le : Real.exp (a * ((L + (k : ℝ) + 1) * Real.sqrt t_hat)) ≤
        Real.exp (a * (L + (k : ℝ) + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      calc a * ((L + (k : ℝ) + 1) * Real.sqrt t_hat)
          ≤ a * ((L + (k : ℝ) + 1) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrt_le_one hk1_nn) ha_nn
        _ = a * (L + (k : ℝ) + 1) := by ring
    have hprod_nn : 0 ≤ unitSphereVolume n * ((L + (k : ℝ) + 1) ^ n * t_hat ^ ((n : ℝ) / 2)) :=
      mul_nonneg (unitSphereVolume_nonneg n)
        (mul_nonneg (pow_nonneg hk1_nn n) (Real.rpow_nonneg ht.1.le _))
    calc modelBallVolume n K_neg ((L + (k : ℝ) + 1) * Real.sqrt t_hat)
        ≤ unitSphereVolume n * ((L + (k : ℝ) + 1) * Real.sqrt t_hat) ^ n *
            Real.exp (a * ((L + (k : ℝ) + 1) * Real.sqrt t_hat)) := by
            simpa [a, mul_assoc] using h1
      _ ≤ unitSphereVolume n * ((L + (k : ℝ) + 1) ^ n * t_hat ^ ((n : ℝ) / 2)) *
            Real.exp (a * (L + (k : ℝ) + 1)) := by
            rw [hpow_eq]
            exact mul_le_mul_of_nonneg_left hexp_le hprod_nn
      _ = unitSphereVolume n * (L + (k : ℝ) + 1) ^ n * t_hat ^ ((n : ℝ) / 2) *
            Real.exp (a * (L + (k : ℝ) + 1)) := by ring
  have hrpow_cancel : t_hat ^ ((n : ℝ) / 2) * t_hat ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add ht.1]; ring_nf; exact Real.rpow_zero t_hat
  have hpoly_le : (L + (k : ℝ) + 1) ^ n *
        Real.exp (a * (L + (k : ℝ) + 1) - b * (L + (k : ℝ)) ^ 2) ≤
      (n : ℝ) ^ n * Real.exp ((a + 1 + 2 * b) ^ 2 / (3 * b)) *
        Real.exp (-c_tail * (L + (k : ℝ) + 1) ^ 2) := by
    have hsub_eq : (L + (k : ℝ) + 1) - 1 = L + (k : ℝ) := by ring
    have h0 := real_pow_mul_exp_tail_le n (a := a) hb_pos hk1_nn
    rwa [hsub_eq, ← hc_tail_eq] at h0
  have hint_unit : Real.exp (-c_tail * (L + (k : ℝ) + 1) ^ 2) ≤
      ∫ u in Ioc (L + (k : ℝ)) (L + (k : ℝ) + 1), Real.exp (-c_tail * u ^ 2) := by
    have hvol : volume.real (Ioc (L + (k : ℝ)) (L + (k : ℝ) + 1)) = 1 := by
      rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hc_int : ∫ _ in Ioc (L + (k : ℝ)) (L + (k : ℝ) + 1),
        Real.exp (-c_tail * (L + (k : ℝ) + 1) ^ 2) =
        Real.exp (-c_tail * (L + (k : ℝ) + 1) ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, hvol, one_mul]
    rw [← hc_int]
    have hf_u_cont : Continuous (fun u : ℝ ↦ Real.exp (-c_tail * u ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
    refine setIntegral_mono_on
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((hf_u_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun u hu ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    have hu_sq : u ^ 2 ≤ (L + (k : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (hk_nn.trans hu.1.le) hu.2 2
    linarith [mul_le_mul_of_nonneg_left hu_sq hc_tail_pos.le]
  have hconst_nn : 0 ≤ t_hat ^ (-(n : ℝ) / 2) * Real.exp (-b * (L + (k : ℝ)) ^ 2) :=
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le
  set C_tail : ℝ := gaussianTailConst n κ c_dist C_hk
  have hC_tail_eq : C_tail =
      unitSphereVolume n * ((n : ℝ) ^ n * Real.exp ((a + 1 + 2 * b) ^ 2 / (3 * b))) := by
    dsimp only [C_tail]; rw [gaussianTailConst_def]; dsimp only; ring
  calc ∫ x in B_hi \ B_lo, f x ∂μ
      ≤ μ.real (B_hi \ B_lo) *
          (t_hat ^ (-(n : ℝ) / 2) * Real.exp (-b * (L + (k : ℝ)) ^ 2)) := hint_ann
    _ ≤ modelBallVolume n K_neg ((L + (k : ℝ) + 1) * Real.sqrt t_hat) *
          (t_hat ^ (-(n : ℝ) / 2) * Real.exp (-b * (L + (k : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_right hmeas_le hconst_nn
    _ ≤ (unitSphereVolume n * (L + (k : ℝ) + 1) ^ n * t_hat ^ ((n : ℝ) / 2) *
          Real.exp (a * (L + (k : ℝ) + 1))) *
          (t_hat ^ (-(n : ℝ) / 2) * Real.exp (-b * (L + (k : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_right hmod_le hconst_nn
    _ = unitSphereVolume n * ((L + (k : ℝ) + 1) ^ n *
          Real.exp (a * (L + (k : ℝ) + 1) - b * (L + (k : ℝ)) ^ 2)) := by
        rw [show (unitSphereVolume n * (L + (k : ℝ) + 1) ^ n * t_hat ^ ((n : ℝ) / 2) *
            Real.exp (a * (L + (k : ℝ) + 1))) *
            (t_hat ^ (-(n : ℝ) / 2) * Real.exp (-b * (L + (k : ℝ)) ^ 2)) =
            unitSphereVolume n * ((L + (k : ℝ) + 1) ^ n *
              (Real.exp (a * (L + (k : ℝ) + 1)) * Real.exp (-b * (L + (k : ℝ)) ^ 2))) *
              (t_hat ^ ((n : ℝ) / 2) * t_hat ^ (-(n : ℝ) / 2)) by ring,
          hrpow_cancel, mul_one, ← Real.exp_add]
        congr 3; ring
    _ ≤ unitSphereVolume n * ((n : ℝ) ^ n * Real.exp ((a + 1 + 2 * b) ^ 2 / (3 * b)) *
          Real.exp (-c_tail * (L + (k : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hpoly_le (unitSphereVolume_nonneg n)
    _ = C_tail * Real.exp (-c_tail * (L + (k : ℝ) + 1) ^ 2) := by
        rw [hC_tail_eq]; ring
    _ ≤ C_tail * ∫ u in Ioc (L + (k : ℝ)) (L + (k : ℝ) + 1),
          Real.exp (-c_tail * u ^ 2) :=
        mul_le_mul_of_nonneg_left hint_unit (gaussianTailConst_pos (by omega) _ _ _).le

/-- **Gaussian complement tail estimate `(3.20)`**:
on a compact connected boundaryless smooth manifold of dimension `n ≥ 2`, given metrics `g_hat`
and `g_s` with `Ric_{g_hat} ≥ κ g_hat` and `c_dist * d_{g_hat} ≤ d_{g_s}` (`c_dist > 0`), for
all `t_hat ∈ (0, 1]`, `y : M`, and `L ≥ 1`,
`∫_{B_{g_hat}(y, L √t_hat)ᶜ} t_hat^{-n/2} exp(-d_{g_s}(x, y)² / (C_hk t_hat)) dV_{g_hat}(x)`
`≤ gaussianTailConst n κ c_dist C_hk * ∫_{L}^∞ exp(-(c_dist² / (4 C_hk)) u²) du`. -/
theorem integral_compl_metricDistBall_exp_neg_dist_sq_le
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (g_hat g_s : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {κ c_dist C_hk : ℝ} (hc_dist : 0 < c_dist) (hC_hk : 0 < C_hk)
    (hric : ∀ (x : M) (v : TangentSpace I x),
      κ * g_hat.inner x v v ≤ metricRicciCLM g_hat x v v)
    (hdist : ∀ x y : M, c_dist * metricDist I g_hat x y ≤ metricDist I g_s x y)
    {t_hat : ℝ} (ht : t_hat ∈ Ioc 0 1) (y : M) {L : ℝ} (hL : 1 ≤ L) :
    ∫ x in (metricDistBall I g_hat y (L * Real.sqrt t_hat))ᶜ,
      t_hat ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-metricDist I g_s x y ^ 2 / (C_hk * t_hat))
      ∂metricRiemannianVolume I M g_hat ≤
      gaussianTailConst (Module.finrank ℝ E) κ c_dist C_hk *
        ∫ u in Ioi L, Real.exp (-(c_dist ^ 2 / (4 * C_hk)) * u ^ 2) := by
  set n : ℕ := Module.finrank ℝ E
  set μ : Measure M := metricRiemannianVolume I M g_hat
  let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) g_hat
  set c_tail : ℝ := c_dist ^ 2 / (4 * C_hk)
  have hc_tail_pos : 0 < c_tail := by positivity
  have hint_tail : IntegrableOn (fun u : ℝ ↦ Real.exp (-c_tail * u ^ 2)) (Ioi L) :=
    (integrable_exp_neg_mul_sq hc_tail_pos).integrableOn
  by_cases hM : Nonempty M
  · have hsqrt_pos : 0 < Real.sqrt t_hat := Real.sqrt_pos.mpr ht.1
    have hbdd := metricDist_bddAbove I g_hat
    set D : ℝ := sSup (Set.range (uncurry (metricDist I g_hat)))
    obtain ⟨N, hN⟩ := exists_nat_gt (D / Real.sqrt t_hat - L)
    have hDN : D < (L + (N : ℝ)) * Real.sqrt t_hat := by
      rw [← div_lt_iff₀ hsqrt_pos]; linarith
    set B : ℕ → Set M := fun k ↦ metricDistBall I g_hat y ((L + (k : ℝ)) * Real.sqrt t_hat)
    have hB_mono : ∀ k, B k ⊆ B (k + 1) := fun k x hx ↦ by
      rw [mem_metricDistBall_iff] at hx ⊢
      refine hx.trans_le (mul_le_mul_of_nonneg_right ?_ hsqrt_pos.le)
      push_cast; linarith
    have hBN : B N = Set.univ := by
      ext x
      simp only [B, mem_metricDistBall_iff, mem_univ, iff_true]
      exact (le_csSup hbdd ⟨(y, x), rfl⟩).trans_lt hDN
    have hcompl : (B 0)ᶜ = ⋃ k ∈ Finset.range N, (B (k + 1) \ B k) := by
      rw [← diff_eq_biUnion_annuli B hB_mono N, hBN, Set.compl_eq_univ_sdiff]
    have hA_meas : ∀ k, MeasurableSet (B (k + 1) \ B k) := fun k ↦
      (measurableSet_metricDistBall I g_hat y _).diff (measurableSet_metricDistBall I g_hat y _)
    set f : M → ℝ := fun x ↦ t_hat ^ (-(n : ℝ) / 2) *
      Real.exp (-metricDist I g_s x y ^ 2 / (C_hk * t_hat))
    have hf_cont : Continuous f := by
      have hd : Continuous (fun x : M ↦ metricDist I g_s x y) :=
        (continuous_metricDist I g_s).comp (continuous_id.prodMk continuous_const)
      exact continuous_const.mul (Real.continuous_exp.comp
        (((hd.pow 2).neg).div_const (C_hk * t_hat)))
    have hf_int : Integrable f μ :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hB0_eq : B 0 = metricDistBall I g_hat y (L * Real.sqrt t_hat) := by simp [B]
    have hsplit : ∫ x in (metricDistBall I g_hat y (L * Real.sqrt t_hat))ᶜ, f x ∂μ =
        ∑ k ∈ Finset.range N, ∫ x in (B (k + 1) \ B k), f x ∂μ := by
      rw [← hB0_eq, hcompl]
      exact integral_biUnion_finset (Finset.range N) (fun k _ ↦ hA_meas k)
        (fun j _ k _ hne ↦ pairwise_disjoint_annuli B hB_mono hne)
        (fun k _ ↦ hf_int.integrableOn)
    have hsum_int : ∑ k ∈ Finset.range N,
        ∫ u in Ioc (L + (k : ℝ)) (L + (k : ℝ) + 1), Real.exp (-c_tail * u ^ 2) ≤
        ∫ u in Ioi L, Real.exp (-c_tail * u ^ 2) := by
      have hf_u_cont : Continuous (fun u : ℝ ↦ Real.exp (-c_tail * u ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
      have hconv : ∀ k : ℕ,
          ∫ u in Ioc (L + (k : ℝ)) (L + (k : ℝ) + 1), Real.exp (-c_tail * u ^ 2) =
            ∫ u in (L + (k : ℝ))..(L + (k : ℝ) + 1), Real.exp (-c_tail * u ^ 2) := fun k ↦
        (intervalIntegral.integral_of_le (by linarith)).symm
      simp_rw [hconv, sum_intervalIntegral_shift hf_u_cont L N,
        intervalIntegral.integral_of_le (by linarith : L ≤ L + (N : ℝ))]
      exact setIntegral_mono_set hint_tail
        (ae_of_all _ fun u ↦ (Real.exp_pos _).le)
        (Ioc_subset_Ioi_self.eventuallySubset)
    calc ∫ x in (metricDistBall I g_hat y (L * Real.sqrt t_hat))ᶜ, f x ∂μ
        = ∑ k ∈ Finset.range N, ∫ x in (B (k + 1) \ B k), f x ∂μ := hsplit
      _ ≤ ∑ k ∈ Finset.range N,
            gaussianTailConst n κ c_dist C_hk *
              ∫ u in Ioc (L + (k : ℝ)) (L + (k : ℝ) + 1), Real.exp (-c_tail * u ^ 2) :=
          Finset.sum_le_sum fun k _ ↦
            gaussianTail_annulus_le hdim g_hat g_s hc_dist hC_hk hric hdist ht y hL hf_int k
      _ = gaussianTailConst n κ c_dist C_hk * ∑ k ∈ Finset.range N,
            ∫ u in Ioc (L + (k : ℝ)) (L + (k : ℝ) + 1), Real.exp (-c_tail * u ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ gaussianTailConst n κ c_dist C_hk * ∫ u in Ioi L, Real.exp (-c_tail * u ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_int (gaussianTailConst_pos (by omega) _ _ _).le
  · have : IsEmpty M := not_nonempty_iff.mp hM
    have hset : (metricDistBall I g_hat y (L * Real.sqrt t_hat))ᶜ = ∅ := Set.eq_empty_of_isEmpty _
    rw [hset, setIntegral_empty]
    exact mul_nonneg (gaussianTailConst_pos (by omega) _ _ _).le
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)

end GaussianTailMain

/-! ### 4. Concrete standard Lean axioms Witness on the Round `2`-Sphere -/

section Witness

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

local instance : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Subtype.preconnectedSpace <| isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1

/-- Concrete witness under standard Lean axioms on the round unit `2`-sphere `S²`: verifies
non-vacuity of
`metricRiemannianVolume_ball_le_modelBallVolume`, `modelBallVolume_nonpos_ge_euclidean`, and the
Gaussian complement tail bound `integral_compl_metricDistBall_exp_neg_dist_sq_le` with `κ = 1`,
`c_dist = 1`, and `C_hk = 1`. -/
theorem sphereTwo_bishopGromov_and_gaussianTail_witness
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {R t_hat L : ℝ}
    (hR : 0 ≤ R) (ht : t_hat ∈ Ioc 0 1) (hL : 1 ≤ L) :
    let g₀ : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
      (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE le_top
    (metricRiemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) g₀).real
        (metricDistBall (𝓡 2) g₀ p R) ≤ modelBallVolume 2 1 R ∧
    (unitSphereVolume 2 / 2) * R ^ 2 ≤ modelBallVolume 2 (-1) R ∧
    ∫ x in (metricDistBall (𝓡 2) g₀ p (L * Real.sqrt t_hat))ᶜ,
      t_hat ^ (-(2 : ℝ) / 2) * Real.exp (-metricDist (𝓡 2) g₀ x p ^ 2 / (1 * t_hat))
      ∂metricRiemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) g₀ ≤
      gaussianTailConst 2 1 1 1 *
        ∫ u in Ioi L, Real.exp (-(1 ^ 2 / (4 * 1)) * u ^ 2) := by
  let g₀ : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
    (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE le_top
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  have hric : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) x),
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * 1 * g₀.inner x v v ≤
        metricRicciCLM g₀ x v v := by
    intro x v
    have hinner_eq : ∀ (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (u w : TangentSpace (𝓡 2) y), g₀.inner y u w = inner ℝ u w := fun y u w ↦ by
      rw [ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner,
        ← TauCeti.inner_tangentSpace_sphere]
    have heq : metricRicciCLM g₀ x v v = ((2 : ℝ) - 1) * inner ℝ v v := by
      rw [metricRicciCLM_eq_ricciTensorCLM g₀ hinner_eq x, ricciTensorCLM_apply]
      exact TauCeti.ricciTensor_sphere x v v
    have hfin : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) = (2 : ℝ) - 1 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    rw [heq, hfin, hinner_eq x v v, mul_one]
  have hric_one : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (v : TangentSpace (𝓡 2) x), 1 * g₀.inner x v v ≤ metricRicciCLM g₀ x v v := by
    intro x v
    have h1 := hric x v
    rw [finrank_euclideanSpace_fin] at h1
    norm_num at h1
    rwa [one_mul]
  refine ⟨?_, ?_, ?_⟩
  · simpa [finrank_euclideanSpace_fin] using
      metricRiemannianVolume_ball_le_modelBallVolume (I := 𝓡 2) hdim g₀ hric p hR
  · exact modelBallVolume_nonpos_ge_euclidean (by omega) (by norm_num) hR
  · simpa [finrank_euclideanSpace_fin] using
      integral_compl_metricDistBall_exp_neg_dist_sq_le (I := 𝓡 2) hdim g₀ g₀
        zero_lt_one zero_lt_one hric_one (fun x y ↦ by rw [one_mul]) ht p hL

end Witness

end TauCeti.Manifold
