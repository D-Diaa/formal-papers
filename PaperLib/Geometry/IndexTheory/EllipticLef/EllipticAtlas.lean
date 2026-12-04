/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticCases

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Centered Euclidean Charts, Finite Smooth Ball Atlases, and Fixed-Point-Adapted Atlases

Constructs general centered Euclidean coordinate charts, finite smooth ball atlases refining
arbitrary open covers with smooth square-partitions of unity and nested smooth cutoffs, and
fixed-point-adapted smooth ball atlases on compact boundaryless smooth manifolds. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.IndexTheory.modelCoordEquiv`: fixed continuous linear equivalence between a
  finite-dimensional real model space `E` and `CoordinateSpace (Module.finrank ℝ E)`.
* `PaperLib.Geometry.IndexTheory.centeredChart`,
  `PaperLib.Geometry.IndexTheory.centeredChartSymm`: centered Euclidean coordinate chart around
  a point `c : M` and its local inverse.
* `PaperLib.Geometry.IndexTheory.CenteredBallAtlas`: finite smooth atlas of centered Euclidean
  balls refining a prescribed open cover, together with chart domains (`dom`, `bigDom`,
  `closedBigDom`), overlaps (`overlap`), and transition maps (`transition`).
* `PaperLib.Geometry.IndexTheory.FixedPtAtlas`: extension of `CenteredBallAtlas` isolating every
  nondegenerate fixed point of a smooth self-map `f : M → M` into a dedicated chart with a
  bi-Lipschitz local displacement ball, a smooth square-partition of unity `∑ γ_i² = 1`, and
  nested smooth cutoffs `η_i, ζ_i`.

## Main results

* `PaperLib.Geometry.IndexTheory.exists_centeredChart_ball_subset`: every open neighborhood of a
  point on a boundaryless manifold contains a closed centered Euclidean ball chart.
* `PaperLib.Geometry.IndexTheory.contDiff_clm_det`: smoothness of `ContinuousLinearMap.det` on
  `CoordinateSpace n`.
* `PaperLib.Geometry.IndexTheory.CenteredBallAtlas.contDiffAt_transition`,
  `PaperLib.Geometry.IndexTheory.CenteredBallAtlas.fderiv_transition_det_ne_zero`: smoothness
  and Jacobian invertibility of coordinate transitions in a centered ball atlas.
* `PaperLib.Geometry.IndexTheory.exists_centeredBallAtlas`,
  `PaperLib.Geometry.IndexTheory.exists_smooth_sq_partitionOfUnity`,
  `PaperLib.Geometry.IndexTheory.exists_smooth_cutoff_of_tsupport_subset`: existence of finite
  subordinate centered ball atlases, smooth square-partitions of unity, and nested smooth
  cutoffs on compact boundaryless smooth manifolds.
* `PaperLib.Geometry.IndexTheory.FixedPtAtlas.localLefschetzDet_eq_fixChart_det`,
  `PaperLib.Geometry.IndexTheory.FixedPtAtlas.exists_offFixedPt_sep`,
  `PaperLib.Geometry.IndexTheory.exists_fixedPtAtlas`: local Lefschetz determinant identity,
  uniform off-fixed-point chart separation, and existence of fixed-point-adapted smooth ball
  atlases.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2012.
* N. Berline, E. Getzler, and M. Vergne, *Heat Kernels and Dirac Operators*, Grundlehren der
  mathematischen Wissenschaften 298, Springer, 1992.
* M. F. Atiyah and R. Bott, *A Lefschetz Fixed Point Formula for Elliptic Complexes: I*,
  Ann. of Math. **86** (1967), 374–407; *II. Applications*, Ann. of Math. **88** (1968),
  451–491.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

namespace PaperLib.Geometry.IndexTheory

open TauCeti

/-! ### 1. Centered Euclidean Charts and Determinant Smoothness -/

/-- Fixed continuous linear equivalence between the model space `E` and `CoordinateSpace n`. -/
def modelCoordEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] CoordinateSpace (Module.finrank ℝ E) :=
  ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm

section CenteredCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- Centered coordinate map around `c : M`, sending `c` to `0 : CoordinateSpace n`. -/
def centeredChart (c : M) (x : M) : CoordinateSpace (Module.finrank ℝ E) :=
  modelCoordEquiv E (extChartAt I c x - extChartAt I c c)

/-- Inverse centered coordinate map around `c : M`, sending `0` to `c`. -/
def centeredChartSymm (c : M) (y : CoordinateSpace (Module.finrank ℝ E)) : M :=
  (extChartAt I c).symm ((modelCoordEquiv E).symm y + extChartAt I c c)

/-- The centered chart around `c` sends `c` to `0`. -/
@[simp]
theorem centeredChart_self (c : M) : centeredChart I c c = 0 := by
  simp [centeredChart]

/-- The inverse centered chart around `c` sends `0` to `c`. -/
@[simp]
theorem centeredChartSymm_zero (c : M) : centeredChartSymm I c 0 = c := by
  simp [centeredChartSymm]

/-- Left-inverse identity for `centeredChartSymm` and `centeredChart` on the extended chart
source. -/
theorem centeredChartSymm_centeredChart {c x : M} (hx : x ∈ (extChartAt I c).source) :
    centeredChartSymm I c (centeredChart I c x) = x := by
  simp only [centeredChartSymm, centeredChart, ContinuousLinearEquiv.symm_apply_apply,
    sub_add_cancel]
  exact (extChartAt I c).left_inv hx

/-- Right-inverse identity for `centeredChart` and `centeredChartSymm` on the translated extended
chart target. -/
theorem centeredChart_centeredChartSymm {c : M} {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : (modelCoordEquiv E).symm y + extChartAt I c c ∈ (extChartAt I c).target) :
    centeredChart I c (centeredChartSymm I c y) = y := by
  simp only [centeredChart, centeredChartSymm]
  rw [(extChartAt I c).right_inv hy, add_sub_cancel_right,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Points in the translated extended chart target map into `(extChartAt I c).source`. -/
theorem centeredChartSymm_mem_source {c : M} {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : (modelCoordEquiv E).symm y + extChartAt I c c ∈ (extChartAt I c).target) :
    centeredChartSymm I c y ∈ (extChartAt I c).source :=
  (extChartAt I c).map_target hy

/-- `centeredChart I c` is injective on `(extChartAt I c).source`. -/
theorem centeredChart_injOn (c : M) : Set.InjOn (centeredChart I c) (extChartAt I c).source := by
  intro x hx y hy hxy
  rw [← centeredChartSymm_centeredChart I hx, ← centeredChartSymm_centeredChart I hy, hxy]

/-- `centeredChartSymm I c` is injective on any subset mapping into `(extChartAt I c).target`. -/
theorem centeredChartSymm_injOn {c : M} {s : Set (CoordinateSpace (Module.finrank ℝ E))}
    (hs : ∀ y ∈ s, (modelCoordEquiv E).symm y + extChartAt I c c ∈ (extChartAt I c).target) :
    Set.InjOn (centeredChartSymm I c) s := by
  intro y hy z hz hyz
  rw [← centeredChart_centeredChartSymm I (hs y hy),
    ← centeredChart_centeredChartSymm I (hs z hz), hyz]

/-- Image of a coordinate set under `centeredChartSymm I c` as an intersection with
`(extChartAt I c).source`. -/
theorem centeredChartSymm_image_eq_inter {c : M} {s : Set (CoordinateSpace (Module.finrank ℝ E))}
    (hs : ∀ y ∈ s, (modelCoordEquiv E).symm y + extChartAt I c c ∈ (extChartAt I c).target) :
    centeredChartSymm I c '' s = (extChartAt I c).source ∩ centeredChart I c ⁻¹' s := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨centeredChartSymm_mem_source I (hs y hy),
      by simpa [centeredChart_centeredChartSymm I (hs y hy)] using hy⟩
  · rintro ⟨hx, hmx⟩
    exact ⟨centeredChart I c x, hmx, centeredChartSymm_centeredChart I hx⟩

/-- Continuity of `centeredChart I c` on `(extChartAt I c).source`. -/
theorem continuousOn_centeredChart (c : M) :
    ContinuousOn (centeredChart I c) (extChartAt I c).source := by
  refine (modelCoordEquiv E).continuous.comp_continuousOn ?_
  exact (continuousOn_extChartAt c).sub continuousOn_const

/-- Continuity of `centeredChartSymm I c` on any set mapping into `(extChartAt I c).target`. -/
theorem continuousOn_centeredChartSymm {c : M} {s : Set (CoordinateSpace (Module.finrank ℝ E))}
    (hs : ∀ y ∈ s, (modelCoordEquiv E).symm y + extChartAt I c c ∈ (extChartAt I c).target) :
    ContinuousOn (centeredChartSymm I c) s := by
  have haff : Continuous (fun y : CoordinateSpace (Module.finrank ℝ E) ↦
      (modelCoordEquiv E).symm y + extChartAt I c c) :=
    (modelCoordEquiv E).symm.continuous.add continuous_const
  exact (continuousOn_extChartAt_symm c).comp haff.continuousOn (fun y hy ↦ hs y hy)

/-- Openness of the image of an open coordinate set under `centeredChartSymm I c`. -/
theorem isOpen_centeredChartSymm_image {c : M} {s : Set (CoordinateSpace (Module.finrank ℝ E))}
    (ho : IsOpen s)
    (hs : ∀ y ∈ s, (modelCoordEquiv E).symm y + extChartAt I c c ∈ (extChartAt I c).target) :
    IsOpen (centeredChartSymm I c '' s) := by
  rw [centeredChartSymm_image_eq_inter I hs]
  exact (continuousOn_centeredChart I c).isOpen_inter_preimage (isOpen_extChartAt_source c) ho

/-- Compactness of the image of a compact coordinate set under `centeredChartSymm I c`. -/
theorem isCompact_centeredChartSymm_image {c : M} {s : Set (CoordinateSpace (Module.finrank ℝ E))}
    (hc : IsCompact s)
    (hs : ∀ y ∈ s, (modelCoordEquiv E).symm y + extChartAt I c c ∈ (extChartAt I c).target) :
    IsCompact (centeredChartSymm I c '' s) :=
  hc.image_of_continuousOn (continuousOn_centeredChartSymm I hs)

/-- Smoothness of `centeredChart I c` at any point of `(extChartAt I c).source`. -/
theorem contMDiffAt_centeredChart [IsManifold I ∞ M] {c x : M}
    (hx : x ∈ (extChartAt I c).source) :
    ContMDiffAt I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) ∞ (centeredChart I c) x := by
  have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I c) x := by
    have ho : (chartAt H c).source ∈ 𝓝 x :=
      (chartAt H c).open_source.mem_nhds (by rwa [← extChartAt_source (I := I)])
    exact (contMDiffOn_extChartAt (I := I) (x := c)).contMDiffAt ho
  have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun z ↦ extChartAt I c z - extChartAt I c c) x :=
    h1.sub contMDiffAt_const
  exact (modelCoordEquiv E).contDiff.contMDiff.contMDiffAt.comp x h2

/-- Smoothness of `centeredChartSymm I c` on any open set mapping into `(extChartAt I c).target`.
-/
theorem contMDiffAt_centeredChartSymm [IsManifold I ∞ M] {c : M}
    {s : Set (CoordinateSpace (Module.finrank ℝ E))} (ho : IsOpen s)
    (hs : ∀ y ∈ s, (modelCoordEquiv E).symm y + extChartAt I c c ∈ (extChartAt I c).target)
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ s) :
    ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞ (centeredChartSymm I c) y := by
  have haff : ContMDiffOn 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) 𝓘(ℝ, E) ∞
      (fun z ↦ (modelCoordEquiv E).symm z + extChartAt I c c) s :=
    ((modelCoordEquiv E).symm.contDiff.add contDiff_const).contMDiff.contMDiffOn
  have hcomp : ContMDiffOn 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞
      (centeredChartSymm I c) s :=
    (contMDiffOn_extChartAt_symm (I := I) c).comp haff (fun z hz ↦ hs z hz)
  exact hcomp.contMDiffAt (ho.mem_nhds hy)

/-- On a boundaryless manifold, every open neighborhood `U` of `c` contains the image of a closed
centered double ball `closedBall 0 (2 * r)` mapping inside `(extChartAt I c).target`. -/
theorem exists_centeredChart_ball_subset [BoundarylessManifold I M] {c : M} {U : Set M}
    (hU : IsOpen U) (hc : c ∈ U) :
    ∃ r : ℝ, 0 < r ∧
      (∀ y ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (2 * r),
        (modelCoordEquiv E).symm y + extChartAt I c c ∈ (extChartAt I c).target) ∧
      centeredChartSymm I c '' closedBall 0 (2 * r) ⊆ U := by
  have haff_cont : Continuous (fun y : CoordinateSpace (Module.finrank ℝ E) ↦
      (modelCoordEquiv E).symm y + extChartAt I c c) :=
    (modelCoordEquiv E).symm.continuous.add continuous_const
  have ht : (extChartAt I c).target ∈ 𝓝 (extChartAt I c c) :=
    mem_interior_iff_mem_nhds.mp ((I.isInteriorPoint_iff).mp BoundarylessManifold.isInteriorPoint)
  have hU' : (extChartAt I c).symm ⁻¹' U ∈ 𝓝 (extChartAt I c c) :=
    (continuousAt_extChartAt_symm c).preimage_mem_nhds
      (by rw [extChartAt_to_inv]; exact hU.mem_nhds hc)
  have hpre : (fun y : CoordinateSpace (Module.finrank ℝ E) ↦
      (modelCoordEquiv E).symm y + extChartAt I c c) ⁻¹'
        ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' U) ∈ 𝓝 (0 : _) := by
    have h0 : (modelCoordEquiv E).symm 0 + extChartAt I c c = extChartAt I c c := by simp
    exact haff_cont.continuousAt.preimage_mem_nhds (by rw [h0]; exact Filter.inter_mem ht hU')
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨R / 4, by positivity, ?_, ?_⟩
  · intro y hy
    have hlt : y ∈ ball (0 : CoordinateSpace (Module.finrank ℝ E)) R :=
      closedBall_subset_ball (by linarith) hy
    exact (hRsub hlt).1
  · rintro _ ⟨y, hy, rfl⟩
    have hlt : y ∈ ball (0 : CoordinateSpace (Module.finrank ℝ E)) R :=
      closedBall_subset_ball (by linarith) hy
    exact (hRsub hlt).2

/-- The determinant of a continuous linear endomorphism on `CoordinateSpace n` is smooth. -/
theorem contDiff_clm_det {n : ℕ} :
    ContDiff ℝ ∞ (fun L : CoordinateSpace n →L[ℝ] CoordinateSpace n ↦ L.det) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hEq : (fun L : CoordinateSpace n →L[ℝ] CoordinateSpace n ↦ L.det) =
      fun L ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, (L (b i)).ofLp (σ i) := by
    funext L
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply]
    simp [b]
  rw [hEq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  have h1 : ContDiff ℝ ∞ (fun L : CoordinateSpace n →L[ℝ] CoordinateSpace n ↦ L (b i)) :=
    (ContinuousLinearMap.apply ℝ (CoordinateSpace n) (b i)).contDiff
  have h2 : ContDiff ℝ ∞ (fun v : CoordinateSpace n ↦ v.ofLp (σ i)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (σ i) : CoordinateSpace n →L[ℝ] ℝ).contDiff
  exact h2.comp h1

end CenteredCharts

/-! ### 2. Finite Centered Euclidean Ball Atlases and Smooth Cutoffs -/

section CenteredBallAtlasSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- A finite centered Euclidean ball atlas on `M` subordinate to a neighborhood family `U`,
whose closed double balls lie inside `(extChartAt I (center i)).target` and `U (center i)` and
whose open inner balls cover `M`. -/
structure CenteredBallAtlas (U : M → Set M) where
  /-- Number of coordinate charts. -/
  m : ℕ
  /-- Center of each coordinate chart. -/
  center : Fin m → M
  /-- Inner chart radius `r_i > 0`; the double ball has radius `2 * r_i`. -/
  radius : Fin m → ℝ
  /-- Positivity of chart radii. -/
  radius_pos : ∀ i, 0 < radius i
  /-- Double closed ball maps into the extended chart target. -/
  target_subset : ∀ i, ∀ y ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (2 * radius i),
    (modelCoordEquiv E).symm y + extChartAt I (center i) (center i) ∈
      (extChartAt I (center i)).target
  /-- Double closed ball image lies inside the prescribed open neighborhood `U (center i)`. -/
  closedBigDom_subset_U : ∀ i,
    centeredChartSymm I (center i) '' closedBall 0 (2 * radius i) ⊆ U (center i)
  /-- Open inner balls cover `M`. -/
  cover : (⋃ i : Fin m, centeredChartSymm I (center i) '' ball 0 (radius i)) = Set.univ

namespace CenteredBallAtlas

variable {I} {U : M → Set M} (A : CenteredBallAtlas I U)

/-- Open inner chart domain `centeredChartSymm i '' ball 0 (radius i)`. -/
def dom (i : Fin A.m) : Set M :=
  centeredChartSymm I (A.center i) '' ball 0 (A.radius i)

/-- Explicit image description of `A.dom i`. -/
theorem dom_eq (i : Fin A.m) :
    A.dom i = centeredChartSymm I (A.center i) '' ball 0 (A.radius i) := by rfl

/-- Open double chart domain `centeredChartSymm i '' ball 0 (2 * radius i)`. -/
def bigDom (i : Fin A.m) : Set M :=
  centeredChartSymm I (A.center i) '' ball 0 (2 * A.radius i)

/-- Explicit image description of `A.bigDom i`. -/
theorem bigDom_eq (i : Fin A.m) :
    A.bigDom i = centeredChartSymm I (A.center i) '' ball 0 (2 * A.radius i) := by rfl

/-- Compact double closed chart domain. -/
def closedBigDom (i : Fin A.m) : Set M :=
  centeredChartSymm I (A.center i) '' closedBall 0 (2 * A.radius i)

/-- Explicit image description of `A.closedBigDom i`. -/
theorem closedBigDom_eq (i : Fin A.m) :
    A.closedBigDom i = centeredChartSymm I (A.center i) '' closedBall 0 (2 * A.radius i) := by rfl

/-- Chart coordinate map for chart `i`. -/
def cmap (i : Fin A.m) : M → CoordinateSpace (Module.finrank ℝ E) :=
  centeredChart I (A.center i)

/-- Characterization of `A.cmap i` as `centeredChart I (A.center i)`. -/
theorem cmap_eq (i : Fin A.m) : A.cmap i = centeredChart I (A.center i) := by rfl

/-- Inverse chart coordinate map for chart `i`. -/
def csymm (i : Fin A.m) : CoordinateSpace (Module.finrank ℝ E) → M :=
  centeredChartSymm I (A.center i)

/-- Characterization of `A.csymm i` as `centeredChartSymm I (A.center i)`. -/
theorem csymm_eq (i : Fin A.m) : A.csymm i = centeredChartSymm I (A.center i) := by rfl

/-- Transition map from chart `i` coordinates to chart `j` coordinates. -/
def transition (i j : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) :
    CoordinateSpace (Module.finrank ℝ E) :=
  A.cmap j (A.csymm i y)

/-- Pointwise evaluation of `A.transition i j`. -/
theorem transition_apply (i j : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) :
    A.transition i j y = A.cmap j (A.csymm i y) := by rfl

/-- Coordinate overlap domain of chart `i` with `bigDom j`. -/
def overlap (i j : Fin A.m) : Set (CoordinateSpace (Module.finrank ℝ E)) :=
  ball 0 (2 * A.radius i) ∩ A.csymm i ⁻¹' A.bigDom j

/-- Explicit description of `A.overlap i j`. -/
theorem overlap_eq (i j : Fin A.m) :
    A.overlap i j = ball 0 (2 * A.radius i) ∩ A.csymm i ⁻¹' A.bigDom j := by rfl

/-- Points of `ball 0 (2 * A.radius i)` map into `(extChartAt I (A.center i)).target`. -/
theorem target_subset_ball (i : Fin A.m) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ ball 0 (2 * A.radius i)) :
    (modelCoordEquiv E).symm y + extChartAt I (A.center i) (A.center i) ∈
      (extChartAt I (A.center i)).target :=
  A.target_subset i y (ball_subset_closedBall hy)

/-- Points of `ball 0 (A.radius i)` map into `(extChartAt I (A.center i)).target`. -/
theorem target_subset_domBall (i : Fin A.m) {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ ball 0 (A.radius i)) :
    (modelCoordEquiv E).symm y + extChartAt I (A.center i) (A.center i) ∈
      (extChartAt I (A.center i)).target := by
  refine A.target_subset i y ?_
  have hr : 0 < A.radius i := A.radius_pos i
  exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)

/-- The inner ball `A.dom i` is contained in the double ball `A.bigDom i`. -/
theorem dom_subset_bigDom (i : Fin A.m) : A.dom i ⊆ A.bigDom i := by
  refine Set.image_mono (ball_subset_ball ?_)
  have hr : 0 < A.radius i := A.radius_pos i
  linarith

/-- The open double ball `A.bigDom i` is contained in `A.closedBigDom i`. -/
theorem bigDom_subset_closedBigDom (i : Fin A.m) : A.bigDom i ⊆ A.closedBigDom i :=
  Set.image_mono ball_subset_closedBall

/-- `A.closedBigDom i` lies inside `(extChartAt I (A.center i)).source`. -/
theorem closedBigDom_subset_source (i : Fin A.m) :
    A.closedBigDom i ⊆ (extChartAt I (A.center i)).source := by
  rintro _ ⟨y, hy, rfl⟩
  exact centeredChartSymm_mem_source I (A.target_subset i y hy)

/-- `A.bigDom i` lies inside `(extChartAt I (A.center i)).source`. -/
theorem bigDom_subset_source (i : Fin A.m) :
    A.bigDom i ⊆ (extChartAt I (A.center i)).source :=
  (A.bigDom_subset_closedBigDom i).trans (A.closedBigDom_subset_source i)

/-- `A.dom i` lies inside `(extChartAt I (A.center i)).source`. -/
theorem dom_subset_source (i : Fin A.m) :
    A.dom i ⊆ (extChartAt I (A.center i)).source :=
  (A.dom_subset_bigDom i).trans (A.bigDom_subset_source i)

/-- The inner chart domain `A.dom i` is open. -/
theorem isOpen_dom (i : Fin A.m) : IsOpen (A.dom i) :=
  isOpen_centeredChartSymm_image I isOpen_ball (fun _ hy ↦ A.target_subset_domBall i hy)

/-- The open double chart domain `A.bigDom i` is open. -/
theorem isOpen_bigDom (i : Fin A.m) : IsOpen (A.bigDom i) :=
  isOpen_centeredChartSymm_image I isOpen_ball (fun _ hy ↦ A.target_subset_ball i hy)

/-- The closed double chart domain `A.closedBigDom i` is compact. -/
theorem isCompact_closedBigDom (i : Fin A.m) : IsCompact (A.closedBigDom i) :=
  isCompact_centeredChartSymm_image I (isCompact_closedBall _ _)
    (fun y hy ↦ A.target_subset i y hy)

/-- On a Hausdorff manifold, `A.closedBigDom i` is closed. -/
theorem isClosed_closedBigDom [T2Space M] (i : Fin A.m) : IsClosed (A.closedBigDom i) :=
  (A.isCompact_closedBigDom i).isClosed

/-- Left-inverse identity `A.csymm i (A.cmap i x) = x` on `A.closedBigDom i`. -/
theorem csymm_cmap {i : Fin A.m} {x : M} (hx : x ∈ A.closedBigDom i) :
    A.csymm i (A.cmap i x) = x :=
  centeredChartSymm_centeredChart I (A.closedBigDom_subset_source i hx)

/-- Right-inverse identity `A.cmap i (A.csymm i y) = y` on `closedBall 0 (2 * A.radius i)`. -/
theorem cmap_csymm {i : Fin A.m} {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ closedBall 0 (2 * A.radius i)) :
    A.cmap i (A.csymm i y) = y :=
  centeredChart_centeredChartSymm I (A.target_subset i y hy)

/-- `A.cmap i` sends `A.bigDom i` into `ball 0 (2 * A.radius i)`. -/
theorem cmap_mem_ball_of_mem_bigDom {i : Fin A.m} {x : M} (hx : x ∈ A.bigDom i) :
    A.cmap i x ∈ ball 0 (2 * A.radius i) := by
  rcases hx with ⟨y, hy, rfl⟩
  rw [← A.csymm_eq i, A.cmap_csymm (ball_subset_closedBall hy)]
  exact hy

/-- `A.cmap i` sends `A.dom i` into `ball 0 (A.radius i)`. -/
theorem cmap_mem_ball_of_mem_dom {i : Fin A.m} {x : M} (hx : x ∈ A.dom i) :
    A.cmap i x ∈ ball 0 (A.radius i) := by
  rcases hx with ⟨y, hy, rfl⟩
  have h2 : y ∈ closedBall 0 (2 * A.radius i) := by
    have hr : 0 < A.radius i := A.radius_pos i
    exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)
  rw [← A.csymm_eq i, A.cmap_csymm h2]
  exact hy

/-- The coordinate overlap `A.overlap i j` is open. -/
theorem isOpen_overlap (i j : Fin A.m) : IsOpen (A.overlap i j) := by
  rw [overlap_eq]
  exact (continuousOn_centeredChartSymm I
    (fun _ hy ↦ A.target_subset_ball i hy)).isOpen_inter_preimage
    isOpen_ball (A.isOpen_bigDom j)

/-- Compatibility of `A.transition i j` with inverse charts on `A.overlap i j`. -/
theorem csymm_transition {i j : Fin A.m} {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ A.overlap i j) : A.csymm j (A.transition i j y) = A.csymm i y :=
  A.csymm_cmap (A.bigDom_subset_closedBigDom j hy.2)

/-- `A.transition i j` maps `A.overlap i j` into `A.overlap j i`. -/
theorem transition_mem_overlap {i j : Fin A.m} {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ A.overlap i j) : A.transition i j y ∈ A.overlap j i := by
  refine ⟨A.cmap_mem_ball_of_mem_bigDom hy.2, ?_⟩
  change A.csymm j (A.transition i j y) ∈ A.bigDom i
  rw [A.csymm_transition hy]
  exact ⟨y, hy.1, rfl⟩

/-- `A.transition j i` is inverse to `A.transition i j` on `A.overlap i j`. -/
theorem transition_transition {i j : Fin A.m} {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ A.overlap i j) : A.transition j i (A.transition i j y) = y := by
  rw [transition_apply, A.csymm_transition hy, A.cmap_csymm (ball_subset_closedBall hy.1)]

/-- `A.transition i j` maps `A.overlap i j` onto `A.overlap j i`. -/
theorem transition_image_overlap (i j : Fin A.m) :
    A.transition i j '' A.overlap i j = A.overlap j i := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact A.transition_mem_overlap hy
  · intro hz
    exact ⟨A.transition j i z, A.transition_mem_overlap hz, A.transition_transition hz⟩

/-- `A.transition i j` is injective on `A.overlap i j`. -/
theorem injOn_transition (i j : Fin A.m) : Set.InjOn (A.transition i j) (A.overlap i j) := by
  intro y hy z hz hEq
  rw [← A.transition_transition hy, ← A.transition_transition hz, hEq]

/-- Smoothness of `A.transition i j` at every point of `A.overlap i j`. -/
theorem contDiffAt_transition [IsManifold I ∞ M] {i j : Fin A.m}
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ A.overlap i j) :
    ContDiffAt ℝ ∞ (A.transition i j) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞ (A.csymm i) y :=
    contMDiffAt_centeredChartSymm I isOpen_ball (fun _ hz ↦ A.target_subset_ball i hz) hy.1
  have h2 : ContMDiffAt I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) ∞ (A.cmap j)
      (A.csymm i y) :=
    contMDiffAt_centeredChart I (A.bigDom_subset_source j hy.2)
  exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)

/-- The self-transition `A.transition i i` agrees with `id` near every point of
`ball 0 (2 * A.radius i)`. -/
theorem transition_self_eventuallyEq {i : Fin A.m} {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ ball 0 (2 * A.radius i)) : A.transition i i =ᶠ[𝓝 y] id := by
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact A.cmap_csymm (ball_subset_closedBall hz)

/-- The Fréchet derivative of `A.transition i i` on `ball 0 (2 * A.radius i)` is the identity. -/
theorem fderiv_transition_self {i : Fin A.m} {y : CoordinateSpace (Module.finrank ℝ E)}
    (hy : y ∈ ball 0 (2 * A.radius i)) :
    fderiv ℝ (A.transition i i) y = ContinuousLinearMap.id ℝ _ := by
  rw [(A.transition_self_eventuallyEq hy).fderiv_eq, fderiv_id]

/-- Cocycle chain rule for Fréchet derivatives of chart transitions on triple overlaps. -/
theorem fderiv_transition_comp [IsManifold I ∞ M] {k i j : Fin A.m}
    {y : CoordinateSpace (Module.finrank ℝ E)}
    (hyi : y ∈ A.overlap k i) (hyj : y ∈ A.overlap k j) :
    fderiv ℝ (A.transition k j) y =
      (fderiv ℝ (A.transition i j) (A.transition k i y)).comp
        (fderiv ℝ (A.transition k i) y) := by
  have hev : A.transition k j =ᶠ[𝓝 y] (A.transition i j ∘ A.transition k i) := by
    filter_upwards [(A.isOpen_overlap k i).mem_nhds hyi] with z hz
    change A.cmap j (A.csymm k z) = A.cmap j (A.csymm i (A.transition k i z))
    rw [A.csymm_transition hz]
  rw [hev.fderiv_eq]
  have hd1 : DifferentiableAt ℝ (A.transition k i) y :=
    (A.contDiffAt_transition hyi).differentiableAt (by simp)
  have hti : A.transition k i y ∈ A.overlap i j := by
    refine ⟨(A.transition_mem_overlap hyi).1, ?_⟩
    change A.csymm i (A.transition k i y) ∈ A.bigDom j
    rw [A.csymm_transition hyi]; exact hyj.2
  have hd2 : DifferentiableAt ℝ (A.transition i j) (A.transition k i y) :=
    (A.contDiffAt_transition hti).differentiableAt (by simp)
  exact fderiv_comp y hd2 hd1

/-- Every chart transition has nonvanishing Jacobian determinant on its overlap domain. -/
theorem fderiv_transition_det_ne_zero [IsManifold I ∞ M] {i j : Fin A.m}
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ A.overlap i j) :
    (fderiv ℝ (A.transition i j) y).det ≠ 0 := by
  have hcomp := A.fderiv_transition_comp hy ⟨hy.1, ⟨y, hy.1, rfl⟩⟩
  rw [A.fderiv_transition_self hy.1] at hcomp
  intro h0
  have h1 : (ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E))).det = 1 :=
    LinearMap.det_id
  have h2 : ((fderiv ℝ (A.transition j i) (A.transition i j y)).comp
      (fderiv ℝ (A.transition i j) y)).det = 0 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    change (fderiv ℝ (A.transition j i) (A.transition i j y)).det *
      (fderiv ℝ (A.transition i j) y).det = 0
    rw [h0, mul_zero]
  rw [← hcomp, h1] at h2
  exact one_ne_zero h2

end CenteredBallAtlas

/-- Existence of a finite centered Euclidean ball atlas refining any open neighborhood assignment
`U` on a compact boundaryless manifold. -/
theorem exists_centeredBallAtlas [CompactSpace M] [BoundarylessManifold I M]
    (U : M → Set M) (hU_open : ∀ x, IsOpen (U x)) (hU_mem : ∀ x, x ∈ U x) :
    Nonempty (CenteredBallAtlas I U) := by
  have hball : ∀ x : M, ∃ r : ℝ, 0 < r ∧
      (∀ y ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (2 * r),
        (modelCoordEquiv E).symm y + extChartAt I x x ∈ (extChartAt I x).target) ∧
      centeredChartSymm I x '' closedBall 0 (2 * r) ⊆ U x :=
    fun x ↦ exists_centeredChart_ball_subset I (hU_open x) (hU_mem x)
  choose rad hrad_pos hrad_tgt hrad_sub using hball
  have hcov : (Set.univ : Set M) ⊆ ⋃ x : M, centeredChartSymm I x '' ball 0 (rad x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, 0, Metric.mem_ball_self (hrad_pos x), centeredChartSymm_zero I x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M ↦ centeredChartSymm I x '' ball 0 (rad x))
    (fun x ↦ isOpen_centeredChartSymm_image I isOpen_ball fun y hy ↦ by
      have hr := hrad_pos x
      exact hrad_tgt x y
        (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)))
    hcov
  let e : {x // x ∈ t} ≃ Fin t.card := t.equivFin
  refine ⟨{
    m := t.card
    center := fun i ↦ (e.symm i).1
    radius := fun i ↦ rad (e.symm i).1
    radius_pos := fun i ↦ hrad_pos (e.symm i).1
    target_subset := fun i ↦ hrad_tgt (e.symm i).1
    closedBigDom_subset_U := fun i ↦ hrad_sub (e.symm i).1
    cover := by
      ext x
      simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
      have hmem := ht (Set.mem_univ x)
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨y, hy, hxy⟩
      exact ⟨e ⟨y, hy⟩, by simpa using hxy⟩
  }⟩

/-- Existence of a smooth square-partition of unity `∑ i, (γ i x) ^ 2 = 1` subordinate to any
finite open cover of a compact Hausdorff smooth manifold. -/
theorem exists_smooth_sq_partitionOfUnity [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
    {ι : Type*} [Fintype ι] (W : ι → Set M) (hW_open : ∀ i, IsOpen (W i))
    (hW_cover : (⋃ i : ι, W i) = Set.univ) :
    ∃ γ : ι → C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ i x, 0 ≤ γ i x) ∧
      (∀ x, ∑ i : ι, (γ i x) ^ 2 = 1) ∧
      (∀ i, tsupport (γ i) ⊆ W i) := by
  obtain ⟨χ, hχ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := ι) I
    isClosed_univ W hW_open (by rw [hW_cover])
  let Sfn : M → ℝ := fun x ↦ ∑ i : ι, (χ i x) ^ 2
  have hSfn_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ Sfn :=
    ContMDiff.sum fun i _ ↦ ((χ i).contMDiff).pow 2
  have hSfn_pos : ∀ x : M, 0 < Sfn x := by
    intro x
    have hsum1 : ∑ i : ι, χ i x = 1 := by
      have h1 := χ.sum_eq_one (Set.mem_univ x)
      rwa [finsum_eq_sum_of_fintype] at h1
    have hnn : ∀ i, 0 ≤ (χ i x) ^ 2 := fun i ↦ sq_nonneg _
    have hge : 0 ≤ Sfn x := Finset.sum_nonneg fun i _ ↦ hnn i
    refine lt_of_le_of_ne hge (Ne.symm fun h0 ↦ ?_)
    have hall : ∀ i ∈ (Finset.univ : Finset ι), (χ i x) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp h0
    have hall0 : ∀ i : ι, χ i x = 0 := fun i ↦
      sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    have h01 : (0 : ℝ) = 1 := by
      rw [← hsum1]; exact (Finset.sum_eq_zero fun i _ ↦ hall0 i).symm
    exact zero_ne_one h01
  have hγ_smooth : ∀ i : ι, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ χ i x / Real.sqrt (Sfn x)) := by
    intro i x
    have hsqrt : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z ↦ Real.sqrt (Sfn z)) x :=
      (Real.contDiffAt_sqrt (ne_of_gt (hSfn_pos x))).contMDiffAt.comp x (hSfn_smooth x)
    exact ((χ i).contMDiff x).div₀ hsqrt (ne_of_gt (Real.sqrt_pos.mpr (hSfn_pos x)))
  let γ : ι → C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := fun i ↦ ⟨fun x ↦ χ i x / Real.sqrt (Sfn x), hγ_smooth i⟩
  refine ⟨γ, fun i x ↦ div_nonneg (χ.nonneg i x) (Real.sqrt_nonneg _), fun x ↦ ?_, fun i ↦ ?_⟩
  · have hpos := hSfn_pos x
    have hEq : ∀ i : ι, (γ i x) ^ 2 = (χ i x) ^ 2 / Sfn x := fun i ↦ by
      change (χ i x / Real.sqrt (Sfn x)) ^ 2 = _
      rw [div_pow, Real.sq_sqrt (le_of_lt hpos)]
    simp_rw [hEq, ← Finset.sum_div]
    exact div_self (ne_of_gt hpos)
  · have hsupp : Function.support (γ i) = Function.support (χ i) := by
      ext x
      simp only [Function.mem_support, ne_eq]
      change χ i x / Real.sqrt (Sfn x) ≠ 0 ↔ χ i x ≠ 0
      exact div_ne_zero_iff.trans (and_iff_left (ne_of_gt (Real.sqrt_pos.mpr (hSfn_pos x))))
    change closure (Function.support (γ i)) ⊆ W i
    rw [hsupp]
    exact hχ_sub i

/-- Smooth Urysohn cutoff on a compact Hausdorff smooth manifold: given a closed subset `K` of an
open set `W`, there exists `η ∈ C^∞(M, [0, 1])` equal to `1` near `K` with `tsupport η ⊆ W`. -/
theorem exists_smooth_cutoff_of_tsupport_subset [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
    {W K : Set M} (hW_open : IsOpen W) (hK_closed : IsClosed K) (hKW : K ⊆ W) :
    ∃ η : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ K, η x = 1) ∧
      tsupport η ⊆ W := by
  obtain ⟨η, h0, h1, hIcc⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hW_open.isClosed_compl hK_closed (Set.disjoint_compl_left_iff_subset.mpr hKW)
  refine ⟨⟨η, η.contMDiff⟩, hIcc, h1, ?_⟩
  obtain ⟨O, hO_open, hO_sub, hO_zero⟩ := eventually_nhdsSet_iff_exists.mp h0
  have hsupp : Function.support (η : M → ℝ) ⊆ Oᶜ := fun x hx hmem ↦ hx (hO_zero x hmem)
  exact (closure_minimal hsupp hO_open.isClosed_compl).trans (Set.compl_subset_comm.mp hO_sub)

end CenteredBallAtlasSection

/-! ### 3. Fixed-Point-Adapted Ball Atlas -/

section FixedPtAtlasSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- A finite centered-ball smooth atlas on `M` refining an open cover `U`, isolating every
nondegenerate fixed point of `f` into its own chart with an inner diffeomorphic displacement ball,
equipped with a square-partition of unity `∑ γ_i² = 1` and nested smooth cutoffs `η_i, ζ_i`. -/
structure FixedPtAtlas (f : M → M) (U : M → Set M) extends CenteredBallAtlas I U where
  /-- Dedicated chart index for each fixed point of `f`. -/
  fixChart : {x : M // f x = x} → Fin m
  /-- Each fixed point has a distinct dedicated chart. -/
  fixChart_injective : Function.Injective fixChart
  /-- The dedicated chart of a fixed point `p` is centered at `p`. -/
  center_fixChart : ∀ p, center (fixChart p) = p.1
  /-- Outer isolation radius around each fixed point. -/
  fixOuterRadius : {x : M // f x = x} → ℝ
  /-- Positivity of outer isolation radii. -/
  fixOuterRadius_pos : ∀ p, 0 < fixOuterRadius p
  /-- Outer isolation ball lies strictly inside the inner ball of `fixChart p`. -/
  fixOuterRadius_le : ∀ p, fixOuterRadius p < radius (fixChart p)
  /-- Every non-dedicated chart's double ball is disjoint from the fixed-point outer ball. -/
  disjoint_bigDom_fixBall : ∀ p (j : Fin m), j ≠ fixChart p →
    Disjoint (centeredChartSymm I (center j) '' ball 0 (2 * radius j))
      (centeredChartSymm I p.1 '' ball 0 (fixOuterRadius p))
  /-- Inner fixed-point radius for local diffeomorphism analysis. -/
  fixInnerRadius : {x : M // f x = x} → ℝ
  /-- Positivity of inner fixed-point radii. -/
  fixInnerRadius_pos : ∀ p, 0 < fixInnerRadius p
  /-- Inner fixed-point radius is at most half the outer isolation radius. -/
  two_mul_fixInnerRadius_le : ∀ p, 2 * fixInnerRadius p ≤ fixOuterRadius p
  /-- `f` maps the closed inner fixed-point ball into the open outer isolation ball. -/
  mapsTo_f_fixInner : ∀ p,
    Set.MapsTo f (centeredChartSymm I p.1 '' closedBall 0 (fixInnerRadius p))
      (centeredChartSymm I p.1 '' ball 0 (fixOuterRadius p))
  /-- Positive bi-Lipschitz lower slope for `y ↦ f_loc(y) - y` on the closed inner ball. -/
  fixSlope : {x : M // f x = x} → ℝ
  /-- Positivity of `fixSlope`. -/
  fixSlope_pos : ∀ p, 0 < fixSlope p
  /-- Bi-Lipschitz lower bound for `y ↦ f_loc(y) - y` on the closed inner fixed-point ball. -/
  fixDisp_lower : ∀ p, ∀ u ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
      (fixInnerRadius p), ∀ v ∈ closedBall 0 (fixInnerRadius p),
    fixSlope p * ‖u - v‖ ≤
      ‖(centeredChart I p.1 (f (centeredChartSymm I p.1 u)) - u) -
        (centeredChart I p.1 (f (centeredChartSymm I p.1 v)) - v)‖
  /-- Nonvanishing Jacobian determinant of `y ↦ f_loc(y) - y` on the closed inner ball. -/
  fixDisp_det_ne_zero : ∀ p, ∀ u ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E))
      (fixInnerRadius p),
    (fderiv ℝ (fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y)) - y) u).det ≠ 0
  /-- Smooth square-partition of unity: `∑ i, (γ i x)^2 = 1`. -/
  γ : Fin m → C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯
  /-- Nonnegativity of `γ`. -/
  γ_nonneg : ∀ i x, 0 ≤ γ i x
  /-- Sum of squares equals `1`. -/
  sum_γ_sq : ∀ x, ∑ i : Fin m, (γ i x) ^ 2 = 1
  /-- Support of `γ i` lies in the inner ball `dom i`. -/
  tsupport_γ_subset : ∀ i, tsupport (γ i) ⊆ centeredChartSymm I (center i) '' ball 0 (radius i)
  /-- First nested smooth cutoff: `η i = 1` near `tsupport (γ i)`, supported in `dom i`. -/
  η : Fin m → C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯
  /-- Range of `η i`. -/
  η_mem_Icc : ∀ i x, η i x ∈ Set.Icc (0 : ℝ) 1
  /-- `η i = 1` on a neighborhood of `tsupport (γ i)`. -/
  η_eq_one_nhds : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (γ i)), η i x = 1
  /-- Support of `η i` lies in `dom i`. -/
  tsupport_η_subset : ∀ i, tsupport (η i) ⊆ centeredChartSymm I (center i) '' ball 0 (radius i)
  /-- Second nested smooth cutoff: `ζ i = 1` near `tsupport (η i)`, supported in `dom i`. -/
  ζ : Fin m → C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯
  /-- Range of `ζ i`. -/
  ζ_mem_Icc : ∀ i x, ζ i x ∈ Set.Icc (0 : ℝ) 1
  /-- `ζ i = 1` on a neighborhood of `tsupport (η i)`. -/
  ζ_eq_one_nhds : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (η i)), ζ i x = 1
  /-- Support of `ζ i` lies in `dom i`. -/
  tsupport_ζ_subset : ∀ i, tsupport (ζ i) ⊆ centeredChartSymm I (center i) '' ball 0 (radius i)

namespace FixedPtAtlas

variable {I} {f : M → M} {U : M → Set M} (A : FixedPtAtlas I f U)

/-- Open outer isolation ball around a fixed point `p`. -/
def fixBall (p : {x : M // f x = x}) : Set M :=
  centeredChartSymm I p.1 '' ball 0 (A.fixOuterRadius p)

/-- Explicit image description of `A.fixBall p`. -/
theorem fixBall_eq (p : {x : M // f x = x}) :
    A.fixBall p = centeredChartSymm I p.1 '' ball 0 (A.fixOuterRadius p) := by rfl

/-- Open inner diffeomorphism ball around a fixed point `p`. -/
def fixInnerBall (p : {x : M // f x = x}) : Set M :=
  centeredChartSymm I p.1 '' ball 0 (A.fixInnerRadius p)

/-- Explicit image description of `A.fixInnerBall p`. -/
theorem fixInnerBall_eq (p : {x : M // f x = x}) :
    A.fixInnerBall p = centeredChartSymm I p.1 '' ball 0 (A.fixInnerRadius p) := by rfl

/-- The outer isolation ball around `p` lies in the dedicated chart domain `A.dom (A.fixChart p)`.
-/
theorem fixBall_subset_dom (p : {x : M // f x = x}) :
    A.fixBall p ⊆ A.dom (A.fixChart p) := by
  rw [fixBall_eq, A.dom_eq, A.center_fixChart p]
  exact Set.image_mono (ball_subset_ball (le_of_lt (A.fixOuterRadius_le p)))

/-- The inner diffeomorphism ball lies inside the outer isolation ball. -/
theorem fixInnerBall_subset_fixBall (p : {x : M // f x = x}) :
    A.fixInnerBall p ⊆ A.fixBall p := by
  refine Set.image_mono (ball_subset_ball ?_)
  have hr : 0 < A.fixInnerRadius p := A.fixInnerRadius_pos p
  linarith [A.two_mul_fixInnerRadius_le p]

/-- The outer isolation ball `A.fixBall p` is open. -/
theorem isOpen_fixBall (p : {x : M // f x = x}) : IsOpen (A.fixBall p) := by
  refine isOpen_centeredChartSymm_image I isOpen_ball (fun y hy ↦ ?_)
  have h1 : y ∈ ball 0 (A.radius (A.fixChart p)) :=
    ball_subset_ball (le_of_lt (A.fixOuterRadius_le p)) hy
  simpa only [A.center_fixChart p] using A.target_subset_domBall (A.fixChart p) h1

/-- The inner diffeomorphism ball `A.fixInnerBall p` is open. -/
theorem isOpen_fixInnerBall (p : {x : M // f x = x}) : IsOpen (A.fixInnerBall p) := by
  refine isOpen_centeredChartSymm_image I isOpen_ball (fun y hy ↦ ?_)
  have hr : 0 < A.fixInnerRadius p := A.fixInnerRadius_pos p
  have h1 : y ∈ ball 0 (A.radius (A.fixChart p)) :=
    ball_subset_ball (by linarith [A.two_mul_fixInnerRadius_le p, A.fixOuterRadius_le p]) hy
  simpa only [A.center_fixChart p] using A.target_subset_domBall (A.fixChart p) h1

/-- Every fixed point belongs to its own inner diffeomorphism ball. -/
theorem mem_fixInnerBall_self (p : {x : M // f x = x}) : p.1 ∈ A.fixInnerBall p :=
  ⟨0, Metric.mem_ball_self (A.fixInnerRadius_pos p), centeredChartSymm_zero I p.1⟩

/-- Pointwise absorption `η_i * γ_i = γ_i`. -/
theorem η_mul_γ (i : Fin A.m) (x : M) : A.η i x * A.γ i x = A.γ i x := by
  by_cases hx : x ∈ tsupport (A.γ i)
  · rw [(A.η_eq_one_nhds i).self_of_nhdsSet x hx, one_mul]
  · have h0 : A.γ i x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [h0, mul_zero]

/-- Pointwise absorption `ζ_i * η_i = η_i`. -/
theorem ζ_mul_η (i : Fin A.m) (x : M) : A.ζ i x * A.η i x = A.η i x := by
  by_cases hx : x ∈ tsupport (A.η i)
  · rw [(A.ζ_eq_one_nhds i).self_of_nhdsSet x hx, one_mul]
  · have h0 : A.η i x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [h0, mul_zero]

/-- `A.γ i` vanishes outside `A.dom i`. -/
theorem γ_eq_zero_of_not_mem_dom {i : Fin A.m} {x : M} (hx : x ∉ A.dom i) :
    A.γ i x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (A.tsupport_γ_subset i h)

/-- `A.η i` vanishes outside `A.dom i`. -/
theorem η_eq_zero_of_not_mem_dom {i : Fin A.m} {x : M} (hx : x ∉ A.dom i) :
    A.η i x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (A.tsupport_η_subset i h)

/-- `A.ζ i` vanishes outside `A.dom i`. -/
theorem ζ_eq_zero_of_not_mem_dom {i : Fin A.m} {x : M} (hx : x ∉ A.dom i) :
    A.ζ i x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (A.tsupport_ζ_subset i h)

/-- On `A.fixBall p`, the dedicated partition weight `A.γ (A.fixChart p)` is identically `1`. -/
theorem γ_fixChart_eq_one {p : {x : M // f x = x}} {x : M} (hx : x ∈ A.fixBall p) :
    A.γ (A.fixChart p) x = 1 := by
  have hsq : (A.γ (A.fixChart p) x) ^ 2 = 1 := by
    rw [← A.sum_γ_sq x]
    symm
    refine Finset.sum_eq_single (A.fixChart p) (fun j _ hj ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)
    have hnot : x ∉ A.dom j := fun hdom ↦
      Set.disjoint_left.mp (A.disjoint_bigDom_fixBall p j hj) (A.dom_subset_bigDom j hdom) hx
    rw [A.γ_eq_zero_of_not_mem_dom hnot, zero_pow two_ne_zero]
  have hnn : 0 ≤ A.γ (A.fixChart p) x := A.γ_nonneg (A.fixChart p) x
  nlinarith

/-- On `A.fixBall p`, the first nested cutoff `A.η (A.fixChart p)` is identically `1`. -/
theorem η_fixChart_eq_one {p : {x : M // f x = x}} {x : M} (hx : x ∈ A.fixBall p) :
    A.η (A.fixChart p) x = 1 := by
  have hts : x ∈ tsupport (A.γ (A.fixChart p)) :=
    subset_tsupport _ (by simp [A.γ_fixChart_eq_one hx])
  exact (A.η_eq_one_nhds (A.fixChart p)).self_of_nhdsSet x hts

/-- On `A.fixBall p`, the second nested cutoff `A.ζ (A.fixChart p)` is identically `1`. -/
theorem ζ_fixChart_eq_one {p : {x : M // f x = x}} {x : M} (hx : x ∈ A.fixBall p) :
    A.ζ (A.fixChart p) x = 1 := by
  have hts : x ∈ tsupport (A.η (A.fixChart p)) :=
    subset_tsupport _ (by simp [A.η_fixChart_eq_one hx])
  exact (A.ζ_eq_one_nhds (A.fixChart p)).self_of_nhdsSet x hts

private theorem hasFDerivAt_fixChart_comp_f [BoundarylessManifold I M]
    (hf : ContMDiff I I ∞ f) (p : {x : M // f x = x}) :
    let eE := modelCoordEquiv E
    let Df : E →L[ℝ] E := mfderiv I I f p.1
    HasFDerivAt (fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y)))
      (eE.toContinuousLinearMap.comp (Df.comp eE.symm.toContinuousLinearMap)) 0 := by
  intro eE Df
  have hfmd : MDifferentiableAt I I f p.1 := hf.mdifferentiableAt (by simp)
  have hfd_ext : HasFDerivAt (writtenInExtChartAt I I p.1 f) Df (extChartAt I p.1 p.1) := by
    have h1 := hfmd.hasMFDerivAt.2
    have hrange : Set.range I ∈ 𝓝 (extChartAt I p.1 p.1) :=
      Filter.mem_of_superset
        (mem_interior_iff_mem_nhds.mp
          ((I.isInteriorPoint_iff).mp BoundarylessManifold.isInteriorPoint))
        (extChartAt_target_subset_range p.1)
    exact h1.hasFDerivAt hrange
  let c : E := extChartAt I p.1 p.1
  let aff : CoordinateSpace (Module.finrank ℝ E) → E := fun y ↦ eE.symm y + c
  have haff0 : aff 0 = c := by simp [aff]
  have haff : HasFDerivAt aff eE.symm.toContinuousLinearMap 0 :=
    (eE.symm.hasFDerivAt (x := (0 : CoordinateSpace (Module.finrank ℝ E)))).add_const c
  have hsub : HasFDerivAt (fun z : E ↦ eE z - eE c) eE.toContinuousLinearMap c :=
    (eE.hasFDerivAt (x := c)).sub_const (eE c)
  have hfd_ext' : HasFDerivAt (writtenInExtChartAt I I p.1 f) Df (aff 0) := by
    rw [haff0]; exact hfd_ext
  have hmid : HasFDerivAt (writtenInExtChartAt I I p.1 f ∘ aff)
      (Df.comp eE.symm.toContinuousLinearMap) 0 :=
    hfd_ext'.comp (0 : CoordinateSpace (Module.finrank ℝ E)) haff
  have hw0 : (writtenInExtChartAt I I p.1 f ∘ aff) 0 = c := by
    simp [Function.comp_apply, haff0, writtenInExtChartAt, p.2, c]
  have hsub' : HasFDerivAt (fun z : E ↦ eE z - eE c) eE.toContinuousLinearMap
      ((writtenInExtChartAt I I p.1 f ∘ aff) 0) := by
    rw [hw0]; exact hsub
  have hcomp : HasFDerivAt ((fun z : E ↦ eE z - eE c) ∘ (writtenInExtChartAt I I p.1 f ∘ aff))
      (eE.toContinuousLinearMap.comp (Df.comp eE.symm.toContinuousLinearMap)) 0 :=
    hsub'.comp (0 : CoordinateSpace (Module.finrank ℝ E)) hmid
  have hEq : (fun z : E ↦ eE z - eE c) ∘ (writtenInExtChartAt I I p.1 f ∘ aff) =
      fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y)) := by
    funext y
    simp only [Function.comp_apply, centeredChart, centeredChartSymm, writtenInExtChartAt, p.2,
      aff, c, map_sub]
    rfl
  rw [hEq] at hcomp
  exact hcomp

/-- At a fixed point `p`, the determinant of `I - df_loc(0)` in the dedicated centered chart
equals `localLefschetzDet I f p`. -/
theorem localLefschetzDet_eq_fixChart_det [BoundarylessManifold I M]
    (hf : ContMDiff I I ∞ f) (p : {x : M // f x = x}) :
    localLefschetzDet I f p =
      (ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E)) -
        fderiv ℝ (fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y))) 0).det := by
  let eE := modelCoordEquiv E
  let Df : E →L[ℝ] E := mfderiv I I f p.1
  have hcomp : HasFDerivAt (fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y)))
      (eE.toContinuousLinearMap.comp (Df.comp eE.symm.toContinuousLinearMap)) 0 :=
    hasFDerivAt_fixChart_comp_f hf p
  rw [hcomp.fderiv, localLefschetzDet_def]
  let eTp : TangentSpace I p.1 ≃ₗ[ℝ] CoordinateSpace (Module.finrank ℝ E) := eE.toLinearEquiv
  have hconj :
      (ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E)) -
        eE.toContinuousLinearMap.comp (Df.comp eE.symm.toContinuousLinearMap)).toLinearMap =
        eTp.toLinearMap ∘ₗ
          ((LinearMap.id - fixedPointDerivative I f p) ∘ₗ eTp.symm.toLinearMap) := by
    refine LinearMap.ext fun y ↦ ?_
    change y - eE (Df (eE.symm y)) =
      eTp (eTp.symm y - fixedPointDerivative I f p (eTp.symm y))
    rw [map_sub, LinearEquiv.apply_symm_apply, fixedPointDerivative_apply]
    rfl
  rw [ContinuousLinearMap.det, hconj, LinearMap.det_conj]

/-- Uniform positive separation outside the union of fixed-point inner balls: for every pair of
charts `i, j`, every `x ∉ ⋃ p, fixInnerBall p` with `x ∈ closedBigDom j`, `f x ∈ closedBigDom i`,
and every `z ∈ closedBigDom i ∩ closedBigDom j`, the sum of chart distances from `f x` to `z`
and from `z` to `x` is bounded below by a uniform positive constant `δ > 0`. -/
theorem exists_offFixedPt_sep [CompactSpace M] [T2Space M] (hf : Continuous f) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (i j : Fin A.m) (x z : M),
        x ∉ ⋃ p : {x : M // f x = x}, A.fixInnerBall p →
        x ∈ A.closedBigDom j → f x ∈ A.closedBigDom i →
        z ∈ A.closedBigDom i ∩ A.closedBigDom j →
        δ ≤ ‖A.cmap i (f x) - A.cmap i z‖ + ‖A.cmap j z - A.cmap j x‖ := by
  let Kout : Set M := (⋃ p : {x : M // f x = x}, A.fixInnerBall p)ᶜ
  have hKout_closed : IsClosed Kout :=
    (isOpen_iUnion fun p ↦ A.isOpen_fixInnerBall p).isClosed_compl
  have hpair : ∀ (i j : Fin A.m), ∃ δ : ℝ, 0 < δ ∧
      ∀ x z : M, x ∈ Kout → x ∈ A.closedBigDom j → f x ∈ A.closedBigDom i →
        z ∈ A.closedBigDom i ∩ A.closedBigDom j →
        δ ≤ ‖A.cmap i (f x) - A.cmap i z‖ + ‖A.cmap j z - A.cmap j x‖ := by
    intro i j
    let S1 : Set (M × M) := Prod.fst ⁻¹' (Kout ∩ A.closedBigDom j ∩ f ⁻¹' A.closedBigDom i)
    let S2 : Set (M × M) := Prod.snd ⁻¹' (A.closedBigDom i ∩ A.closedBigDom j)
    let S : Set (M × M) := S1 ∩ S2
    have hS1_closed : IsClosed S1 :=
      ((hKout_closed.inter (A.isClosed_closedBigDom j)).inter
        ((A.isClosed_closedBigDom i).preimage hf)).preimage continuous_fst
    have hS2_closed : IsClosed S2 :=
      ((A.isClosed_closedBigDom i).inter (A.isClosed_closedBigDom j)).preimage continuous_snd
    have hS_comp : IsCompact S := (hS1_closed.inter hS2_closed).isCompact
    have hmemS : ∀ {x z : M}, x ∈ Kout → x ∈ A.closedBigDom j → f x ∈ A.closedBigDom i →
        z ∈ A.closedBigDom i ∩ A.closedBigDom j → (x, z) ∈ S :=
      fun h1 h2 h3 h4 ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    by_cases hne : S.Nonempty
    · let distFun : M × M → ℝ :=
        fun q ↦ ‖A.cmap i (f q.1) - A.cmap i q.2‖ + ‖A.cmap j q.2 - A.cmap j q.1‖
      have hcont : ContinuousOn distFun S := by
        have hc1 : ContinuousOn (fun q : M × M ↦ A.cmap i (f q.1)) S :=
          (continuousOn_centeredChart I (A.center i)).comp (hf.comp continuous_fst).continuousOn
            (fun q hq ↦ A.closedBigDom_subset_source i hq.1.2)
        have hc2 : ContinuousOn (fun q : M × M ↦ A.cmap i q.2) S :=
          (continuousOn_centeredChart I (A.center i)).comp continuous_snd.continuousOn
            (fun q hq ↦ A.closedBigDom_subset_source i hq.2.1)
        have hc3 : ContinuousOn (fun q : M × M ↦ A.cmap j q.2) S :=
          (continuousOn_centeredChart I (A.center j)).comp continuous_snd.continuousOn
            (fun q hq ↦ A.closedBigDom_subset_source j hq.2.2)
        have hc4 : ContinuousOn (fun q : M × M ↦ A.cmap j q.1) S :=
          (continuousOn_centeredChart I (A.center j)).comp continuous_fst.continuousOn
            (fun q hq ↦ A.closedBigDom_subset_source j hq.1.1.2)
        exact ((hc1.sub hc2).norm).add ((hc3.sub hc4).norm)
      obtain ⟨q₀, hq₀, hmin⟩ := hS_comp.exists_isMinOn hne hcont
      have hpos : 0 < distFun q₀ := by
        rcases hq₀ with ⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4, hq5⟩
        have hnn : 0 ≤ distFun q₀ := add_nonneg (norm_nonneg _) (norm_nonneg _)
        refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
        have ha : ‖A.cmap i (f q₀.1) - A.cmap i q₀.2‖ = 0 := by
          have hb : 0 ≤ ‖A.cmap j q₀.2 - A.cmap j q₀.1‖ := norm_nonneg _
          have ha' : 0 ≤ ‖A.cmap i (f q₀.1) - A.cmap i q₀.2‖ := norm_nonneg _
          linarith
        have hb : ‖A.cmap j q₀.2 - A.cmap j q₀.1‖ = 0 := by linarith
        have heq1 : A.cmap i (f q₀.1) = A.cmap i q₀.2 := sub_eq_zero.mp (norm_eq_zero.mp ha)
        have heq2 : A.cmap j q₀.2 = A.cmap j q₀.1 := sub_eq_zero.mp (norm_eq_zero.mp hb)
        have hfxz : f q₀.1 = q₀.2 := centeredChart_injOn I (A.center i)
          (A.closedBigDom_subset_source i hq3)
          (A.closedBigDom_subset_source i hq4) heq1
        have hzx : q₀.2 = q₀.1 := centeredChart_injOn I (A.center j)
          (A.closedBigDom_subset_source j hq5)
          (A.closedBigDom_subset_source j hq2) heq2
        have hfix : f q₀.1 = q₀.1 := hfxz.trans hzx
        have hmem : q₀.1 ∈ ⋃ p : {x : M // f x = x}, A.fixInnerBall p :=
          Set.mem_iUnion.mpr ⟨⟨q₀.1, hfix⟩, A.mem_fixInnerBall_self ⟨q₀.1, hfix⟩⟩
        exact hq1 hmem
      refine ⟨distFun q₀, hpos, fun x z h1 h2 h3 h4 ↦ ?_⟩
      exact isMinOn_iff.mp hmin (x, z) (hmemS h1 h2 h3 h4)
    · refine ⟨1, zero_lt_one, fun x z h1 h2 h3 h4 ↦ ?_⟩
      exact absurd ⟨(x, z), hmemS h1 h2 h3 h4⟩ hne
  choose δ hδ_pos hδ_le using hpair
  by_cases hm : 0 < A.m
  · let Sfin : Finset (Fin A.m × Fin A.m) := Finset.univ
    have hne : Sfin.Nonempty := ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
    let δ0 := Sfin.inf' hne (fun p ↦ δ p.1 p.2)
    refine ⟨δ0, (Finset.lt_inf'_iff hne).mpr (fun p _ ↦ hδ_pos p.1 p.2), ?_⟩
    intro i j x z h1 h2 h3 h4
    exact (Finset.inf'_le (fun p : Fin A.m × Fin A.m ↦ δ p.1 p.2)
      (Finset.mem_univ (i, j))).trans (hδ_le i j x z h1 h2 h3 h4)
  · refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
    exact absurd i.isLt (by omega)

end FixedPtAtlas

/-- Existence of a fixed-point-adapted ball atlas refining any open neighborhood assignment `U`. -/
theorem exists_fixedPtAtlas [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M] (f : M → M) (hf : ContMDiff I I ∞ f)
    (hnd : ∀ p : {x // f x = x}, IsNondegenerateFixedPt I f p.1)
    (U : M → Set M) (hU_open : ∀ x, IsOpen (U x)) (hU_mem : ∀ x, x ∈ U x) :
    Nonempty (FixedPtAtlas I f U) := by
  classical
  let Fix := {x : M // f x = x}
  let _ : Finite Fix :=
    (finite_fixedPoints_of_isNondegenerateFixedPt (I := I) hf.continuous
      fun x hx ↦ hnd ⟨x, hx⟩).to_subtype
  let _ : Fintype Fix := Fintype.ofFinite Fix
  -- Step 1: Pairwise disjoint open neighborhoods `W p ⊆ U p.1` around each fixed point.
  have hsep : ∀ p q : Fix, p ≠ q → ∃ u v : Set M,
      IsOpen u ∧ IsOpen v ∧ p.1 ∈ u ∧ q.1 ∈ v ∧ Disjoint u v :=
    fun p q hpq ↦ t2_separation (Subtype.coe_ne_coe.mpr hpq)
  let W : Fix → Set M := fun p ↦
    U p.1 ∩ (⋂ q : Fix, ⋂ (hq : p ≠ q), (hsep p q hq).choose) ∩
      (⋂ q : Fix, ⋂ (hq : q ≠ p), (hsep q p hq).choose_spec.choose)
  have hW_open : ∀ p, IsOpen (W p) := by
    intro p
    refine ((hU_open p.1).inter (isOpen_iInter_of_finite fun q ↦
      isOpen_iInter_of_finite fun hq ↦ (hsep p q hq).choose_spec.choose_spec.1)).inter
      (isOpen_iInter_of_finite fun q ↦
        isOpen_iInter_of_finite fun hq ↦ (hsep q p hq).choose_spec.choose_spec.2.1)
  have hW_mem : ∀ p, p.1 ∈ W p := by
    intro p
    refine ⟨⟨hU_mem p.1, ?_⟩, ?_⟩
    · simp only [Set.mem_iInter]
      exact fun q hq ↦ (hsep p q hq).choose_spec.choose_spec.2.2.1
    · simp only [Set.mem_iInter]
      exact fun q hq ↦ (hsep q p hq).choose_spec.choose_spec.2.2.2.1
  have hW_disj : ∀ p q : Fix, p ≠ q → Disjoint (W p) (W q) := by
    intro p q hpq
    have h1 : W p ⊆ (hsep p q hpq).choose := by
      intro x hx
      have hmem := Set.mem_iInter.mp hx.1.2 q
      exact Set.mem_iInter.mp hmem hpq
    have h2 : W q ⊆ (hsep p q hpq).choose_spec.choose := by
      intro x hx
      have hmem := Set.mem_iInter.mp hx.2 p
      exact Set.mem_iInter.mp hmem hpq
    exact ((hsep p q hpq).choose_spec.choose_spec.2.2.2.2).mono h1 h2
  -- Step 2: Ball charts around each fixed point inside `W p`.
  have hfixBall : ∀ p : Fix, ∃ r : ℝ, 0 < r ∧
      (∀ y ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (2 * r),
        (modelCoordEquiv E).symm y + extChartAt I p.1 p.1 ∈ (extChartAt I p.1).target) ∧
      centeredChartSymm I p.1 '' closedBall 0 (2 * r) ⊆ W p :=
    fun p ↦ exists_centeredChart_ball_subset I (hW_open p) (hW_mem p)
  choose rFix hrFix_pos hrFix_target hrFix_sub using hfixBall
  let rOut : Fix → ℝ := fun p ↦ rFix p / 2
  have hrOut_pos : ∀ p, 0 < rOut p := fun p ↦ half_pos (hrFix_pos p)
  have hrOut_lt : ∀ p, rOut p < rFix p := fun p ↦ half_lt_self (hrFix_pos p)
  -- Step 3: Closed set `Fout` covered by the fixed-point charts' open inner balls `dom p`.
  let Fout : Set M := ⋃ p : Fix, centeredChartSymm I p.1 '' closedBall 0 (rOut p)
  have hFout_closed : IsClosed Fout := by
    refine isClosed_iUnion_of_finite fun p ↦ (isCompact_centeredChartSymm_image I
      (isCompact_closedBall _ _) (fun y hy ↦ hrFix_target p y ?_)).isClosed
    have hr := hrFix_pos p
    exact closedBall_subset_closedBall (by dsimp [rOut]; linarith) hy
  let Ufix : Set M := ⋃ p : Fix, centeredChartSymm I p.1 '' ball 0 (rFix p)
  have hUfix_open : IsOpen Ufix := by
    refine isOpen_iUnion fun p ↦ isOpen_centeredChartSymm_image I isOpen_ball (fun y hy ↦ ?_)
    have hr := hrFix_pos p
    exact hrFix_target p y (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))
  have hFout_sub_Ufix : Fout ⊆ Ufix := by
    rintro x hx
    rcases Set.mem_iUnion.mp hx with ⟨p, y, hy, rfl⟩
    exact Set.mem_iUnion.mpr ⟨p, y, closedBall_subset_ball (hrOut_lt p) hy, rfl⟩
  -- Step 4: Cover the compact complement `Krest = Ufixᶜ` by charts disjoint from `Fout`.
  let Krest : Set M := Ufixᶜ
  have hKrest_comp : IsCompact Krest := hUfix_open.isClosed_compl.isCompact
  have hrestBall : ∀ x : Krest, ∃ r : ℝ, 0 < r ∧
      (∀ y ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (2 * r),
        (modelCoordEquiv E).symm y + extChartAt I x.1 x.1 ∈ (extChartAt I x.1).target) ∧
      centeredChartSymm I x.1 '' closedBall 0 (2 * r) ⊆ U x.1 ∩ Foutᶜ := by
    intro x
    have hxF : x.1 ∉ Fout := fun h ↦ x.2 (hFout_sub_Ufix h)
    exact exists_centeredChart_ball_subset I ((hU_open x.1).inter hFout_closed.isOpen_compl)
      ⟨hU_mem x.1, hxF⟩
  choose rRest hrRest_pos hrRest_target hrRest_sub using hrestBall
  have hKrest_cov : Krest ⊆ ⋃ x : Krest, centeredChartSymm I x.1 '' ball 0 (rRest x) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, 0, Metric.mem_ball_self (hrRest_pos ⟨x, hx⟩),
      centeredChartSymm_zero I x⟩
  obtain ⟨tRest, htRest⟩ := hKrest_comp.elim_finite_subcover
    (fun x : Krest ↦ centeredChartSymm I x.1 '' ball 0 (rRest x))
    (fun x ↦ isOpen_centeredChartSymm_image I isOpen_ball (fun y hy ↦ by
      have hr := hrRest_pos x
      exact hrRest_target x y
        (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))))
    hKrest_cov
  -- Step 5: Index all charts by `Fin m` with `m = Fintype.card Fix + tRest.card`.
  let eFix : Fix ≃ Fin (Fintype.card Fix) := Fintype.equivFin Fix
  let eRest : {x // x ∈ tRest} ≃ Fin tRest.card := tRest.equivFin
  let m : ℕ := Fintype.card Fix + tRest.card
  let splitIdx : Fin m ≃ Fix ⊕ {x // x ∈ tRest} :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr eFix.symm eRest.symm)
  let center : Fin m → M := fun i ↦ match splitIdx i with
    | Sum.inl p => p.1
    | Sum.inr x => x.1.1
  let radius : Fin m → ℝ := fun i ↦ match splitIdx i with
    | Sum.inl p => rFix p
    | Sum.inr x => rRest x.1
  let fixChart : Fix → Fin m := fun p ↦ splitIdx.symm (Sum.inl p)
  have hcenter_fix : ∀ p, center (fixChart p) = p.1 := fun p ↦ by
    simp [center, fixChart]
  have hradius_fix : ∀ p, radius (fixChart p) = rFix p := fun p ↦ by
    simp [radius, fixChart]
  have hradius_pos : ∀ i, 0 < radius i := fun i ↦ by
    dsimp only [radius]; cases splitIdx i with
    | inl p => exact hrFix_pos p
    | inr x => exact hrRest_pos x.1
  have htarget : ∀ i, ∀ y ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) (2 * radius i),
      (modelCoordEquiv E).symm y + extChartAt I (center i) (center i) ∈
        (extChartAt I (center i)).target := by
    intro i y hy
    dsimp only [center, radius] at hy ⊢
    cases h : splitIdx i with
    | inl p => rw [h] at hy; exact hrFix_target p y hy
    | inr x => rw [h] at hy; exact hrRest_target x.1 y hy
  have hclosedSubU : ∀ i,
      centeredChartSymm I (center i) '' closedBall 0 (2 * radius i) ⊆ U (center i) := by
    intro i
    dsimp only [center, radius]
    cases splitIdx i with
    | inl p => exact (hrFix_sub p).trans (fun _ hx ↦ hx.1.1)
    | inr x => exact (hrRest_sub x.1).trans Set.inter_subset_left
  have hcover : (⋃ i : Fin m, centeredChartSymm I (center i) '' ball 0 (radius i)) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    by_cases hx : x ∈ Ufix
    · rcases Set.mem_iUnion.mp hx with ⟨p, hp⟩
      refine ⟨fixChart p, ?_⟩
      simpa only [hcenter_fix p, hradius_fix p] using hp
    · have hxK : x ∈ Krest := hx
      have hmem := htRest hxK
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨y, hy, hxy⟩
      refine ⟨splitIdx.symm (Sum.inr ⟨y, hy⟩), ?_⟩
      simpa [center, radius] using hxy
  have hdisj : ∀ p (j : Fin m), j ≠ fixChart p →
      Disjoint (centeredChartSymm I (center j) '' ball 0 (2 * radius j))
        (centeredChartSymm I p.1 '' ball 0 (rOut p)) := by
    intro p j hj
    dsimp only [center, radius]
    cases h : splitIdx j with
    | inl q =>
      have hqp : q ≠ p := fun heq ↦ hj (by rw [← splitIdx.symm_apply_apply j, h, heq])
      have hsub1 : centeredChartSymm I q.1 '' ball 0 (2 * rFix q) ⊆ W q :=
        (Set.image_mono ball_subset_closedBall).trans (hrFix_sub q)
      have hsub2 : centeredChartSymm I p.1 '' ball 0 (rOut p) ⊆ W p := by
        have hr := hrFix_pos p
        have hball : ball (0 : CoordinateSpace (Module.finrank ℝ E)) (rOut p) ⊆
            closedBall 0 (2 * rFix p) :=
          (ball_subset_closedBall).trans (closedBall_subset_closedBall (by dsimp [rOut]; linarith))
        exact (Set.image_mono hball).trans (hrFix_sub p)
      exact (hW_disj q p hqp).mono hsub1 hsub2
    | inr x =>
      have hsub1 : centeredChartSymm I x.1.1 '' ball 0 (2 * rRest x.1) ⊆ Foutᶜ :=
        (Set.image_mono ball_subset_closedBall).trans
          ((hrRest_sub x.1).trans Set.inter_subset_right)
      have hsub2 : centeredChartSymm I p.1 '' ball 0 (rOut p) ⊆ Fout :=
        Set.subset_iUnion_of_subset p (Set.image_mono ball_subset_closedBall)
      exact disjoint_compl_left.mono hsub1 hsub2
  -- Step 6: Inner fixed-point radii with bi-Lipschitz displacement and nonvanishing det.
  have hinner : ∀ p : Fix, ∃ rIn s : ℝ, 0 < rIn ∧ 2 * rIn ≤ rOut p ∧ 0 < s ∧
      Set.MapsTo f (centeredChartSymm I p.1 '' closedBall 0 rIn)
        (centeredChartSymm I p.1 '' ball 0 (rOut p)) ∧
      (∀ u ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) rIn,
        ∀ v ∈ closedBall 0 rIn,
        s * ‖u - v‖ ≤
          ‖(centeredChart I p.1 (f (centeredChartSymm I p.1 u)) - u) -
            (centeredChart I p.1 (f (centeredChartSymm I p.1 v)) - v)‖) ∧
      (∀ u ∈ closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) rIn,
        (fderiv ℝ (fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y)) - y) u).det ≠ 0) :=
    by
    intro p
    let g : CoordinateSpace (Module.finrank ℝ E) → CoordinateSpace (Module.finrank ℝ E) :=
      fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y)) - y
    have hfb_open : IsOpen (centeredChartSymm I p.1 '' ball 0 (rOut p)) := by
      refine isOpen_centeredChartSymm_image I isOpen_ball (fun y hy ↦ ?_)
      have hr := hrFix_pos p
      exact hrFix_target p y
        (closedBall_subset_closedBall (by dsimp [rOut]; linarith) (ball_subset_closedBall hy))
    have hf_cont_csymm : ContinuousOn (f ∘ centeredChartSymm I p.1) (ball 0 (rOut p)) := by
      have hr := hrFix_pos p
      exact hf.continuous.continuousOn.comp
        (continuousOn_centeredChartSymm I fun y hy ↦ hrFix_target p y
          (closedBall_subset_closedBall (by dsimp [rOut]; linarith) (ball_subset_closedBall hy)))
        (Set.mapsTo_univ _ _)
    have hpre_open :
        (f ∘ centeredChartSymm I p.1) ⁻¹' (centeredChartSymm I p.1 '' ball 0 (rOut p)) ∈
          𝓝 (0 : _) := by
      have h0 : f (centeredChartSymm I p.1 0) ∈ centeredChartSymm I p.1 '' ball 0 (rOut p) := by
        rw [centeredChartSymm_zero, p.2]
        exact ⟨0, Metric.mem_ball_self (hrOut_pos p), centeredChartSymm_zero I p.1⟩
      exact (hf_cont_csymm.continuousAt
          (isOpen_ball.mem_nhds (Metric.mem_ball_self (hrOut_pos p))))
        |>.preimage_mem_nhds (hfb_open.mem_nhds h0)
    obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp hpre_open
    let r2 : ℝ := min (r1 / 2) (rOut p / 2)
    have hr2_pos : 0 < r2 := lt_min (half_pos hr1_pos) (half_pos (hrOut_pos p))
    have hg_smooth : ∀ y ∈ ball 0 r2, ContDiffAt ℝ ∞ g y := by
      intro y hy
      have hyOut : y ∈ ball 0 (2 * rFix p) := by
        have hr := hrFix_pos p
        have hy2 : ‖y‖ < rOut p / 2 := (mem_ball_zero_iff.mp hy).trans_le (min_le_right _ _)
        exact mem_ball_zero_iff.mpr (by dsimp [rOut] at hy2; linarith)
      have hcs : ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞
          (centeredChartSymm I p.1) y :=
        contMDiffAt_centeredChartSymm I isOpen_ball
          (fun z hz ↦ hrFix_target p z (ball_subset_closedBall hz)) hyOut
      have hfy : f (centeredChartSymm I p.1 y) ∈ centeredChartSymm I p.1 '' ball 0 (rOut p) := by
        have hy1 : y ∈ ball 0 r1 := by
          have hy2 : ‖y‖ < r1 / 2 := (mem_ball_zero_iff.mp hy).trans_le (min_le_left _ _)
          exact mem_ball_zero_iff.mpr (by linarith)
        exact hr1_sub hy1
      have hfy_src : f (centeredChartSymm I p.1 y) ∈ (extChartAt I p.1).source := by
        rcases hfy with ⟨z, hz, hzeq⟩
        rw [← hzeq]
        have hr := hrFix_pos p
        exact centeredChartSymm_mem_source I (hrFix_target p z
          (closedBall_subset_closedBall (by dsimp [rOut]; linarith) (ball_subset_closedBall hz)))
      have hcm := contMDiffAt_centeredChart I hfy_src
      have hcomp := (hcm.comp (centeredChartSymm I p.1 y) (hf.contMDiffAt)).comp y hcs
      exact (contMDiffAt_iff_contDiffAt.mp hcomp).sub contDiffAt_id
    -- Compute invertibility of `L = fderiv ℝ g 0`.
    let L : CoordinateSpace (Module.finrank ℝ E) →L[ℝ] CoordinateSpace (Module.finrank ℝ E) :=
      fderiv ℝ g 0
    have hL_inj : Function.Injective L.toLinearMap := by
      let eE := modelCoordEquiv E
      let Df : E →L[ℝ] E := mfderiv I I f p.1
      have hcomp : HasFDerivAt (fun y ↦ centeredChart I p.1 (f (centeredChartSymm I p.1 y)))
          (eE.toContinuousLinearMap.comp (Df.comp eE.symm.toContinuousLinearMap)) 0 :=
        FixedPtAtlas.hasFDerivAt_fixChart_comp_f hf p
      have hLg : L = eE.toContinuousLinearMap.comp (Df.comp eE.symm.toContinuousLinearMap) -
          ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E)) :=
        (hcomp.sub (hasFDerivAt_id (0 : CoordinateSpace (Module.finrank ℝ E)))).fderiv
      rw [injective_iff_map_eq_zero]
      intro v hv
      change L v = 0 at hv
      rw [hLg, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hv
      let w : TangentSpace I p.1 := eE.symm v
      have hfix_w : mfderiv I I f p.1 w = w := by
        have hv' : Df (eE.symm v) = eE.symm v := by simpa using congrArg eE.symm hv
        exact hv'
      have hz : w = 0 := (hnd p).eq_zero_of_mfderiv_apply_eq hfix_w
      have hz' : eE.symm v = eE.symm 0 := by rw [map_zero]; exact hz
      exact eE.symm.injective hz'
    let eL : CoordinateSpace (Module.finrank ℝ E) ≃L[ℝ] CoordinateSpace (Module.finrank ℝ E) :=
      (LinearEquiv.ofInjectiveEndo L.toLinearMap hL_inj).toContinuousLinearEquiv
    have heL_comp : eL.symm.toContinuousLinearMap.comp L =
        ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E)) :=
      ContinuousLinearMap.ext fun v ↦ eL.symm_apply_apply v
    -- Shrink `rIn` using continuity of `u ↦ eL.symm ∘ fderiv ℝ g u` at `0`.
    have hfd_cont :
        ContinuousAt (fun u ↦ eL.symm.toContinuousLinearMap.comp (fderiv ℝ g u)) 0 := by
      have h1 : ContinuousAt (fderiv ℝ g) 0 :=
        ((hg_smooth 0 (Metric.mem_ball_self hr2_pos)).fderiv_right (m := 1) (by simp)).continuousAt
      exact ((ContinuousLinearMap.compL ℝ (CoordinateSpace (Module.finrank ℝ E))
        (CoordinateSpace (Module.finrank ℝ E)) (CoordinateSpace (Module.finrank ℝ E)))
        eL.symm.toContinuousLinearMap).continuous.continuousAt.comp h1
    have hball_nhds : {u | ‖eL.symm.toContinuousLinearMap.comp (fderiv ℝ g u) -
        ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E))‖ < (1 / 2 : ℝ)} ∈
        𝓝 (0 : CoordinateSpace (Module.finrank ℝ E)) := by
      have h0 : ‖eL.symm.toContinuousLinearMap.comp (fderiv ℝ g 0) -
          ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E))‖ < (1 / 2 : ℝ) := by
        change ‖eL.symm.toContinuousLinearMap.comp L -
          ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E))‖ < (1 / 2 : ℝ)
        rw [heL_comp, sub_self, norm_zero]; positivity
      exact (hfd_cont.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
    obtain ⟨r3, hr3_pos, hr3_sub⟩ := Metric.mem_nhds_iff.mp hball_nhds
    let rIn : ℝ := min (r2 / 2) (r3 / 2)
    have hrIn_pos : 0 < rIn := lt_min (half_pos hr2_pos) (half_pos hr3_pos)
    have hrIn_lt_r2 : rIn < r2 :=
      (min_le_left _ _).trans_lt (half_lt_self hr2_pos)
    have hrIn_lt_r3 : rIn < r3 :=
      (min_le_right _ _).trans_lt (half_lt_self hr3_pos)
    have h2rIn : 2 * rIn ≤ rOut p := by
      have h1 : rIn ≤ r2 / 2 := min_le_left _ _
      have h2 : r2 ≤ rOut p / 2 := min_le_right _ _
      linarith
    have hmaps : Set.MapsTo f (centeredChartSymm I p.1 '' closedBall 0 rIn)
        (centeredChartSymm I p.1 '' ball 0 (rOut p)) := by
      rintro _ ⟨y, hy, rfl⟩
      have hy1 : y ∈ ball 0 r1 := by
        have hy_le : ‖y‖ ≤ rIn := mem_closedBall_zero_iff.mp hy
        have h1 : rIn ≤ r2 / 2 := min_le_left _ _
        have h2 : r2 ≤ r1 / 2 := min_le_left _ _
        exact mem_ball_zero_iff.mpr (by linarith)
      exact hr1_sub hy1
    let Cinv : ℝ := ‖eL.symm.toContinuousLinearMap‖ + 1
    have hCinv_pos : 0 < Cinv := by positivity
    refine ⟨rIn, (1 / 2) / Cinv, hrIn_pos, h2rIn, by positivity, hmaps, ?_, ?_⟩
    · intro u hu v hv
      let h : CoordinateSpace (Module.finrank ℝ E) → CoordinateSpace (Module.finrank ℝ E) :=
        fun y ↦ eL.symm (g y) - y
      have hh_diff : ∀ w ∈ closedBall 0 rIn, DifferentiableAt ℝ h w := by
        intro w hw
        have hw2 : w ∈ ball 0 r2 := closedBall_subset_ball hrIn_lt_r2 hw
        exact (eL.symm.differentiableAt.comp w ((hg_smooth w hw2).differentiableAt (by simp))).sub
          differentiableAt_id
      have hh_bound : ∀ w ∈ closedBall 0 rIn, ‖fderiv ℝ h w‖ ≤ (1 / 2 : ℝ) := by
        intro w hw
        have hw2 : w ∈ ball 0 r2 := closedBall_subset_ball hrIn_lt_r2 hw
        have hw3 : w ∈ ball 0 r3 := closedBall_subset_ball hrIn_lt_r3 hw
        have hfdh : fderiv ℝ h w =
            eL.symm.toContinuousLinearMap.comp (fderiv ℝ g w) -
              ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E)) := by
          have hg_d := ((hg_smooth w hw2).differentiableAt (by simp)).hasFDerivAt
          have h1 := (eL.symm.hasFDerivAt.comp w hg_d).sub (hasFDerivAt_id w)
          exact h1.fderiv
        rw [hfdh]
        exact le_of_lt (hr3_sub hw3)
      have hmvt := (convex_closedBall (0 : CoordinateSpace (Module.finrank ℝ E)) rIn)
        |>.norm_image_sub_le_of_norm_fderiv_le hh_diff hh_bound hv hu
      have htri : ‖u - v‖ - ‖eL.symm (g u - g v)‖ ≤ ‖h u - h v‖ := by
        have hrew : h u - h v = eL.symm (g u - g v) - (u - v) := by
          change (eL.symm (g u) - u) - (eL.symm (g v) - v) = eL.symm (g u - g v) - (u - v)
          rw [map_sub eL.symm (g u) (g v)]; abel
        calc ‖u - v‖ - ‖eL.symm (g u - g v)‖
            ≤ ‖(u - v) - eL.symm (g u - g v)‖ := norm_sub_norm_le _ _
          _ = ‖eL.symm (g u - g v) - (u - v)‖ := norm_sub_rev _ _
          _ = ‖h u - h v‖ := by rw [hrew]
      have hge : (1 / 2 : ℝ) * ‖u - v‖ ≤ ‖eL.symm (g u - g v)‖ := by linarith
      have hle : ‖eL.symm (g u - g v)‖ ≤ Cinv * ‖g u - g v‖ := by
        calc ‖eL.symm (g u - g v)‖
            ≤ ‖eL.symm.toContinuousLinearMap‖ * ‖g u - g v‖ :=
              eL.symm.toContinuousLinearMap.le_opNorm _
          _ ≤ Cinv * ‖g u - g v‖ := by
              gcongr; linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hCinv_pos]
      linarith
    · intro u hu
      have hu3 : u ∈ ball 0 r3 := closedBall_subset_ball hrIn_lt_r3 hu
      let Δu : CoordinateSpace (Module.finrank ℝ E) →L[ℝ]
          CoordinateSpace (Module.finrank ℝ E) :=
        eL.symm.toContinuousLinearMap.comp (fderiv ℝ g u) -
          ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E))
      have hlt : ‖Δu‖ < 1 := (hr3_sub hu3).trans (by norm_num)
      have hinj : Function.Injective (fderiv ℝ g u) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        by_contra hv0
        have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have heq : Δu v = -v := by
          change (eL.symm.toContinuousLinearMap.comp (fderiv ℝ g u) -
            ContinuousLinearMap.id ℝ (CoordinateSpace (Module.finrank ℝ E))) v = -v
          rw [sub_apply, ContinuousLinearMap.comp_apply, hv, map_zero,
            ContinuousLinearMap.id_apply, zero_sub]
        have hle := Δu.le_opNorm v
        rw [heq, norm_neg] at hle
        have hstrict : ‖Δu‖ * ‖v‖ < 1 * ‖v‖ := mul_lt_mul_of_pos_right hlt hnorm_pos
        linarith
      intro h0
      have hker := LinearMap.bot_lt_ker_of_det_eq_zero (f := (fderiv ℝ g u).toLinearMap) h0
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_of_gt hker)
      exact hv_ne (hinj (by simpa [LinearMap.mem_ker] using hv_ker))
  choose rIn sFix hrIn_pos h2rIn hsFix_pos hmapsFix hdispLower hdispDet using hinner
  -- Step 7: Square-partition of unity `γ` and nested smooth cutoffs `η, ζ`.
  let domF : Fin m → Set M := fun i ↦ centeredChartSymm I (center i) '' ball 0 (radius i)
  have hdomF_open : ∀ i, IsOpen (domF i) := fun i ↦
    isOpen_centeredChartSymm_image I isOpen_ball (fun y hy ↦ by
      have hr := hradius_pos i
      exact htarget i y (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)))
  obtain ⟨γ, hγ_nonneg, hsum_γ_sq, hts_γ⟩ :=
    exists_smooth_sq_partitionOfUnity I domF hdomF_open hcover
  have hη_ex : ∀ i : Fin m, ∃ η : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport (γ i)), η x = 1) ∧ tsupport η ⊆ domF i :=
    fun i ↦ exists_smooth_cutoff_of_tsupport_subset I (hdomF_open i)
      (isClosed_tsupport (γ i)) (hts_γ i)
  choose η hη_Icc hη_one hη_ts using hη_ex
  have hζ_ex : ∀ i : Fin m, ∃ ζ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport (η i)), ζ x = 1) ∧ tsupport ζ ⊆ domF i :=
    fun i ↦ exists_smooth_cutoff_of_tsupport_subset I (hdomF_open i)
      (isClosed_tsupport (η i)) (hη_ts i)
  choose ζ hζ_Icc hζ_one hζ_ts using hζ_ex
  exact ⟨{
    m := m
    center := center
    radius := radius
    radius_pos := hradius_pos
    target_subset := htarget
    closedBigDom_subset_U := hclosedSubU
    cover := hcover
    fixChart := fixChart
    fixChart_injective := fun p q h ↦ by
      have h' := congrArg splitIdx h
      simpa [fixChart] using h'
    center_fixChart := hcenter_fix
    fixOuterRadius := rOut
    fixOuterRadius_pos := hrOut_pos
    fixOuterRadius_le := fun p ↦ by rw [hradius_fix p]; exact hrOut_lt p
    disjoint_bigDom_fixBall := hdisj
    fixInnerRadius := rIn
    fixInnerRadius_pos := hrIn_pos
    two_mul_fixInnerRadius_le := h2rIn
    mapsTo_f_fixInner := hmapsFix
    fixSlope := sFix
    fixSlope_pos := hsFix_pos
    fixDisp_lower := hdispLower
    fixDisp_det_ne_zero := hdispDet
    γ := γ
    γ_nonneg := hγ_nonneg
    sum_γ_sq := hsum_γ_sq
    tsupport_γ_subset := hts_γ
    η := η
    η_mem_Icc := hη_Icc
    η_eq_one_nhds := hη_one
    tsupport_η_subset := hη_ts
    ζ := ζ
    ζ_mem_Icc := hζ_Icc
    ζ_eq_one_nhds := hζ_one
    tsupport_ζ_subset := hζ_ts
  }⟩

end FixedPtAtlasSection

/-! ### 4. Non-Vacuity Witnesses -/

example : Nonempty (CenteredBallAtlas (𝓡 1) (fun _ : Circle ↦ (Set.univ : Set Circle))) :=
  exists_centeredBallAtlas (𝓡 1) (fun _ ↦ Set.univ) (fun _ ↦ isOpen_univ) (fun _ ↦ Set.mem_univ _)

example : Nonempty (FixedPtAtlas (𝓡 1) (Inv.inv : Circle → Circle)
    (fun _ : Circle ↦ (Set.univ : Set Circle))) := by
  refine exists_fixedPtAtlas (𝓡 1) (Inv.inv : Circle → Circle) (contMDiff_inv (𝓡 1) ∞) ?_
    (fun _ ↦ Set.univ) (fun _ ↦ isOpen_univ) (fun _ ↦ Set.mem_univ _)
  intro p
  have h1 : (p.1 : ℂ) ^ 2 = 1 := by
    have hmul : (p.1 : ℂ) * (p.1 : ℂ) = (p.1 : ℂ) * (p.1⁻¹ : Circle) := by rw [p.2]
    have hinv : (p.1 : ℂ) * ((p.1⁻¹ : Circle) : ℂ) = 1 := by
      rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    simpa [sq] using hmul.trans hinv
  rcases sq_eq_one_iff.mp h1 with hpos | hneg
  · have hp : p.1 = 1 := Subtype.ext hpos
    rw [hp]
    exact isNondegenerateFixedPt_circle_inv_one
  · have hp : p.1 = -1 := Subtype.ext hneg
    rw [hp]
    exact isNondegenerateFixedPt_circle_inv_neg_one

end PaperLib.Geometry.IndexTheory
