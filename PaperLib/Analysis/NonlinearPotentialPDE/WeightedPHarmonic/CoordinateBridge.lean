/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.FrozenMetric
public import PaperLib.Analysis.NonlinearPotentialPDE.WeightedPHarmonic.LocalSobolev

import PaperLib.Geometry.Riemannian.BarrierLaplacian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Coordinate Chart Bridge for Local Sobolev Spaces and Weighted `p`-Harmonic Functions

On a smooth boundaryless Riemannian manifold $(M, g)$, this module transfers volume integrals,
almost-everywhere predicates, $L^1$ integrability, compactly supported smooth test vector fields,
and Riemannian metric/gradient pairings between Euclidean chart balls and
`EuclideanSpace ℝ (Fin (d + 1))`.

## Main declarations

* `TauCeti.Manifold.chartModelEquiv`, `TauCeti.Manifold.chartToEuc`,
  `TauCeti.Manifold.chartFromEuc`, `TauCeti.Manifold.chartTarget`,
  `TauCeti.Manifold.chartMetricInv`, `TauCeti.Manifold.chartDensityCoord`
* `TauCeti.Manifold.chartU_props`, `TauCeti.Manifold.setIntegral_chartToEuc`,
  `TauCeti.Manifold.ae_chartFromEuc_iff`, `TauCeti.Manifold.integrableOn_chartFromEuc`
* `TauCeti.Manifold.chartBallTestField`, `TauCeti.Manifold.chartBallTestField_spec`,
  `TauCeti.Manifold.hasWeakFDerivOn_of_coord_ibp_euc`
* `TauCeti.Manifold.chartCovecCoord`, `TauCeti.Manifold.chartMetricOpCoord`,
  `TauCeti.Manifold.chartCovecCoord_mgradient_eq_gradient`,
  `TauCeti.Manifold.inner_eq_chartMetricOpCoord`,
  `TauCeti.Manifold.inner_pLaplaceVec_eq_metricPLaplaceVecCoord`,
  `TauCeti.Manifold.contDiffOn_chartMetricOpCoord`,
  `TauCeti.Manifold.exists_uniformBounds_chartMetricCoord`
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold

namespace TauCeti.Manifold

section ChartMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Linear topological equivalence identifying the model space `E` with
`EuclideanSpace ℝ (Fin (d + 1))` by mapping `Module.finBasis ℝ E` to the standard basis. -/
def chartModelEquiv {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (((Module.finBasis ℝ E).reindex (finCongr hdim)).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm).toContinuousLinearEquiv

omit [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] in
theorem chartModelEquiv_finBasis {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    (i : Fin (d + 1)) :
    chartModelEquiv hdim (Module.finBasis ℝ E ((finCongr hdim).symm i)) =
      EuclideanSpace.single i 1 := by
  have hre : Module.finBasis ℝ E ((finCongr hdim).symm i) =
      ((Module.finBasis ℝ E).reindex (finCongr hdim)) i := by
    simp [Module.Basis.reindex_apply]
  ext j
  rw [hre]
  change (((Module.finBasis ℝ E).reindex (finCongr hdim)).equivFun
      (((Module.finBasis ℝ E).reindex (finCongr hdim)) i)) j =
    (EuclideanSpace.single i (1 : ℝ)) j
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply,
    PiLp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

omit [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] in
@[simp]
theorem chartModelEquiv_symm_single {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    (i : Fin (d + 1)) :
    (chartModelEquiv hdim).symm (EuclideanSpace.single i 1) =
      Module.finBasis ℝ E ((finCongr hdim).symm i) := by
  apply (chartModelEquiv hdim).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, chartModelEquiv_finBasis]

/-- Forward Euclidean coordinate map on the extended chart at `α`. -/
def chartToEuc {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    M → EuclideanSpace ℝ (Fin (d + 1)) :=
  chartModelEquiv hdim ∘ extChartAt I α

theorem chartToEuc_def {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    chartToEuc I hdim α = chartModelEquiv hdim ∘ extChartAt I α := by
  rfl

/-- Inverse Euclidean coordinate map from `EuclideanSpace ℝ (Fin (d + 1))` into the chart
at `α`. -/
def chartFromEuc {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    EuclideanSpace ℝ (Fin (d + 1)) → M :=
  (extChartAt I α).symm ∘ (chartModelEquiv hdim).symm

theorem chartFromEuc_def {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    chartFromEuc I hdim α = (extChartAt I α).symm ∘ (chartModelEquiv hdim).symm := by
  rfl

/-- Open target domain in `EuclideanSpace ℝ (Fin (d + 1))` of the extended chart at `α`. -/
def chartTarget {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  (chartModelEquiv hdim).symm ⁻¹' (extChartAt I α).target

theorem chartTarget_def {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    chartTarget I hdim α = (chartModelEquiv hdim).symm ⁻¹' (extChartAt I α).target := by
  rfl

variable {I}

theorem isOpen_chartTarget {d : ℕ} [I.Boundaryless]
    (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    IsOpen (chartTarget I hdim α) :=
  (isOpen_extChartAt_target (I := I) α).preimage (chartModelEquiv hdim).symm.continuous

theorem chartToEuc_mem_chartTarget {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) {α y : M}
    (hy : y ∈ (chartAt H α).source) :
    chartToEuc I hdim α y ∈ chartTarget I hdim α := by
  change (chartModelEquiv hdim).symm (chartModelEquiv hdim (extChartAt I α y)) ∈
    (extChartAt I α).target
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I α).map_source (by rwa [extChartAt_source])

theorem chartFromEuc_mem_chart_source {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) {α : M}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ chartTarget I hdim α) :
    chartFromEuc I hdim α z ∈ (chartAt H α).source := by
  have hmem := (extChartAt I α).map_target hz
  rwa [extChartAt_source] at hmem

@[simp]
theorem chartFromEuc_chartToEuc {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) {α y : M}
    (hy : y ∈ (chartAt H α).source) :
    chartFromEuc I hdim α (chartToEuc I hdim α y) = y := by
  change (extChartAt I α).symm ((chartModelEquiv hdim).symm
    (chartModelEquiv hdim (extChartAt I α y))) = y
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I α).left_inv (by rwa [extChartAt_source])

@[simp]
theorem chartToEuc_chartFromEuc {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) {α : M}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ chartTarget I hdim α) :
    chartToEuc I hdim α (chartFromEuc I hdim α z) = z := by
  change chartModelEquiv hdim (extChartAt I α ((extChartAt I α).symm
    ((chartModelEquiv hdim).symm z))) = z
  rw [(extChartAt I α).right_inv hz, ContinuousLinearEquiv.apply_symm_apply]

theorem contMDiffOn_chartToEuc {d : ℕ} [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
      (chartToEuc I hdim α) (chartAt H α).source :=
  (chartModelEquiv hdim).contDiff.contMDiff.comp_contMDiffOn
    (by simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := α))

theorem contMDiffOn_chartFromEuc {d : ℕ} [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I ∞
      (chartFromEuc I hdim α) (chartTarget I hdim α) :=
  (contMDiffOn_extChartAt_symm (I := I) α).comp
    (chartModelEquiv hdim).symm.contDiff.contMDiff.contMDiffOn (fun _ hz ↦ hz)

theorem mvfderiv_chartLocalFrame_chartFromEuc {d : ℕ} [I.Boundaryless] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = d + 1) (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f y) (i : Fin (d + 1)) :
    mvfderiv I f y (chartLocalFrame (I := I) α ((finCongr hdim).symm i) y) =
      fderiv ℝ (f ∘ chartFromEuc I hdim α) (chartToEuc I hdim α y)
        (EuclideanSpace.single i 1) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  rw [mvfderiv_chartLocalFrame α hy hf]
  have hsymm_eq : (chartModelEquiv hdim).symm (chartToEuc I hdim α y) = extChartAt I α y := by
    change (chartModelEquiv hdim).symm (chartModelEquiv hdim (extChartAt I α y)) = extChartAt I α y
    exact (chartModelEquiv hdim).symm_apply_apply _
  have hdiff_ext : DifferentiableAt ℝ (f ∘ (extChartAt I α).symm)
      ((chartModelEquiv hdim).symm (chartToEuc I hdim α y)) := by
    rw [hsymm_eq]
    have hmem : extChartAt I α y ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source (by rwa [extChartAt_source])
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α y) := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hmem
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have hy' : (extChartAt I α).symm (extChartAt I α y) = y :=
      (extChartAt I α).left_inv (by rwa [extChartAt_source])
    exact mdifferentiableAt_iff_differentiableAt.mp ((hy'.symm ▸ hf).comp _ hsymm)
  have hcomp := (hdiff_ext.hasFDerivAt.comp (chartToEuc I hdim α y)
    (chartModelEquiv hdim).symm.hasFDerivAt).fderiv
  rw [hsymm_eq] at hcomp
  have hfun : (f ∘ (extChartAt I α).symm) ∘ (chartModelEquiv hdim).symm =
      f ∘ chartFromEuc I hdim α := rfl
  rw [hfun] at hcomp
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    chartModelEquiv_symm_single]

variable (I) in
/-- Reindexed inverse metric matrix in Euclidean chart coordinates at `α`. -/
def chartMetricInv {d : ℕ} [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = d + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (chartInvGramMatrix (I := I) α (chartFromEuc I hdim α z)).submatrix
    (finCongr hdim).symm (finCongr hdim).symm

@[simp]
theorem chartMetricInv_apply {d : ℕ} [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = d + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (d + 1))) (i j : Fin (d + 1)) :
    chartMetricInv I hdim α z i j =
      chartInvGramMatrix (I := I) α (chartFromEuc I hdim α z)
        ((finCongr hdim).symm i) ((finCongr hdim).symm j) := by
  rfl

variable (I) in
/-- Chart volume density in Euclidean chart coordinates at `α`. -/
def chartDensityCoord {d : ℕ} [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = d + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  TauCeti.chartVolumeDensity (I := I) α (chartFromEuc I hdim α z)

theorem chartDensityCoord_def {d : ℕ} [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = d + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    chartDensityCoord I hdim α z =
      TauCeti.chartVolumeDensity (I := I) α (chartFromEuc I hdim α z) := by
  rfl

theorem chartDensityCoord_pos {d : ℕ} [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = d + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ chartTarget I hdim α) :
    0 < chartDensityCoord I hdim α z := by
  rw [chartDensityCoord_def]
  exact TauCeti.chartVolumeDensity_pos (I := I) α (by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      chartFromEuc_mem_chart_source hdim hz)

theorem posDef_chartMetricInv {d : ℕ} [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = d + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ chartTarget I hdim α) :
    (chartMetricInv I hdim α z).PosDef := by
  have hbase : chartFromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using chartFromEuc_mem_chart_source hdim hz
  dsimp only [chartMetricInv]
  rw [chartInvGramMatrix_def]
  exact TauCeti.posDef_submatrix_of_posDef
    (TauCeti.posDef_inv_of_posDef (posDef_chartGramMatrix (I := I) α hbase))
    (finCongr hdim).symm

theorem contDiffOn_chartMetricInv_entry {d : ℕ} [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = d + 1) (α : M) (i j : Fin (d + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ chartMetricInv I hdim α z i j) (chartTarget I hdim α) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hinv := contMDiffOn_chartInvGramMatrix_entry (I := I) (n := (∞ : ℕ∞ω)) α
    ((finCongr hdim).symm i) ((finCongr hdim).symm j)
  have hcomp : ContDiffOn ℝ ∞
      ((fun x ↦ chartInvGramMatrix (I := I) α x ((finCongr hdim).symm i) ((finCongr hdim).symm j)) ∘
        chartFromEuc I hdim α) (chartTarget I hdim α) :=
    contMDiffOn_iff_contDiffOn.mp <| hinv.comp (contMDiffOn_chartFromEuc hdim α) fun z hz ↦
      show chartFromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet by
        simpa only [TangentBundle.trivializationAt_baseSet] using
          chartFromEuc_mem_chart_source hdim hz
  exact hcomp.congr fun z _ ↦ (chartMetricInv_apply hdim α z i j).symm

theorem contDiffOn_chartDensityCoord {d : ℕ} [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    ContDiffOn ℝ ∞ (chartDensityCoord I hdim α) (chartTarget I hdim α) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hρ := TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : ℕ∞ω)) α
  have hcomp : ContDiffOn ℝ ∞
      (TauCeti.chartVolumeDensity (I := I) α ∘ chartFromEuc I hdim α) (chartTarget I hdim α) :=
    contMDiffOn_iff_contDiffOn.mp <| hρ.comp (contMDiffOn_chartFromEuc hdim α) fun z hz ↦
      show chartFromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet by
        simpa only [TangentBundle.trivializationAt_baseSet] using
          chartFromEuc_mem_chart_source hdim hz
  exact hcomp.congr fun z _ ↦ (chartDensityCoord_def hdim α z).symm

end ChartMaps

section CoordinateBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instManifoldZeroAddOne_cb : IsManifold I (0 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldOne_cb : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldOneAddOne_cb : IsManifold I (1 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldTwo_cb : IsManifold I 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldAddOne_cb : IsManifold I ((∞ : ℕ∞ω) + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemOne_cb :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemZero_cb :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := (∞ : ℕ∞ω))

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

omit [TopologicalSpace H] [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma map_chartModelEquiv_addHaar {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) :
    Measure.map (chartModelEquiv hdim) (Module.finBasis ℝ E).addHaar =
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hmap := Module.Basis.map_addHaar ((Module.finBasis ℝ E).reindex (finCongr hdim))
    (chartModelEquiv hdim)
  have hb : ((Module.finBasis ℝ E).reindex (finCongr hdim)).map
      (chartModelEquiv hdim).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis := by
    apply DFunLike.coe_injective
    funext i
    change (((Module.finBasis ℝ E).reindex (finCongr hdim)).map
      (chartModelEquiv hdim).toLinearEquiv) i =
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis i
    rw [Module.Basis.map_apply, Module.Basis.reindex_apply]
    change chartModelEquiv hdim (Module.finBasis ℝ E ((finCongr hdim).symm i)) =
      EuclideanSpace.basisFun (Fin (d + 1)) ℝ i
    rw [chartModelEquiv_finBasis, EuclideanSpace.basisFun_apply]
  rw [← (Module.finBasis ℝ E).addHaar_reindex (finCongr hdim), hmap, hb,
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).addHaar_eq_volume]

omit [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Topological and image properties of the preimage `U = (extChartAt I α).source ∩
chartToEuc ⁻¹' B` for an open subset `B ⊆ chartTarget I hdim α`. -/
theorem chartU_props {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M)
    {B : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hBo : IsOpen B)
    (hBt : B ⊆ chartTarget I hdim α) :
    let U := (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' B
    IsOpen U ∧ U ⊆ (chartAt H α).source ∧ U ⊆ (extChartAt I α).source ∧
      chartToEuc I hdim α '' U = B ∧ chartFromEuc I hdim α '' B = U := by
  intro U
  have hUo : IsOpen U :=
    isOpen_extChartAt_preimage' α (hBo.preimage (chartModelEquiv hdim).continuous)
  have hUsrc : U ⊆ (extChartAt I α).source := inter_subset_left
  have hUch : U ⊆ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
  have himg : chartToEuc I hdim α '' U = B := by
    ext z; constructor
    · rintro ⟨x, ⟨_, hxB⟩, rfl⟩; exact hxB
    · intro hz
      refine ⟨chartFromEuc I hdim α z, ⟨(extChartAt I α).map_target (hBt hz), ?_⟩,
        chartToEuc_chartFromEuc hdim (hBt hz)⟩
      simpa only [mem_preimage, chartToEuc_chartFromEuc hdim (hBt hz)] using hz
  have hfrom : chartFromEuc I hdim α '' B = U := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(extChartAt I α).map_target (hBt hz),
        by simpa only [mem_preimage, chartToEuc_chartFromEuc hdim (hBt hz)] using hz⟩
    · intro hx
      exact ⟨chartToEuc I hdim α x, hx.2, chartFromEuc_chartToEuc hdim (hUch hx)⟩
  exact ⟨hUo, hUch, hUsrc, himg, hfrom⟩

omit [I.Boundaryless] [T2Space M] in
/-- Coordinate Bochner integral formula on a measurable subset `s ⊆ (chartAt H α).source` against
`TauCeti.riemannianVolume I M`. -/
theorem setIntegral_chartToEuc {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hdim : Module.finrank ℝ E = d + 1) (α : M) {s : Set M}
    (hs : s ⊆ (chartAt H α).source) (hsm : MeasurableSet s) (f : M → F) :
    ∫ x in s, f x ∂TauCeti.riemannianVolume I M =
      ∫ z in chartToEuc I hdim α '' s,
        chartDensityCoord I hdim α z • f (chartFromEuc I hdim α z) := by
  let e := (chartModelEquiv hdim).toHomeomorph
  have hme := e.measurableEmbedding
  have himg : chartToEuc I hdim α '' s = e '' (extChartAt I α '' s) := by
    rw [chartToEuc_def, Set.image_comp]; rfl
  have hpre : e ⁻¹' (chartToEuc I hdim α '' s) = extChartAt I α '' s := by
    rw [himg, e.injective.preimage_image]
  rw [TauCeti.setIntegral_riemannianVolume_of_subset hs hsm, ← map_chartModelEquiv_addHaar hdim]
  change _ = ∫ z in chartToEuc I hdim α '' s,
      chartDensityCoord I hdim α z • f (chartFromEuc I hdim α z)
      ∂Measure.map (⇑e) (Module.finBasis ℝ E).addHaar
  rw [hme.setIntegral_map, hpre]
  simp only [e, chartDensityCoord_def, chartFromEuc_def]
  congr 1; funext x
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_toHomeomorph,
    ContinuousLinearEquiv.symm_apply_apply]

omit [I.Boundaryless] [T2Space M] in
/-- Equivalence between `volume.restrict B`-a.e. predicates pulled back by `chartFromEuc` and
`riemannianVolume`-a.e. predicates on the corresponding chart preimage. -/
theorem ae_chartFromEuc_iff {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M)
    {B : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hBo : IsOpen B)
    (hBt : B ⊆ chartTarget I hdim α) {P : M → Prop} :
    (∀ᵐ z ∂volume.restrict B, P (chartFromEuc I hdim α z)) ↔
      ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict
        ((extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' B), P x := by
  obtain ⟨hUo, hUch, hUsrc, -, hfrom⟩ := chartU_props hdim α hBo hBt
  let U := (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' B
  let e := (chartModelEquiv hdim).toHomeomorph
  have hme := e.measurableEmbedding
  rw [ae_iff, ae_iff, Measure.restrict_apply' hBo.measurableSet,
    Measure.restrict_apply' hUo.measurableSet]
  have hset : e '' (extChartAt I α '' ({x | ¬P x} ∩ U)) =
      {z | ¬P (chartFromEuc I hdim α z)} ∩ B := by
    ext z; constructor
    · rintro ⟨w, ⟨x, ⟨hnP, hxU⟩, rfl⟩, rfl⟩
      change ¬P (chartFromEuc I hdim α (chartToEuc I hdim α x)) ∧
        chartToEuc I hdim α x ∈ B
      rw [chartFromEuc_chartToEuc hdim (hUch hxU)]
      exact ⟨hnP, hxU.2⟩
    · rintro ⟨hnP, hzB⟩
      refine ⟨extChartAt I α (chartFromEuc I hdim α z),
        ⟨chartFromEuc I hdim α z, ⟨hnP, ?_⟩, rfl⟩,
        chartToEuc_chartFromEuc hdim (hBt hzB)⟩
      dsimp only [U]; rw [← hfrom]; exact ⟨z, hzB, rfl⟩
  rw [← map_chartModelEquiv_addHaar hdim]
  change (Measure.map e (Module.finBasis ℝ E).addHaar) _ = 0 ↔ _
  rw [← hset, hme.map_apply, e.injective.preimage_image,
    ← TauCeti.riemannianVolume_eq_zero_iff_image_of_subset (inter_subset_right.trans hUsrc)
      (Module.finBasis ℝ E).addHaar]

omit [I.Boundaryless] [T2Space M] in
/-- Pullback of `riemannianVolume`-integrability on `chartFromEuc '' K` to `volume`-integrability
on any open subset `B ⊆ K` of the Euclidean chart target. -/
theorem integrableOn_chartFromEuc {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (hdim : Module.finrank ℝ E = d + 1) (α : M)
    {B K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hBo : IsOpen B) (hKc : IsCompact K)
    (hBK : B ⊆ K) (hKt : K ⊆ chartTarget I hdim α) {f : M → F}
    (hf : IntegrableOn f (chartFromEuc I hdim α '' K) (TauCeti.riemannianVolume I M)) :
    IntegrableOn (fun z ↦ f (chartFromEuc I hdim α z)) B volume := by
  classical
  by_cases hBne : B.Nonempty
  · have hBt : B ⊆ chartTarget I hdim α := hBK.trans hKt
    obtain ⟨hUo, hUch, hUsrc, himg, hfrom⟩ := chartU_props hdim α hBo hBt
    let U := (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' B
    have hfU : IntegrableOn f U (TauCeti.riemannianVolume I M) :=
      hf.mono_set (by dsimp only [U]; rw [← hfrom]; exact image_mono hBK)
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hKc.exists_isMinOn (hBne.mono hBK)
      ((contDiffOn_chartDensityCoord hdim α).continuousOn.mono hKt)
    let m := chartDensityCoord I hdim α z₀
    have hm_pos : 0 < m := chartDensityCoord_pos hdim α (hKt hz₀K)
    let f₀ := hfU.aestronglyMeasurable.mk f
    have hf₀_sm : StronglyMeasurable f₀ := hfU.aestronglyMeasurable.stronglyMeasurable_mk
    have hfae_B : (∀ᵐ z ∂volume.restrict B,
        f (chartFromEuc I hdim α z) = f₀ (chartFromEuc I hdim α z)) :=
      (ae_chartFromEuc_iff hdim α hBo hBt).mpr hfU.aestronglyMeasurable.ae_eq_mk
    let g : EuclideanSpace ℝ (Fin (d + 1)) → M :=
      B.piecewise (chartFromEuc I hdim α) (fun _ ↦ α)
    have hg_meas : Measurable g :=
      ((contMDiffOn_chartFromEuc hdim α).continuousOn.mono hBt).measurable_piecewise
        continuous_const.continuousOn hBo.measurableSet
    have hsm_B : AEStronglyMeasurable (fun z ↦ f (chartFromEuc I hdim α z))
        (volume.restrict B) :=
      ⟨f₀ ∘ g, hf₀_sm.comp_measurable hg_meas, by
        filter_upwards [hfae_B, ae_restrict_mem hBo.measurableSet] with z hz hzB
        simpa [g, Set.piecewise_eq_of_mem _ _ _ hzB] using hz⟩
    refine ⟨hsm_B, ?_⟩
    let e := (chartModelEquiv hdim).toHomeomorph
    have hme := e.measurableEmbedding
    have hIm_open : IsOpen (e.symm '' B) := e.symm.isOpenMap B hBo
    have hIm_tgt : e.symm '' B ⊆ (extChartAt I α).target := image_subset_iff.mpr hBt
    have hpre : e ⁻¹' B = e.symm '' B := by
      ext y; constructor
      · intro hy; exact ⟨e y, hy, e.symm_apply_apply y⟩
      · rintro ⟨z, hz, rfl⟩; simpa only [mem_preimage, e.apply_symm_apply] using hz
    have hle := TauCeti.setLIntegral_comp_extChartAt_symm_le_mul_lintegral (I := I) α hIm_open
      hIm_tgt hm_pos (fun y hy ↦ by
        obtain ⟨z, hzB, rfl⟩ := hy
        have hz' := hz₀min (hBK hzB)
        rwa [chartDensityCoord_def, chartFromEuc_def] at hz')
      (U.indicator fun x ↦ ‖f x‖ₑ)
    rw [HasFiniteIntegral, ← map_chartModelEquiv_addHaar hdim]
    change ∫⁻ z in B, ‖f (chartFromEuc I hdim α z)‖ₑ
      ∂Measure.map e (Module.finBasis ℝ E).addHaar < (∞ : ℝ≥0∞)
    rw [Measure.restrict_map hme.measurable hBo.measurableSet, hpre,
      lintegral_map' (by
        rw [← hpre, ← Measure.restrict_map hme.measurable hBo.measurableSet]
        change AEMeasurable (fun z ↦ ‖f (chartFromEuc I hdim α z)‖ₑ)
          ((Measure.map (chartModelEquiv hdim) (Module.finBasis ℝ E).addHaar).restrict B)
        rw [map_chartModelEquiv_addHaar hdim]
        exact hsm_B.eNorm) hme.measurable.aemeasurable]
    have hcongr : ∫⁻ y in e.symm '' B,
        ‖f (chartFromEuc I hdim α (e y))‖ₑ ∂(Module.finBasis ℝ E).addHaar =
        ∫⁻ y in e.symm '' B,
          (U.indicator fun x ↦ ‖f x‖ₑ) ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar :=
      setLIntegral_congr_fun hIm_open.measurableSet fun y hy ↦ by
        obtain ⟨z, hzB, rfl⟩ := hy
        have hmemU : chartFromEuc I hdim α z ∈ U := by
          dsimp only [U]; rw [← hfrom]; exact ⟨z, hzB, rfl⟩
        rw [e.apply_symm_apply]
        change ‖f (chartFromEuc I hdim α z)‖ₑ =
          (U.indicator fun x ↦ ‖f x‖ₑ) (chartFromEuc I hdim α z)
        rw [indicator_of_mem hmemU]
    rw [hcongr]
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_indicator hUo.measurableSet]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfU.2
  · rw [Set.not_nonempty_iff_eq_empty] at hBne; subst hBne; simp

variable (I) in
/-- Smooth coordinate test vector field `(φ ∘ chartToEuc / ρ_α) • e_i` whose weighted divergence
equals the Euclidean directional derivative `∂_i φ`. -/
def chartBallTestField {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M)
    (B : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hBo : IsOpen B)
    (i : Fin (d + 1)) (φ : 𝓓(⟨B, hBo⟩, ℝ)) (x : M) : TangentSpace I x := by
  classical
  exact if x ∈ (extChartAt I α).source then
    (φ (chartToEuc I hdim α x) / TauCeti.chartVolumeDensity (I := I) α x) •
      chartLocalFrame (I := I) α ((finCongr hdim).symm i) x
  else 0

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Outside `(extChartAt I α).source`, `chartBallTestField` vanishes. -/
theorem chartBallTestField_eq_zero_of_notMem {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    (α : M) {B : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hBo : IsOpen B)
    (i : Fin (d + 1)) (φ : 𝓓(⟨B, hBo⟩, ℝ)) {x : M} (hx : x ∉ (extChartAt I α).source) :
    chartBallTestField I hdim α B hBo i φ x = 0 := by
  dsimp only [chartBallTestField]
  split_ifs; rfl

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Outside `(chartAt H α).source`, `chartBallTestField` vanishes. -/
@[simp]
theorem chartBallTestField_eq_zero_of_notMem_chartAt {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    (α : M) {B : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hBo : IsOpen B)
    (i : Fin (d + 1)) (φ : 𝓓(⟨B, hBo⟩, ℝ)) {x : M} (hx : x ∉ (chartAt H α).source) :
    chartBallTestField I hdim α B hBo i φ x = 0 :=
  chartBallTestField_eq_zero_of_notMem hdim α hBo i φ (by rwa [extChartAt_source])

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- On `(extChartAt I α).source`, `chartBallTestField` evaluates to
`(φ(chartToEuc x) / chartVolumeDensity α x) • chartLocalFrame α ((finCongr hdim).symm i) x`. -/
theorem chartBallTestField_apply_of_mem {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    (α : M) {B : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hBo : IsOpen B)
    (i : Fin (d + 1)) (φ : 𝓓(⟨B, hBo⟩, ℝ)) {x : M} (hx : x ∈ (extChartAt I α).source) :
    chartBallTestField I hdim α B hBo i φ x =
      (φ (chartToEuc I hdim α x) / TauCeti.chartVolumeDensity (I := I) α x) •
        chartLocalFrame (I := I) α ((finCongr hdim).symm i) x := by
  dsimp only [chartBallTestField]
  split_ifs; rfl

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- On `(chartAt H α).source`, `chartBallTestField` evaluates to
`(φ(chartToEuc x) / chartVolumeDensity α x) • chartLocalFrame α ((finCongr hdim).symm i) x`. -/
@[simp]
theorem chartBallTestField_apply_of_mem_chartAt {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    (α : M) {B : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hBo : IsOpen B)
    (i : Fin (d + 1)) (φ : 𝓓(⟨B, hBo⟩, ℝ)) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartBallTestField I hdim α B hBo i φ x =
      (φ (chartToEuc I hdim α x) / TauCeti.chartVolumeDensity (I := I) α x) •
        chartLocalFrame (I := I) α ((finCongr hdim).symm i) x :=
  chartBallTestField_apply_of_mem hdim α hBo i φ (by rwa [extChartAt_source])

omit [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Support, smoothness, and coordinate divergence identity for `chartBallTestField`. -/
theorem chartBallTestField_spec {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M)
    {B : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hBo : IsOpen B)
    (hBt : B ⊆ chartTarget I hdim α) (i : Fin (d + 1)) (φ : 𝓓(⟨B, hBo⟩, ℝ)) :
    let X := chartBallTestField I hdim α B hBo i φ
    let K := chartFromEuc I hdim α '' tsupport (φ : _ → ℝ)
    IsCompact K ∧ K ⊆ (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' B ∧
      tsupport (α := E) X ⊆ K ∧ ContMDiff I I.tangent ∞ (T% X) ∧
      ∀ z ∈ B, chartDensityCoord I hdim α z *
        divergence I X (chartFromEuc I hdim α z) =
        lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) := by
  intro X K
  obtain ⟨_, _, _, _, hfrom⟩ := chartU_props hdim α hBo hBt
  have hKc : IsCompact K := φ.hasCompactSupport.image_of_continuousOn
    ((contMDiffOn_chartFromEuc hdim α).continuousOn.mono (φ.tsupport_subset.trans hBt))
  have hKU : K ⊆ (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' B := by
    rw [← hfrom]; exact image_mono φ.tsupport_subset
  have hts : tsupport (α := E) X ⊆ K := closure_minimal (fun x hx ↦ by
    by_contra hxK; apply hx; change X x = 0; dsimp only [X]
    by_cases hxs : x ∈ (extChartAt I α).source
    · rw [chartBallTestField_apply_of_mem hdim α hBo i φ hxs]
      have hnot : chartToEuc I hdim α x ∉ tsupport (φ : _ → ℝ) := fun hm ↦
        hxK ⟨chartToEuc I hdim α x, hm,
          chartFromEuc_chartToEuc hdim (by rwa [extChartAt_source (I := I)] at hxs)⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_div, zero_smul]
    · exact chartBallTestField_eq_zero_of_notMem hdim α hBo i φ hxs) hKc.isClosed
  have hXcd : ContMDiff I I.tangent ∞ (T% X) := by
    have hon : ContMDiffOn I I.tangent ∞
        (fun x ↦ TotalSpace.mk' E x
          ((φ (chartToEuc I hdim α x) / TauCeti.chartVolumeDensity (I := I) α x) •
            chartLocalFrame (I := I) α ((finCongr hdim).symm i) x))
        (extChartAt I α).source := by
      have hφc : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ φ (chartToEuc I hdim α x))
          (extChartAt I α).source :=
        φ.contDiff.contMDiff.comp_contMDiffOn
          (by simpa only [extChartAt_source] using contMDiffOn_chartToEuc hdim α)
      have hρ : ContMDiffOn I 𝓘(ℝ) ∞ (TauCeti.chartVolumeDensity (I := I) α)
          (extChartAt I α).source := by
        have h1 := TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : ℕ∞ω)) α
        rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at h1
      have hfr : ContMDiffOn I I.tangent ∞
          (fun x ↦ TotalSpace.mk' E x (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x))
          (extChartAt I α).source := by
        have h1 := (trivializationAt E (TangentSpace I) α).contMDiffOn_localFrame_baseSet
          (I := I) (n := (∞ : ℕ∞ω)) (Module.finBasis ℝ E) ((finCongr hdim).symm i)
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at h1
        simpa only [chartLocalFrame_def] using h1
      exact (hφc.div₀ hρ fun x hx ↦ (TauCeti.chartVolumeDensity_pos (I := I) α (by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
        exact hx)).ne').smul_section hfr
    intro x
    by_cases hxs : x ∈ (extChartAt I α).source
    · refine (hon.contMDiffAt ((isOpen_extChartAt_source α).mem_nhds hxs)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source α).mem_nhds hxs] with y hy
      simp [X, chartBallTestField_apply_of_mem hdim α hBo i φ hy]
    · refine (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds (fun h ↦ hxs (hKU h).1)] with y hy
      have h0 : X y = 0 := image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hy (hts h)
      simp [h0, zeroSection]
  refine ⟨hKc, hKU, hts, hXcd, fun z hzB ↦ ?_⟩
  let x := chartFromEuc I hdim α z
  have hxs : x ∈ (extChartAt I α).source := (extChartAt I α).map_target (hBt hzB)
  have hxb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact hxs
  rw [chartDensityCoord_def]
  change TauCeti.chartVolumeDensity (I := I) α x * divergence I X x = _
  rw [TauCeti.chartVolumeDensity_mul_divergence α hxb ((hXcd x).mdifferentiableAt (by simp))]
  have hcoeff : ∀ j : Fin (Module.finrank ℝ E),
      (fun y ↦ TauCeti.chartVolumeDensity (I := I) α y *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) j y (X y))
        =ᶠ[𝓝 x] fun y ↦ if j = (finCongr hdim).symm i then φ (chartToEuc I hdim α y)
          else 0 := fun j ↦ by
    filter_upwards [(isOpen_extChartAt_source α).mem_nhds hxs] with y hy'
    have hy'b : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]; exact hy'
    have hρne := (TauCeti.chartVolumeDensity_pos (I := I) α hy'b).ne'
    simp only [X, chartBallTestField_apply_of_mem hdim α hBo i φ hy', map_smul, smul_eq_mul,
      chartLocalFrame_def, localFrameCoeff_localFrame (Module.finBasis ℝ E) hy'b j
      ((finCongr hdim).symm i)]
    split_ifs <;> [field_simp [hρne]; simp]
  rw [Finset.sum_eq_single ((finCongr hdim).symm i)]
  · rw [(hcoeff _).mvfderiv_eq]; simp only [ite_true]
    have hmd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ φ (chartToEuc I hdim α y)) x :=
      ((φ.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chartToEuc hdim α)).contMDiffAt
        ((chartAt H α).open_source.mem_nhds
          (by rwa [← extChartAt_source (I := I)]))).mdifferentiableAt (by simp)
    rw [mvfderiv_chartLocalFrame_chartFromEuc hdim α
      (by rwa [← extChartAt_source (I := I)]) hmd i,
      chartToEuc_chartFromEuc hdim (hBt hzB)]
    have hev : ((fun y ↦ φ (chartToEuc I hdim α y)) ∘ chartFromEuc I hdim α)
        =ᶠ[𝓝 z] (φ : _ → ℝ) := by
      filter_upwards [(isOpen_chartTarget hdim α).mem_nhds (hBt hzB)] with w hw
      change φ (chartToEuc I hdim α (chartFromEuc I hdim α w)) = φ w
      rw [chartToEuc_chartFromEuc hdim hw]
    rw [hev.fderiv_eq, ← (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv]
  · intro j _ hjk
    rw [(hcoeff j).mvfderiv_eq]
    simp only [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim, mvfderiv_const]
    rfl
  · intro hk; exact (hk (Finset.mem_univ _)).elim

omit [TopologicalSpace H] [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Coordinate distributional integration-by-parts implies `TauCeti.HasWeakFDerivOn`. -/
theorem hasWeakFDerivOn_of_coord_ibp_euc {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {g : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hu : IntegrableOn u Ω volume) (hg : ∀ i, IntegrableOn (g i) Ω volume)
    (hibp : ∀ i (φ : 𝓓(Ω, ℝ)),
      ∫ z, lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) * u z =
        -∫ z, (φ : _ → ℝ) z * g i z) :
    TauCeti.HasWeakFDerivOn volume Ω u (fun z ↦ innerSL ℝ (WithLp.toLp 2 (fun i ↦ g i z))) := by
  have hg_vec : IntegrableOn (fun z ↦ WithLp.toLp 2 (fun i ↦ g i z)) Ω volume :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.integrable_comp
      (integrable_pi_iff.mpr hg)
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hloc_g : LocallyIntegrableOn
      (fun z ↦ innerSL ℝ (WithLp.toLp 2 (fun i ↦ g i z)) v) Ω volume :=
    IntegrableOn.locallyIntegrableOn (((innerSL ℝ v).integrable_comp hg_vec).congr
      (Eventually.of_forall fun z ↦ by
        simp only [innerSL_apply_apply]; exact real_inner_comm _ _))
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, hu.locallyIntegrableOn, hloc_g, fun φ ↦ ?_⟩
  have hv_sum : v = ∑ i : Fin (d + 1), v i • EuclideanSpace.single i 1 := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  have hld_sum (z : EuclideanSpace ℝ (Fin (d + 1))) :
      lineDeriv ℝ (φ : _ → ℝ) z v =
        ∑ i, v i * lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) := by
    have hd := φ.contDiff.differentiable (by simp) z
    rw [hd.lineDeriv_eq_fderiv]; conv_lhs => rw [hv_sum]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, hd.lineDeriv_eq_fderiv]
  have hin_sum (z : EuclideanSpace ℝ (Fin (d + 1))) :
      innerSL ℝ (WithLp.toLp 2 (fun i ↦ g i z)) v = ∑ i, v i * g i z := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  have hint_l (i : Fin (d + 1)) :
      Integrable (fun z ↦ v i * (lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) * u z)) :=
    ((TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu.locallyIntegrableOn φ
      (EuclideanSpace.single i 1)).const_mul (v i)).congr
      (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul])
  have hint_r (i : Fin (d + 1)) :
      Integrable (fun z ↦ v i * ((φ : _ → ℝ) z * g i z)) :=
    (((hg i).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
      φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset).const_mul (v i)).congr
      (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul])
  simp_rw [hld_sum, hin_sum, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [show (fun z ↦ ∑ i, (φ : _ → ℝ) z * (v i * g i z)) =
      fun z ↦ ∑ i, v i * ((φ : _ → ℝ) z * g i z) by
      funext z; exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _,
    integral_finsetSum Finset.univ fun i _ ↦ hint_l i,
    integral_finsetSum Finset.univ fun i _ ↦ hint_r i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_const_mul, hibp i φ,
    mul_neg]

section ChartMetricCoords

variable (I) in
omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Coordinate covector of `v : TangentSpace I x` in the reindexed chart local frame at `α`. -/
def chartCovecCoord {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α x : M)
    (v : TangentSpace I x) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i ↦ inner ℝ v (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x)

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
@[simp]
theorem chartCovecCoord_apply {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α x : M)
    (v : TangentSpace I x) (i : Fin (d + 1)) :
    chartCovecCoord I hdim α x v i =
      inner ℝ v (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x) := by
  dsimp only [chartCovecCoord]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
@[simp]
theorem chartCovecCoord_zero {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α x : M) :
    chartCovecCoord I hdim α x 0 = 0 := by
  ext i; simp

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
@[simp]
theorem chartCovecCoord_add {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α x : M)
    (v w : TangentSpace I x) :
    chartCovecCoord I hdim α x (v + w) =
      chartCovecCoord I hdim α x v + chartCovecCoord I hdim α x w := by
  ext i; simp [inner_add_left]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
@[simp]
theorem chartCovecCoord_sub {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α x : M)
    (v w : TangentSpace I x) :
    chartCovecCoord I hdim α x (v - w) =
      chartCovecCoord I hdim α x v - chartCovecCoord I hdim α x w := by
  ext i; simp [inner_sub_left]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
@[simp]
theorem chartCovecCoord_smul {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α x : M) (c : ℝ)
    (v : TangentSpace I x) :
    chartCovecCoord I hdim α x (c • v) = c • chartCovecCoord I hdim α x v := by
  ext i; simp [real_inner_smul_left]

omit [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Coordinate representation of `mgradient I f x` along `chartFromEuc I hdim α`. -/
theorem chartCovecCoord_mgradient_eq_gradient {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    (α : M) {x : M} (hx : x ∈ (extChartAt I α).source)
    {f : M → ℝ} {F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hF : DifferentiableAt ℝ F (chartToEuc I hdim α x))
    (heq : f =ᶠ[𝓝 x] F ∘ chartToEuc I hdim α) :
    chartCovecCoord I hdim α x (mgradient I f x) =
      ∇ F (chartToEuc I hdim α x) := by
  have hxs : x ∈ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
  have hto_md : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (chartToEuc I hdim α) x :=
    ((contMDiffOn_chartToEuc hdim α).contMDiffAt
      ((chartAt H α).open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
  have hf_md : MDifferentiableAt I 𝓘(ℝ) f x :=
    (hF.mdifferentiableAt.comp x hto_md).congr_of_eventuallyEq heq
  have hgr : fderiv ℝ F (chartToEuc I hdim α x) =
      innerSL ℝ (∇ F (chartToEuc I hdim α x)) :=
    (hasGradientAt_iff_hasFDerivAt.mp hF.hasGradientAt).fderiv
  have hcont_from : ContinuousAt (chartFromEuc I hdim α) (chartToEuc I hdim α x) :=
    (contMDiffOn_chartFromEuc hdim α).continuousOn.continuousAt
      ((isOpen_chartTarget hdim α).mem_nhds (chartToEuc_mem_chartTarget hdim hxs))
  have htend :
      Tendsto (chartFromEuc I hdim α) (𝓝 (chartToEuc I hdim α x)) (𝓝 x) := by
    simpa only [chartFromEuc_chartToEuc hdim hxs] using hcont_from.tendsto
  have hev' : (f ∘ chartFromEuc I hdim α) =ᶠ[𝓝 (chartToEuc I hdim α x)] F := by
    filter_upwards [htend.eventually heq, (isOpen_chartTarget hdim α).mem_nhds
      (chartToEuc_mem_chartTarget hdim hxs)] with z hz hzt
    change f (chartFromEuc I hdim α z) = F z
    rw [hz]; change F (chartToEuc I hdim α (chartFromEuc I hdim α z)) = F z
    rw [chartToEuc_chartFromEuc hdim hzt]
  ext i
  rw [chartCovecCoord_apply, inner_mgradient,
    mvfderiv_chartLocalFrame_chartFromEuc hdim α hxs hf_md i,
    hev'.fderiv_eq, hgr, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp

variable (I) in
omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Inverse metric linear operator `G(z) : E →L[ℝ] E` in Euclidean chart coordinates at `α`. -/
def chartMetricOpCoord {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
    chartMetricInv I hdim α z i j •
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).smulRight (EuclideanSpace.single i (1 : ℝ))

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
@[simp]
theorem chartMetricOpCoord_apply {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M)
    (z ξ : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin (d + 1)) :
    chartMetricOpCoord I hdim α z ξ i =
      ∑ j : Fin (d + 1), chartMetricInv I hdim α z i j * ξ j := by
  dsimp only [chartMetricOpCoord]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_single_left, PiLp.ofLp_single, Pi.single_apply,
    starRingEnd_apply, star_one, one_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_ite_eq]; simp

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `chartMetricOpCoord I hdim α z` is symmetric on `chartTarget I hdim α`. -/
theorem chartMetricOpCoord_isSymmetric {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ chartTarget I hdim α) :
    (chartMetricOpCoord I hdim α z).toLinearMap.IsSymmetric := by
  have hsym := (posDef_chartMetricInv hdim α hz).isHermitian.eq
  intro ξ η
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, ContinuousLinearMap.coe_coe, chartMetricOpCoord_apply, star_trivial,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := congrFun (congrFun hsym i) j
  simp only [Matrix.conjTranspose_apply, star_trivial] at hij
  rw [hij]; ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- `chartMetricOpCoord I hdim α` is `C^∞` on `chartTarget I hdim α`. -/
theorem contDiffOn_chartMetricOpCoord {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M) :
    ContDiffOn ℝ ∞ (chartMetricOpCoord I hdim α) (chartTarget I hdim α) :=
  ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (contDiffOn_chartMetricInv_entry hdim α i j).smul contDiffOn_const

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Riemannian inner product expressed via `chartMetricOpCoord` and `chartCovecCoord`. -/
theorem inner_eq_chartMetricOpCoord {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (α : M)
    {x : M} (hx : x ∈ (extChartAt I α).source) (v w : TangentSpace I x) :
    inner ℝ v w =
      ⟪chartMetricOpCoord I hdim α (chartToEuc I hdim α x)
          (chartCovecCoord I hdim α x v),
        chartCovecCoord I hdim α x w⟫_ℝ := by
  let T := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  let σ : Fin (d + 1) ≃ Fin (Module.finrank ℝ E) := (finCongr hdim).symm
  have hxs : x ∈ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
  have hxb : x ∈ T.baseSet := by simpa only [T, TangentBundle.trivializationAt_baseSet] using hxs
  have hv_exp := b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hxb v
  let c : Fin (Module.finrank ℝ E) → ℝ := fun k ↦ b.repr (T.continuousLinearMapAt ℝ x v) k
  have hcov_v : ∀ j : Fin (d + 1),
      chartCovecCoord I hdim α x v j = ∑ k, c k * chartGramMatrix (I := I) α x k (σ j) := fun j ↦ by
    rw [chartCovecCoord_apply]
    conv_lhs => rw [hv_exp]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, chartGramMatrix_apply, chartLocalFrame_def]
  have hinv_eq : ∀ i : Fin (d + 1),
      (chartMetricOpCoord I hdim α (chartToEuc I hdim α x)
        (chartCovecCoord I hdim α x v)) i = c (σ i) := fun i ↦ by
    rw [chartMetricOpCoord_apply]
    have hinv_row : ∀ j,
        chartMetricInv I hdim α (chartToEuc I hdim α x) i j =
          chartInvGramMatrix (I := I) α x (σ i) (σ j) := fun j ↦ by
      rw [chartMetricInv_apply, chartFromEuc_chartToEuc hdim hxs]
    simp_rw [hinv_row, hcov_v, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmul : ∀ k, ∑ j : Fin (d + 1),
        chartInvGramMatrix (I := I) α x (σ i) (σ j) * (c k * chartGramMatrix (I := I) α x k (σ j)) =
        c k * (if σ i = k then 1 else 0) := fun k ↦ by
      have hG := congrFun (congrFun (chartInvGramMatrix_mul_chartGramMatrix (I := I) α hxb) (σ i)) k
      simp only [Matrix.mul_apply, Matrix.one_apply] at hG
      calc ∑ j : Fin (d + 1),
          chartInvGramMatrix (I := I) α x (σ i) (σ j) *
            (c k * chartGramMatrix (I := I) α x k (σ j))
          = c k * ∑ j : Fin (d + 1),
              chartInvGramMatrix (I := I) α x (σ i) (σ j) *
                chartGramMatrix (I := I) α x (σ j) k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [chartGramMatrix_apply, chartGramMatrix_apply, real_inner_comm]; ring
        _ = c k * ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) α x (σ i) l * chartGramMatrix (I := I) α x l k := by
              congr 1
              exact Equiv.sum_comp σ fun l ↦
                chartInvGramMatrix (I := I) α x (σ i) l * chartGramMatrix (I := I) α x l k
        _ = c k * (if σ i = k then 1 else 0) := by rw [hG]
    simp_rw [hmul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  calc inner ℝ v w
      = inner ℝ (∑ k, c k • T.localFrame b k x) w := by rw [← hv_exp]
    _ = ∑ k, c k * inner ℝ w (chartLocalFrame (I := I) α k x) := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [real_inner_smul_left, real_inner_comm, chartLocalFrame_def]
    _ = ∑ i : Fin (d + 1), c (σ i) * chartCovecCoord I hdim α x w i :=
        (Equiv.sum_comp σ fun k ↦ c k * inner ℝ w (chartLocalFrame (I := I) α k x)).symm
    _ = ∑ i : Fin (d + 1),
          chartCovecCoord I hdim α x w i *
            star (chartMetricOpCoord I hdim α (chartToEuc I hdim α x)
              (chartCovecCoord I hdim α x v) i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hinv_eq i, star_trivial, mul_comm]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Pairing `pLaplaceVec p v` with `w` in coordinates via `metricPLaplaceVec` and
`chartMetricOpCoord`. -/
theorem inner_pLaplaceVec_eq_metricPLaplaceVecCoord {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    (α : M) {x : M} (hx : x ∈ (extChartAt I α).source) (p : ℝ) (v w : TangentSpace I x) :
    inner ℝ (TauCeti.PDE.pLaplaceVec p v) w =
      ⟪TauCeti.PDE.metricPLaplaceVec p (chartMetricOpCoord I hdim α (chartToEuc I hdim α x))
          (chartCovecCoord I hdim α x v),
        chartCovecCoord I hdim α x w⟫_ℝ := by
  have hnorm_sq : ‖v‖ ^ 2 =
      ⟪chartMetricOpCoord I hdim α (chartToEuc I hdim α x) (chartCovecCoord I hdim α x v),
        chartCovecCoord I hdim α x v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_chartMetricOpCoord hdim α hx v v]
  have hrpow : ‖v‖ ^ (p - 2) =
      ⟪chartMetricOpCoord I hdim α (chartToEuc I hdim α x) (chartCovecCoord I hdim α x v),
        chartCovecCoord I hdim α x v⟫_ℝ ^ ((p - 2) / 2) := by
    rw [← hnorm_sq, ← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg v)]; congr 1; ring
  rw [TauCeti.PDE.pLaplaceVec_def, TauCeti.PDE.metricPLaplaceVec_def,
    real_inner_smul_left, real_inner_smul_left, inner_eq_chartMetricOpCoord hdim α hx v w, hrpow]

omit [TopologicalSpace H] [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma exists_quadBounds_on_compact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K) (hKne : K.Nonempty)
    {G : EuclideanSpace ℝ (Fin (d + 1)) →
      (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))}
    (hGc : ContinuousOn G K)
    (hGpos : ∀ z ∈ K, ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, 0 < ⟪G z ξ, ξ⟫_ℝ) :
    ∃ m_G M_G : ℝ, 0 < m_G ∧ m_G ≤ M_G ∧
      ∀ z ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
        m_G * ‖ξ‖ ^ 2 ≤ ⟪G z ξ, ξ⟫_ℝ ∧ ⟪G z ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2 := by
  let S : Set (EuclideanSpace ℝ (Fin (d + 1))) := sphere 0 1
  have hSne : S.Nonempty := ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr (by rw [PiLp.norm_single, norm_one])⟩
  let q : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun p ↦ ⟪G p.1 p.2, p.2⟫_ℝ
  have hG1 : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1)) ↦ G p.1)
      (K ×ˢ S) :=
    hGc.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hq_cont : ContinuousOn q (K ×ˢ S) :=
    (hG1.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  obtain ⟨⟨z₁, ξ₁⟩, ⟨hz₁, hξ₁⟩, hq_min⟩ :=
    (hK.prod (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).exists_isMinOn
      (hKne.prod hSne) hq_cont
  obtain ⟨⟨z₂, ξ₂⟩, ⟨hz₂, hξ₂⟩, hq_max⟩ :=
    (hK.prod (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).exists_isMaxOn
      (hKne.prod hSne) hq_cont
  refine ⟨q (z₁, ξ₁), q (z₂, ξ₂), hGpos z₁ hz₁ ξ₁ hξ₁, hq_min ⟨hz₂, hξ₂⟩, fun z hz ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [map_zero]
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hunit : (‖ξ‖⁻¹ • ξ) ∈ S := mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hscal : q (z, ‖ξ‖⁻¹ • ξ) * ‖ξ‖ ^ 2 = ⟪G z ξ, ξ⟫_ℝ := by
      dsimp only [q]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      have hne : ‖ξ‖ ≠ 0 := hpos.ne'
      calc (‖ξ‖⁻¹ * (‖ξ‖⁻¹ * ⟪G z ξ, ξ⟫_ℝ)) * ‖ξ‖ ^ 2
          = ((‖ξ‖ * ‖ξ‖⁻¹) * (‖ξ‖ * ‖ξ‖⁻¹)) * ⟪G z ξ, ξ⟫_ℝ := by ring
        _ = ⟪G z ξ, ξ⟫_ℝ := by rw [mul_inv_cancel₀ hne, one_mul, one_mul]
    have hlo : q (z₁, ξ₁) ≤ q (z, ‖ξ‖⁻¹ • ξ) := hq_min (Set.mk_mem_prod hz hunit)
    have hhi : q (z, ‖ξ‖⁻¹ • ξ) ≤ q (z₂, ξ₂) := hq_max (Set.mk_mem_prod hz hunit)
    refine ⟨(mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖ξ‖)).trans_eq hscal,
      hscal.symm.trans_le (mul_le_mul_of_nonneg_right hhi (sq_nonneg ‖ξ‖))⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Uniform positivity of `chartDensityCoord` and uniform ellipticity of `chartMetricOpCoord` on
any compact subset of `chartTarget I hdim α`. -/
theorem exists_uniformBounds_chartMetricCoord {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    (α : M) {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (hKt : K ⊆ chartTarget I hdim α) :
    ∃ (m_ρ M_ρ m_G M_G : ℝ), 0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧
      (∀ z ∈ K, m_ρ ≤ chartDensityCoord I hdim α z ∧
        chartDensityCoord I hdim α z ≤ M_ρ) ∧
      (∀ z ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
        m_G * ‖ξ‖ ^ 2 ≤ ⟪chartMetricOpCoord I hdim α z ξ, ξ⟫_ℝ ∧
          ⟪chartMetricOpCoord I hdim α z ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, 1, 1, one_pos, le_rfl, one_pos, le_rfl,
      fun _ h ↦ h.elim, fun _ h _ ↦ h.elim⟩
  have hρc : ContinuousOn (chartDensityCoord I hdim α) K :=
    (contDiffOn_chartDensityCoord hdim α).continuousOn.mono hKt
  obtain ⟨z_min, hz_min, hρ_min⟩ := hK.exists_isMinOn hKne hρc
  obtain ⟨z_max, hz_max, hρ_max⟩ := hK.exists_isMaxOn hKne hρc
  have hmρ : 0 < chartDensityCoord I hdim α z_min :=
    chartDensityCoord_pos hdim α (hKt hz_min)
  obtain ⟨m_G, M_G, hmG, hGM, hG_bd⟩ := exists_quadBounds_on_compact hK hKne
    ((contDiffOn_chartMetricOpCoord hdim α).continuousOn.mono hKt) fun z hz ξ hξ ↦ by
      have hpd := posDef_chartMetricInv hdim α (hKt hz)
      have hξ_ne : (WithLp.ofLp ξ : Fin (d + 1) → ℝ) ≠ 0 := fun h0 ↦ by
        have hn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
        have hξ0 : ξ = 0 := by ext i; exact congrFun h0 i
        rw [hξ0, norm_zero] at hn; exact zero_ne_one hn
      have hdp := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hξ_ne
      have hq_eq : ⟪chartMetricOpCoord I hdim α z ξ, ξ⟫_ℝ =
          dotProduct (star ξ.ofLp) ((chartMetricInv I hdim α z).mulVec ξ.ofLp) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [chartMetricOpCoord_apply, star_trivial, Matrix.mulVec, dotProduct]
      rwa [hq_eq]
  exact ⟨chartDensityCoord I hdim α z_min, chartDensityCoord I hdim α z_max,
    m_G, M_G, hmρ, hρ_min hz_max, hmG, hGM, fun z hz ↦ ⟨hρ_min hz, hρ_max hz⟩, hG_bd⟩

end ChartMetricCoords

end CoordinateBridge

end TauCeti.Manifold

end
