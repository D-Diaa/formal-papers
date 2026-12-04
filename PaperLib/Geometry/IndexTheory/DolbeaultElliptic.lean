/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultChart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Chart Metric Weight, Coordinate Dolbeault Laplacian, and Elliptic Symbol Package

Connects the global Dolbeault Laplacian `Δ_q` on a compact complex manifold with a smooth
Hermitian metric to the Euclidean divergence-form operators of `DolbeaultSymbol.lean` in
holomorphic chart coordinates (`DolbeaultChart.lean`):

1. **Chart metric weight (`ChartMetric`)**: `haarScale`, `map_chartCoordCLE_addHaar`,
   `chartLiftForm`, `chartMetricOp`, `inner_chartMetricOp`, `isPosDefHermitian_chartMetricOp`,
   `contDiffOn_chartMetricOp`.
2. **Coordinate `∂bar^*` and `Δ_q` (`ChartIntegrals`)**:
   `dolbeaultL2Inner_eq_setIntegral_chartMetricOp`,
   `dolbeaultL2Inner_pushChartZeroQ_left`, `chartMetricOp_chartZeroQ_delBarAdj`,
   `chartMetricOp_chartZeroQ_dolbeaultLaplacian_zero`,
   `chartMetricOp_chartZeroQ_dolbeaultLaplacian_succ`.
3. **Blended elliptic symbols and flat-ball reduction (`BlendedAndFlat`)**:
   `blendMetricOp`, `exists_chartEllipticSymbol`, `chartMetricOp_eq_id_of_flat`, and
   `chartZeroQ_dolbeaultLaplacian_eq_flat`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set Topology
open scoped BesselPotentialSpace ComplexConjugate ContDiff InnerProductSpace Manifold
  RealInnerProductSpace SchwartzMap TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### Part 1: Chart metric weight `H_q(y)` and coordinate formulas for `∂bar^*` and `Δ_q` -/

section ChartMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The positive Jacobian factor converting `(Module.finBasis ℝ E).addHaar` on `E` to standard
Lebesgue volume on `CoordinateSpace (2 * n)` under `chartCoordCLE eE`. -/
def haarScale {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) : ℝ :=
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let L := chartCoordCLE eE
  let b' := (Module.finBasis ℝ E).map L.toLinearEquiv
  let o := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).reindex
    (finCongr (by rw [L.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]))
  |o.toBasis.det b'|⁻¹

theorem haarScale_pos {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) :
    0 < haarScale eE := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let L := chartCoordCLE eE
  let b' := (Module.finBasis ℝ E).map L.toLinearEquiv
  have hdim : 2 * n = Module.finrank ℝ E := by
    rw [L.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  let o := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).reindex (finCongr hdim)
  have hd : o.toBasis.det b' ≠ 0 := (o.toBasis.isUnit_det b').ne_zero
  exact inv_pos.mpr (abs_pos.mpr hd)

theorem map_chartCoordCLE_addHaar {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) :
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ : MeasurableSpace E := borel E
    let _ : BorelSpace E := ⟨rfl⟩
    Measure.map (chartCoordCLE eE) (Module.finBasis ℝ E).addHaar =
      (haarScale eE).toNNReal • (volume : Measure (CoordinateSpace (2 * n))) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let L := chartCoordCLE eE
  let b := Module.finBasis ℝ E
  let b' := b.map L.toLinearEquiv
  have hdim : 2 * n = Module.finrank ℝ E := by
    rw [L.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  let o := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).reindex (finCongr hdim)
  set d := o.toBasis.det b'
  have hd : d ≠ 0 := (o.toBasis.isUnit_det b').ne_zero
  have hvol : volume (parallelepiped b') = ENNReal.ofReal |d| := by
    rw [← o.addHaar_eq_volume, Measure.addHaar_parallelepiped]
  dsimp only
  change Measure.map L b.addHaar = (haarScale eE).toNNReal • volume
  rw [Module.Basis.map_addHaar, Module.Basis.addHaar_eq_iff, smul_apply,
    Module.Basis.coe_parallelepiped, hvol]
  change ENNReal.ofReal |d|⁻¹ * ENNReal.ofReal |d| = 1
  rw [← ENNReal.ofReal_mul (by positivity)]
  simp [hd]

/-- Lifts an element of the model fiber `↥(zeroQSubmodule n q)` to a complex alternating
`(0+q)`-form on `TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)`. -/
def chartLiftForm {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    (y : CoordinateSpace (2 * n)) (u : ↥(zeroQSubmodule n q)) :
    TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y) [⋀^Fin (0 + q)]→L[ℝ] ℂ :=
  ((castZeroAddForm q).symm (zeroQToForm n q u)).compContinuousLinearMap
    ((chartCoordCLE eE).toContinuousLinearMap.comp
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ
        (chartPt eE x₀ y)))

@[simp] theorem chartLiftForm_zero {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) (y : CoordinateSpace (2 * n)) :
    chartLiftForm eE x₀ q y 0 = 0 := by
  ext w; simp [chartLiftForm]

@[simp] theorem chartLiftForm_add {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) (y : CoordinateSpace (2 * n)) (u v : ↥(zeroQSubmodule n q)) :
    chartLiftForm eE x₀ q y (u + v) =
      chartLiftForm eE x₀ q y u + chartLiftForm eE x₀ q y v := by
  ext w; simp [chartLiftForm, map_add]

@[simp] theorem chartLiftForm_smul {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) (y : CoordinateSpace (2 * n)) (c : ℂ) (u : ↥(zeroQSubmodule n q)) :
    chartLiftForm eE x₀ q y (c • u) = c • chartLiftForm eE x₀ q y u := by
  ext w; simp [chartLiftForm, map_smul]

theorem chartLiftForm_chartZeroQ {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    chartLiftForm eE x₀ q y (chartZeroQ eE x₀ α y) = α.1.1 (chartPt eE x₀ y) := by
  have hp : chartPt eE x₀ y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet :=
    chartPt_mem_source eE x₀ hy
  rw [chartLiftForm, zeroQToForm_chartZeroQ eE x₀ α hy, LinearIsometryEquiv.symm_apply_apply,
    chartPullbackForm_eq_comp_chartTangentMap eE x₀ α.1.1 hy]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  simp only [Function.comp_apply, chartTangentMap_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  exact (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_continuousLinearMapAt
    (R := ℝ) hp (v i)

theorem chartLiftForm_injective {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    Function.Injective (chartLiftForm eE x₀ q y) := by
  intro u v huv
  have hp : chartPt eE x₀ y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet :=
    chartPt_mem_source eE x₀ hy
  have hform : zeroQToForm n q u = zeroQToForm n q v := by
    apply (castZeroAddForm q).symm.injective
    ext w
    have hw := congrArg (fun η ↦ η (fun i ↦ chartTangentMap eE x₀ y (w i))) huv
    have harg : (fun i ↦ ((chartCoordCLE eE).toContinuousLinearMap.comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ
          (chartPt eE x₀ y))) (chartTangentMap eE x₀ y (w i))) = w := by
      funext i
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        chartTangentMap_apply, Trivialization.continuousLinearMapAt_symmL _ hp,
        ContinuousLinearEquiv.apply_symm_apply]
    simp only [chartLiftForm, ContinuousAlternatingMap.compContinuousLinearMap_apply] at hw
    change ((castZeroAddForm q).symm (zeroQToForm n q u))
        (fun i ↦ ((chartCoordCLE eE).toContinuousLinearMap.comp
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ
            (chartPt eE x₀ y))) (chartTangentMap eE x₀ y (w i))) =
      ((castZeroAddForm q).symm (zeroQToForm n q v))
        (fun i ↦ ((chartCoordCLE eE).toContinuousLinearMap.comp
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ
            (chartPt eE x₀ y))) (chartTangentMap eE x₀ y (w i))) at hw
    rwa [harg] at hw
  rw [← formToZeroQ_zeroQToForm n q u, ← formToZeroQ_zeroQToForm n q v, hform]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The chart metric weight `H_q(y) : ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q)`,
defined so that `⟪u, H_q(y) v⟫_ℂ = haarScale eE * chartVolumeDensity x₀ (chartPt y) *
hermitianFormInner (chartLiftForm y u) (chartLiftForm y v)`. -/
def chartMetricOp {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    (y : CoordinateSpace (2 * n)) :
    ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q) :=
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let b := stdOrthonormalBasis ℂ ↥(zeroQSubmodule n q)
  let ρ : ℂ :=
    ((haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) : ℝ) : ℂ)
  ∑ i, ∑ j, (ρ * hermitianFormInner (TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)) (0 + q)
      (chartLiftForm eE x₀ q y (b i)) (chartLiftForm eE x₀ q y (b j))) •
    (innerSL ℂ (b j)).smulRight (b i)

theorem inner_chartMetricOp {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (q : ℕ) (y : CoordinateSpace (2 * n)) (u v : ↥(zeroQSubmodule n q)) :
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    ⟪u, chartMetricOp eE x₀ q y v⟫_ℂ =
      ((haarScale eE *
          chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) : ℝ) : ℂ) *
        hermitianFormInner (TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)) (0 + q)
          (chartLiftForm eE x₀ q y u) (chartLiftForm eE x₀ q y v) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let b := stdOrthonormalBasis ℂ ↥(zeroQSubmodule n q)
  let ρ : ℂ :=
    ((haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) : ℝ) : ℂ)
  let liftL : ↥(zeroQSubmodule n q) →ₗ[ℂ]
      TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y) [⋀^Fin (0 + q)]→L[ℝ] ℂ :=
    { toFun := chartLiftForm eE x₀ q y
      map_add' := chartLiftForm_add eE x₀ q y
      map_smul' := chartLiftForm_smul eE x₀ q y }
  have hlift_sum (w : ↥(zeroQSubmodule n q)) :
      chartLiftForm eE x₀ q y w =
        ∑ i, ⟪b i, w⟫_ℂ • chartLiftForm eE x₀ q y (b i) := by
    conv_lhs => rw [← b.sum_repr' w]
    exact (map_sum liftL _ _).trans (Finset.sum_congr rfl fun i _ ↦ liftL.map_smul _ _)
  have hLHS : ⟪u, chartMetricOp eE x₀ q y v⟫_ℂ =
      ∑ i, ∑ j, ⟪u, b i⟫_ℂ * (ρ *
        hermitianFormInner (TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)) (0 + q)
          (chartLiftForm eE x₀ q y (b i)) (chartLiftForm eE x₀ q y (b j)) *
        ⟪b j, v⟫_ℂ) := by
    simp only [chartMetricOp, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  dsimp only
  rw [hLHS, hlift_sum u, hlift_sum v, hermitianFormInner_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hermitianFormInner_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hermitianFormInner_smul_left, hermitianFormInner_smul_right, inner_conj_symm]
  ring

theorem isPosDefHermitian_chartMetricOp {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    IsPosDefHermitian (chartMetricOp eE x₀ q y) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [isPosDefHermitian_iff]
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp only [ContinuousLinearMap.coe_coe]
    rw [← inner_conj_symm, inner_chartMetricOp, inner_chartMetricOp, map_mul, Complex.conj_ofReal,
      hermitianFormInner_conj_symm]
  · intro v hv
    rw [inner_chartMetricOp, hermitianFormInner_self_eq_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    have hρ : 0 < haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) :=
      mul_pos (haarScale_pos eE)
        (chartVolumeDensity_pos (I := 𝓘(ℝ, E)) x₀ (chartPt_mem_source eE x₀ hy))
    have hnorm : 0 < hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)) (0 + q)
        (chartLiftForm eE x₀ q y v) := by
      refine lt_of_le_of_ne (hermitianFormNormSq_nonneg _) ?_
      intro h0
      have hz := hermitianFormNormSq_eq_zero.mp h0.symm
      have hv0 : chartLiftForm eE x₀ q y v = chartLiftForm eE x₀ q y 0 := by
        rw [hz]; ext w; simp [chartLiftForm]
      exact hv (chartLiftForm_injective eE x₀ q hy hv0)
    exact mul_pos hρ hnorm

theorem contDiffOn_chartMetricOp [T2Space M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ) :
    ContDiffOn ℝ ∞ (chartMetricOp eE x₀ q) (chartDomain eE x₀) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hρ : ContDiffOn ℝ ∞ (fun y ↦
      ((haarScale eE *
        chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) : ℝ) : ℂ))
      (chartDomain eE x₀) := by
    have hd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (chartVolumeDensity (I := 𝓘(ℝ, E)) x₀)
        (chartAt E x₀).source :=
      contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) x₀
    have hcomp : ContMDiffOn 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ) ∞
        (fun y ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y))
        (chartDomain eE x₀) :=
      hd.comp (contMDiffOn_chartPt eE x₀) (fun _ hy ↦ chartPt_mem_source eE x₀ hy)
    have hcd : ContDiffOn ℝ ∞
        (fun y ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y))
        (chartDomain eE x₀) :=
      contMDiffOn_iff_contDiffOn.mp hcomp
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hcd)
  have hpair (u v : ↥(zeroQSubmodule n q)) : ContDiffOn ℝ ∞
      (fun y ↦ hermitianFormInner (TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)) (0 + q)
        (chartLiftForm eE x₀ q y u) (chartLiftForm eE x₀ q y v)) (chartDomain eE x₀) := by
    intro y hy
    obtain ⟨σ, hσ_cd, hσ_one, hσ_supp, hσ_sub, -⟩ :=
      isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset
        (I := 𝓘(ℝ, CoordinateSpace (2 * n))) (isOpen_chartDomain eE x₀)
        (singleton_subset_iff.mpr hy)
    have hσ_diff : ContDiff ℝ ∞ σ := contMDiff_iff_contDiff.mp hσ_cd
    let gu : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) := fun z ↦ (σ z : ℂ) • u
    let gv : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) := fun z ↦ (σ z : ℂ) • v
    have hgu_cd : ContDiff ℝ ∞ gu :=
      (Complex.ofRealCLM.contDiff.comp hσ_diff).smul contDiff_const
    have hgv_cd : ContDiff ℝ ∞ gv :=
      (Complex.ofRealCLM.contDiff.comp hσ_diff).smul contDiff_const
    have hgu_supp : HasCompactSupport gu :=
      hσ_supp.mono (Function.support_subset_iff'.mpr fun z hz ↦ by
        simp [gu, Function.notMem_support.mp hz])
    have hgv_supp : HasCompactSupport gv :=
      hσ_supp.mono (Function.support_subset_iff'.mpr fun z hz ↦ by
        simp [gv, Function.notMem_support.mp hz])
    have hgu_sub : tsupport gu ⊆ chartDomain eE x₀ :=
      (closure_mono (Function.support_subset_iff'.mpr fun z hz ↦ by
        simp [gu, Function.notMem_support.mp hz])).trans hσ_sub
    have hgv_sub : tsupport gv ⊆ chartDomain eE x₀ :=
      (closure_mono (Function.support_subset_iff'.mpr fun z hz ↦ by
        simp [gv, Function.notMem_support.mp hz])).trans hσ_sub
    let αu := pushChartZeroQ eE x₀ gu hgu_cd hgu_supp hgu_sub
    let αv := pushChartZeroQ eE x₀ gv hgv_cd hgv_supp hgv_sub
    have hglobal : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        (fun x ↦ hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) (0 + q)
          (αu.1.1 x) (αv.1.1 x)) :=
      IsSmoothForm.contMDiff_hermitianFormInner
    have hloc : ContDiffOn ℝ ∞
        (fun z ↦ hermitianFormInner (TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ z)) (0 + q)
          (αu.1.1 (chartPt eE x₀ z)) (αv.1.1 (chartPt eE x₀ z))) (chartDomain eE x₀) :=
      contMDiffOn_iff_contDiffOn.mp
        ((hglobal.contMDiffOn (s := univ)).comp (contMDiffOn_chartPt eE x₀)
          (fun _ _ ↦ mem_univ _))
    have hnhds : ∀ᶠ z in 𝓝 y, z ∈ chartDomain eE x₀ ∧ σ z = 1 :=
      ((isOpen_chartDomain eE x₀).eventually_mem hy).and
        (by simpa [nhdsSet_singleton] using hσ_one)
    refine (hloc.contDiffAt ((isOpen_chartDomain eE x₀).mem_nhds hy)).congr_of_eventuallyEq
      (hnhds.mono fun z ⟨hz, hσz⟩ ↦ ?_) |>.contDiffWithinAt
    dsimp only
    rw [← chartLiftForm_chartZeroQ eE x₀ αu hz, ← chartLiftForm_chartZeroQ eE x₀ αv hz,
      chartZeroQ_pushChartZeroQ eE x₀ hgu_cd hgu_supp hgu_sub hz,
      chartZeroQ_pushChartZeroQ eE x₀ hgv_cd hgv_supp hgv_sub hz]
    simp [gu, gv, hσz]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  exact (hρ.mul (hpair _ _)).smul contDiffOn_const

section ChartIntegrals

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [T2Space M] in
/-- **Exact `L²` inner-product representation in a chart**: if `α` is supported in
`(chartAt E x₀).source`, then `⟨α, β⟩_{L²(M)}` equals
`∫_{chartDomain} ⟪chartZeroQ α, H_q chartZeroQ β⟫`. -/
theorem dolbeaultL2Inner_eq_setIntegral_chartMetricOp {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    (hsupp : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ) α.1.1 ⊆
      (chartAt E x₀).source) :
    dolbeaultL2Inner (0 + q) α.1 β.1 =
      ∫ y in chartDomain eE x₀,
        ⟪chartZeroQ eE x₀ α y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y)⟫_ℂ := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
  have hzero : ∀ x ∉ (chartAt E x₀).source,
      hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) (0 + q) (α.1.1 x) (β.1.1 x) = 0 := by
    intro x hx
    have hαx : α.1.1 x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupp h))
    rw [hαx, hermitianFormInner_zero_left]
  rw [dolbeaultL2Inner_eq_integral, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    dolbeaultMeasure_def]
  rw [setIntegral_riemannianVolume_of_subset Subset.rfl (chartAt E x₀).open_source.measurableSet]
  have himg : extChartAt 𝓘(ℝ, E) x₀ '' (chartAt E x₀).source =
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa [extChartAt_source] using (extChartAt 𝓘(ℝ, E) x₀).image_source_eq_target
  rw [himg]
  let L := chartCoordCLE eE
  have hpre : L ⁻¹' chartDomain eE x₀ = (extChartAt 𝓘(ℝ, E) x₀).target := by
    ext z; simp [mem_chartDomain_iff, L]
  have hmap : Measure.map L (Module.finBasis ℝ E).addHaar =
      (haarScale eE).toNNReal • (volume : Measure (CoordinateSpace (2 * n))) :=
    map_chartCoordCLE_addHaar eE
  have hset_int := L.toHomeomorph.measurableEmbedding.setIntegral_map
    (μ := (Module.finBasis ℝ E).addHaar)
    (fun y : CoordinateSpace (2 * n) ↦
      chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) •
        hermitianFormInner (TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)) (0 + q)
          (α.1.1 (chartPt eE x₀ y)) (β.1.1 (chartPt eE x₀ y)))
    (chartDomain eE x₀)
  change (∫ y in chartDomain eE x₀, _ ∂Measure.map L (Module.finBasis ℝ E).addHaar) =
    ∫ x in L ⁻¹' chartDomain eE x₀, _ ∂(Module.finBasis ℝ E).addHaar at hset_int
  rw [hmap, hpre] at hset_int
  have hL_eq :
      (∫ z in (extChartAt 𝓘(ℝ, E) x₀).target,
        chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm z) •
          hermitianFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm z))
            (0 + q) (α.1.1 ((extChartAt 𝓘(ℝ, E) x₀).symm z))
            (β.1.1 ((extChartAt 𝓘(ℝ, E) x₀).symm z))
          ∂(Module.finBasis ℝ E).addHaar) =
      ∫ y in chartDomain eE x₀,
        chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ (chartPt eE x₀ y) •
          hermitianFormInner (TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y)) (0 + q)
            (α.1.1 (chartPt eE x₀ y)) (β.1.1 (chartPt eE x₀ y))
          ∂((haarScale eE).toNNReal • volume) := by
    rw [hset_int]
    refine setIntegral_congr_fun (by
      simpa [extChartAt] using (chartAt E x₀).open_target.measurableSet) fun z _ ↦ ?_
    have hz' : chartPt eE x₀ (L.toHomeomorph z) = (extChartAt 𝓘(ℝ, E) x₀).symm z := by
      simp [chartPt_def, L, extChartAt]
    rw [hz']
  rw [hL_eq, Measure.restrict_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, Real.coe_toNNReal _ (haarScale_pos eE).le, ← integral_smul]
  refine setIntegral_congr_fun (isOpen_chartDomain eE x₀).measurableSet fun y hy ↦ ?_
  rw [inner_chartMetricOp, chartLiftForm_chartZeroQ eE x₀ α hy,
    chartLiftForm_chartZeroQ eE x₀ β hy, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_mul, mul_assoc]

/-- `L²` inner product of `pushChartZeroQ g` with any global smooth `(0, q)`-form `β`. -/
theorem dolbeaultL2Inner_pushChartZeroQ_left {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    {g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)}
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ chartDomain eE x₀)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    dolbeaultL2Inner (0 + q) (pushChartZeroQ eE x₀ g hg hg_supp hg_sub).1 β.1 =
      ∫ y, ⟪g y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y)⟫_ℂ := by
  have hsupp : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ)
      (pushChartZeroQ eE x₀ g hg hg_supp hg_sub).1.1 ⊆ (chartAt E x₀).source := by
    refine (tsupport_pushChartZeroQ_subset eE x₀ hg hg_supp hg_sub).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact chartPt_mem_source eE x₀ (hg_sub hy)
  rw [dolbeaultL2Inner_eq_setIntegral_chartMetricOp eE x₀ _ β hsupp]
  have hzero : ∀ y ∉ chartDomain eE x₀,
      ⟪g y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y)⟫_ℂ = 0 := by
    intro y hy
    have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hg_sub h))
    rw [hgy, inner_zero_left]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine setIntegral_congr_fun (isOpen_chartDomain eE x₀).measurableSet fun y hy ↦ ?_
  rw [chartZeroQ_pushChartZeroQ eE x₀ hg hg_supp hg_sub hy]

private theorem eq_of_integral_inner_eq_on_open {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {U : Set (CoordinateSpace m)}
    (hU : IsOpen U) {F G : CoordinateSpace m → V}
    (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (hint : ∀ (g : CoordinateSpace m → V) (_ : ContDiff ℝ ∞ g) (_ : HasCompactSupport g)
      (_ : tsupport g ⊆ U), ∫ y, ⟪g y, F y⟫_ℂ = ∫ y, ⟪g y, G y⟫_ℂ)
    {y : CoordinateSpace m} (hy : y ∈ U) : F y = G y := by
  by_contra hne
  set v : V := F y - G y
  have hv_pos : 0 < (⟪v, F y - G y⟫_ℂ).re := by
    have : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) v)
    rw [this]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hcont : ContinuousOn (fun z ↦ (⟪v, F z - G z⟫_ℂ).re) U :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.inner (hF.sub hG))
  let W : Set (CoordinateSpace m) := U ∩ {z | 0 < (⟪v, F z - G z⟫_ℂ).re}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hzpos⟩
    have hca : ContinuousAt (fun w ↦ (⟪v, F w - G w⟫_ℂ).re) z :=
      hcont.continuousAt (hU.mem_nhds hzU)
    exact Filter.inter_mem (hU.mem_nhds hzU) (hca.eventually (isOpen_Ioi.mem_nhds hzpos))
  obtain ⟨ρ, hρ_cd, hρ_one, hρ_supp, hρ_sub, hρ_Icc⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, CoordinateSpace m)) hW_open (singleton_subset_iff.mpr ⟨hy, hv_pos⟩)
  have hρ_diff : ContDiff ℝ ∞ ρ := contMDiff_iff_contDiff.mp hρ_cd
  let g : CoordinateSpace m → V := fun z ↦ (ρ z : ℂ) • v
  have hg_cd : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp hρ_diff).smul contDiff_const
  have hg_supp : HasCompactSupport g :=
    hρ_supp.mono (Function.support_subset_iff'.mpr fun z hz ↦ by
      simp [g, Function.notMem_support.mp hz])
  have hg_sub : tsupport g ⊆ U := by
    refine (closure_mono (Function.support_subset_iff'.mpr fun z hz ↦ ?_)).trans
      (hρ_sub.trans inter_subset_left)
    simp [g, Function.notMem_support.mp hz]
  have hint_inner {H : CoordinateSpace m → V} (hH : ContinuousOn H U) :
      Integrable (fun z ↦ ⟪g z, H z⟫_ℂ) := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hg_supp.mono (Function.support_subset_iff'.mpr fun z hz ↦ by
        simp [Function.notMem_support.mp hz]))
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ U
    · exact hg_cd.continuous.continuousAt.inner (hH.continuousAt (hU.mem_nhds hz))
    · have hnot : z ∉ tsupport g := fun h ↦ hz (hg_sub h)
      exact (continuousAt_const (y := (0 : ℂ))).congr
        ((notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw ↦ by
          change g w = 0 at hw; simp [hw])
  have hsub_zero : ∫ z, ⟪g z, F z - G z⟫_ℂ = 0 := by
    simp_rw [inner_sub_right]
    rw [integral_sub (hint_inner hF) (hint_inner hG), hint g hg_cd hg_supp hg_sub, sub_self]
  let h : CoordinateSpace m → ℝ := fun z ↦ ρ z * (⟪v, F z - G z⟫_ℂ).re
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ U
    · exact hρ_diff.continuous.continuousAt.mul (hcont.continuousAt (hU.mem_nhds hz))
    · have hnot : z ∉ tsupport ρ := fun h' ↦ hz ((hρ_sub h').1)
      exact (continuousAt_const (y := (0 : ℝ))).congr
        ((notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw ↦ by
          change ρ w = 0 at hw; simp [h, hw])
  have hh_nonneg : ∀ z, 0 ≤ h z := by
    intro z
    by_cases hz : z ∈ W
    · exact mul_nonneg (hρ_Icc z).1 hz.2.le
    · have hnot : z ∉ tsupport ρ := fun h' ↦ hz (hρ_sub h')
      simp [h, image_eq_zero_of_notMem_tsupport hnot]
  have hh_int : Integrable h :=
    hh_cont.integrable_of_hasCompactSupport
      (hρ_supp.mono (Function.support_subset_iff'.mpr fun z hz ↦ by
        simp [h, Function.notMem_support.mp hz]))
  have hre_eq : ∫ z, h z = 0 := by
    have h1 := congrArg Complex.re hsub_zero
    have hint_sub : Integrable (fun z ↦ ⟪g z, F z - G z⟫_ℂ) := hint_inner (hF.sub hG)
    rw [Complex.zero_re, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_sub] at h1
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [h, g, Complex.reCLM_apply, inner_smul_left, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hh_pos_y : 0 < h y := by
    have hρy : ρ y = 1 :=
      (by simpa [nhdsSet_singleton] using hρ_one : ∀ᶠ z in 𝓝 y, ρ z = 1).self_of_nhds
    simpa [h, hρy] using hv_pos
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hh_cont hh_int hh_nonneg hh_pos_y.ne'
  linarith

/-- **Exact coordinate formula for `∂bar^*`**: on `chartDomain eE x₀`,
`H_q(y) (chartZeroQ (∂bar^* β) y) =
  - ∑_j modelInterior e_j (∂_j (H_{q+1} · chartZeroQ β) y)`. -/
theorem chartMetricOp_chartZeroQ_delBarAdj
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1))
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    chartMetricOp eE x₀ q y (chartZeroQ eE x₀ (delBarAdj q β) y) =
      - ∑ j : Fin (2 * n), modelInterior n q (EuclideanSpace.single j 1)
        (coordinateDeriv [j]
          (fun z ↦ chartMetricOp eE x₀ (q + 1) z (chartZeroQ eE x₀ β z)) y) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let F : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) :=
    fun z ↦ chartMetricOp eE x₀ q z (chartZeroQ eE x₀ (delBarAdj q β) z)
  let Hβ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1)) :=
    fun z ↦ chartMetricOp eE x₀ (q + 1) z (chartZeroQ eE x₀ β z)
  let G : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) :=
    fun z ↦ - ∑ j : Fin (2 * n), modelInterior n q (EuclideanSpace.single j 1)
      (coordinateDeriv [j] Hβ z)
  have hHβ_cd : ContDiffOn ℝ ∞ Hβ (chartDomain eE x₀) :=
    ((ContinuousLinearMap.restrictScalarsL ℂ ↥(zeroQSubmodule n (q + 1))
        ↥(zeroQSubmodule n (q + 1)) ℝ ℝ).contDiff.comp_contDiffOn
      (contDiffOn_chartMetricOp eE x₀ (q + 1))).clm_apply (contDiffOn_chartZeroQ eE x₀ β)
  have hF_cont : ContinuousOn F (chartDomain eE x₀) :=
    (((ContinuousLinearMap.restrictScalarsL ℂ ↥(zeroQSubmodule n q)
        ↥(zeroQSubmodule n q) ℝ ℝ).contDiff.comp_contDiffOn
      (contDiffOn_chartMetricOp eE x₀ q)).clm_apply
      (contDiffOn_chartZeroQ eE x₀ (delBarAdj q β))).continuousOn
  have hG_cont : ContinuousOn G (chartDomain eE x₀) := by
    refine ContinuousOn.neg (continuousOn_finsetSum _ fun j _ ↦ ?_)
    refine (modelInterior n q (EuclideanSpace.single j 1)).continuous.comp_continuousOn ?_
    intro z hz
    have hcd := (hHβ_cd.contDiffAt ((isOpen_chartDomain eE x₀).mem_nhds hz)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    have hcd' : ContinuousAt (coordinateDeriv [j] Hβ) z := by
      have hf := hcd.continuousAt_fderiv (by simp)
      refine (ContinuousLinearMap.apply ℝ ↥(zeroQSubmodule n (q + 1))
        (EuclideanSpace.single j 1)).continuous.continuousAt.comp hf |>.congr ?_
      filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hz] with w _
      simp [coordinateDeriv_cons, coordinateDeriv_nil]
    exact hcd'.continuousWithinAt
  refine eq_of_integral_inner_eq_on_open (isOpen_chartDomain eE x₀) hF_cont hG_cont
    (fun g hg hg_supp hg_sub ↦ ?_) hy
  let α := pushChartZeroQ eE x₀ g hg hg_supp hg_sub
  obtain ⟨χ, hχ_cd, hχ_one, hχ_supp, hχ_sub, -⟩ :=
    hg_supp.exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, CoordinateSpace (2 * n))) (isOpen_chartDomain eE x₀) hg_sub
  have hχ_diff : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp hχ_cd
  let u : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1)) :=
    fun z ↦ (χ z : ℂ) • Hβ z
  have hu_cd : ContDiff ℝ 1 u := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ chartDomain eE x₀
    · exact (((Complex.ofRealCLM.contDiff.comp hχ_diff).contDiffAt).smul
        (hHβ_cd.contDiffAt ((isOpen_chartDomain eE x₀).mem_nhds hz))).of_le (by simp)
    · have hnot : z ∉ tsupport χ := fun h ↦ hz (hχ_sub h)
      exact (contDiffAt_const (c := (0 : ↥(zeroQSubmodule n (q + 1))))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw ↦ by
          change χ w = 0 at hw; simp [u, hw])
  have hsupp_dα : _root_.tsupport (α := E [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ)
      ((ofComplexManifold E M).delBarType 0 q α).1.1 ⊆ (chartAt E x₀).source := by
    refine (tsupport_delBarType_subset α).trans
      ((tsupport_pushChartZeroQ_subset eE x₀ hg hg_supp hg_sub).trans ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact chartPt_mem_source eE x₀ (hg_sub hz)
  have h1 : ∫ z, ⟪g z, F z⟫_ℂ = dolbeaultL2Inner (0 + q) α.1 (delBarAdj q β).1 :=
    (dolbeaultL2Inner_pushChartZeroQ_left eE x₀ hg hg_supp hg_sub (delBarAdj q β)).symm
  rw [h1, ← dolbeaultL2Inner_delBarType_eq_delBarAdj hJ_iso α β,
    dolbeaultL2Inner_eq_setIntegral_chartMetricOp eE x₀ _ β hsupp_dα]
  have h2 :
      (∫ z in chartDomain eE x₀,
        ⟪chartZeroQ eE x₀ ((ofComplexManifold E M).delBarType 0 q α) z, Hβ z⟫_ℂ) =
      ∫ z, ⟪∑ j : Fin (2 * n), modelWedge n q (EuclideanSpace.single j 1)
        (coordinateDeriv [j] g z), u z⟫_ℂ := by
    have hzero : ∀ z ∉ chartDomain eE x₀,
        ⟪∑ j : Fin (2 * n), modelWedge n q (EuclideanSpace.single j 1)
          (coordinateDeriv [j] g z), u z⟫_ℂ = 0 := by
      intro z hz
      have hnot : z ∉ tsupport χ := fun h ↦ hz (hχ_sub h)
      simp [u, image_eq_zero_of_notMem_tsupport hnot]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine setIntegral_congr_fun (isOpen_chartDomain eE x₀).measurableSet fun z hz ↦ ?_
    rw [chartZeroQ_delBarType eE x₀ α hz]
    have hev_g : chartZeroQ eE x₀ α =ᶠ[𝓝 z] g := by
      filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hz] with w hw
      exact chartZeroQ_pushChartZeroQ eE x₀ hg hg_supp hg_sub hw
    have hcd_eq (j : Fin (2 * n)) : coordinateDeriv [j] (chartZeroQ eE x₀ α) z =
        coordinateDeriv [j] g z := (hev_g.coordinateDeriv [j]).eq_of_nhds
    simp_rw [hcd_eq]
    by_cases hzg : z ∈ tsupport g
    · have hχz : χ z = 1 :=
        mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ_one z hzg)
      simp [u, hχz]
    · have hdg : ∀ j : Fin (2 * n), coordinateDeriv [j] g z = 0 := fun j ↦ by
        have h0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hzg
        rw [(h0.coordinateDeriv [j]).eq_of_nhds, coordinateDeriv_zero]; rfl
      simp [hdg]
  rw [h2]
  simp_rw [sum_inner, inner_modelWedge]
  have hint_j (j : Fin (2 * n)) :
      Integrable (fun z ↦ ⟪coordinateDeriv [j] g z,
        modelInterior n q (EuclideanSpace.single j 1) (u z)⟫_ℂ) := by
    have hcd_g : ContDiff ℝ ∞ (coordinateDeriv [j] g) :=
      hg.coordinateDeriv_of_le [j] (by simp)
    have hsupp_dj : HasCompactSupport (coordinateDeriv [j] g) :=
      HasCompactSupport.of_support_subset_isCompact hg_supp fun z hz ↦ by
        by_contra hnot
        have h0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        exact hz (by rw [(h0.coordinateDeriv [j]).eq_of_nhds, coordinateDeriv_zero]; rfl)
    exact (hcd_g.continuous.inner
      ((modelInterior n q (EuclideanSpace.single j 1)).continuous.comp hu_cd.continuous))
        |>.integrable_of_hasCompactSupport
          (hsupp_dj.mono (Function.support_subset_iff'.mpr fun z hz ↦ by
            simp [Function.notMem_support.mp hz]))
  rw [integral_finsetSum _ fun j _ ↦ hint_j j]
  have hibp (j : Fin (2 * n)) :
      (∫ z, ⟪coordinateDeriv [j] g z,
        modelInterior n q (EuclideanSpace.single j 1) (u z)⟫_ℂ) =
      ∫ z, ⟪g z, -(modelInterior n q (EuclideanSpace.single j 1)
        (coordinateDeriv [j] u z))⟫_ℂ := by
    have h := integral_inner_coordinateDeriv_eq_neg (hg.of_le (by simp))
      (((modelInterior n q (EuclideanSpace.single j 1)).restrictScalars ℝ).contDiff.comp hu_cd)
      (Or.inl hg_supp) j
    have h' : (∫ z, ⟪coordinateDeriv [j] g z,
        modelInterior n q (EuclideanSpace.single j 1) (u z)⟫_ℂ) =
        - ∫ z, ⟪g z, coordinateDeriv [j]
          (fun w ↦ modelInterior n q (EuclideanSpace.single j 1) (u w)) z⟫_ℂ := by
      rw [← neg_eq_iff_eq_neg]; exact h.symm
    rw [h', ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← inner_neg_right]
    congr 2
    exact ((modelInterior n q (EuclideanSpace.single j 1)).restrictScalars ℝ)
      |>.coordinateDeriv_comp_left [j] hu_cd z
  simp_rw [hibp]
  have hint_r (j : Fin (2 * n)) :
      Integrable (fun z ↦ ⟪g z,
        -(modelInterior n q (EuclideanSpace.single j 1) (coordinateDeriv [j] u z))⟫_ℂ) := by
    have hcd_u : ContDiff ℝ 0 (coordinateDeriv [j] u) :=
      hu_cd.coordinateDeriv_of_le [j] (by norm_num)
    exact (hg.continuous.inner
      ((modelInterior n q (EuclideanSpace.single j 1)).continuous.comp hcd_u.continuous).neg)
        |>.integrable_of_hasCompactSupport
          (hg_supp.mono (Function.support_subset_iff'.mpr fun z hz ↦ by
            simp [Function.notMem_support.mp hz]))
  rw [← integral_finsetSum _ fun j _ ↦ hint_r j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hzg : z ∈ tsupport g
  · have hu_ev : u =ᶠ[𝓝 z] Hβ := by
      filter_upwards [mem_nhdsSet_iff_forall.mp hχ_one z hzg] with w hw
      simp [u, hw]
    simp_rw [← inner_sum, Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hu_ev.coordinateDeriv [j]).eq_of_nhds]
  · have hgz : g z = 0 := image_eq_zero_of_notMem_tsupport hzg
    simp [hgz]

/-- **Exact coordinate formula for `Δ_0`**: on `chartDomain eE x₀`,
`H_0(y) (chartZeroQ (Δ_0 α) y) = modelLaplacianOpZero H_1 (chartZeroQ α) y`. -/
theorem chartMetricOp_chartZeroQ_dolbeaultLaplacian_zero
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 0)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    chartMetricOp eE x₀ 0 y (chartZeroQ eE x₀ (dolbeaultLaplacian 0 α) y) =
      modelLaplacianOpZero (chartMetricOp eE x₀ 1) (chartZeroQ eE x₀ α) y := by
  rw [dolbeaultLaplacian_zero, chartMetricOp_chartZeroQ_delBarAdj hJ_iso eE x₀ _ hy,
    modelLaplacianOpZero_def, divFormOp_def, ContinuousLinearMap.id_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjoint_modelWedge]
  congr 1
  have hev : (fun z ↦ chartMetricOp eE x₀ 1 z
      (chartZeroQ eE x₀ ((ofComplexManifold E M).delBarType 0 0 α) z)) =ᶠ[𝓝 y]
      fun z ↦ chartMetricOp eE x₀ 1 z (∑ k : Fin (2 * n),
        modelWedge n 0 (EuclideanSpace.single k 1)
          (coordinateDeriv [k] (fun w ↦ chartZeroQ eE x₀ α w) z)) := by
    filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hy] with z hz
    rw [chartZeroQ_delBarType eE x₀ α hz]
  exact (hev.coordinateDeriv [j]).eq_of_nhds

/-- **Exact coordinate formula for `Δ_{q+1}`**: on `chartDomain eE x₀`,
`H_{q+1}(y) (chartZeroQ (Δ_{q+1} α) y) =
  modelLaplacianOpSucc q H_q H_{q+1} H_{q+2} (chartZeroQ α) y`. -/
theorem chartMetricOp_chartZeroQ_dolbeaultLaplacian_succ
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1))
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀) :
    chartMetricOp eE x₀ (q + 1) y (chartZeroQ eE x₀ (dolbeaultLaplacian (q + 1) α) y) =
      modelLaplacianOpSucc q (chartMetricOp eE x₀ q) (chartMetricOp eE x₀ (q + 1))
        (chartMetricOp eE x₀ (q + 2)) (chartZeroQ eE x₀ α) y := by
  rw [dolbeaultLaplacian_succ, chartZeroQ_add, map_add, modelLaplacianOpSucc_def]
  congr 1
  · rw [chartMetricOp_chartZeroQ_delBarAdj hJ_iso eE x₀ _ hy, divFormOp_def,
      ContinuousLinearMap.id_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjoint_modelWedge]
    congr 1
    have hev : (fun z ↦ chartMetricOp eE x₀ (q + 2) z
        (chartZeroQ eE x₀ ((ofComplexManifold E M).delBarType 0 (q + 1) α) z)) =ᶠ[𝓝 y]
        fun z ↦ chartMetricOp eE x₀ (q + 2) z (∑ k : Fin (2 * n),
          modelWedge n (q + 1) (EuclideanSpace.single k 1)
            (coordinateDeriv [k] (fun w ↦ chartZeroQ eE x₀ α w) z)) := by
      filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hy] with z hz
      rw [chartZeroQ_delBarType eE x₀ α hz]
    exact (hev.coordinateDeriv [j]).eq_of_nhds
  · rw [chartZeroQ_delBarType eE x₀ (delBarAdj q α) hy, divFormOp_def]
    have hneg_sum :
        (∑ j : Fin (2 * n), modelWedge n q (EuclideanSpace.single j 1)
          (coordinateDeriv [j] (chartZeroQ eE x₀ (delBarAdj q α)) y)) =
        - ∑ j : Fin (2 * n), (ContinuousLinearMap.adjoint
            (modelInterior n q (EuclideanSpace.single j 1)))
          (coordinateDeriv [j] (fun z ↦ (chartMetricOp eE x₀ q z).inverse
            (∑ k : Fin (2 * n), modelInterior n q (EuclideanSpace.single k 1)
              (coordinateDeriv [k] (fun w ↦ chartMetricOp eE x₀ (q + 1) w
                (chartZeroQ eE x₀ α w)) z))) y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [adjoint_modelInterior, ← map_neg]
      congr 1
      have hev : chartZeroQ eE x₀ (delBarAdj q α) =ᶠ[𝓝 y]
          -(fun z ↦ (chartMetricOp eE x₀ q z).inverse
            (∑ k : Fin (2 * n), modelInterior n q (EuclideanSpace.single k 1)
              (coordinateDeriv [k] (fun w ↦ chartMetricOp eE x₀ (q + 1) w
                (chartZeroQ eE x₀ α w)) z))) := by
        filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hy] with z hz
        have hpos := isPosDefHermitian_chartMetricOp eE x₀ q hz
        have h1 := hpos.isInvertible.inverse_apply_self (chartZeroQ eE x₀ (delBarAdj q α) z)
        rw [← h1, chartMetricOp_chartZeroQ_delBarAdj hJ_iso eE x₀ α hz, map_neg]
        rfl
      rw [(hev.coordinateDeriv [j]).eq_of_nhds, coordinateDeriv_neg, Pi.neg_apply]
    rw [hneg_sum, map_neg]

end ChartIntegrals

end ChartMetric

/-! ### Part 2: Blended global elliptic chart symbols and flat-ball reduction -/

section BlendedAndFlat

private theorem divFormOp_continuous {m : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (P : Fin m → V →L[ℂ] W) {Mop : CoordinateSpace m → W →L[ℂ] W}
    (hMop : ContDiff ℝ ∞ Mop) {Kop : CoordinateSpace m → V →L[ℂ] V}
    (hKop : ContDiff ℝ ∞ Kop) {v : CoordinateSpace m → V} (hv : ContDiff ℝ ∞ v) :
    Continuous (divFormOp P Mop Kop v) := by
  have hKv : ContDiff ℝ ∞ (fun w ↦ Kop w (v w)) :=
    ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp hKop).clm_apply hv
  have hinner : ContDiff ℝ 1 (fun z ↦ Mop z (∑ k : Fin m,
      P k (coordinateDeriv [k] (fun w ↦ Kop w (v w)) z))) :=
    ((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).contDiff.comp
      (hMop.of_le (by simp))).clm_apply
      (ContDiff.sum fun k _ ↦ ((P k).restrictScalars ℝ).contDiff.comp
        (hKv.coordinateDeriv_of_le [k] (by simp)))
  have hsum : Continuous (fun y ↦ ∑ j : Fin m, (ContinuousLinearMap.adjoint (P j))
      (coordinateDeriv [j] (fun z ↦ Mop z (∑ k : Fin m,
        P k (coordinateDeriv [k] (fun w ↦ Kop w (v w)) z))) y)) :=
    continuous_finsetSum _ fun j _ ↦
      (ContinuousLinearMap.adjoint (P j)).continuous.comp
        (hinner.coordinateDeriv_of_le (m := 0) [j] (by norm_num)).continuous
  have hK_cont : Continuous (fun y ↦ Kop y (∑ j : Fin m, (ContinuousLinearMap.adjoint (P j))
      (coordinateDeriv [j] (fun z ↦ Mop z (∑ k : Fin m,
        P k (coordinateDeriv [k] (fun w ↦ Kop w (v w)) z))) y))) :=
    ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).continuous.comp
      hKop.continuous).clm_apply hsum
  have heq : divFormOp P Mop Kop v = fun y ↦ - Kop y (∑ j : Fin m,
      (ContinuousLinearMap.adjoint (P j)) (coordinateDeriv [j] (fun z ↦ Mop z (∑ k : Fin m,
        P k (coordinateDeriv [k] (fun w ↦ Kop w (v w)) z))) y)) :=
    funext fun y ↦ divFormOp_def ..
  rw [heq]
  exact hK_cont.neg

private theorem divFormOp_eq_zero_of_eventuallyEq_zero {m : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (P : Fin m → V →L[ℂ] W) (Mop : CoordinateSpace m → W →L[ℂ] W)
    (Kop : CoordinateSpace m → V →L[ℂ] V) {v : CoordinateSpace m → V}
    {y : CoordinateSpace m} (hv0 : v =ᶠ[𝓝 y] 0) : divFormOp P Mop Kop v y = 0 := by
  have hKv0 : (fun w ↦ Kop w (v w)) =ᶠ[𝓝 y] 0 := hv0.mono fun w hw ↦ by simp [hw]
  have hinner0 : (fun z ↦ Mop z (∑ k : Fin m,
      P k (coordinateDeriv [k] (fun w ↦ Kop w (v w)) z))) =ᶠ[𝓝 y] 0 := by
    have hall : ∀ k : Fin m, coordinateDeriv [k] (fun w ↦ Kop w (v w)) =ᶠ[𝓝 y] 0 :=
      fun k ↦ by simpa [coordinateDeriv_zero] using hKv0.coordinateDeriv [k]
    filter_upwards [Filter.eventually_all.mpr hall] with z hz
    simp [hz]
  have hsum0 : ∀ j : Fin m, coordinateDeriv [j]
      (fun z ↦ Mop z (∑ k : Fin m, P k (coordinateDeriv [k]
        (fun w ↦ Kop w (v w)) z))) y = 0 := fun j ↦ by
    rw [(hinner0.coordinateDeriv [j]).eq_of_nhds, coordinateDeriv_zero]; rfl
  rw [divFormOp_def]
  simp_rw [hsum0]
  simp

private theorem divFormOp_congr_nhds {m : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (P : Fin m → V →L[ℂ] W) {M₁ M₂ : CoordinateSpace m → W →L[ℂ] W}
    {K₁ K₂ : CoordinateSpace m → V →L[ℂ] V} {u₁ u₂ : CoordinateSpace m → V}
    {y : CoordinateSpace m} (hM : M₁ =ᶠ[𝓝 y] M₂) (hK : K₁ =ᶠ[𝓝 y] K₂)
    (hu : u₁ =ᶠ[𝓝 y] u₂) :
    divFormOp P M₁ K₁ u₁ y = divFormOp P M₂ K₂ u₂ y := by
  rw [divFormOp_def, divFormOp_def, hK.eq_of_nhds]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hKu : (fun w ↦ K₁ w (u₁ w)) =ᶠ[𝓝 y] fun w ↦ K₂ w (u₂ w) := by
    filter_upwards [hK, hu] with w hKw huw
    simp [hKw, huw]
  have hinner : (fun z ↦ M₁ z (∑ k : Fin m,
        P k (coordinateDeriv [k] (fun w ↦ K₁ w (u₁ w)) z)))
      =ᶠ[𝓝 y]
      fun z ↦ M₂ z (∑ k : Fin m,
        P k (coordinateDeriv [k] (fun w ↦ K₂ w (u₂ w)) z)) := by
    have hall : ∀ k : Fin m,
        coordinateDeriv [k] (fun w ↦ K₁ w (u₁ w)) =ᶠ[𝓝 y]
          coordinateDeriv [k] (fun w ↦ K₂ w (u₂ w)) := fun k ↦ hKu.coordinateDeriv [k]
    filter_upwards [hM, Filter.eventually_all.mpr hall] with z hMz hkz
    simp [hMz, hkz]
  exact (hinner.coordinateDeriv [j]).eq_of_nhds

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Smoothly blends `chartMetricOp eE x₀ q` with the identity operator outside
`chartDomain eE x₀` using a `[0, 1]`-valued smooth cutoff `σ` with
`tsupport σ ⊆ chartDomain eE x₀`. -/
def blendMetricOp {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    (σ : CoordinateSpace (2 * n) → ℝ) (y : CoordinateSpace (2 * n)) :
    ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q) := by
  classical
  exact if y ∈ chartDomain eE x₀ then
    ((σ y : ℝ) : ℂ) • chartMetricOp eE x₀ q y +
      (((1 - σ y : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ↥(zeroQSubmodule n q))
  else ContinuousLinearMap.id ℂ ↥(zeroQSubmodule n q)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem contDiff_blendMetricOp {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (q : ℕ) {σ : CoordinateSpace (2 * n) → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ_sub : tsupport σ ⊆ chartDomain eE x₀) :
    ContDiff ℝ ∞ (blendMetricOp eE x₀ q σ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ chartDomain eE x₀
  · have hcd : ContDiffAt ℝ ∞ (fun z ↦ ((σ z : ℝ) : ℂ) • chartMetricOp eE x₀ q z +
        (((1 - σ z : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ↥(zeroQSubmodule n q))) y :=
      ((Complex.ofRealCLM.contDiff.comp hσ).contDiffAt.smul
        ((contDiffOn_chartMetricOp eE x₀ q).contDiffAt
          ((isOpen_chartDomain eE x₀).mem_nhds hy))).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hσ)).contDiffAt.smul
          contDiffAt_const)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hy] with z hz
    simp [blendMetricOp, hz]
  · have hnot : y ∉ tsupport σ := fun h ↦ hy (hσ_sub h)
    refine (contDiffAt_const
        (c := ContinuousLinearMap.id ℂ ↥(zeroQSubmodule n q))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
    change σ z = 0 at hz
    by_cases hzd : z ∈ chartDomain eE x₀
    · simp [blendMetricOp, hzd, hz]
    · simp [blendMetricOp, hzd]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem isPosDefHermitian_blendMetricOp {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) {σ : CoordinateSpace (2 * n) → ℝ} (hσ_Icc : ∀ y, σ y ∈ Icc 0 1)
    (y : CoordinateSpace (2 * n)) :
    IsPosDefHermitian (blendMetricOp eE x₀ q σ y) := by
  classical
  by_cases hy : y ∈ chartDomain eE x₀
  · simp only [blendMetricOp, hy, ↓reduceIte]
    exact IsPosDefHermitian.convexBlend (hσ_Icc y).1 (hσ_Icc y).2
      (fun _ ↦ isPosDefHermitian_chartMetricOp eE x₀ q hy) IsPosDefHermitian.id
  · simp only [blendMetricOp, hy, ↓reduceIte]
    exact IsPosDefHermitian.id

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem blendMetricOp_eventuallyEq {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) {σ : CoordinateSpace (2 * n) → ℝ}
    {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀)
    (hσ1 : ∀ᶠ z in 𝓝 y, σ z = 1) :
    blendMetricOp eE x₀ q σ =ᶠ[𝓝 y] chartMetricOp eE x₀ q := by
  classical
  filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hy, hσ1] with z hz hσz
  simp [blendMetricOp, hz, hσz]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem chartMetricOp_chartZeroQ_linComb_zero {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (k : ℕ) (c₀ c₁ : ℝ)
    {g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n k)}
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ chartDomain eE x₀)
    {y : CoordinateSpace (2 * n)} (hyU : y ∈ chartDomain eE x₀) (hy_not : y ∉ tsupport g) :
    chartMetricOp eE x₀ k y (chartZeroQ eE x₀
      ((c₀ : ℂ) • pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub +
        (c₁ : ℂ) • dolbeaultLaplacian k
          (pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub)) y) = 0 := by
  have hp_not_in : chartPt eE x₀ y ∉ chartPt eE x₀ '' tsupport g := by
    rintro ⟨z, hz, hpt⟩
    have hyz : y = z := by
      rw [← chartMap_chartPt eE x₀ hyU, ← hpt, chartMap_chartPt eE x₀ (hg_sub hz)]
    exact hy_not (hyz ▸ hz)
  have hα0 : (pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub).1.1 (chartPt eE x₀ y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hp_not_in (tsupport_pushChartZeroQ_subset eE x₀ hg_cd hg_supp hg_sub hmem)
  have hΔ0 : (dolbeaultLaplacian k
      (pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub)).1.1 (chartPt eE x₀ y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hp_not_in (tsupport_pushChartZeroQ_subset eE x₀ hg_cd hg_supp hg_sub
        (tsupport_dolbeaultLaplacian_subset _ hmem))
  have hval0 :
      ((c₀ : ℂ) • pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub +
        (c₁ : ℂ) • dolbeaultLaplacian k
          (pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub)).1.1 (chartPt eE x₀ y) = 0 := by
    change (c₀ : ℂ) • (pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub).1.1 (chartPt eE x₀ y) +
        (c₁ : ℂ) • (dolbeaultLaplacian k
          (pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub)).1.1 (chartPt eE x₀ y) = 0
    rw [hα0, hΔ0, smul_zero, smul_zero, add_zero]
  have hcz :
      chartZeroQ eE x₀
        ((c₀ : ℂ) • pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub +
          (c₁ : ℂ) • dolbeaultLaplacian k
            (pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub)) y = 0 := by
    rw [chartZeroQ_def, chartPullbackForm_eq_comp_chartTangentMap eE x₀ _ hyU, hval0]
    have h0 : ContinuousAlternatingMap.compContinuousLinearMap
        (0 : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y) [⋀^Fin (0 + k)]→L[ℝ] ℂ)
        (chartTangentMap eE x₀ y) = 0 := by ext v; rfl
    rw [h0, map_zero, map_zero]
  rw [hcz, map_zero]

private abbrev ChartEllipticSpec {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (q : ℕ) (K : Set (CoordinateSpace (2 * n))) (c₀ c₁ : ℝ) : Prop :=
  ∃ a : ClassicalSymbol (2 * n) ↥(zeroQSubmodule n q) ↥(zeroQSubmodule n q) 2,
    a.IsElliptic ∧
    ∀ (ψ : 𝓢(CoordinateSpace (2 * n), ℂ))
      (hψ : HasCompactSupport (ψ : CoordinateSpace (2 * n) → ℂ))
      (_ : tsupport (ψ : CoordinateSpace (2 * n) → ℂ) ⊆ K)
      (u : H^{0}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)))
      (e : ↥(zeroQSubmodule n q)) (φ : 𝓢(CoordinateSpace (2 * n), ℂ))
      (hg_cd : ContDiff ℝ ∞ (fun z : CoordinateSpace (2 * n) ↦ star (φ z * ψ z) • e))
      (hg_supp : HasCompactSupport (fun z : CoordinateSpace (2 * n) ↦ star (φ z * ψ z) • e))
      (hg_sub : tsupport (fun z : CoordinateSpace (2 * n) ↦ star (φ z * ψ z) • e) ⊆
        chartDomain eE x₀),
      let αg := pushChartZeroQ eE x₀ _ hg_cd hg_supp hg_sub
      ⟪e, ((localizedSymbol ψ a).toSymbol.quantizeSobolev
        (hasCompactSpatialSupport_localizedSymbol hψ a) 0 u).toDistr φ⟫_ℂ =
        ∫ y in chartDomain eE x₀,
          ⟪chartMetricOp eE x₀ q y
            (chartZeroQ eE x₀
              ((c₀ : ℂ) • αg + (c₁ : ℂ) • dolbeaultLaplacian q αg) y),
            u.toLp y⟫_ℂ

private theorem exists_chartEllipticSymbol_zero
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {K : Set (CoordinateSpace (2 * n))} (hK : IsCompact K) (hKU : K ⊆ chartDomain eE x₀)
    {c₀ c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    ChartEllipticSpec eE x₀ 0 K c₀ c₁ := by
  obtain ⟨σ, hσ_cd, hσ_one, -, hσ_sub, hσ_Icc⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, CoordinateSpace (2 * n))) (isOpen_chartDomain eE x₀) hKU
  have hσ_diff : ContDiff ℝ ∞ σ := contMDiff_iff_contDiff.mp hσ_cd
  have hc₁C : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁
  let H₀ := blendMetricOp eE x₀ 0 σ
  let H₁ := blendMetricOp eE x₀ 1 σ
  have hH₀_cd : ContDiff ℝ ∞ H₀ := contDiff_blendMetricOp eE x₀ 0 hσ_diff hσ_sub
  have hH₁_cd : ContDiff ℝ ∞ H₁ := contDiff_blendMetricOp eE x₀ 1 hσ_diff hσ_sub
  have hH₀_pos : ∀ y, IsPosDefHermitian (H₀ y) :=
    isPosDefHermitian_blendMetricOp eE x₀ 0 hσ_Icc
  have hH₁_pos : ∀ y, IsPosDefHermitian (H₁ y) :=
    isPosDefHermitian_blendMetricOp eE x₀ 1 hσ_Icc
  let a := modelLaplacianSymbolZero (c₀ : ℂ) (c₁ : ℂ) H₀ hH₀_cd H₁ hH₁_cd
  refine ⟨a, isElliptic_modelLaplacianSymbolZero hc₁C H₀ hH₀_cd H₁ hH₁_cd hH₁_pos, ?_⟩
  intro ψ hψ hψK u e φ hg_cd hg_supp hg_sub
  dsimp only
  set g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 0) :=
    fun z ↦ star (φ z * ψ z) • e
  set αg := pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub
  let rhsModel : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 0) :=
    fun y ↦ (c₀ : ℂ) • H₀ y (g y) + (c₁ : ℂ) • modelLaplacianOpZero H₁ g y
  have hop_cont {v : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n 0)} (hv : ContDiff ℝ ∞ v) :
      Continuous (modelLaplacianOpZero H₁ v) := by
    have heq : modelLaplacianOpZero H₁ v =
        divFormOp (fun j ↦ modelWedge n 0 (EuclideanSpace.single j 1)) H₁
          (fun _ ↦ ContinuousLinearMap.id ℂ _) v :=
      funext fun y ↦ modelLaplacianOpZero_def ..
    rw [heq]
    exact divFormOp_continuous _ hH₁_cd contDiff_const hv
  have hop_zero {y : CoordinateSpace (2 * n)} (hy : y ∉ tsupport g) :
      modelLaplacianOpZero H₁ g y = 0 := by
    rw [modelLaplacianOpZero_def]
    exact divFormOp_eq_zero_of_eventuallyEq_zero _ _ _ (notMem_tsupport_iff_eventuallyEq.mp hy)
  have hop_g_supp : HasCompactSupport (modelLaplacianOpZero H₁ g) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp fun _ hy ↦ by
      by_contra hnot; exact hy (hop_zero hnot)
  have hrhs_cont : Continuous rhsModel :=
    ((hH₀_cd.continuous.clm_apply hg_cd.continuous).const_smul (c₀ : ℂ)).add
      ((hop_cont hg_cd).const_smul (c₁ : ℂ))
  have hrhs_supp : HasCompactSupport rhsModel :=
    HasCompactSupport.add
      (hg_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
        simp [Function.notMem_support.mp hy]))
      (hop_g_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
        simp [Function.notMem_support.mp hy]))
  have hrhs_mem : MemLp rhsModel 2 volume := hrhs_cont.memLp_of_hasCompactSupport hrhs_supp
  have hschwartz (u₀ : 𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n 0))) :
      ∫ y, ⟪e,
        φ y • quantizeSchwartzValue (localizedSymbol ψ a).toSymbol.coefficient u₀ y⟫_ℂ =
        ∫ y, ⟪rhsModel y, u₀ y⟫_ℂ := by
    have h1 : ∀ y,
        ⟪e, φ y •
          quantizeSchwartzValue (localizedSymbol ψ a).toSymbol.coefficient u₀ y⟫_ℂ =
        (c₀ : ℂ) * ⟪g y, H₀ y (u₀ y)⟫_ℂ +
          (c₁ : ℂ) * ⟪g y, modelLaplacianOpZero H₁ u₀ y⟫_ℂ := by
      intro y
      rw [quantizeSchwartzValue_localizedSymbol, smul_smul,
        quantizeSchwartzValue_modelLaplacianSymbolZero, inner_smul_right, inner_add_right,
        inner_smul_right, inner_smul_right]
      simp only [g, inner_smul_left, starRingEnd_apply, star_star]
      ring
    have h2 : ∀ y, ⟪rhsModel y, u₀ y⟫_ℂ =
        (c₀ : ℂ) * ⟪H₀ y (g y), u₀ y⟫_ℂ +
          (c₁ : ℂ) * ⟪modelLaplacianOpZero H₁ g y, u₀ y⟫_ℂ := by
      intro y
      simp only [rhsModel, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    have hint0 : Integrable (fun y ↦ ⟪g y, H₀ y (u₀ y)⟫_ℂ) :=
      (hg_cd.continuous.inner (hH₀_cd.continuous.clm_apply u₀.continuous))
        |>.integrable_of_hasCompactSupport
          (hg_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
            simp [Function.notMem_support.mp hy]))
    have hint1 : Integrable (fun y ↦ ⟪g y, modelLaplacianOpZero H₁ u₀ y⟫_ℂ) :=
      (hg_cd.continuous.inner (hop_cont (u₀.smooth ⊤)))
        |>.integrable_of_hasCompactSupport
          (hg_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
            simp [Function.notMem_support.mp hy]))
    have hint0' : Integrable (fun y ↦ ⟪H₀ y (g y), u₀ y⟫_ℂ) :=
      ((hH₀_cd.continuous.clm_apply hg_cd.continuous).inner u₀.continuous)
        |>.integrable_of_hasCompactSupport
          (hg_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
            simp [Function.notMem_support.mp hy]))
    have hint1' : Integrable (fun y ↦ ⟪modelLaplacianOpZero H₁ g y, u₀ y⟫_ℂ) :=
      ((hop_cont hg_cd).inner u₀.continuous)
        |>.integrable_of_hasCompactSupport
          (hop_g_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
            simp [Function.notMem_support.mp hy]))
    simp_rw [h1, h2]
    rw [integral_add (hint0.const_mul _) (hint1.const_mul _),
      integral_add (hint0'.const_mul _) (hint1'.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    congr 1
    · congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      exact ((hH₀_pos y).inner_eq_left (g y) (u₀ y)).symm
    · congr 1
      exact integral_inner_modelLaplacianOpZero_eq_of_hasCompactSupport
        (hH₁_cd.of_le (by simp)) (fun y ↦ (hH₁_pos y).selfAdjoint)
        (hg_cd.of_le (by simp)) ((u₀.smooth ⊤).of_le (by simp)) hg_supp
  rw [inner_toDistr_quantizeSobolev_zero_eq
    (hasCompactSpatialSupport_localizedSymbol hψ a) e φ hrhs_mem hschwartz]
  have hzero_compl : ∀ y ∉ chartDomain eE x₀, ⟪rhsModel y, u.toLp y⟫_ℂ = 0 := by
    intro y hy
    have hnot : y ∉ tsupport g := fun h ↦ hy (hg_sub h)
    simp [rhsModel, image_eq_zero_of_notMem_tsupport hnot, hop_zero hnot]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl]
  refine setIntegral_congr_fun (isOpen_chartDomain eE x₀).measurableSet fun y hyU ↦ ?_
  congr 1
  by_cases hy : y ∈ tsupport g
  · have hyψ : y ∈ tsupport (ψ : CoordinateSpace (2 * n) → ℂ) :=
      closure_mono (Function.support_subset_iff'.mpr fun z hz ↦ by
        simp [g, Function.notMem_support.mp hz]) hy
    have hσ1 : ∀ᶠ z in 𝓝 y, σ z = 1 := mem_nhdsSet_iff_forall.mp hσ_one y (hψK hyψ)
    have hH₀_ev : H₀ =ᶠ[𝓝 y] chartMetricOp eE x₀ 0 := blendMetricOp_eventuallyEq eE x₀ 0 hyU hσ1
    have hH₁_ev : H₁ =ᶠ[𝓝 y] chartMetricOp eE x₀ 1 := blendMetricOp_eventuallyEq eE x₀ 1 hyU hσ1
    have hαg_ev : chartZeroQ eE x₀ αg =ᶠ[𝓝 y] g := by
      filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hyU] with z hz
      exact chartZeroQ_pushChartZeroQ eE x₀ hg_cd hg_supp hg_sub hz
    simp only [rhsModel, chartZeroQ_add, chartZeroQ_smul, map_add, map_smul,
      chartMetricOp_chartZeroQ_dolbeaultLaplacian_zero hJ_iso eE x₀ αg hyU,
      hαg_ev.eq_of_nhds, hH₀_ev.eq_of_nhds]
    congr 2
    rw [modelLaplacianOpZero_def, modelLaplacianOpZero_def]
    exact divFormOp_congr_nhds _ hH₁_ev Filter.EventuallyEq.rfl hαg_ev.symm
  · rw [chartMetricOp_chartZeroQ_linComb_zero eE x₀ 0 c₀ c₁ hg_cd hg_supp hg_sub hyU hy]
    simp [rhsModel, image_eq_zero_of_notMem_tsupport hy, hop_zero hy]

private theorem exists_chartEllipticSymbol_succ
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {K : Set (CoordinateSpace (2 * n))} (hK : IsCompact K) (hKU : K ⊆ chartDomain eE x₀)
    {c₀ c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    ChartEllipticSpec eE x₀ (q + 1) K c₀ c₁ := by
  obtain ⟨σ, hσ_cd, hσ_one, -, hσ_sub, hσ_Icc⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, CoordinateSpace (2 * n))) (isOpen_chartDomain eE x₀) hKU
  have hσ_diff : ContDiff ℝ ∞ σ := contMDiff_iff_contDiff.mp hσ_cd
  have hc₁C : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁
  let H₀ := blendMetricOp eE x₀ q σ
  let H₁ := blendMetricOp eE x₀ (q + 1) σ
  let H₂ := blendMetricOp eE x₀ (q + 2) σ
  have hH₀_cd : ContDiff ℝ ∞ H₀ := contDiff_blendMetricOp eE x₀ q hσ_diff hσ_sub
  have hH₁_cd : ContDiff ℝ ∞ H₁ := contDiff_blendMetricOp eE x₀ (q + 1) hσ_diff hσ_sub
  have hH₂_cd : ContDiff ℝ ∞ H₂ := contDiff_blendMetricOp eE x₀ (q + 2) hσ_diff hσ_sub
  have hH₀_pos : ∀ y, IsPosDefHermitian (H₀ y) :=
    isPosDefHermitian_blendMetricOp eE x₀ q hσ_Icc
  have hH₁_pos : ∀ y, IsPosDefHermitian (H₁ y) :=
    isPosDefHermitian_blendMetricOp eE x₀ (q + 1) hσ_Icc
  have hH₂_pos : ∀ y, IsPosDefHermitian (H₂ y) :=
    isPosDefHermitian_blendMetricOp eE x₀ (q + 2) hσ_Icc
  have hH₀_inv_cd : ContDiff ℝ ∞ (fun y ↦ (H₀ y).inverse) :=
    contDiff_iff_contDiffAt.mpr fun y ↦
      hH₀_cd.contDiffAt.clm_inverse (hH₀_pos y).isInvertible
  let a :=
    modelLaplacianSymbolSucc q (c₀ : ℂ) (c₁ : ℂ) H₀ hH₀_cd hH₀_pos H₁ hH₁_cd H₂ hH₂_cd
  refine ⟨a,
    isElliptic_modelLaplacianSymbolSucc q hc₁C H₀ hH₀_cd hH₀_pos H₁ hH₁_cd hH₁_pos
      H₂ hH₂_cd hH₂_pos, ?_⟩
  intro ψ hψ hψK u e φ hg_cd hg_supp hg_sub
  dsimp only
  set g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1)) :=
    fun z ↦ star (φ z * ψ z) • e
  set αg := pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub
  let rhsModel : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1)) :=
    fun y ↦ (c₀ : ℂ) • H₁ y (g y) + (c₁ : ℂ) • modelLaplacianOpSucc q H₀ H₁ H₂ g y
  have hop_cont {v : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n (q + 1))}
      (hv : ContDiff ℝ ∞ v) : Continuous (modelLaplacianOpSucc q H₀ H₁ H₂ v) := by
    have heq : modelLaplacianOpSucc q H₀ H₁ H₂ v = fun y ↦
        divFormOp (fun j ↦ modelWedge n (q + 1) (EuclideanSpace.single j 1)) H₂
          (fun _ ↦ ContinuousLinearMap.id ℂ _) v y +
        divFormOp (fun j ↦ modelInterior n q (EuclideanSpace.single j 1))
          (fun z ↦ (H₀ z).inverse) H₁ v y := funext fun y ↦ modelLaplacianOpSucc_def ..
    rw [heq]
    exact (divFormOp_continuous _ hH₂_cd contDiff_const hv).add
      (divFormOp_continuous _ hH₀_inv_cd hH₁_cd hv)
  have hop_zero {y : CoordinateSpace (2 * n)} (hy : y ∉ tsupport g) :
      modelLaplacianOpSucc q H₀ H₁ H₂ g y = 0 := by
    have hg0 := notMem_tsupport_iff_eventuallyEq.mp hy
    rw [modelLaplacianOpSucc_def, divFormOp_eq_zero_of_eventuallyEq_zero _ _ _ hg0,
      divFormOp_eq_zero_of_eventuallyEq_zero _ _ _ hg0, add_zero]
  have hop_g_supp : HasCompactSupport (modelLaplacianOpSucc q H₀ H₁ H₂ g) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp fun _ hy ↦ by
      by_contra hnot; exact hy (hop_zero hnot)
  have hrhs_cont : Continuous rhsModel :=
    ((hH₁_cd.continuous.clm_apply hg_cd.continuous).const_smul (c₀ : ℂ)).add
      ((hop_cont hg_cd).const_smul (c₁ : ℂ))
  have hrhs_supp : HasCompactSupport rhsModel :=
    HasCompactSupport.add
      (hg_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
        simp [Function.notMem_support.mp hy]))
      (hop_g_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
        simp [Function.notMem_support.mp hy]))
  have hrhs_mem : MemLp rhsModel 2 volume := hrhs_cont.memLp_of_hasCompactSupport hrhs_supp
  have hschwartz (u₀ : 𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n (q + 1)))) :
      ∫ y, ⟪e,
        φ y • quantizeSchwartzValue (localizedSymbol ψ a).toSymbol.coefficient u₀ y⟫_ℂ =
        ∫ y, ⟪rhsModel y, u₀ y⟫_ℂ := by
    have h1 : ∀ y,
        ⟪e, φ y •
          quantizeSchwartzValue (localizedSymbol ψ a).toSymbol.coefficient u₀ y⟫_ℂ =
        (c₀ : ℂ) * ⟪g y, H₁ y (u₀ y)⟫_ℂ +
          (c₁ : ℂ) * ⟪g y, modelLaplacianOpSucc q H₀ H₁ H₂ u₀ y⟫_ℂ := by
      intro y
      rw [quantizeSchwartzValue_localizedSymbol, smul_smul,
        quantizeSchwartzValue_modelLaplacianSymbolSucc, inner_smul_right, inner_add_right,
        inner_smul_right, inner_smul_right]
      simp only [g, inner_smul_left, starRingEnd_apply, star_star]
      ring
    have h2 : ∀ y, ⟪rhsModel y, u₀ y⟫_ℂ =
        (c₀ : ℂ) * ⟪H₁ y (g y), u₀ y⟫_ℂ +
          (c₁ : ℂ) * ⟪modelLaplacianOpSucc q H₀ H₁ H₂ g y, u₀ y⟫_ℂ := by
      intro y
      simp only [rhsModel, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    have hint0 : Integrable (fun y ↦ ⟪g y, H₁ y (u₀ y)⟫_ℂ) :=
      (hg_cd.continuous.inner (hH₁_cd.continuous.clm_apply u₀.continuous))
        |>.integrable_of_hasCompactSupport
          (hg_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
            simp [Function.notMem_support.mp hy]))
    have hint1 :
        Integrable (fun y ↦ ⟪g y, modelLaplacianOpSucc q H₀ H₁ H₂ u₀ y⟫_ℂ) :=
      (hg_cd.continuous.inner (hop_cont (u₀.smooth ⊤)))
        |>.integrable_of_hasCompactSupport
          (hg_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
            simp [Function.notMem_support.mp hy]))
    have hint0' : Integrable (fun y ↦ ⟪H₁ y (g y), u₀ y⟫_ℂ) :=
      ((hH₁_cd.continuous.clm_apply hg_cd.continuous).inner u₀.continuous)
        |>.integrable_of_hasCompactSupport
          (hg_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
            simp [Function.notMem_support.mp hy]))
    have hint1' :
        Integrable (fun y ↦ ⟪modelLaplacianOpSucc q H₀ H₁ H₂ g y, u₀ y⟫_ℂ) :=
      ((hop_cont hg_cd).inner u₀.continuous)
        |>.integrable_of_hasCompactSupport
          (hop_g_supp.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
            simp [Function.notMem_support.mp hy]))
    simp_rw [h1, h2]
    rw [integral_add (hint0.const_mul _) (hint1.const_mul _),
      integral_add (hint0'.const_mul _) (hint1'.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    congr 1
    · congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      exact ((hH₁_pos y).inner_eq_left (g y) (u₀ y)).symm
    · congr 1
      exact integral_inner_modelLaplacianOpSucc_eq_of_hasCompactSupport q
        (hH₀_cd.of_le (by simp)) hH₀_pos (hH₁_cd.of_le (by simp))
        (fun y ↦ (hH₁_pos y).selfAdjoint) (hH₂_cd.of_le (by simp))
        (fun y ↦ (hH₂_pos y).selfAdjoint) (hg_cd.of_le (by simp))
        ((u₀.smooth ⊤).of_le (by simp)) hg_supp
  rw [inner_toDistr_quantizeSobolev_zero_eq
    (hasCompactSpatialSupport_localizedSymbol hψ a) e φ hrhs_mem hschwartz]
  have hzero_compl : ∀ y ∉ chartDomain eE x₀, ⟪rhsModel y, u.toLp y⟫_ℂ = 0 := by
    intro y hy
    have hnot : y ∉ tsupport g := fun h ↦ hy (hg_sub h)
    simp [rhsModel, image_eq_zero_of_notMem_tsupport hnot, hop_zero hnot]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl]
  refine setIntegral_congr_fun (isOpen_chartDomain eE x₀).measurableSet fun y hyU ↦ ?_
  congr 1
  by_cases hy : y ∈ tsupport g
  · have hyψ : y ∈ tsupport (ψ : CoordinateSpace (2 * n) → ℂ) :=
      closure_mono (Function.support_subset_iff'.mpr fun z hz ↦ by
        simp [g, Function.notMem_support.mp hz]) hy
    have hσ1 : ∀ᶠ z in 𝓝 y, σ z = 1 := mem_nhdsSet_iff_forall.mp hσ_one y (hψK hyψ)
    have hH₀_ev : H₀ =ᶠ[𝓝 y] chartMetricOp eE x₀ q := blendMetricOp_eventuallyEq eE x₀ q hyU hσ1
    have hH₁_ev : H₁ =ᶠ[𝓝 y] chartMetricOp eE x₀ (q + 1) :=
      blendMetricOp_eventuallyEq eE x₀ (q + 1) hyU hσ1
    have hH₂_ev : H₂ =ᶠ[𝓝 y] chartMetricOp eE x₀ (q + 2) :=
      blendMetricOp_eventuallyEq eE x₀ (q + 2) hyU hσ1
    have hαg_ev : chartZeroQ eE x₀ αg =ᶠ[𝓝 y] g := by
      filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hyU] with z hz
      exact chartZeroQ_pushChartZeroQ eE x₀ hg_cd hg_supp hg_sub hz
    simp only [rhsModel, chartZeroQ_add, chartZeroQ_smul, map_add, map_smul,
      chartMetricOp_chartZeroQ_dolbeaultLaplacian_succ hJ_iso eE x₀ q αg hyU,
      hαg_ev.eq_of_nhds, hH₁_ev.eq_of_nhds]
    congr 2
    rw [modelLaplacianOpSucc_def, modelLaplacianOpSucc_def]
    congr 1
    · exact divFormOp_congr_nhds _ hH₂_ev Filter.EventuallyEq.rfl hαg_ev.symm
    · exact divFormOp_congr_nhds _
        (hH₀_ev.mono fun z hz ↦ congrArg _ hz) hH₁_ev hαg_ev.symm
  · rw [chartMetricOp_chartZeroQ_linComb_zero eE x₀ (q + 1) c₀ c₁ hg_cd hg_supp hg_sub hyU hy]
    simp [rhsModel, image_eq_zero_of_notMem_tsupport hy, hop_zero hy]

/-- **Chart elliptic symbol package.** For any compact `K ⊆ chartDomain eE x₀`, degree `q`,
and real scalars `c₀, c₁` with `c₁ ≠ 0`, there exists a globally elliptic order-`2`
classical symbol `a` on `CoordinateSpace (2 * n)` such that for every compactly supported Schwartz
cutoff `ψ` with `tsupport ψ ⊆ K`, every `u ∈ H^0`, every `e : ↥(zeroQSubmodule n q)`, and
every scalar Schwartz test function `φ`:
`⟪e, (Op_0(localizedSymbol ψ a) u).toDistr φ⟫_ℂ =
  ∫ y in chartDomain eE x₀,
    ⟪H_q(y) (chartZeroQ ((c₀ + c₁ Δ_q) α_g) y), u.toLp y⟫_ℂ`,
where `α_g = pushChartZeroQ (fun z ↦ star (φ z * ψ z) • e)`. -/
theorem exists_chartEllipticSymbol
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {K : Set (CoordinateSpace (2 * n))} (hK : IsCompact K) (hKU : K ⊆ chartDomain eE x₀)
    {c₀ c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    ∃ a : ClassicalSymbol (2 * n) ↥(zeroQSubmodule n q) ↥(zeroQSubmodule n q) 2,
      a.IsElliptic ∧
      ∀ (ψ : 𝓢(CoordinateSpace (2 * n), ℂ))
        (hψ : HasCompactSupport (ψ : CoordinateSpace (2 * n) → ℂ))
        (_ : tsupport (ψ : CoordinateSpace (2 * n) → ℂ) ⊆ K)
        (u : H^{0}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)))
        (e : ↥(zeroQSubmodule n q)) (φ : 𝓢(CoordinateSpace (2 * n), ℂ))
        (hg_cd : ContDiff ℝ ∞ (fun z : CoordinateSpace (2 * n) ↦ star (φ z * ψ z) • e))
        (hg_supp : HasCompactSupport (fun z : CoordinateSpace (2 * n) ↦ star (φ z * ψ z) • e))
        (hg_sub : tsupport (fun z : CoordinateSpace (2 * n) ↦ star (φ z * ψ z) • e) ⊆
          chartDomain eE x₀),
        let αg := pushChartZeroQ eE x₀ _ hg_cd hg_supp hg_sub
        ⟪e, ((localizedSymbol ψ a).toSymbol.quantizeSobolev
          (hasCompactSpatialSupport_localizedSymbol hψ a) 0 u).toDistr φ⟫_ℂ =
          ∫ y in chartDomain eE x₀,
            ⟪chartMetricOp eE x₀ q y
              (chartZeroQ eE x₀
                ((c₀ : ℂ) • αg + (c₁ : ℂ) • dolbeaultLaplacian q αg) y),
              u.toLp y⟫_ℂ := by
  cases q with
  | zero => exact exists_chartEllipticSymbol_zero hJ_iso eE x₀ hK hKU hc₁
  | succ q => exact exists_chartEllipticSymbol_succ hJ_iso eE x₀ q hK hKU hc₁

private theorem hermitianFormInner_castZeroAddForm_symm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (q : ℕ)
    (α β : V [⋀^Fin q]→L[ℝ] ℂ) :
    hermitianFormInner V (0 + q) ((castZeroAddForm q).symm α)
        ((castZeroAddForm q).symm β) =
      hermitianFormInner V q α β := by
  have hgen : ∀ (k : ℕ) (hk : k = q) (γ δ : V [⋀^Fin q]→L[ℝ] ℂ),
      hermitianFormInner V k
        { γ.toAlternatingMap.domDomCongr (finCongr hk).symm with
          cont := γ.cont.comp (continuous_pi fun i ↦ continuous_apply _) }
        { δ.toAlternatingMap.domDomCongr (finCongr hk).symm with
          cont := δ.cont.comp (continuous_pi fun i ↦ continuous_apply _) } =
        hermitianFormInner V q γ δ := by
    rintro k rfl γ δ
    have h (η : V [⋀^Fin k]→L[ℝ] ℂ) :
        ({ η.toAlternatingMap.domDomCongr (finCongr rfl).symm with
            cont := η.cont.comp (continuous_pi fun i ↦ continuous_apply _) } :
          V [⋀^Fin k]→L[ℝ] ℂ) = η := by ext v; rfl
    rw [h, h]
  have hcast (γ : V [⋀^Fin q]→L[ℝ] ℂ) : (castZeroAddForm q).symm γ =
      { γ.toAlternatingMap.domDomCongr (finCongr (Nat.zero_add q)).symm with
        cont := γ.cont.comp (continuous_pi fun i ↦ continuous_apply _) } := by
    ext v; exact castZeroAddForm_symm_apply q γ v
  rw [hcast α, hcast β]
  exact hgen (0 + q) (Nat.zero_add q) α β

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **Flat-metric chart identity**: at any `y ∈ chartDomain eE x₀` where the Riemannian metric
on `T_{chartPt y} M` equals `localFlatChartForm eE x₀`, the chart metric weight `H_q(y)` is
the identity operator. -/
theorem chartMetricOp_eq_id_of_flat {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) {y : CoordinateSpace (2 * n)} (hy : y ∈ chartDomain eE x₀)
    (hflat : ∀ v w : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y),
      ⟪v, w⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ y) v w) :
    chartMetricOp eE x₀ q y = ContinuousLinearMap.id ℂ ↥(zeroQSubmodule n q) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  set p := chartPt eE x₀ y
  have hp : p ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet :=
    chartPt_mem_source eE x₀ hy
  have hvol_eq : haarScale eE * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ p = 1 := by
    let L := chartCoordCLE eE
    let b := Module.finBasis ℝ E
    let b' := b.map L.toLinearEquiv
    have hdim : 2 * n = Module.finrank ℝ E := by
      rw [L.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    let o := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).reindex (finCongr hdim)
    set d := o.toBasis.det b'
    have hgram : chartGramMatrix (I := 𝓘(ℝ, E)) x₀ p = Matrix.gram ℝ b' := by
      ext i j
      rw [chartGramMatrix_apply, chartLocalFrame_eq_symmL, chartLocalFrame_eq_symmL, hflat,
        localFlatChartForm_apply, Trivialization.continuousLinearMapAt_symmL _ hp,
        Trivialization.continuousLinearMapAt_symmL _ hp, flatEuclideanForm_eq_inner_chartCoordCLE]
      rfl
    have hρ : chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ p = |d| := by
      rw [chartVolumeDensity_def, hgram, Matrix.gram_eq_conjTranspose_mul o, Matrix.det_mul,
        Matrix.det_conjTranspose]
      simp only [RCLike.star_def, conj_trivial, d, Module.Basis.det_apply]
      rw [← sq, Real.sqrt_sq_eq_abs]
      congr 2
    have hd : d ≠ 0 := (o.toBasis.isUnit_det b').ne_zero
    change |d|⁻¹ * chartVolumeDensity (I := 𝓘(ℝ, E)) x₀ p = 1
    rw [hρ, inv_mul_cancel₀ (abs_ne_zero.mpr hd)]
  let Tinv : TangentSpace 𝓘(ℝ, E) p →L[ℝ] CoordinateSpace (2 * n) :=
    (chartCoordCLE eE).toContinuousLinearMap.comp
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ p)
  let eTan : TangentSpace 𝓘(ℝ, E) p ≃ₗᵢ[ℝ] CoordinateSpace (2 * n) :=
    { toFun := Tinv
      invFun := chartTangentMap eE x₀ y
      map_add' := Tinv.map_add
      map_smul' := Tinv.map_smul
      left_inv := fun v ↦ by
        simp only [Tinv, chartTangentMap_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
        exact (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_continuousLinearMapAt
          (R := ℝ) hp v
      right_inv := fun v ↦ by
        simp only [Tinv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          chartTangentMap_apply]
        change (chartCoordCLE eE)
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ p
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ p
              ((chartCoordCLE eE).symm v))) = v
        rw [Trivialization.continuousLinearMapAt_symmL _ hp,
          ContinuousLinearEquiv.apply_symm_apply]
      norm_map' := fun v ↦ by
        change ‖Tinv v‖ = ‖v‖
        have hsq : ‖Tinv v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hflat,
            localFlatChartForm_apply, flatEuclideanForm_eq_inner_chartCoordCLE]
          rfl
        nlinarith [norm_nonneg (Tinv v), norm_nonneg v] }
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [inner_chartMetricOp, hvol_eq, Complex.ofReal_one, one_mul, ContinuousLinearMap.id_apply]
  have hlift (w : ↥(zeroQSubmodule n q)) : chartLiftForm eE x₀ q y w =
      ((castZeroAddForm q).symm (zeroQToForm n q w)).compContinuousLinearMap
        eTan.toContinuousLinearMap := rfl
  rw [hlift u, hlift v, hermitianFormInner_comp_isometryEquiv eTan,
    hermitianFormInner_castZeroAddForm_symm, ← inner_zeroQ]

/-- **Flat-ball Dolbeault Laplacian theorem**: on any open `U ⊆ chartDomain eE x₀` where the
Riemannian metric equals `localFlatChartForm eE x₀`, the Dolbeault Laplacian in coordinates is
`-(1/2)` times the Euclidean Laplacian `∑_j ∂_j²`. -/
theorem chartZeroQ_dolbeaultLaplacian_eq_flat
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {U : Set (CoordinateSpace (2 * n))} (hU : IsOpen U) (hU_sub : U ⊆ chartDomain eE x₀)
    (hflat : ∀ y ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y),
      ⟪v, w⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ y) v w)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    {y : CoordinateSpace (2 * n)} (hy : y ∈ U) :
    chartZeroQ eE x₀ (dolbeaultLaplacian q α) y =
      -(2 : ℂ)⁻¹ • ∑ j : Fin (2 * n),
        coordinateDeriv [j, j] (chartZeroQ eE x₀ α) y := by
  have hyU : y ∈ chartDomain eE x₀ := hU_sub hy
  have hH_ev (k : ℕ) :
      chartMetricOp eE x₀ k =ᶠ[𝓝 y] fun _ ↦ ContinuousLinearMap.id ℂ _ := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact chartMetricOp_eq_id_of_flat eE x₀ k (hU_sub hz) (hflat z hz)
  obtain ⟨ρ, hρ_cd, hρ_one, -, hρ_sub, -⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, CoordinateSpace (2 * n))) (isOpen_chartDomain eE x₀)
      (singleton_subset_iff.mpr hyU)
  have hρ_diff : ContDiff ℝ ∞ ρ := contMDiff_iff_contDiff.mp hρ_cd
  let u : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) :=
    fun z ↦ (ρ z : ℂ) • chartZeroQ eE x₀ α z
  have hu_cd : ContDiff ℝ 2 u := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ chartDomain eE x₀
    · exact ((Complex.ofRealCLM.contDiff.comp hρ_diff).contDiffAt.smul
        ((contDiffOn_chartZeroQ eE x₀ α).contDiffAt
          ((isOpen_chartDomain eE x₀).mem_nhds hz))).of_le (by simp)
    · have hnot : z ∉ tsupport ρ := fun h ↦ hz (hρ_sub h)
      exact (contDiffAt_const (c := (0 : ↥(zeroQSubmodule n q)))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw ↦ by
          change ρ w = 0 at hw; simp [u, hw])
  have hρ_one' : ∀ᶠ z in 𝓝 y, ρ z = 1 := by simpa [nhdsSet_singleton] using hρ_one
  have hu_ev : u =ᶠ[𝓝 y] chartZeroQ eE x₀ α := by
    filter_upwards [hρ_one'] with z hz
    simp [u, hz]
  have hcd2_eq (j : Fin (2 * n)) :
      coordinateDeriv [j, j] u y = coordinateDeriv [j, j] (chartZeroQ eE x₀ α) y :=
    (hu_ev.coordinateDeriv [j, j]).eq_of_nhds
  cases q with
  | zero =>
    have h1 := chartMetricOp_chartZeroQ_dolbeaultLaplacian_zero hJ_iso eE x₀ α hyU
    rw [chartMetricOp_eq_id_of_flat eE x₀ 0 hyU (hflat y hy), ContinuousLinearMap.id_apply] at h1
    have h2 : modelLaplacianOpZero (chartMetricOp eE x₀ 1) (chartZeroQ eE x₀ α) y =
        modelLaplacianOpZero (chartMetricOp eE x₀ 1) u y := by
      rw [modelLaplacianOpZero_def, modelLaplacianOpZero_def]
      exact divFormOp_congr_nhds _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hu_ev.symm
    rw [h1, h2, modelLaplacianOpZero_eq_flat hu_cd (hH_ev 1)]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hcd2_eq j
  | succ q =>
    have h1 := chartMetricOp_chartZeroQ_dolbeaultLaplacian_succ hJ_iso eE x₀ q α hyU
    rw [chartMetricOp_eq_id_of_flat eE x₀ (q + 1) hyU (hflat y hy),
      ContinuousLinearMap.id_apply] at h1
    have h2 : modelLaplacianOpSucc q (chartMetricOp eE x₀ q) (chartMetricOp eE x₀ (q + 1))
        (chartMetricOp eE x₀ (q + 2)) (chartZeroQ eE x₀ α) y =
        modelLaplacianOpSucc q (chartMetricOp eE x₀ q) (chartMetricOp eE x₀ (q + 1))
          (chartMetricOp eE x₀ (q + 2)) u y := by
      rw [modelLaplacianOpSucc_def, modelLaplacianOpSucc_def]
      congr 1
      · exact divFormOp_congr_nhds _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hu_ev.symm
      · exact divFormOp_congr_nhds _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hu_ev.symm
    rw [h1, h2, modelLaplacianOpSucc_eq_flat q hu_cd (hH_ev q) (hH_ev (q + 1)) (hH_ev (q + 2))]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hcd2_eq j

end BlendedAndFlat

end TauCeti
