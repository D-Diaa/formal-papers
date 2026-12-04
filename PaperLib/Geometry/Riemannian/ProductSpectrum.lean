/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.LaplacianSpectrum
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Lichnerowicz.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Sphere.Connected

/-!
# Product Spectral Formula and Round Two-Sphere Witnesses

This module proves the Riemannian product formula for the first positive Laplace–Beltrami
eigenvalue (`firstLaplaceEigenvalue_prod`) together with product volume and gradient splitting
(`riemannianVolume_prod`, `tangentSpaceProdEquiv_mgradient`, `norm_sq_mgradient_prod`), and
supplies concrete `[Nontrivial]` spectral and sharpness witnesses on the unit round `2`-sphere
`S² ⊂ ℝ³`.

## Main declarations

* `TauCeti.Manifold.riemannianVolume_prod`: the Riemannian volume measure of `M₁ × M₂` equals the
  product measure `(riemannianVolume I₁ M₁).prod (riemannianVolume I₂ M₂)`.
* `TauCeti.Manifold.tangentSpaceProdEquiv_mgradient`, `TauCeti.Manifold.norm_sq_mgradient_prod`:
  orthogonal gradient decomposition and squared-norm splitting on Riemannian products.
* `TauCeti.Manifold.firstLaplaceEigenvalue_prod`: product spectral formula
  `λ₁(M₁ × M₂) = min (λ₁(M₁)) (λ₁(M₂))`.
* `TauCeti.Manifold.firstLaplaceEigenvalue_sphere_two`: `firstLaplaceEigenvalue` on `S² ⊂ ℝ³`
  equals `2`.
* `TauCeti.Manifold.laplaceBeltrami_const_one_sphere_two_and_integral_pos`: sharpness witness on
  `S² ⊂ ℝ³` showing the mean-zero hypothesis cannot be dropped.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff Manifold InnerProductSpace Topology ENNReal Real

namespace TauCeti

namespace Manifold

/-! ### Section 1: Riemannian product spectral formula -/

section ProductSpectrum

open scoped TauCeti

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

private theorem chartVolumeDensity_prod_eq [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    (σ : Fin (Module.finrank ℝ E₁) ⊕ Fin (Module.finrank ℝ E₂) ≃
      Fin (Module.finrank ℝ (E₁ × E₂)))
    (α p : M₁ × M₂) (hp : p ∈ (chartAt (ModelProd H₁ H₂) α).source) :
    let b_fin := Module.finBasis ℝ (E₁ × E₂)
    let b_prod' := ((Module.finBasis ℝ E₁).prod (Module.finBasis ℝ E₂)).reindex σ
    TauCeti.chartVolumeDensity (I := I₁.prod I₂) α p =
      |(b_prod'.toMatrix b_fin).det| *
        (TauCeti.chartVolumeDensity (I := I₁) α.1 p.1 *
          TauCeti.chartVolumeDensity (I := I₂) α.2 p.2) := by
  intro b_fin b_prod'
  have hbase : p ∈ (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp
  have hbase1 : p.1 ∈ (trivializationAt E₁ (TangentSpace I₁) α.1).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp.1
  have hbase2 : p.2 ∈ (trivializationAt E₂ (TangentSpace I₂) α.2).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp.2
  let e := trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) α
  let b_prod := (Module.finBasis ℝ E₁).prod (Module.finBasis ℝ E₂)
  let B_fin := e.basisAt b_fin hbase
  let B_prod := e.basisAt b_prod hbase
  let B_prod' := e.basisAt b_prod' hbase
  have hB_reindex : B_prod' = B_prod.reindex σ := by
    ext i
    rw [Module.Basis.reindex_apply, basisAt_apply (e := e) b_prod' hbase,
      basisAt_apply (e := e) b_prod hbase]
    simp only [b_prod', Module.Basis.reindex_apply]
    rfl
  have htoMat : B_prod'.toMatrix B_fin = b_prod'.toMatrix b_fin := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply,
      show B_fin j = e.symmL ℝ p (b_fin j) from basisAt_apply (e := e) b_fin hbase j]
    have hlin : (e.continuousLinearEquivAt ℝ p hbase).symm.toLinearEquiv (b_fin j) =
        e.symmL ℝ p (b_fin j) := by simp [Trivialization.symmL_apply e hbase]
    rw [← hlin]
    change (b_prod'.map (e.continuousLinearEquivAt ℝ p hbase).symm.toLinearEquiv).repr
      ((e.continuousLinearEquivAt ℝ p hbase).symm.toLinearEquiv (b_fin j)) i =
      b_prod'.repr (b_fin j) i
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have hgram_block : LinearMap.BilinForm.toMatrix B_prod (innerₗ (TangentSpace (I₁.prod I₂) p)) =
      Matrix.fromBlocks (Riemannian.Tensor.chartGramMatrix (I := I₁) α.1 p.1) 0 0
        (Riemannian.Tensor.chartGramMatrix (I := I₂) α.2 p.2) := by
    have hB_inl (i : Fin (Module.finrank ℝ E₁)) :
        tangentSpaceProdEquiv p (B_prod (Sum.inl i)) =
          (Riemannian.Tensor.chartLocalFrame (I := I₁) α.1 i p.1, 0) := by
      rw [show B_prod (Sum.inl i) = e.symmL ℝ p (Module.finBasis ℝ E₁ i, 0) by
        simp [B_prod, b_prod, basisAt_apply (e := e) b_prod hbase],
        tangentSpaceProdEquiv_symmL_trivializationAt hp,
        Riemannian.Tensor.chartLocalFrame_eq_symmL, map_zero]
    have hB_inr (j : Fin (Module.finrank ℝ E₂)) :
        tangentSpaceProdEquiv p (B_prod (Sum.inr j)) =
          (0, Riemannian.Tensor.chartLocalFrame (I := I₂) α.2 j p.2) := by
      rw [show B_prod (Sum.inr j) = e.symmL ℝ p (0, Module.finBasis ℝ E₂ j) by
        simp [B_prod, b_prod, basisAt_apply (e := e) b_prod hbase],
        tangentSpaceProdEquiv_symmL_trivializationAt hp,
        Riemannian.Tensor.chartLocalFrame_eq_symmL, map_zero]
    ext a b
    rcases a with i | j <;> rcases b with i' | j'
    · simp only [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, inner_tangentSpace_prod,
        hB_inl, inner_zero_left, add_zero, Matrix.fromBlocks_apply₁₁,
        Riemannian.Tensor.chartGramMatrix_eq_toMatrix α.1 hbase1,
        Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α.1 hp.1]
    · simp [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, hB_inl, hB_inr]
    · simp [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, hB_inl, hB_inr]
    · simp only [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, inner_tangentSpace_prod,
        hB_inr, inner_zero_left, zero_add, Matrix.fromBlocks_apply₂₂,
        Riemannian.Tensor.chartGramMatrix_eq_toMatrix α.2 hbase2,
        Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α.2 hp.2]
  have hdet_prod :
      (LinearMap.BilinForm.toMatrix B_prod' (innerₗ (TangentSpace (I₁.prod I₂) p))).det =
        (Riemannian.Tensor.chartGramMatrix (I := I₁) α.1 p.1).det *
          (Riemannian.Tensor.chartGramMatrix (I := I₂) α.2 p.2).det := by
    have hreidx : LinearMap.BilinForm.toMatrix B_prod' (innerₗ (TangentSpace (I₁.prod I₂) p)) =
        Matrix.reindex σ σ
          (LinearMap.BilinForm.toMatrix B_prod (innerₗ (TangentSpace (I₁.prod I₂) p))) := by
      ext i j; simp [hB_reindex, LinearMap.BilinForm.toMatrix_apply, Matrix.reindex_apply]
    rw [hreidx, Matrix.det_reindex_self, hgram_block, Matrix.det_fromBlocks_zero₁₂]
  have hdet_fin : (Riemannian.Tensor.chartGramMatrix (I := I₁.prod I₂) α p).det =
      (b_prod'.toMatrix b_fin).det ^ 2 *
        ((Riemannian.Tensor.chartGramMatrix (I := I₁) α.1 p.1).det *
          (Riemannian.Tensor.chartGramMatrix (I := I₂) α.2 p.2).det) := by
    rw [Riemannian.Tensor.chartGramMatrix_eq_toMatrix α hbase,
      ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix B_prod' B_fin
        (innerₗ (TangentSpace (I₁.prod I₂) p)),
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, htoMat, hdet_prod]
    ring
  rw [TauCeti.chartVolumeDensity_def, hdet_fin, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (Riemannian.Tensor.chartGramMatrix_det_nonneg α.1 p.1),
    ← TauCeti.chartVolumeDensity_def, ← TauCeti.chartVolumeDensity_def]

private theorem basis_addHaar_prod_eq
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (σ : Fin (Module.finrank ℝ E₁) ⊕ Fin (Module.finrank ℝ E₂) ≃
      Fin (Module.finrank ℝ (E₁ × E₂))) :
    let b_fin := Module.finBasis ℝ (E₁ × E₂)
    let b_prod' := ((Module.finBasis ℝ E₁).prod (Module.finBasis ℝ E₂)).reindex σ
    b_fin.addHaar =
      (Real.toNNReal |(b_prod'.toMatrix b_fin).det|⁻¹) •
        ((Module.finBasis ℝ E₁).addHaar.prod (Module.finBasis ℝ E₂).addHaar) := by
  intro b_fin b_prod'
  have hc_pos : 0 < |(b_prod'.toMatrix b_fin).det| := abs_pos.mpr fun h0 ↦ by
    have h1 := congrArg Matrix.det (b_prod'.toMatrix_mul_toMatrix_flip b_fin)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
  rw [b_fin.addHaar_eq_iff, smul_apply, ENNReal.smul_def, smul_eq_mul,
    ← Module.Basis.prod_addHaar, ← Module.Basis.addHaar_reindex _ σ,
    Module.Basis.coe_parallelepiped, Measure.addHaar_parallelepiped, Module.Basis.det_apply]
  change ENNReal.ofReal |(b_prod'.toMatrix b_fin).det|⁻¹ *
      ENNReal.ofReal |(b_prod'.toMatrix b_fin).det| = 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
    ENNReal.ofReal_one]

/-- **Riemannian product volume measure**: on compact second-countable Riemannian manifolds
`M₁` and `M₂`, the Riemannian volume of the product metric equals the product of the factor
volume measures. -/
theorem riemannianVolume_prod [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    [MeasurableSpace M₁] [BorelSpace M₁] [SecondCountableTopology M₁] [CompactSpace M₁]
    [MeasurableSpace M₂] [BorelSpace M₂] [SecondCountableTopology M₂] [CompactSpace M₂]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContinuousRiemannianBundle E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] :
    riemannianVolume (I₁.prod I₂) (M₁ × M₂) =
      (riemannianVolume I₁ M₁).prod (riemannianVolume I₂ M₂) := by
  let _ : MeasurableSpace E₁ := TauCeti.extChartAtMeasurableSpaceE
  let _ : BorelSpace E₁ := TauCeti.extChartAtBorelSpaceE
  let _ : MeasurableSpace E₂ := TauCeti.extChartAtMeasurableSpaceE
  let _ : BorelSpace E₂ := TauCeti.extChartAtBorelSpaceE
  symm; rw [TauCeti.eq_riemannianVolume_iff]; intro α
  have hsrc : (chartAt (ModelProd H₁ H₂) α).source =
      (chartAt H₁ α.1).source ×ˢ (chartAt H₂ α.2).source := rfl
  rw [hsrc, ← Measure.prod_restrict, TauCeti.riemannianVolume_restrict_source α.1,
    TauCeti.riemannianVolume_restrict_source α.2]
  have hfin1 : IsFiniteMeasure (TauCeti.chartRiemannianVolume (I := I₁) α.1) := by
    rw [← TauCeti.riemannianVolume_restrict_source α.1]; infer_instance
  have hfin2 : IsFiniteMeasure (TauCeti.chartRiemannianVolume (I := I₂) α.2) := by
    rw [← TauCeti.riemannianVolume_restrict_source α.2]; infer_instance
  let σ : Fin (Module.finrank ℝ E₁) ⊕ Fin (Module.finrank ℝ E₂) ≃
      Fin (Module.finrank ℝ (E₁ × E₂)) := Fintype.equivOfCardEq (by simp [Module.finrank_prod])
  let b_fin := Module.finBasis ℝ (E₁ × E₂)
  let b_prod' := ((Module.finBasis ℝ E₁).prod (Module.finBasis ℝ E₂)).reindex σ
  let c : ℝ := |(b_prod'.toMatrix b_fin).det|
  have hc_pos : 0 < c := abs_pos.mpr fun h0 ↦ by
    have h1 := congrArg Matrix.det (b_prod'.toMatrix_mul_toMatrix_flip b_fin)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
  let e1 := extChartAt I₁ α.1
  let e2 := extChartAt I₂ α.2
  let e12 := extChartAt (I₁.prod I₂) α
  have he12_tgt : e12.target = e1.target ×ˢ e2.target := by
    simp only [e12, e1, e2, extChartAt_prod]; rfl
  have he1_tgt_meas : MeasurableSet e1.target := by
    simpa only [e1, Set.range_domRestrict, PartialEquiv.image_source_eq_target] using
      (TauCeti.measurableEmbedding_extChartAt_restrict (I := I₁) α.1).measurableSet_range
  have he2_tgt_meas : MeasurableSet e2.target := by
    simpa only [e2, Set.range_domRestrict, PartialEquiv.image_source_eq_target] using
      (TauCeti.measurableEmbedding_extChartAt_restrict (I := I₂) α.2).measurableSet_range
  ext s hs
  rw [Measure.prod_apply hs, ← setLIntegral_univ,
    TauCeti.setLIntegral_chartRiemannianVolume (I := I₁) α.1 MeasurableSet.univ,
    TauCeti.chartRiemannianVolume_apply (I := I₁.prod I₂) α hs,
    show e1 '' (univ ∩ e1.source) = e1.target by rw [univ_inter, e1.image_source_eq_target]]
  have hmsEF : (Prod.instMeasurableSpace : MeasurableSpace (E₁ × E₂)) =
      TauCeti.extChartAtMeasurableSpaceE :=
    let _ : MeasurableSpace (E₁ × E₂) := Prod.instMeasurableSpace
    BorelSpace.measurable_eq
  have himg12_meas_borel :
      @MeasurableSet (E₁ × E₂) TauCeti.extChartAtMeasurableSpaceE (e12 '' (s ∩ e12.source)) := by
    let _ : MeasurableSpace (E₁ × E₂) := TauCeti.extChartAtMeasurableSpaceE
    rw [← Set.image_domRestrict]
    exact (TauCeti.measurableEmbedding_extChartAt_restrict
      (I := I₁.prod I₂) α).measurableSet_image.mpr (hs.preimage measurable_subtype_coe)
  have hRHS_ind :
      @MeasureTheory.lintegral (E₁ × E₂) TauCeti.extChartAtMeasurableSpaceE
        ((@Module.Basis.addHaar _ _ _ _ _ TauCeti.extChartAtMeasurableSpaceE
            TauCeti.extChartAtBorelSpaceE b_fin).restrict (e12 '' (s ∩ e12.source)))
        (fun y ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁.prod I₂) α (e12.symm y))) =
        @MeasureTheory.lintegral (E₁ × E₂) Prod.instMeasurableSpace
          (((Module.finBasis ℝ E₁).addHaar.prod (Module.finBasis ℝ E₂).addHaar).restrict
            (e1.target ×ˢ e2.target))
          (fun y ↦ s.indicator (fun p ↦
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁) α.1 p.1) *
              ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₂) α.2 p.2)) (e12.symm y)) := by
    have himg12_sub : e12 '' (s ∩ e12.source) ⊆ e12.target :=
      (Set.image_mono inter_subset_right).trans e12.image_source_eq_target.subset
    have hcast : ∀ (m : MeasurableSpace (E₁ × E₂)) (_ : m = Prod.instMeasurableSpace)
        [BorelSpace (α := E₁ × E₂)],
        @MeasureTheory.lintegral (E₁ × E₂) m
          ((@Module.Basis.addHaar _ _ _ _ _ m _ b_fin).restrict (e12 '' (s ∩ e12.source)))
          (fun y ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁.prod I₂) α (e12.symm y))) =
        @MeasureTheory.lintegral (E₁ × E₂) Prod.instMeasurableSpace
          (((Module.finBasis ℝ E₁).addHaar.prod (Module.finBasis ℝ E₂).addHaar).restrict
            (e1.target ×ˢ e2.target))
          (fun y ↦ s.indicator (fun p ↦
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁) α.1 p.1) *
              ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₂) α.2 p.2)) (e12.symm y)) := by
      rintro m rfl _
      have himg12_meas : @MeasurableSet (E₁ × E₂) Prod.instMeasurableSpace
          (e12 '' (s ∩ e12.source)) := hmsEF.symm ▸ himg12_meas_borel
      have he12_tgt_meas : @MeasurableSet (E₁ × E₂) Prod.instMeasurableSpace
          (e1.target ×ˢ e2.target) := he1_tgt_meas.prod he2_tgt_meas
      let _ : MeasurableSpace (E₁ × E₂) := Prod.instMeasurableSpace
      rw [basis_addHaar_prod_eq (E₁ := E₁) (E₂ := E₂) σ, Measure.restrict_smul,
        lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      change ENNReal.ofReal c⁻¹ * _ = _
      rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator himg12_meas,
        ← lintegral_indicator he12_tgt_meas]
      refine lintegral_congr fun y ↦ ?_
      by_cases hyt : y ∈ e1.target ×ˢ e2.target
      · have hyt12 : y ∈ e12.target := he12_tgt.symm ▸ hyt
        have hp_src : e12.symm y ∈ (chartAt (ModelProd H₁ H₂) α).source := by
          simpa only [e12, extChartAt_source] using e12.map_target hyt12
        have hmem : y ∈ e12 '' (s ∩ e12.source) ↔ e12.symm y ∈ s :=
          ⟨fun ⟨_, ⟨hqs, hqsrc⟩, hq⟩ ↦ by simpa [← hq, e12.left_inv hqsrc] using hqs,
            fun hys ↦ ⟨e12.symm y, ⟨hys, e12.map_target hyt12⟩, e12.right_inv hyt12⟩⟩
        by_cases hys : e12.symm y ∈ s
        · rw [Set.indicator_of_mem (hmem.mpr hys), Set.indicator_of_mem hyt,
            Set.indicator_of_mem hys, chartVolumeDensity_prod_eq σ α (e12.symm y) hp_src,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), ← mul_assoc,
            inv_mul_cancel₀ hc_pos.ne', one_mul,
            ENNReal.ofReal_mul (TauCeti.chartVolumeDensity_nonneg _ _)]
        · rw [Set.indicator_of_notMem (mt hmem.mp hys), Set.indicator_of_mem hyt,
            Set.indicator_of_notMem hys]
      · rw [Set.indicator_of_notMem (fun hy ↦ hyt (he12_tgt ▸ himg12_sub hy)),
          Set.indicator_of_notMem hyt]
    exact @hcast TauCeti.extChartAtMeasurableSpaceE hmsEF.symm TauCeti.extChartAtBorelSpaceE
  let _ : MeasurableSpace (E₁ × E₂) := Prod.instMeasurableSpace
  change _ = @MeasureTheory.lintegral (E₁ × E₂) TauCeti.extChartAtMeasurableSpaceE
    ((@Module.Basis.addHaar _ _ _ _ _ TauCeti.extChartAtMeasurableSpaceE
        TauCeti.extChartAtBorelSpaceE b_fin).restrict (e12 '' (s ∩ e12.source)))
    (fun y ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁.prod I₂) α (e12.symm y)))
  rw [hRHS_ind, ← Measure.prod_restrict, lintegral_prod]
  · refine setLIntegral_congr_fun he1_tgt_meas fun y1 _ ↦ ?_
    rw [TauCeti.chartRiemannianVolume_apply (I := I₂) α.2 (hs.preimage measurable_prodMk_left)]
    have himg2_sub : e2 '' ((Prod.mk (e1.symm y1) ⁻¹' s) ∩ e2.source) ⊆ e2.target :=
      (Set.image_mono inter_subset_right).trans e2.image_source_eq_target.subset
    have himg2_meas : MeasurableSet (e2 '' ((Prod.mk (e1.symm y1) ⁻¹' s) ∩ e2.source)) := by
      rw [← Set.image_domRestrict]
      exact (TauCeti.measurableEmbedding_extChartAt_restrict (I := I₂) α.2).measurableSet_image.mpr
        ((hs.preimage measurable_prodMk_left).preimage measurable_subtype_coe)
    rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator himg2_meas,
      ← lintegral_indicator he2_tgt_meas]
    refine lintegral_congr fun y2 ↦ ?_
    by_cases hy2 : y2 ∈ e2.target
    · have hmem2 : y2 ∈ e2 '' ((Prod.mk (e1.symm y1) ⁻¹' s) ∩ e2.source) ↔
          (e1.symm y1, e2.symm y2) ∈ s :=
        ⟨fun ⟨_, ⟨hqs, hqsrc⟩, hq⟩ ↦ by simpa [← hq, e2.left_inv hqsrc] using hqs,
          fun hqs ↦ ⟨e2.symm y2, ⟨hqs, e2.map_target hy2⟩, e2.right_inv hy2⟩⟩
      have he12_eq : e12.symm (y1, y2) = (e1.symm y1, e2.symm y2) := rfl
      by_cases hqs : (e1.symm y1, e2.symm y2) ∈ s
      · rw [Set.indicator_of_mem (hmem2.mpr hqs), Set.indicator_of_mem hy2, he12_eq,
          Set.indicator_of_mem hqs]
      · rw [Set.indicator_of_notMem (mt hmem2.mp hqs), Set.indicator_of_mem hy2, he12_eq,
          Set.indicator_of_notMem hqs]
    · rw [Set.indicator_of_notMem (fun hy ↦ hy2 (himg2_sub hy)), Set.indicator_of_notMem hy2]
  · rw [Measure.prod_restrict]
    have himg12_meas : @MeasurableSet (E₁ × E₂) Prod.instMeasurableSpace
        (e12 '' (s ∩ e12.source)) := hmsEF.symm ▸ himg12_meas_borel
    have he12_tgt_meas : MeasurableSet (e1.target ×ˢ e2.target) := he1_tgt_meas.prod he2_tgt_meas
    have hcont_symm : ContinuousOn e12.symm (e1.target ×ˢ e2.target) :=
      he12_tgt ▸ continuousOn_extChartAt_symm (I := I₁.prod I₂) α
    have hcont1 : ContinuousOn (fun p : M₁ × M₂ ↦
        TauCeti.chartVolumeDensity (I := I₁) α.1 p.1) e12.source := by
      let _ : IsManifold I₁ (0 + 1) M₁ := by simpa only [zero_add] using ‹IsManifold I₁ 1 M₁›
      let _ : IsContMDiffRiemannianBundle I₁ 0 E₁ (fun x : M₁ ↦ TangentSpace I₁ x) :=
        IsContinuousRiemannianBundle.toIsContMDiffZero
      have hc1 : ContinuousOn (TauCeti.chartVolumeDensity (I := I₁) α.1) e1.source := by
        simpa only [e1, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
          (TauCeti.contMDiffOn_chartVolumeDensity (I := I₁) (n := 0) α.1).continuousOn
      exact hc1.comp continuous_fst.continuousOn fun p hp ↦ by
        rw [extChartAt_source] at hp ⊢; exact hp.1
    have hcont2 : ContinuousOn (fun p : M₁ × M₂ ↦
        TauCeti.chartVolumeDensity (I := I₂) α.2 p.2) e12.source := by
      let _ : IsManifold I₂ (0 + 1) M₂ := by simpa only [zero_add] using ‹IsManifold I₂ 1 M₂›
      let _ : IsContMDiffRiemannianBundle I₂ 0 E₂ (fun y : M₂ ↦ TangentSpace I₂ y) :=
        IsContinuousRiemannianBundle.toIsContMDiffZero
      have hc2 : ContinuousOn (TauCeti.chartVolumeDensity (I := I₂) α.2) e2.source := by
        simpa only [e2, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
          (TauCeti.contMDiffOn_chartVolumeDensity (I := I₂) (n := 0) α.2).continuousOn
      exact hc2.comp continuous_snd.continuousOn fun p hp ↦ by
        rw [extChartAt_source] at hp ⊢; exact hp.2
    have hae1 : AEMeasurable
        (fun y : E₁ × E₂ ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁) α.1 (e12.symm y).1))
        (((Module.finBasis ℝ E₁).addHaar.prod (Module.finBasis ℝ E₂).addHaar).restrict
          (e1.target ×ˢ e2.target)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (hcont1.comp hcont_symm fun _ hy ↦ e12.map_target (he12_tgt.symm ▸ hy))).aemeasurable
        he12_tgt_meas
    have hae2 : AEMeasurable
        (fun y : E₁ × E₂ ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₂) α.2 (e12.symm y).2))
        (((Module.finBasis ℝ E₁).addHaar.prod (Module.finBasis ℝ E₂).addHaar).restrict
          (e1.target ×ˢ e2.target)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (hcont2.comp hcont_symm fun _ hy ↦ e12.map_target (he12_tgt.symm ▸ hy))).aemeasurable
        he12_tgt_meas
    refine ((hae1.mul hae2).indicator himg12_meas).congr ?_
    filter_upwards [ae_restrict_mem he12_tgt_meas] with y hy
    have hyt12 : y ∈ e12.target := he12_tgt.symm ▸ hy
    have hmem : y ∈ e12 '' (s ∩ e12.source) ↔ e12.symm y ∈ s :=
      ⟨fun ⟨_, ⟨hqs, hqsrc⟩, hq⟩ ↦ by simpa [← hq, e12.left_inv hqsrc] using hqs,
        fun hys ↦ ⟨e12.symm y, ⟨hys, e12.map_target hyt12⟩, e12.right_inv hyt12⟩⟩
    by_cases hys : e12.symm y ∈ s
    · rw [Set.indicator_of_mem (hmem.mpr hys), Set.indicator_of_mem hys]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp hys), Set.indicator_of_notMem hys]

/-- **Product gradient decomposition**: for a differentiable function `F : M₁ × M₂ → ℝ`,
the gradient at `(x, y)` splits orthogonally into the factor gradients. -/
theorem tangentSpaceProdEquiv_mgradient [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {F : M₁ × M₂ → ℝ} {p : M₁ × M₂}
    (hF : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ) F p) :
    tangentSpaceProdEquiv p (mgradient (I₁.prod I₂) F p) =
      (mgradient I₁ (fun x ↦ F (x, p.2)) p.1, mgradient I₂ (fun y ↦ F (p.1, y)) p.2) := by
  ext : 1
  · apply ext_inner_right ℝ; intro v₁
    have hsw_md : MDifferentiableAt (I₂.prod I₁) (I₁.prod I₂) Prod.swap (p.2, p.1) :=
      mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
    have hswap : MDifferentiableAt (I₂.prod I₁) 𝓘(ℝ) (F ∘ Prod.swap) (p.2, p.1) :=
      hF.comp_of_eq _ hsw_md (Prod.mk.eta (p := p))
    have hcur := congrArg (fun L : TangentSpace I₁ p.1 →L[ℝ] ℝ ↦ L v₁)
      (TauCeti.mvfderiv_curry_right p.2 p.1 hswap)
    have hsw_val := congrArg (fun L : TangentSpace (I₂.prod I₁) (p.2, p.1) →L[ℝ] ℝ ↦
        L ((0 : TangentSpace I₂ p.2), v₁))
      (mvfderiv_comp_of_eq hF hsw_md (Prod.mk.eta (p := p)))
    have hcomp : mvfderiv I₁ (fun x ↦ F (x, p.2)) p.1 v₁ =
        mvfderiv (I₁.prod I₂) F p ((tangentSpaceProdEquiv p).symm (v₁, 0)) := by
      have h1 : mvfderiv I₁ (fun x ↦ F (x, p.2)) p.1 v₁ =
          mvfderiv (I₂.prod I₁) (F ∘ Prod.swap) (p.2, p.1) ((0 : TangentSpace I₂ p.2), v₁) :=
        hcur
      have h2 : mvfderiv (I₂.prod I₁) (F ∘ Prod.swap) (p.2, p.1) ((0 : TangentSpace I₂ p.2), v₁) =
          mvfderiv (I₁.prod I₂) F p ((tangentSpaceProdEquiv p).symm (v₁, 0)) := by
        rw [tangentSpaceProdEquiv_symm_apply]
        exact hsw_val.trans (by
          change mvfderiv (I₁.prod I₂) F p
            (mfderiv (I₂.prod I₁) (I₁.prod I₂) Prod.swap (p.2, p.1) (0, v₁)) = _
          rw [TauCeti.mfderiv_swap]; rfl)
      exact h1.trans h2
    have h1 := inner_mgradient (I := I₁.prod I₂) (f := F) (x := p)
      ((tangentSpaceProdEquiv p).symm (v₁, 0))
    rw [inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right,
      add_zero] at h1
    rw [h1, ← hcomp, inner_mgradient]
  · apply ext_inner_right ℝ; intro v₂
    have hcur := congrArg (fun L : TangentSpace I₂ p.2 →L[ℝ] ℝ ↦ L v₂)
      (TauCeti.mvfderiv_curry_right p.1 p.2 hF)
    have hcomp : mvfderiv I₂ (fun y ↦ F (p.1, y)) p.2 v₂ =
        mvfderiv (I₁.prod I₂) F p ((tangentSpaceProdEquiv p).symm (0, v₂)) := by
      rw [tangentSpaceProdEquiv_symm_apply]
      exact hcur
    have h2 := inner_mgradient (I := I₁.prod I₂) (f := F) (x := p)
      ((tangentSpaceProdEquiv p).symm (0, v₂))
    rw [inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right,
      zero_add] at h2
    rw [h2, ← hcomp, inner_mgradient]

/-- **Product gradient norm splitting**: for a differentiable function `F : M₁ × M₂ → ℝ`,
`‖∇ F (x, y)‖² = ‖∇₁ F (x, y)‖² + ‖∇₂ F (x, y)‖²`. -/
theorem norm_sq_mgradient_prod [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {F : M₁ × M₂ → ℝ} {p : M₁ × M₂}
    (hF : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ) F p) :
    ‖mgradient (I₁.prod I₂) F p‖ ^ 2 =
      ‖mgradient I₁ (fun x ↦ F (x, p.2)) p.1‖ ^ 2 +
        ‖mgradient I₂ (fun y ↦ F (p.1, y)) p.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_prod,
    tangentSpaceProdEquiv_mgradient hF, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Smoothness and Cauchy–Schwarz gradient bound for the fiberwise average
`g(x) = V₂⁻¹ ∫ F(x, y) dV₂` on a compact factor `M₂`. -/
private theorem contMDiff_and_mgradient_fiberAvg
    [IsManifold I₁ ∞ M₁] [I₁.Boundaryless]
    [IsManifold I₂ ∞ M₂] [I₂.Boundaryless] [CompactSpace M₂] [Nonempty M₂]
    [MeasurableSpace M₂] [BorelSpace M₂]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContinuousRiemannianBundle E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {F : M₁ × M₂ → ℝ} (hF : ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ F) :
    let μ₂ := riemannianVolume I₂ M₂
    let V₂ := riemannianTotalVolume I₂ M₂
    let g : M₁ → ℝ := fun x ↦ V₂⁻¹ * ∫ y, F (x, y) ∂μ₂
    ContMDiff I₁ 𝓘(ℝ) ∞ g ∧
      ∀ x : M₁, ‖mgradient I₁ g x‖ ^ 2 ≤
        V₂⁻¹ * ∫ y, ‖mgradient I₁ (fun x' ↦ F (x', y)) x‖ ^ 2 ∂μ₂ := by
  intro μ₂ V₂ g
  have hV₂_pos : 0 < V₂ := riemannianTotalVolume_pos
  have hlocal (x₀ : M₁) :
      ContMDiffAt I₁ 𝓘(ℝ) ∞ g x₀ ∧
        ‖mgradient I₁ g x₀‖ ^ 2 ≤
          V₂⁻¹ * ∫ y, ‖mgradient I₁ (fun x' ↦ F (x', y)) x₀‖ ^ 2 ∂μ₂ := by
    let e := extChartAt I₁ x₀
    let s := e.target
    have hs : IsOpen s := isOpen_extChartAt_target x₀
    let f : M₂ → E₁ → ℝ := fun y z ↦ F (e.symm z, y)
    have hf_cont : ∀ y, ContDiffOn ℝ ∞ (f y) s := fun y ↦
      ((hF.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm x₀)).contDiffOn
    have hjets (k : ℕ) : ContinuousOn (fun p : M₂ × E₁ ↦ iteratedFDeriv ℝ k (f p.1) p.2)
        (univ ×ˢ s) := by
      have hcd : ContMDiffOn (I₂.prod 𝓘(ℝ, E₁)) 𝓘(ℝ) ∞
          (fun p : M₂ × E₁ ↦ F (e.symm p.2, p.1)) (univ ×ˢ s) :=
        hF.comp_contMDiffOn (((contMDiffOn_extChartAt_symm x₀).comp contMDiff_snd.contMDiffOn
          (fun _ (hp : _ ∈ univ ×ˢ s) ↦ hp.2)).prodMk contMDiff_fst.contMDiffOn)
      intro ⟨y₀, z₀⟩ ⟨_, hz₀⟩
      let e₂ := extChartAt I₂ y₀
      have hopen_prod : IsOpen (e₂.target ×ˢ s) := (isOpen_extChartAt_target y₀).prod hs
      have hchart : ContDiffOn ℝ ∞ (fun q : E₂ × E₁ ↦ F (e.symm q.2, e₂.symm q.1))
          (e₂.target ×ˢ s) := by
        have hcm := hcd.comp (((contMDiffOn_extChartAt_symm y₀).comp contMDiff_fst.contMDiffOn
          (fun _ (hq : _ ∈ e₂.target ×ˢ s) ↦ hq.1)).prodMk contMDiff_snd.contMDiffOn)
          (fun _ (hq : _ ∈ e₂.target ×ˢ s) ↦ ⟨mem_univ _, hq.2⟩)
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcm
        exact hcm.contDiffOn
      have hcont_chart : ContinuousOn (fun q : E₂ × E₁ ↦
            iteratedFDeriv ℝ k (fun z ↦ F (e.symm z, e₂.symm q.1)) q.2) (e₂.target ×ˢ s) := by
        refine (hchart.continuousOn_iteratedFDerivWithin_prod_right hopen_prod.uniqueDiffOn k
          (by simp)).congr fun q hq ↦ ?_
        have hcd_q : ContDiffAt ℝ k (fun z ↦ F (e.symm z, e₂.symm q.1)) q.2 :=
          ((hf_cont (e₂.symm q.1) q.2 hq.2).contDiffAt (hs.mem_nhds hq.2)).of_le (by simp)
        exact (iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hcd_q hq.2).symm
      have hback : ContinuousAt (fun p : M₂ × E₁ ↦ (e₂ p.1, p.2)) (y₀, z₀) :=
        (ContinuousAt.comp (g := e₂) (f := Prod.fst) (x := (y₀, z₀))
          ((continuousOn_extChartAt (I := I₂) y₀).continuousAt
            ((isOpen_extChartAt_source (I := I₂) y₀).mem_nhds
              (mem_extChartAt_source (I := I₂) y₀)))
          continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
      refine ((hcont_chart.continuousAt (hopen_prod.mem_nhds
        ⟨mem_extChartAt_target y₀, hz₀⟩)).comp hback |>.congr ?_).continuousWithinAt
      filter_upwards [((isOpen_extChartAt_source (I := I₂) y₀).prod hs).mem_nhds
        ⟨mem_extChartAt_source (I := I₂) y₀, hz₀⟩] with p hp
      simp [f, e₂.left_inv hp.1]
    have hsmooth_int : ContDiffOn ℝ ∞ (fun z ↦ ∫ y, f y z ∂μ₂) s :=
      contDiffOn_integral_of_continuous_jets (μ := μ₂) hs hf_cont hjets
    have he_mdiff : MDifferentiableAt I₁ 𝓘(ℝ, E₁) e x₀ :=
      (contMDiffAt_extChartAt (I := I₁) (n := ∞) (x := x₀)).mdifferentiableAt (by simp)
    have hg_at : ContMDiffAt I₁ 𝓘(ℝ) ∞ g x₀ := by
      refine ((contMDiffAt_const (c := V₂⁻¹)).mul
        ((hsmooth_int.contDiffAt (hs.mem_nhds (mem_extChartAt_target x₀))).comp_contMDiffAt
          (contMDiffAt_extChartAt (I := I₁) (x := x₀)))
        ).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source (I := I₁) x₀).mem_nhds
        (mem_extChartAt_source (I := I₁) x₀)] with x hx
      change g x = V₂⁻¹ * ∫ y, F (e.symm (e x), y) ∂μ₂
      simp_rw [e.left_inv hx]; rfl
    have hfd_cont : Continuous (fun y : M₂ ↦ fderiv ℝ (f y) (e x₀)) := by
      let C := (continuousMultilinearCurryFin1 ℝ E₁ ℝ).toContinuousLinearEquiv
      exact (C.continuous.comp ((hjets 1).comp_continuous (continuous_id.prodMk continuous_const)
        (fun y ↦ ⟨mem_univ y, mem_extChartAt_target x₀⟩))).congr fun y ↦ by
          ext w; simp [C, e, iteratedFDeriv_one_apply]
    have hmvf_y (y : M₂) :
        mvfderiv I₁ (fun x' ↦ F (x', y)) x₀ =
          (fderiv ℝ (f y) (e x₀)).comp (mvfderiv I₁ e x₀) := by
      have heq_y : (fun x ↦ F (x, y)) =ᶠ[𝓝 x₀] (f y) ∘ e := by
        filter_upwards [(isOpen_extChartAt_source (I := I₁) x₀).mem_nhds
          (mem_extChartAt_source (I := I₁) x₀)] with x hx
        simp [f, e.left_inv hx]
      have hdiff_y : DifferentiableAt ℝ (f y) (e x₀) :=
        ((hf_cont y (e x₀) (mem_extChartAt_target x₀)).contDiffAt
          (hs.mem_nhds (mem_extChartAt_target x₀))).differentiableAt (by simp)
      ext w
      rw [heq_y.mvfderiv_eq, TauCeti.mvfderiv_comp_apply_of_differentiableAt hdiff_y he_mdiff]; rfl
    have hfderiv_int :
        fderiv ℝ (fun z ↦ ∫ y, f y z ∂μ₂) (e x₀) = ∫ y, fderiv ℝ (f y) (e x₀) ∂μ₂ := by
      let C := (continuousMultilinearCurryFin1 ℝ E₁ ℝ).toContinuousLinearEquiv
      have h1 := congrArg C (iteratedFDeriv_integral_of_continuous_jets (μ := μ₂) hs hf_cont
        hjets 1 (mem_extChartAt_target x₀))
      rw [← ContinuousLinearEquiv.integral_comp_comm C] at h1
      have hLHS : C (iteratedFDeriv ℝ 1 (fun z ↦ ∫ y, f y z ∂μ₂) (extChartAt I₁ x₀ x₀)) =
          fderiv ℝ (fun z ↦ ∫ y, f y z ∂μ₂) (e x₀) := by
        ext w; simp [C, e, iteratedFDeriv_one_apply]
      have hRHS : (fun y : M₂ ↦ C (iteratedFDeriv ℝ 1 (f y) (extChartAt I₁ x₀ x₀))) =
          fun y ↦ fderiv ℝ (f y) (e x₀) := funext fun y ↦ by
        ext w; simp [C, e, iteratedFDeriv_one_apply]
      rwa [hLHS, hRHS] at h1
    have hcont_grad : Continuous (fun y : M₂ ↦ mgradient I₁ (fun x' ↦ F (x', y)) x₀) := by
      let R := (InnerProductSpace.toDual ℝ (TangentSpace I₁ x₀)).symm.toContinuousLinearEquiv
      have hcont_mvf : Continuous (fun y : M₂ ↦ mvfderiv I₁ (fun x' ↦ F (x', y)) x₀) := by
        simp_rw [hmvf_y]
        exact ((ContinuousLinearMap.compL ℝ (TangentSpace I₁ x₀) E₁ ℝ).flip
          (mvfderiv I₁ e x₀)).continuous.comp hfd_cont
      refine (R.continuous.comp hcont_mvf).congr fun y ↦ ?_
      apply ext_inner_right ℝ; intro w
      rw [inner_mgradient]
      exact InnerProductSpace.toDual_symm_apply
    have hint_grad : Integrable (fun y : M₂ ↦ mgradient I₁ (fun x' ↦ F (x', y)) x₀) μ₂ :=
      hcont_grad.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgrad_eq : mgradient I₁ g x₀ = V₂⁻¹ • ∫ y, mgradient I₁ (fun x' ↦ F (x', y)) x₀ ∂μ₂ := by
      apply ext_inner_right ℝ; intro w
      have heq_loc : g =ᶠ[𝓝 x₀] fun x ↦ V₂⁻¹ • ((fun z ↦ ∫ y, f y z ∂μ₂) ∘ e) x := by
        filter_upwards [(isOpen_extChartAt_source (I := I₁) x₀).mem_nhds
          (mem_extChartAt_source (I := I₁) x₀)] with x hx
        simp [g, f, e.left_inv hx]
      have hdiff_int : DifferentiableAt ℝ (fun z ↦ ∫ y, f y z ∂μ₂) (e x₀) :=
        (hsmooth_int.contDiffAt (hs.mem_nhds (mem_extChartAt_target x₀))).differentiableAt (by simp)
      have hmvf_g : mvfderiv I₁ g x₀ w =
          V₂⁻¹ * ∫ y, mvfderiv I₁ (fun x' ↦ F (x', y)) x₀ w ∂μ₂ := by
        rw [heq_loc.mvfderiv_eq, mvfderiv_const_smul (hdiff_int.mdifferentiableAt.comp x₀ he_mdiff),
          smul_apply, smul_eq_mul,
          TauCeti.mvfderiv_comp_apply_of_differentiableAt hdiff_int he_mdiff, hfderiv_int,
          ContinuousLinearMap.integral_apply
            (hfd_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only; rw [hmvf_y y]; rfl
      rw [inner_mgradient, hmvf_g, inner_smul_left, conj_trivial, real_inner_comm]
      change V₂⁻¹ * _ = V₂⁻¹ * (innerSL ℝ w) (∫ y, mgradient I₁ (fun x' ↦ F (x', y)) x₀ ∂μ₂)
      rw [← (innerSL ℝ w).integral_comp_comm hint_grad]
      congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_)
      change mvfderiv I₁ (fun x' ↦ F (x', y)) x₀ w =
        inner ℝ w (mgradient I₁ (fun x' ↦ F (x', y)) x₀)
      rw [real_inner_comm, inner_mgradient]
    have hgrad_bound : ‖mgradient I₁ g x₀‖ ^ 2 ≤
        V₂⁻¹ * ∫ y, ‖mgradient I₁ (fun x' ↦ F (x', y)) x₀‖ ^ 2 ∂μ₂ := by
      let φ : M₂ → ℝ := fun y ↦ ‖mgradient I₁ (fun x' ↦ F (x', y)) x₀‖
      have hφ2_int : Integrable (fun y ↦ φ y ^ 2) μ₂ :=
        (hcont_grad.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      let a : ℝ := V₂⁻¹ * ∫ y, φ y ∂μ₂
      have hcs : (∫ y, φ y ∂μ₂) ^ 2 ≤ V₂ * ∫ y, φ y ^ 2 ∂μ₂ := by
        have hnonneg : 0 ≤ ∫ y, (φ y - a) ^ 2 ∂μ₂ := integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : ∫ y, (φ y - a) ^ 2 ∂μ₂ =
            ((∫ y, φ y ^ 2 ∂μ₂) - (2 * a) * (∫ y, φ y ∂μ₂)) + a ^ 2 * V₂ := by
          have hφ_int : Integrable (fun y ↦ φ y) μ₂ := hint_grad.norm
          rw [show (fun y ↦ (φ y - a) ^ 2) = fun y ↦ (φ y ^ 2 - (2 * a) * φ y) + a ^ 2 from
              funext fun y ↦ by ring,
            integral_add (f := fun y ↦ φ y ^ 2 - (2 * a) * φ y) (g := fun _ ↦ a ^ 2)
              (hφ2_int.sub (hφ_int.const_mul _)) (integrable_const _),
            integral_sub (f := fun y ↦ φ y ^ 2) (g := fun y ↦ (2 * a) * φ y)
              hφ2_int (hφ_int.const_mul _),
            integral_const_mul, MeasureTheory.integral_const,
            smul_eq_mul, ← riemannianTotalVolume_def, mul_comm V₂]
        rw [hexp] at hnonneg
        have hmul := mul_nonneg hV₂_pos.le hnonneg
        have halg : V₂ * (((∫ y, φ y ^ 2 ∂μ₂) - (2 * a) * (∫ y, φ y ∂μ₂)) + a ^ 2 * V₂) =
            V₂ * (∫ y, φ y ^ 2 ∂μ₂) - (∫ y, φ y ∂μ₂) ^ 2 := by
          dsimp only [a]; field_simp [hV₂_pos.ne']; ring
        linarith
      rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV₂_pos.le)]
      calc (V₂⁻¹ * ‖∫ y, mgradient I₁ (fun x' ↦ F (x', y)) x₀ ∂μ₂‖) ^ 2
          ≤ (V₂⁻¹ * ∫ y, φ y ∂μ₂) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
                (inv_nonneg.mpr hV₂_pos.le)) 2
        _ = (V₂⁻¹) ^ 2 * (∫ y, φ y ∂μ₂) ^ 2 := by ring
        _ ≤ (V₂⁻¹) ^ 2 * (V₂ * ∫ y, φ y ^ 2 ∂μ₂) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = V₂⁻¹ * ∫ y, φ y ^ 2 ∂μ₂ := by field_simp [hV₂_pos.ne']
    exact ⟨hg_at, hgrad_bound⟩
  exact ⟨fun x ↦ (hlocal x).1, fun x ↦ (hlocal x).2⟩

/-- **Riemannian product spectral formula**: on the Riemannian product `M₁ × M₂` of two
compact second-countable boundaryless nonempty positive-dimensional smooth Riemannian manifolds,
`firstLaplaceEigenvalue (I₁.prod I₂) (M₁ × M₂) = min (firstLaplaceEigenvalue I₁ M₁)
  (firstLaplaceEigenvalue I₂ M₂)`. -/
theorem firstLaplaceEigenvalue_prod
    [T2Space M₁] [IsManifold I₁ ∞ M₁] [I₁.Boundaryless] [CompactSpace M₁] [Nonempty M₁]
    [SecondCountableTopology M₁] [MeasurableSpace M₁] [BorelSpace M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    [T2Space M₂] [IsManifold I₂ ∞ M₂] [I₂.Boundaryless] [CompactSpace M₂] [Nonempty M₂]
    [SecondCountableTopology M₂] [MeasurableSpace M₂] [BorelSpace M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContinuousRiemannianBundle E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (hdim₁ : 0 < Module.finrank ℝ E₁) (hdim₂ : 0 < Module.finrank ℝ E₂) :
    firstLaplaceEigenvalue (I₁.prod I₂) (M₁ × M₂) =
      min (firstLaplaceEigenvalue I₁ M₁) (firstLaplaceEigenvalue I₂ M₂) := by
  let μ₁ := riemannianVolume I₁ M₁
  let μ₂ := riemannianVolume I₂ M₂
  let μ := riemannianVolume (I₁.prod I₂) (M₁ × M₂)
  have hμ_eq : μ = μ₁.prod μ₂ := riemannianVolume_prod
  let V₁ := riemannianTotalVolume I₁ M₁
  let V₂ := riemannianTotalVolume I₂ M₂
  have hV₁_pos : 0 < V₁ := riemannianTotalVolume_pos
  have hV₂_pos : 0 < V₂ := riemannianTotalVolume_pos
  obtain ⟨y_wit⟩ := ‹Nonempty M₂›
  obtain ⟨x_wit⟩ := ‹Nonempty M₁›
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [firstLaplaceEigenvalue_def I₁ M₁]
      obtain ⟨f₀, hf₀_sm, hf₀_mean, hf₀_nz⟩ :=
        exists_smooth_mean_zero_ne_zero (I := I₁) (M := M₁) hdim₁
      refine le_csInf ⟨_, f₀, hf₀_sm, hf₀_mean, hf₀_nz, rfl⟩ ?_
      rintro r ⟨f, hf_sm, hf_mean, ⟨x₀, hx₀⟩, rfl⟩
      let F : M₁ × M₂ → ℝ := f ∘ Prod.fst
      have hF_sm : ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ F := hf_sm.comp contMDiff_fst
      have hF_mean : ∫ p, F p ∂μ = 0 := by
        rw [hμ_eq, integral_prod _ (hF_sm.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
        simp only [F, Function.comp_apply, MeasureTheory.integral_const, smul_eq_mul,
          integral_const_mul]
        dsimp only [μ₁]
        rw [hf_mean, mul_zero]
      have hle := firstLaplaceEigenvalue_le_rayleighQuotient (I := I₁.prod I₂) hF_sm hF_mean
        ⟨(x₀, y_wit), hx₀⟩
      have hF_grad (p : M₁ × M₂) : ‖mgradient (I₁.prod I₂) F p‖ ^ 2 = ‖mgradient I₁ f p.1‖ ^ 2 := by
        rw [norm_sq_mgradient_prod (hF_sm.mdifferentiable (by simp) p)]
        have hc : mgradient I₂ (fun _ : M₂ ↦ f p.1) p.2 = 0 :=
          ext_inner_right ℝ fun w ↦ by
            rw [inner_mgradient, inner_zero_left, mvfderiv_const, zero_apply]
        simp [F, hc]
      have hnum : ∫ p, ‖mgradient (I₁.prod I₂) F p‖ ^ 2 ∂μ =
          V₂ * ∫ x, ‖mgradient I₁ f x‖ ^ 2 ∂μ₁ := by
        let h1 : M₁ → ℝ := fun x ↦ ‖mgradient I₁ f x‖ ^ 2
        have hg : Continuous (h1 ∘ Prod.fst : M₁ × M₂ → ℝ) :=
          (continuous_norm_sq_mgradient (hf_sm.of_le (by simp))).comp continuous_fst
        simp_rw [hF_grad]; rw [hμ_eq]
        change ∫ p, (h1 ∘ Prod.fst) p ∂(μ₁.prod μ₂) = V₂ * ∫ x, h1 x ∂μ₁
        rw [integral_prod (h1 ∘ Prod.fst)
          (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        simp only [Function.comp_apply, MeasureTheory.integral_const, smul_eq_mul,
          integral_const_mul]
        dsimp only [μ₂, V₂]; rw [riemannianTotalVolume_def]
      have hden : ∫ p, F p ^ 2 ∂μ = V₂ * ∫ x, f x ^ 2 ∂μ₁ := by
        rw [hμ_eq, integral_prod (fun p : M₁ × M₂ ↦ F p ^ 2)
          ((hF_sm.continuous.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
        simp only [F, Function.comp_apply, MeasureTheory.integral_const, smul_eq_mul,
          integral_const_mul]
        dsimp only [μ₂, V₂]; rw [riemannianTotalVolume_def]
      rwa [hnum, hden, mul_div_mul_left _ _ hV₂_pos.ne'] at hle
    · rw [firstLaplaceEigenvalue_def I₂ M₂]
      obtain ⟨f₀, hf₀_sm, hf₀_mean, hf₀_nz⟩ :=
        exists_smooth_mean_zero_ne_zero (I := I₂) (M := M₂) hdim₂
      refine le_csInf ⟨_, f₀, hf₀_sm, hf₀_mean, hf₀_nz, rfl⟩ ?_
      rintro r ⟨f, hf_sm, hf_mean, ⟨y₀, hy₀⟩, rfl⟩
      let F : M₁ × M₂ → ℝ := f ∘ Prod.snd
      have hF_sm : ContMDiff (I₁.prod I₂) 𝓘(ℝ) ∞ F := hf_sm.comp contMDiff_snd
      have hF_mean : ∫ p, F p ∂μ = 0 := by
        rw [hμ_eq, integral_prod _ (hF_sm.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
        dsimp only [F, Function.comp_apply, μ₂]
        simp_rw [hf_mean]
        exact integral_zero _ _
      have hle := firstLaplaceEigenvalue_le_rayleighQuotient (I := I₁.prod I₂) hF_sm hF_mean
        ⟨(x_wit, y₀), hy₀⟩
      have hF_grad (p : M₁ × M₂) : ‖mgradient (I₁.prod I₂) F p‖ ^ 2 = ‖mgradient I₂ f p.2‖ ^ 2 := by
        rw [norm_sq_mgradient_prod (hF_sm.mdifferentiable (by simp) p)]
        have hc : mgradient I₁ (fun _ : M₁ ↦ f p.2) p.1 = 0 :=
          ext_inner_right ℝ fun w ↦ by
            rw [inner_mgradient, inner_zero_left, mvfderiv_const, zero_apply]
        simp [F, hc]
      have hnum : ∫ p, ‖mgradient (I₁.prod I₂) F p‖ ^ 2 ∂μ =
          V₁ * ∫ y, ‖mgradient I₂ f y‖ ^ 2 ∂μ₂ := by
        let h2 : M₂ → ℝ := fun y ↦ ‖mgradient I₂ f y‖ ^ 2
        have hg : Continuous (h2 ∘ Prod.snd : M₁ × M₂ → ℝ) :=
          (continuous_norm_sq_mgradient (hf_sm.of_le (by simp))).comp continuous_snd
        simp_rw [hF_grad]; rw [hμ_eq]
        change ∫ p, (h2 ∘ Prod.snd) p ∂(μ₁.prod μ₂) = V₁ * ∫ y, h2 y ∂μ₂
        rw [integral_prod (h2 ∘ Prod.snd)
          (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        simp only [Function.comp_apply, MeasureTheory.integral_const, smul_eq_mul]
        dsimp only [μ₁, V₁]; rw [riemannianTotalVolume_def]
      have hden : ∫ p, F p ^ 2 ∂μ = V₁ * ∫ y, f y ^ 2 ∂μ₂ := by
        rw [hμ_eq, integral_prod (fun p : M₁ × M₂ ↦ F p ^ 2)
          ((hF_sm.continuous.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
        simp only [F, Function.comp_apply, MeasureTheory.integral_const, smul_eq_mul]
        dsimp only [μ₁, V₁]; rw [riemannianTotalVolume_def]
      rwa [hnum, hden, mul_div_mul_left _ _ hV₁_pos.ne'] at hle
  · rw [firstLaplaceEigenvalue_def (I₁.prod I₂) (M₁ × M₂)]
    have hdim_prod : 0 < Module.finrank ℝ (E₁ × E₂) := by rw [Module.finrank_prod]; omega
    obtain ⟨F₀, hF₀_sm, hF₀_mean, hF₀_nz⟩ :=
      exists_smooth_mean_zero_ne_zero (I := I₁.prod I₂) (M := M₁ × M₂) hdim_prod
    refine le_csInf ⟨_, F₀, hF₀_sm, hF₀_mean, hF₀_nz, rfl⟩ ?_
    rintro r ⟨F, hF_sm, hF_mean, ⟨p₀, hp₀⟩, rfl⟩
    let _ : IsManifold (I₁.prod I₂) 1 (M₁ × M₂) := IsManifold.of_le (n := ∞) (by simp)
    have hpos_F : 0 < ∫ p, F p ^ 2 ∂μ := by
      dsimp only [μ]
      exact (hF_sm.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (sq_pos_of_ne_zero hp₀).ne'
    rw [le_div_iff₀ hpos_F]
    let g : M₁ → ℝ := fun x ↦ V₂⁻¹ * ∫ y, F (x, y) ∂μ₂
    obtain ⟨hg_sm, hg_grad⟩ := contMDiff_and_mgradient_fiberAvg hF_sm
    have hg_mean : ∫ x, g x ∂μ₁ = 0 := by
      have hfub := integral_prod (μ := μ₁) (ν := μ₂) F
        (hF_sm.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [← hμ_eq, hF_mean] at hfub
      simp only [g, integral_const_mul, ← hfub, mul_zero]
    have hfiber_orth (x : M₁) :
        ∫ y, F (x, y) ^ 2 ∂μ₂ = (∫ y, (F (x, y) - g x) ^ 2 ∂μ₂) + V₂ * g x ^ 2 := by
      have hFx_int : Integrable (fun y ↦ F (x, y)) μ₂ :=
        (hF_sm.continuous.comp
          (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hFx2_int : Integrable (fun y ↦ F (x, y) ^ 2) μ₂ :=
        ((hF_sm.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hexp : ∫ y, (F (x, y) - g x) ^ 2 ∂μ₂ =
          ((∫ y, F (x, y) ^ 2 ∂μ₂) - (2 * g x) * ∫ y, F (x, y) ∂μ₂) + g x ^ 2 * V₂ := by
        rw [show (fun y ↦ (F (x, y) - g x) ^ 2) =
              fun y ↦ (F (x, y) ^ 2 - (2 * g x) * F (x, y)) + g x ^ 2 from funext fun y ↦ by ring,
          integral_add (f := fun y ↦ F (x, y) ^ 2 - (2 * g x) * F (x, y))
            (g := fun _ ↦ g x ^ 2) (hFx2_int.sub (hFx_int.const_mul _)) (integrable_const _),
          integral_sub (f := fun y ↦ F (x, y) ^ 2) (g := fun y ↦ (2 * g x) * F (x, y))
            hFx2_int (hFx_int.const_mul _),
          integral_const_mul, MeasureTheory.integral_const, smul_eq_mul,
          ← riemannianTotalVolume_def, mul_comm V₂]
      have hF_avg : ∫ y, F (x, y) ∂μ₂ = V₂ * g x := by
        dsimp only [g]; rw [← mul_assoc, mul_inv_cancel₀ hV₂_pos.ne', one_mul]
      rw [hexp, hF_avg]
      ring
    have hfiber_poinc (x : M₁) :
        firstLaplaceEigenvalue I₂ M₂ * ∫ y, (F (x, y) - g x) ^ 2 ∂μ₂ ≤
          ∫ y, ‖mgradient I₂ (fun y' ↦ F (x, y')) y‖ ^ 2 ∂μ₂ := by
      let hx : M₂ → ℝ := fun y ↦ F (x, y) - g x
      have hhx_sm : ContMDiff I₂ 𝓘(ℝ) ∞ hx :=
        (hF_sm.comp (contMDiff_const.prodMk contMDiff_id)).sub contMDiff_const
      have hhx_mean : ∫ y, hx y ∂μ₂ = 0 := by
        have hFx_int : Integrable (fun y ↦ F (x, y)) μ₂ :=
          (hF_sm.continuous.comp
            (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_sub hFx_int (integrable_const _), integral_const, smul_eq_mul,
          ← riemannianTotalVolume_def]
        dsimp only [g]; rw [← mul_assoc, mul_inv_cancel₀ hV₂_pos.ne', one_mul, sub_self]
      have hgrad_sub (y : M₂) : mgradient I₂ hx y = mgradient I₂ (fun y' ↦ F (x, y')) y :=
        ext_inner_right ℝ fun w ↦ by
          rw [inner_mgradient, inner_mgradient]
          have hslice : MDifferentiableAt I₂ 𝓘(ℝ) (fun y' ↦ F (x, y')) y :=
            (hF_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) y
          dsimp only [hx]
          rw [mvfderiv_fun_sub hslice mdifferentiableAt_const, mvfderiv_const, sub_zero]
      simpa only [hx, hgrad_sub] using firstLaplaceEigenvalue_mul_integral_sq_le hhx_sm hhx_mean
    have hgrad1_cont :
        Continuous (fun p : M₁ × M₂ ↦ ‖mgradient I₁ (fun x ↦ F (x, p.2)) p.1‖ ^ 2) := by
      let _ : IsManifold (I₁.prod I₂) (0 + 1) (M₁ × M₂) :=
        IsManifold.of_le (n := ∞) (by simp)
      let _ : IsManifold I₁ 1 M₁ := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsManifold I₂ 1 M₂ := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle (I₁.prod I₂) 0 (E₁ × E₂)
          (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p) :=
        IsContinuousRiemannianBundle.toIsContMDiffZero
      have hcd_mgrad : ContMDiff (I₁.prod I₂) (I₁.prod I₂).tangent 0
          (T% (mgradient (I₁.prod I₂) F)) := contMDiff_mgradient (n := 0) (hF_sm.of_le (by simp))
      have hzero2 : ContMDiff (I₁.prod I₂) I₂.tangent 0
          (fun p : M₁ × M₂ ↦ (⟨p.2, 0⟩ : TangentBundle I₂ M₂)) :=
        (contMDiff_zeroSection ℝ (TangentSpace I₂)).comp contMDiff_snd
      have hX1 : ContMDiff (I₁.prod I₂) (I₁.prod I₂).tangent 0
          (T% (fun p : M₁ × M₂ ↦ (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm
            ((tangentSpaceProdEquiv (I := I₁) (J := I₂) p
              (mgradient (I₁.prod I₂) F p)).1, 0))) := by
        refine ((contMDiff_equivTangentBundleProd_symm (I := I₁) (M := M₁) (I' := I₂) (M' := M₂)
          (n := 0)).comp (((contMDiff_fst.comp (contMDiff_equivTangentBundleProd
            (I := I₁) (M := M₁) (I' := I₂) (M' := M₂) (n := 0))).comp hcd_mgrad).prodMk
            hzero2)).congr fun ⟨x, y⟩ ↦ ?_
        simp only [equivTangentBundleProd, Function.comp_apply, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk]
        exact congrArg (Bundle.TotalSpace.mk' (E₁ × E₂) (x, y))
          (by rw [tangentSpaceProdEquiv_symm_apply, tangentSpaceProdEquiv_apply]; rfl)
      have hinner_cd : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 0
          (fun p : M₁ × M₂ ↦ inner ℝ
            ((tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm
              ((tangentSpaceProdEquiv (I := I₁) (J := I₂) p (mgradient (I₁.prod I₂) F p)).1, 0))
            ((tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm
              ((tangentSpaceProdEquiv (I := I₁) (J := I₂) p (mgradient (I₁.prod I₂) F p)).1, 0))) :=
        ContMDiff.inner_bundle (IB := I₁.prod I₂) (F := E₁ × E₂)
          (E := fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p) (b := id) hX1 hX1
      refine hinner_cd.continuous.congr fun p ↦ ?_
      rw [inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right,
        add_zero, tangentSpaceProdEquiv_mgradient (hF_sm.mdifferentiable (by simp) p),
        real_inner_self_eq_norm_sq]
    have hgrad2_cont :
        Continuous (fun p : M₁ × M₂ ↦ ‖mgradient I₂ (fun y ↦ F (p.1, y)) p.2‖ ^ 2) := by
      refine ((continuous_norm_sq_mgradient (hF_sm.of_le (by simp))).sub hgrad1_cont).congr
        fun p ↦ ?_
      dsimp only [Pi.sub_apply]
      linarith [norm_sq_mgradient_prod (hF_sm.mdifferentiable (by simp) p)]
    have hgrad1_int : Integrable (fun p : M₁ × M₂ ↦ ‖mgradient I₁ (fun x ↦ F (x, p.2)) p.1‖ ^ 2)
        (μ₁.prod μ₂) :=
      hgrad1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgrad2_int : Integrable (fun p : M₁ × M₂ ↦ ‖mgradient I₂ (fun y ↦ F (p.1, y)) p.2‖ ^ 2)
        (μ₁.prod μ₂) :=
      hgrad2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsub_int : Integrable (fun p : M₁ × M₂ ↦ (F p - g p.1) ^ 2) (μ₁.prod μ₂) :=
      ((hF_sm.continuous.sub (hg_sm.continuous.comp continuous_fst)).pow 2
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg2_int : Integrable (fun x : M₁ ↦ V₂ * g x ^ 2) μ₁ :=
      ((Continuous.pow hg_sm.continuous 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul V₂
    have hL2_split : ∫ p, F p ^ 2 ∂μ =
        (∫ x, ∫ y, (F (x, y) - g x) ^ 2 ∂μ₂ ∂μ₁) + V₂ * ∫ x, g x ^ 2 ∂μ₁ := by
      rw [hμ_eq, integral_prod (fun p : M₁ × M₂ ↦ F p ^ 2)
        ((hF_sm.continuous.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp_rw [hfiber_orth]
      rw [integral_add hsub_int.integral_prod_left hg2_int, integral_const_mul]
    have hE_split : ∫ p, ‖mgradient (I₁.prod I₂) F p‖ ^ 2 ∂μ =
        (∫ x, ∫ y, ‖mgradient I₁ (fun x' ↦ F (x', y)) x‖ ^ 2 ∂μ₂ ∂μ₁) +
          (∫ x, ∫ y, ‖mgradient I₂ (fun y' ↦ F (x, y')) y‖ ^ 2 ∂μ₂ ∂μ₁) := by
      rw [hμ_eq, show (fun p : M₁ × M₂ ↦ ‖mgradient (I₁.prod I₂) F p‖ ^ 2) =
            fun p ↦ ‖mgradient I₁ (fun x ↦ F (x, p.2)) p.1‖ ^ 2 +
              ‖mgradient I₂ (fun y ↦ F (p.1, y)) p.2‖ ^ 2 from
          funext fun p ↦ norm_sq_mgradient_prod (hF_sm.mdifferentiable (by simp) p),
        integral_add hgrad1_int hgrad2_int, integral_prod _ hgrad1_int,
        integral_prod _ hgrad2_int]
    have hpart1 : firstLaplaceEigenvalue I₁ M₁ * (V₂ * ∫ x, g x ^ 2 ∂μ₁) ≤
        ∫ x, ∫ y, ‖mgradient I₁ (fun x' ↦ F (x', y)) x‖ ^ 2 ∂μ₂ ∂μ₁ := by
      have h1 := mul_le_mul_of_nonneg_left
        (firstLaplaceEigenvalue_mul_integral_sq_le hg_sm hg_mean) hV₂_pos.le
      have h2 : V₂ * ∫ x, ‖mgradient I₁ g x‖ ^ 2 ∂μ₁ ≤
          ∫ x, ∫ y, ‖mgradient I₁ (fun x' ↦ F (x', y)) x‖ ^ 2 ∂μ₂ ∂μ₁ := by
        rw [← integral_const_mul]
        refine integral_mono (((continuous_norm_sq_mgradient
          (hg_sm.of_le (by simp))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul V₂)
          hgrad1_int.integral_prod_left fun x ↦ ?_
        have hx := mul_le_mul_of_nonneg_left (hg_grad x) hV₂_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hV₂_pos.ne', one_mul] at hx
      linarith
    have hpart2 : firstLaplaceEigenvalue I₂ M₂ * (∫ x, ∫ y, (F (x, y) - g x) ^ 2 ∂μ₂ ∂μ₁) ≤
        ∫ x, ∫ y, ‖mgradient I₂ (fun y' ↦ F (x, y')) y‖ ^ 2 ∂μ₂ ∂μ₁ := by
      rw [← integral_const_mul]
      exact integral_mono (hsub_int.integral_prod_left.const_mul _)
        hgrad2_int.integral_prod_left hfiber_poinc
    rw [hL2_split, hE_split, mul_add]
    have hmin1 :
        min (firstLaplaceEigenvalue I₁ M₁) (firstLaplaceEigenvalue I₂ M₂) *
            (V₂ * ∫ x, g x ^ 2 ∂μ₁) ≤
          firstLaplaceEigenvalue I₁ M₁ * (V₂ * ∫ x, g x ^ 2 ∂μ₁) :=
      mul_le_mul_of_nonneg_right
        (min_le_left (firstLaplaceEigenvalue I₁ M₁) (firstLaplaceEigenvalue I₂ M₂))
        (mul_nonneg hV₂_pos.le (integral_nonneg fun x ↦ sq_nonneg (g x)))
    have hmin2 :
        min (firstLaplaceEigenvalue I₁ M₁) (firstLaplaceEigenvalue I₂ M₂) *
            (∫ x, ∫ y, (F (x, y) - g x) ^ 2 ∂μ₂ ∂μ₁) ≤
          firstLaplaceEigenvalue I₂ M₂ * (∫ x, ∫ y, (F (x, y) - g x) ^ 2 ∂μ₂ ∂μ₁) :=
      mul_le_mul_of_nonneg_right
        (min_le_right (firstLaplaceEigenvalue I₁ M₁) (firstLaplaceEigenvalue I₂ M₂))
        (integral_nonneg fun x ↦ integral_nonneg fun y ↦ sq_nonneg (F (x, y) - g x))
    linarith

end ProductSpectrum

/-! ### Section 2: Concrete `[Nontrivial]` witnesses on the unit 2-sphere `S² ⊂ ℝ³` -/

section SphereTwoWitness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Positive witness**: on the unit round `2`-sphere `S² ⊂ ℝ³`, the first positive
Laplace–Beltrami eigenvalue equals `2`. -/
theorem firstLaplaceEigenvalue_sphere_two :
    firstLaplaceEigenvalue (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let _ : ConnectedSpace S2 := TauCeti.connectedSpace_sphere (n := 2)
  apply le_antisymm
  · let f : S2 → ℝ := fun p ↦ MvPolynomial.sphereEval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) p
    have hf_sm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f := MvPolynomial.contMDiff_sphereEval _
    have hf_eig : ∀ p : S2, laplaceBeltrami (𝓡 2) f p = -(2 : ℝ) * f p :=
      MvPolynomial.laplaceBeltrami_sphereEval_X_zero_fin_three
    have hf_mean : ∫ p, f p ∂riemannianVolume (𝓡 2) S2 = 0 := by
      have h0 := integral_laplaceBeltrami_eq_zero (I := 𝓡 2) (hf_sm.of_le (by simp))
        (HasCompactSupport.of_compactSpace _)
      simp_rw [hf_eig] at h0; rw [integral_const_mul] at h0; linarith
    have hf_nz : ∃ p : S2, f p ≠ 0 := by
      let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
      have hv₀ : v₀ ∈ S2 := by simp [S2, v₀, PiLp.norm_single]
      refine ⟨⟨v₀, hv₀⟩, ?_⟩
      simp [f, MvPolynomial.sphereEval_apply, v₀]
    exact firstLaplaceEigenvalue_le_of_isEigenfunction hf_sm hf_mean hf_nz hf_eig
  · let o : Manifold.Orientation (𝓡 2) S2 (Fin 2) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
    refine le_firstLaplaceEigenvalue_of_forall_eigenvalue_ge o
      fun f μ hf_sm hf_mean hf_nz hf_eig ↦ ?_
    have hμ_pos : 0 < μ := pos_of_isEigenfunction_mean_zero hf_sm hf_mean hf_nz hf_eig
    have hlich := finrank_mul_le_of_laplaceBeltrami_eq_neg_mul (I := 𝓡 2) (k := 1)
      (by simp) hf_sm hμ_pos hf_eig hf_nz fun p v ↦ by
        rw [TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin,
          TauCeti.norm_tangentSpace_sphere]
        linarith
    simpa [finrank_euclideanSpace_fin] using hlich

/-- **Sharpness witness for the mean-zero condition**: on the unit `2`-sphere `S² ⊂ ℝ³`, the
nonzero constant function `1` is smooth and solves `Δ_{S²}(1) = 0 = -0 · 1` (below `λ₁(S²) = 2`),
witnessing that the mean-zero hypothesis cannot be omitted. -/
theorem laplaceBeltrami_const_one_sphere_two_and_integral_pos :
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun _ : S2 ↦ (1 : ℝ)) ∧
      (∀ p : S2, laplaceBeltrami (𝓡 2) (fun _ : S2 ↦ (1 : ℝ)) p = 0) ∧
      (∃ _ : S2, (1 : ℝ) ≠ 0) ∧
      0 < ∫ _ : S2, (1 : ℝ) ∂riemannianVolume (𝓡 2) S2 := by
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hv₀ : v₀ ∈ S2 := by simp [S2, v₀, PiLp.norm_single]
  let _ : Nonempty S2 := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨contMDiff_const, fun p ↦ laplaceBeltrami_const (𝓡 2) 1 p,
    ⟨⟨v₀, hv₀⟩, one_ne_zero⟩, ?_⟩
  rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, ← riemannianTotalVolume_def]
  exact riemannianTotalVolume_pos

end SphereTwoWitness

end Manifold

end TauCeti
