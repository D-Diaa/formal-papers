/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Product Riemannian Volume and Isometric Open Embeddings

This module establishes (under standard Lean axioms) two foundational properties of the
Riemannian volume measure on finite-dimensional `C¹` manifolds (possibly with boundary or corners)
equipped with continuous Riemannian metrics:

1. For second-countable Riemannian manifolds `M` and `N`, the Riemannian volume measure of the
   Riemannian product `M × N` coincides with the product measure of the factor Riemannian volume
   measures (`PaperLib.Geometry.Riemannian.riemannianVolume_prod`), without assuming compactness.
2. Any differentiable open isometric embedding `Φ : N → M` between Lindelöf Riemannian manifolds
   modeled on normed spaces of the same finite dimension pushes forward the Riemannian volume
   measure of `N` to the restriction of the Riemannian volume measure of `M` to `Set.range Φ`
   (`PaperLib.Geometry.Riemannian.map_riemannianVolume_of_isOpenEmbedding`).

## Main results

- `PaperLib.Geometry.Riemannian.riemannianVolume_prod`: the Riemannian volume measure of a product
  manifold `M × N` equals `(TauCeti.riemannianVolume I₁ M).prod (TauCeti.riemannianVolume I₂ N)`.
- `PaperLib.Geometry.Riemannian.map_riemannianVolume_of_isOpenEmbedding`: pushforward of Riemannian
  volume under a differentiable open isometric embedding into a manifold of the same dimension.

## References

- John M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics
  176, Springer, Cham, 2018. DOI: `10.1007/978-3-319-91755-9`.
- Isaac Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics 115, Academic
  Press, 1984. DOI: `10.1016/s0079-8169(08)x6051-9`.
-/

public section

noncomputable section

open Bundle FiberBundle MeasureTheory Riemannian.Tensor Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold TauCeti

namespace PaperLib.Geometry.Riemannian

section ProductVolume

private lemma setLIntegral_addHaar_borel_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : MeasurableSpace E) [hB : @BorelSpace E _ m]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (s : Set E) (f : E → ℝ≥0∞) :
    @lintegral E (borel E) (@Measure.restrict E (borel E)
        (let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩; b.addHaar) s) f =
      @lintegral E m (@Measure.restrict E m (let _ : MeasurableSpace E := m; b.addHaar) s) f := by
  rcases hB with ⟨h⟩
  cases h
  rfl

/-- The Riemannian volume measure of a product Riemannian manifold equals the product of the
factor Riemannian volume measures. -/
theorem riemannianVolume_prod
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E₁ (fun x : M ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ 1 N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I₂ y)]
    [IsContinuousRiemannianBundle E₂ (fun y : N ↦ TangentSpace I₂ y)] :
    TauCeti.riemannianVolume (I₁.prod I₂) (M × N) =
      (TauCeti.riemannianVolume I₁ M).prod (TauCeti.riemannianVolume I₂ N) := by
  let _ : MeasurableSpace E₁ := borel E₁
  let _ : BorelSpace E₁ := ⟨rfl⟩
  let _ : MeasurableSpace E₂ := borel E₂
  let _ : BorelSpace E₂ := ⟨rfl⟩
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume I₁ M) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := I₁) (M := M)
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume I₂ N) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := I₂) (M := N)
  symm
  rw [TauCeti.eq_riemannianVolume_iff]
  intro p
  obtain ⟨α, β⟩ := p
  have hsrc : (chartAt (ModelProd H₁ H₂) (α, β)).source =
      (chartAt H₁ α).source ×ˢ (chartAt H₂ β).source := rfl
  rw [hsrc, ← Measure.prod_restrict, TauCeti.riemannianVolume_restrict_source α,
    TauCeti.riemannianVolume_restrict_source β]
  let _ : SigmaFinite (TauCeti.chartRiemannianVolume (I := I₁) α) := by
    rw [← TauCeti.riemannianVolume_restrict_source α]; infer_instance
  let _ : SigmaFinite (TauCeti.chartRiemannianVolume (I := I₂) β) := by
    rw [← TauCeti.riemannianVolume_restrict_source β]; infer_instance
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [TauCeti.chartRiemannianVolume_apply (I := I₁.prod I₂) (α, β) (hs.prod ht),
    TauCeti.chartRiemannianVolume_apply (I := I₁) α hs,
    TauCeti.chartRiemannianVolume_apply (I := I₂) β ht,
    setLIntegral_addHaar_borel_eq Prod.instMeasurableSpace]
  let b₁ := Module.finBasis ℝ E₁
  let b₂ := Module.finBasis ℝ E₂
  let b := Module.finBasis ℝ (E₁ × E₂)
  have hfr : Module.finrank ℝ E₁ + Module.finrank ℝ E₂ = Module.finrank ℝ (E₁ × E₂) :=
    (Module.finrank_prod (R := ℝ) (M := E₁) (M' := E₂)).symm
  let eIdx : Fin (Module.finrank ℝ E₁) ⊕ Fin (Module.finrank ℝ E₂) ≃
      Fin (Module.finrank ℝ (E₁ × E₂)) :=
    finSumFinEquiv.trans (finCongr hfr)
  let b' : Module.Basis (Fin (Module.finrank ℝ (E₁ × E₂))) ℝ (E₁ × E₂) :=
    (b₁.prod b₂).reindex eIdx
  let A : Matrix (Fin (Module.finrank ℝ (E₁ × E₂))) (Fin (Module.finrank ℝ (E₁ × E₂))) ℝ :=
    b'.toMatrix b
  have hAdet_ne : A.det ≠ 0 := (b'.isUnit_det b).ne_zero
  have hhaar_prod : b'.addHaar = b₁.addHaar.prod b₂.addHaar := by
    rw [Module.Basis.addHaar_reindex, Module.Basis.prod_addHaar]
  have hhaar_scale : b.addHaar = ENNReal.ofReal |A.det|⁻¹ • (b₁.addHaar.prod b₂.addHaar) := by
    rw [← hhaar_prod]
    let cA : NNReal := Real.toNNReal |A.det|⁻¹
    have hcA : cA ≠ 0 := by simp [cA, hAdet_ne]
    have hsm : ENNReal.ofReal |A.det|⁻¹ • b'.addHaar = cA • b'.addHaar := by
      ext u _; simp [ENNReal.ofReal, cA, Measure.nnreal_smul_coe_apply]
    rw [hsm]
    have _ : (cA • b'.addHaar).IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul _ hcA
    rw [Module.Basis.addHaar_eq_iff, smul_apply, Measure.nnreal_smul_coe_apply,
      Module.Basis.coe_parallelepiped]
    have hpar : b'.addHaar (parallelepiped b) = ENNReal.ofReal |A.det| := by
      simpa [A, Module.Basis.det_apply] using Measure.addHaar_parallelepiped b' b
    rw [hpar]
    change ENNReal.ofReal |A.det|⁻¹ * ENNReal.ofReal |A.det| = 1
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (abs_ne_zero.mpr hAdet_ne),
      ENNReal.ofReal_one]
  have hdens : ∀ q : M × N, q ∈ (extChartAt (I₁.prod I₂) (α, β)).source →
      TauCeti.chartVolumeDensity (I := I₁.prod I₂) (α, β) q =
        |A.det| * TauCeti.chartVolumeDensity (I := I₁) α q.1 *
          TauCeti.chartVolumeDensity (I := I₂) β q.2 := fun q hq ↦ by
    have hq_chart : q ∈ (chartAt (ModelProd H₁ H₂) (α, β)).source := by
      simpa [extChartAt_source] using hq
    have hq' : q.1 ∈ (chartAt H₁ α).source ∧ q.2 ∈ (chartAt H₂ β).source := by
      simpa [prodChartedSpace_chartAt] using hq_chart
    have hq₁ : q.1 ∈ (trivializationAt E₁ (TangentSpace I₁) α).baseSet := by simpa using hq'.1
    have hq₂ : q.2 ∈ (trivializationAt E₂ (TangentSpace I₂) β).baseSet := by simpa using hq'.2
    have hq₁₂ :
        q ∈ (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) (α, β)).baseSet := by
      simpa using hq_chart
    let tr₁ := trivializationAt E₁ (TangentSpace I₁) α
    let tr₂ := trivializationAt E₂ (TangentSpace I₂) β
    let tr := trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) (α, β)
    let fB := tr.basisAt b hq₁₂
    let fB' := tr.basisAt b' hq₁₂
    have htoMat : fB'.toMatrix fB = A := by
      ext i j
      simp only [fB', fB, A, Trivialization.basisAt, Module.Basis.toMatrix_apply,
        Module.Basis.map_repr, Module.Basis.map_apply]
      change (b'.repr (tr ⟨q, tr.symm q (b j)⟩).2) i = (b'.repr (b j)) i
      rw [tr.mk_symm hq₁₂, tr.apply_symm_apply' hq₁₂]
    have hdet_change : (chartGramMatrix (I := I₁.prod I₂) (α, β) q).det = A.det ^ 2 *
        (LinearMap.BilinForm.toMatrix fB' (innerₗ (TangentSpace (I₁.prod I₂) q))).det := by
      rw [chartGramMatrix_eq_toMatrix (α, β) hq₁₂,
        ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix fB' fB
          (innerₗ (TangentSpace (I₁.prod I₂) q)), htoMat]
      simp only [Matrix.det_mul, Matrix.det_transpose]
      ring
    have hblock :
        (LinearMap.BilinForm.toMatrix fB' (innerₗ (TangentSpace (I₁.prod I₂) q))).det =
          (chartGramMatrix (I := I₁) α q.1).det * (chartGramMatrix (I := I₂) β q.2).det := by
      let fB₁₂ := fB'.reindex eIdx.symm
      have hdet_re :
          (LinearMap.BilinForm.toMatrix fB' (innerₗ (TangentSpace (I₁.prod I₂) q))).det =
          (LinearMap.BilinForm.toMatrix fB₁₂ (innerₗ (TangentSpace (I₁.prod I₂) q))).det := by
        have hre : LinearMap.BilinForm.toMatrix fB₁₂ (innerₗ (TangentSpace (I₁.prod I₂) q)) =
            (LinearMap.BilinForm.toMatrix fB' (innerₗ (TangentSpace (I₁.prod I₂) q))).submatrix
              eIdx eIdx := by
          ext i j; simp [fB₁₂, LinearMap.BilinForm.toMatrix_apply]
        rw [hre, Matrix.det_submatrix_equiv_self]
      rw [hdet_re]
      have hfB₁₂ : ∀ x, fB₁₂ x = tr.symmL ℝ q ((b₁.prod b₂) x) := fun x ↦ by
        simp [fB₁₂, fB', b', TauCeti.Manifold.basisAt_apply]
      have hinner_tr : ∀ (u₁ u₂ : E₁) (v₁ v₂ : E₂),
          ⟪tr.symmL ℝ q (u₁, v₁), tr.symmL ℝ q (u₂, v₂)⟫_ℝ =
            ⟪tr₁.symmL ℝ q.1 u₁, tr₁.symmL ℝ q.1 u₂⟫_ℝ +
              ⟪tr₂.symmL ℝ q.2 v₁, tr₂.symmL ℝ q.2 v₂⟫_ℝ := fun u₁ u₂ v₁ v₂ ↦ by
        rw [TauCeti.Manifold.inner_tangentSpace_prod,
          TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq_chart,
          TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq_chart]
      have hmat_eq :
          LinearMap.BilinForm.toMatrix fB₁₂ (innerₗ (TangentSpace (I₁.prod I₂) q)) =
          Matrix.fromBlocks (chartGramMatrix (I := I₁) α q.1) 0 0
            (chartGramMatrix (I := I₂) β q.2) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.fromBlocks_apply₁₁,
            chartGramMatrix_apply, chartLocalFrame_eq_symmL, hfB₁₂, Module.Basis.prod_apply]
          change ⟪tr.symmL ℝ q (b₁ i, 0), tr.symmL ℝ q (b₁ j, 0)⟫_ℝ = _
          rw [hinner_tr]; simp; rfl
        · simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, hfB₁₂, Module.Basis.prod_apply]
          change ⟪tr.symmL ℝ q (b₁ i, 0), tr.symmL ℝ q (0, b₂ j)⟫_ℝ = 0
          rw [hinner_tr]; simp
        · simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply, hfB₁₂, Module.Basis.prod_apply]
          change ⟪tr.symmL ℝ q (0, b₂ i), tr.symmL ℝ q (b₁ j, 0)⟫_ℝ = 0
          rw [hinner_tr]; simp
        · simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.fromBlocks_apply₂₂,
            chartGramMatrix_apply, chartLocalFrame_eq_symmL, hfB₁₂, Module.Basis.prod_apply]
          change ⟪tr.symmL ℝ q (0, b₂ i), tr.symmL ℝ q (0, b₂ j)⟫_ℝ = _
          rw [hinner_tr]; simp; rfl
      rw [hmat_eq, Matrix.det_fromBlocks_zero₁₂]
    rw [TauCeti.chartVolumeDensity_def, TauCeti.chartVolumeDensity_def,
      TauCeti.chartVolumeDensity_def, hdet_change, hblock,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (chartGramMatrix_det_nonneg α q.1), mul_assoc]
  have him : extChartAt (I₁.prod I₂) (α, β) ''
      ((s ×ˢ t) ∩ (extChartAt (I₁.prod I₂) (α, β)).source) =
      (extChartAt I₁ α '' (s ∩ (extChartAt I₁ α).source)) ×ˢ
        (extChartAt I₂ β '' (t ∩ (extChartAt I₂ β).source)) := by
    ext ⟨u, v⟩
    simp only [mem_image, mem_inter_iff, mem_prod, extChartAt_prod, PartialEquiv.prod_source,
      PartialEquiv.prod_coe, Prod.mk.injEq, Prod.exists]
    exact ⟨fun ⟨a, b, ⟨⟨ha, hb⟩, ha', hb'⟩, hu, hv⟩ ↦ ⟨⟨a, ⟨ha, ha'⟩, hu⟩, ⟨b, ⟨hb, hb'⟩, hv⟩⟩,
      fun ⟨⟨a, ⟨ha, ha'⟩, hu⟩, ⟨b, ⟨hb, hb'⟩, hv⟩⟩ ↦ ⟨a, b, ⟨⟨ha, hb⟩, ha', hb'⟩, hu, hv⟩⟩
  let S₁ := extChartAt I₁ α '' (s ∩ (extChartAt I₁ α).source)
  let S₂ := extChartAt I₂ β '' (t ∩ (extChartAt I₂ β).source)
  have hS₁ : MeasurableSet S₁ :=
    (hs.inter (isOpen_extChartAt_source α).measurableSet).image_extChartAt α inter_subset_right
  have hS₂ : MeasurableSet S₂ :=
    (ht.inter (isOpen_extChartAt_source β).measurableSet).image_extChartAt β inter_subset_right
  change ∫⁻ z in extChartAt (I₁.prod I₂) (α, β) ''
      ((s ×ˢ t) ∩ (extChartAt (I₁.prod I₂) (α, β)).source),
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁.prod I₂) (α, β)
        ((extChartAt (I₁.prod I₂) (α, β)).symm z)) ∂b.addHaar =
    (∫⁻ x in S₁, ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁) α
      ((extChartAt I₁ α).symm x)) ∂b₁.addHaar) *
    (∫⁻ y in S₂, ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₂) β
      ((extChartAt I₂ β).symm y)) ∂b₂.addHaar)
  rw [him, hhaar_scale, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hcongr : ∫⁻ z : E₁ × E₂ in S₁ ×ˢ S₂,
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁.prod I₂) (α, β)
        ((extChartAt (I₁.prod I₂) (α, β)).symm z)) ∂(b₁.addHaar.prod b₂.addHaar) =
      ∫⁻ z : E₁ × E₂ in S₁ ×ˢ S₂,
        ENNReal.ofReal |A.det| *
          (ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁) α ((extChartAt I₁ α).symm z.1)) *
           ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₂) β ((extChartAt I₂ β).symm z.2)))
        ∂(b₁.addHaar.prod b₂.addHaar) := by
    refine setLIntegral_congr_fun (hS₁.prod hS₂) fun z hz ↦ ?_
    have hz₁ : z.1 ∈ (extChartAt I₁ α).target := by
      rcases hz.1 with ⟨x, hx, hxz⟩
      exact hxz ▸ (extChartAt I₁ α).map_source hx.2
    have hz₂ : z.2 ∈ (extChartAt I₂ β).target := by
      rcases hz.2 with ⟨y, hy, hyz⟩
      exact hyz ▸ (extChartAt I₂ β).map_source hy.2
    have hq_src : (extChartAt (I₁.prod I₂) (α, β)).symm z ∈
        (extChartAt (I₁.prod I₂) (α, β)).source :=
      (extChartAt (I₁.prod I₂) (α, β)).map_target (by
        rw [extChartAt_prod, PartialEquiv.prod_target]; exact ⟨hz₁, hz₂⟩)
    rw [hdens _ hq_src, ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _)
        (TauCeti.chartVolumeDensity_nonneg _ _)),
      ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
    rfl
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (abs_ne_zero.mpr hAdet_ne),
    ENNReal.ofReal_one, one_mul, ← Measure.prod_restrict]
  have hf₁ : AEMeasurable (fun x : E₁ ↦
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₁) α ((extChartAt I₁ α).symm x)))
      (b₁.addHaar.restrict S₁) := by
    have hcont : ContinuousOn (fun x ↦ ENNReal.ofReal
        (TauCeti.chartVolumeDensity (I := I₁) α ((extChartAt I₁ α).symm x))) S₁ := by
      have : IsManifold I₁ (0 + 1) M := by simpa using (inferInstance : IsManifold I₁ 1 M)
      have : IsContMDiffRiemannianBundle I₁ 0 E₁ (fun x : M ↦ TangentSpace I₁ x) :=
        Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
      refine ENNReal.continuous_ofReal.comp_continuousOn
        ((TauCeti.contMDiffOn_chartVolumeDensity (I := I₁) (n := 0) α).continuousOn.comp
          ((continuousOn_extChartAt_symm α).mono ?_) ?_)
      · rintro x ⟨p, hp, rfl⟩; exact (extChartAt I₁ α).map_source hp.2
      · rintro x ⟨p, hp, rfl⟩
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I₁ α,
          (extChartAt I₁ α).left_inv hp.2]
        exact hp.2
    exact hcont.aemeasurable hS₁
  have hf₂ : AEMeasurable (fun y : E₂ ↦
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I₂) β ((extChartAt I₂ β).symm y)))
      (b₂.addHaar.restrict S₂) := by
    have hcont : ContinuousOn (fun y ↦ ENNReal.ofReal
        (TauCeti.chartVolumeDensity (I := I₂) β ((extChartAt I₂ β).symm y))) S₂ := by
      have : IsManifold I₂ (0 + 1) N := by simpa using (inferInstance : IsManifold I₂ 1 N)
      have : IsContMDiffRiemannianBundle I₂ 0 E₂ (fun y : N ↦ TangentSpace I₂ y) :=
        Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
      refine ENNReal.continuous_ofReal.comp_continuousOn
        ((TauCeti.contMDiffOn_chartVolumeDensity (I := I₂) (n := 0) β).continuousOn.comp
          ((continuousOn_extChartAt_symm β).mono ?_) ?_)
      · rintro y ⟨p, hp, rfl⟩; exact (extChartAt I₂ β).map_source hp.2
      · rintro y ⟨p, hp, rfl⟩
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I₂ β,
          (extChartAt I₂ β).left_inv hp.2]
        exact hp.2
    exact hcont.aemeasurable hS₂
  exact lintegral_prod_mul hf₁ hf₂

end ProductVolume

section OpenEmbeddingVolume

private lemma map_addHaar_basis_equiv
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E) :
    let b' := Module.finBasis ℝ E'
    let b := Module.finBasis ℝ E
    let e : E' ≃L[ℝ] E := (b'.equiv b (finCongr hdim)).toContinuousLinearEquiv
    Measure.map e b'.addHaar = b.addHaar := by
  intro b' b e
  have _ : (Measure.map e b'.addHaar).IsAddHaarMeasure :=
    e.isAddHaarMeasure_map b'.addHaar
  rw [eq_comm, Module.Basis.addHaar_eq_iff,
    Measure.map_apply e.continuous.measurable b.parallelepiped.isCompact.measurableSet]
  have hpre : e ⁻¹' (b.parallelepiped : Set E) = (parallelepiped b' : Set E') := by
    ext x
    simp only [mem_preimage, Module.Basis.coe_parallelepiped, mem_parallelepiped_iff]
    constructor
    · rintro ⟨c, hc, hcx⟩
      refine ⟨fun i ↦ c (finCongr hdim i), ⟨fun i ↦ hc.1 _, fun i ↦ hc.2 _⟩, ?_⟩
      apply e.injective
      rw [hcx, map_sum]
      refine (Fintype.sum_equiv (finCongr hdim) _ _ fun i ↦ ?_).symm
      rw [map_smul]
      congr 1
      change (b'.equiv b (finCongr hdim)) (b' i) = b (finCongr hdim i)
      simp [Module.Basis.equiv_apply]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun j ↦ c ((finCongr hdim).symm j), ⟨fun j ↦ hc.1 _, fun j ↦ hc.2 _⟩, ?_⟩
      rw [map_sum]
      refine (Fintype.sum_equiv (finCongr hdim).symm _ _ fun j ↦ ?_).symm
      rw [map_smul]
      congr 1
      change b j = (b'.equiv b (finCongr hdim)) (b' ((finCongr hdim).symm j))
      simp [Module.Basis.equiv_apply]
  rw [hpre, Module.Basis.addHaar_self]

private lemma chartVolumeDensity_eq_abs_det_mul_equiv
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E)
    {Φ : N → M} {α y : N} {β : M}
    (hyα : y ∈ (chartAt H' α).source) (hyβ : Φ y ∈ (chartAt H β).source)
    (hinner : ∀ v w : TangentSpace I' y,
      ⟪mfderiv I' I Φ y v, mfderiv I' I Φ y w⟫_ℝ = ⟪v, w⟫_ℝ) :
    let e : E' ≃L[ℝ] E :=
      ((Module.finBasis ℝ E').equiv (Module.finBasis ℝ E) (finCongr hdim)).toContinuousLinearEquiv
    TauCeti.chartVolumeDensity (I := I') α y =
      |(mfderiv I 𝓘(ℝ, E) (extChartAt I β) (Φ y) ∘L mfderiv I' I Φ y ∘L
        mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' α).symm (range I') (extChartAt I' α y) ∘L
        e.symm.toContinuousLinearMap : E →L[ℝ] E).det| *
        TauCeti.chartVolumeDensity (I := I) β (Φ y) := by
  intro e
  have hα : y ∈ (trivializationAt E' (TangentSpace I') α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hyα
  have hβ : Φ y ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hyβ
  set b' := Module.finBasis ℝ E'
  set b := Module.finBasis ℝ E
  set b'r := b'.reindex (finCongr hdim)
  set bα := (trivializationAt E' (TangentSpace I') α).basisAt b'r hα
  set bβ := (trivializationAt E (TangentSpace I) β).basisAt b hβ
  set L : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I β) (Φ y) ∘L mfderiv I' I Φ y ∘L
    mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' α).symm (range I') (extChartAt I' α y) ∘L
    e.symm.toContinuousLinearMap
  have hesymm : ∀ i, e.symm (b i) = b'r i := fun i ↦ by
    apply e.injective
    rw [e.apply_symm_apply]
    simp only [b'r, Module.Basis.reindex_apply]
    change b i = (b'.equiv b (finCongr hdim)) (b' ((finCongr hdim).symm i))
    simp [Module.Basis.equiv_apply]
  have hmat : LinearMap.toMatrix bα bβ (mfderiv I' I Φ y).toLinearMap =
      LinearMap.toMatrix b b L.toLinearMap := by
    ext k i
    simp only [LinearMap.toMatrix_apply, bα, bβ, Trivialization.basisAt, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Trivialization.linearEquivAt_symm_apply, Trivialization.linearEquivAt_apply]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hβ,
      ← Trivialization.symmL_apply (R := ℝ) _ hα, TangentBundle.symmL_trivializationAt hyα,
      TangentBundle.continuousLinearMapAt_trivializationAt hyβ, ← hesymm i]
    rfl
  have hform : innerₗ (TangentSpace I' y) = LinearMap.BilinForm.comp
      (innerₗ (TangentSpace I (Φ y))) (mfderiv I' I Φ y).toLinearMap
      (mfderiv I' I Φ y).toLinearMap := by
    ext v w
    simp [hinner]
  have hgram_re : (chartGramMatrix (I := I') α y).det =
      (LinearMap.BilinForm.toMatrix bα (innerₗ (TangentSpace I' y))).det := by
    have hsub : chartGramMatrix (I := I') α y =
        (LinearMap.BilinForm.toMatrix bα (innerₗ (TangentSpace I' y))).submatrix
          (finCongr hdim) (finCongr hdim) := by
      ext i j
      rw [chartGramMatrix_eq_toMatrix α hα]
      simp [bα, b'r, LinearMap.BilinForm.toMatrix_apply, Trivialization.basisAt]
      rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hdet : (chartGramMatrix (I := I') α y).det =
      L.det ^ 2 * (chartGramMatrix (I := I) β (Φ y)).det := by
    rw [hgram_re, chartGramMatrix_eq_toMatrix β hβ, hform,
      LinearMap.BilinForm.toMatrix_comp bβ bα, hmat, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix, ContinuousLinearMap.det]
    ring
  rw [TauCeti.chartVolumeDensity_def, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    TauCeti.chartVolumeDensity_def]

/-- An open isometric embedding between Riemannian manifolds (possibly modeled on different vector
spaces of the same dimension) pushes the domain Riemannian volume forward to the restriction of the
codomain Riemannian volume to its range. -/
theorem map_riemannianVolume_of_isOpenEmbedding
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
    [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
    [IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace I' y)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E)
    {Φ : N → M} (hΦ_open : Topology.IsOpenEmbedding Φ) (hΦ_diff : MDifferentiable I' I Φ)
    (hinner : ∀ y (v w : TangentSpace I' y),
      ⟪mfderiv I' I Φ y v, mfderiv I' I Φ y w⟫_ℝ = ⟪v, w⟫_ℝ) :
    Measure.map Φ (TauCeti.riemannianVolume I' N) =
      (TauCeti.riemannianVolume I M).restrict (range Φ) := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace E' := borel E'
  let _ : BorelSpace E' := ⟨rfl⟩
  set b' := Module.finBasis ℝ E'
  set b := Module.finBasis ℝ E
  set e : E' ≃L[ℝ] E := (b'.equiv b (finCongr hdim)).toContinuousLinearEquiv
  have hme : MeasurableEmbedding Φ := hΦ_open.measurableEmbedding
  have hchart_eq : ∀ (α : N) (β : M) (s : Set N),
      MeasurableSet s → s ⊆ (chartAt H' α).source → MapsTo Φ s (chartAt H β).source →
      TauCeti.chartRiemannianVolume (I := I) β (Φ '' s) =
        TauCeti.chartRiemannianVolume (I := I') α s := fun α β s hs hsα hsβ ↦ by
    have hΦs : MeasurableSet (Φ '' s) := hme.measurableSet_image.mpr hs
    have hsα' : s ⊆ (extChartAt I' α).source := by rwa [extChartAt_source]
    have hsβ' : Φ '' s ⊆ (extChartAt I β).source := by
      rw [extChartAt_source]; exact hsβ.image_subset
    rw [TauCeti.chartRiemannianVolume_apply β hΦs, TauCeti.chartRiemannianVolume_apply α hs,
      inter_eq_left.2 hsα', inter_eq_left.2 hsβ']
    let A' := extChartAt I' α '' s
    let A := e '' A'
    let g := extChartAt I β ∘ Φ ∘ (extChartAt I' α).symm ∘ e.symm
    have hA' : MeasurableSet A' := hs.image_extChartAt α hsα'
    have hA : MeasurableSet A := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hA'
    have hA'_range : A' ⊆ range I' :=
      (image_mono hsα').trans ((extChartAt I' α).image_source_eq_target.subset.trans
        (extChartAt_target_subset_range α))
    have hA_range : A ⊆ e '' range I' := image_mono hA'_range
    have himage : g '' A = extChartAt I β '' (Φ '' s) := by
      simp only [A, A', g, image_image]
      refine image_congr fun y hy ↦ ?_
      simp only [Function.comp_apply, e.symm_apply_apply, (extChartAt I' α).left_inv (hsα' hy)]
    have hinjA : InjOn g A := by
      rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, rfl⟩ _ ⟨_, ⟨y₂, hy₂, rfl⟩, rfl⟩ h
      simp only [g, Function.comp_apply, e.symm_apply_apply,
        (extChartAt I' α).left_inv (hsα' hy₁), (extChartAt I' α).left_inv (hsα' hy₂)] at h
      have hΦeq := (extChartAt I β).injOn (hsβ' (mem_image_of_mem Φ hy₁))
        (hsβ' (mem_image_of_mem Φ hy₂)) h
      rw [hΦ_open.injective hΦeq]
    have huniq : UniqueDiffOn ℝ (e '' range I') := by
      have heq : e '' range I' = e.symm ⁻¹' range I' := by
        ext z
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨a, by simp⟩
        · rintro ⟨a, ha⟩
          exact ⟨I' a, ⟨a, rfl⟩, by rw [ha, e.apply_symm_apply]⟩
      rw [heq]
      exact e.symm.uniqueDiffOn_preimage_iff.2 I'.uniqueDiffOn
    have hderiv : ∀ y ∈ s, HasFDerivWithinAt g
        (mfderiv I 𝓘(ℝ, E) (extChartAt I β) (Φ y) ∘L mfderiv I' I Φ y ∘L
          mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' α).symm (range I') (extChartAt I' α y) ∘L
          e.symm.toContinuousLinearMap : E →L[ℝ] E)
        (e '' range I') (e (extChartAt I' α y)) := fun y hy ↦ by
      let L₁ : E' →L[ℝ] E :=
        mfderiv I 𝓘(ℝ, E) (extChartAt I β) (Φ y) ∘L mfderiv I' I Φ y ∘L
          mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' α).symm (range I') (extChartAt I' α y)
      have h1 : HasFDerivWithinAt (extChartAt I β ∘ Φ ∘ (extChartAt I' α).symm) L₁
          (range I') (extChartAt I' α y) :=
        (hΦ_diff y).hasMFDerivAt.hasFDerivWithinAt_of_mem_source (hsα hy) (hsβ hy)
      have h1' : HasFDerivWithinAt (extChartAt I β ∘ Φ ∘ (extChartAt I' α).symm) L₁
          (range I') (e.symm (e (extChartAt I' α y))) := by
        rw [e.symm_apply_apply]
        exact h1
      have h2 : HasFDerivWithinAt e.symm e.symm.toContinuousLinearMap
          (e '' range I') (e (extChartAt I' α y)) :=
        e.symm.hasFDerivAt.hasFDerivWithinAt
      have hmaps : MapsTo e.symm (e '' range I') (range I') := by
        rintro _ ⟨w, hw, rfl⟩; simpa using hw
      have hcomp := h1'.comp (e (extChartAt I' α y)) h2 hmaps
      have hLeq : L₁.comp e.symm.toContinuousLinearMap =
          mfderiv I 𝓘(ℝ, E) (extChartAt I β) (Φ y) ∘L mfderiv I' I Φ y ∘L
            mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' α).symm (range I') (extChartAt I' α y) ∘L
            e.symm.toContinuousLinearMap := by
        ext u; rfl
      rw [hLeq] at hcomp
      exact hcomp
    rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul b.addHaar hA
      (f' := fun z ↦ fderivWithin ℝ g (e '' range I') z) ?_ hinjA]
    · have hl : ∫⁻ z in A,
          ENNReal.ofReal |(fderivWithin ℝ g (e '' range I') z).det| *
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) β ((extChartAt I β).symm (g z)))
            ∂b.addHaar =
          ∫⁻ z in A, ENNReal.ofReal
            (TauCeti.chartVolumeDensity (I := I') α ((extChartAt I' α).symm (e.symm z)))
            ∂b.addHaar := by
        refine setLIntegral_congr_fun hA ?_
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        dsimp only
        rw [(hderiv y hy).fderivWithin (huniq _ (hA_range ⟨_, ⟨y, hy, rfl⟩, rfl⟩))]
        simp only [g, Function.comp_apply, e.symm_apply_apply,
          (extChartAt I' α).left_inv (hsα' hy),
          (extChartAt I β).left_inv (hsβ' (mem_image_of_mem Φ hy))]
        rw [← ENNReal.ofReal_mul (abs_nonneg _),
          ← chartVolumeDensity_eq_abs_det_mul_equiv hdim (hsα hy) (hsβ hy) (hinner y)]
      have he_me : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
      rw [hl, ← map_addHaar_basis_equiv hdim, Measure.restrict_map e.continuous.measurable hA,
        he_me.lintegral_map]
      have hpreA : e ⁻¹' A = A' := e.injective.preimage_image A'
      rw [hpreA]
      refine setLIntegral_congr_fun hA' fun x _ ↦ ?_
      simp only [e.symm_apply_apply]
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact (hderiv y hy).differentiableWithinAt.hasFDerivWithinAt.mono hA_range
  obtain ⟨tM, htM, hcovM⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  obtain ⟨tN, htN, hcovN⟩ := LindelofSpace.elim_nhds_subcover
    (fun y : N ↦ (chartAt H' y).source) fun y ↦ chart_source_mem_nhds H' y
  refine Measure.ext_of_biUnion_eq_univ htM hcovM fun β _ ↦ ?_
  have hβ_meas : MeasurableSet (chartAt H β).source := (chartAt H β).open_source.measurableSet
  ext S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    Measure.restrict_apply (hS.inter hβ_meas),
    Measure.map_apply hme.measurable (hS.inter hβ_meas)]
  have hS_eq : S ∩ (chartAt H β).source ∩ range Φ =
      Φ '' (Φ ⁻¹' (S ∩ (chartAt H β).source)) := by
    rw [image_preimage_eq_inter_range]
  rw [hS_eq]
  have hpre_meas : MeasurableSet (Φ ⁻¹' (S ∩ (chartAt H β).source)) :=
    (hS.inter hβ_meas).preimage hme.measurable
  suffices hμ : (TauCeti.riemannianVolume I' N).restrict (Φ ⁻¹' (chartAt H β).source) =
      ((TauCeti.riemannianVolume I M).restrict (chartAt H β).source).comap Φ by
    have h1 := congrArg (fun ν : Measure N ↦ ν (Φ ⁻¹' (S ∩ (chartAt H β).source))) hμ
    rw [Measure.restrict_apply hpre_meas, Measure.comap_apply Φ hme.injective
      (fun u hu ↦ hme.measurableSet_image.mpr hu) _ hpre_meas,
      Measure.restrict_apply (hme.measurableSet_image.mpr hpre_meas)] at h1
    have h2 : Φ ⁻¹' (S ∩ (chartAt H β).source) ∩ Φ ⁻¹' (chartAt H β).source =
        Φ ⁻¹' (S ∩ (chartAt H β).source) := by
      ext y; simp only [mem_inter_iff, mem_preimage]; tauto
    have h3 : Φ '' (Φ ⁻¹' (S ∩ (chartAt H β).source)) ∩ (chartAt H β).source =
        Φ '' (Φ ⁻¹' (S ∩ (chartAt H β).source)) := by
      rw [image_preimage_eq_inter_range]
      ext x; simp only [mem_inter_iff]; tauto
    rw [h2, h3] at h1
    exact h1
  refine Measure.ext_of_biUnion_eq_univ htN hcovN fun α _ ↦ ?_
  ext u hu
  have hα_meas : MeasurableSet (chartAt H' α).source := (chartAt H' α).open_source.measurableSet
  have hu' : MeasurableSet (u ∩ (chartAt H' α).source ∩ Φ ⁻¹' (chartAt H β).source) :=
    (hu.inter hα_meas).inter (hβ_meas.preimage hme.measurable)
  rw [Measure.restrict_apply hu, Measure.restrict_apply hu,
    Measure.restrict_apply (hu.inter hα_meas),
    Measure.comap_apply Φ hme.injective (fun v hv ↦ hme.measurableSet_image.mpr hv) _
      (hu.inter hα_meas),
    Measure.restrict_apply (hme.measurableSet_image.mpr (hu.inter hα_meas))]
  have him_inter : Φ '' (u ∩ (chartAt H' α).source) ∩ (chartAt H β).source =
      Φ '' (u ∩ (chartAt H' α).source ∩ Φ ⁻¹' (chartAt H β).source) := by
    rw [image_inter_preimage]
  rw [him_inter]
  have hsubα : u ∩ (chartAt H' α).source ∩ Φ ⁻¹' (chartAt H β).source ⊆ (chartAt H' α).source :=
    inter_subset_left.trans inter_subset_right
  have hmapsβ : MapsTo Φ (u ∩ (chartAt H' α).source ∩ Φ ⁻¹' (chartAt H β).source)
      (chartAt H β).source := fun _ hy ↦ hy.2
  rw [TauCeti.riemannianVolume_apply_of_subset hsubα,
    TauCeti.riemannianVolume_apply_of_subset hmapsβ.image_subset,
    hchart_eq α β _ hu' hsubα hmapsβ]

end OpenEmbeddingVolume

end PaperLib.Geometry.Riemannian
