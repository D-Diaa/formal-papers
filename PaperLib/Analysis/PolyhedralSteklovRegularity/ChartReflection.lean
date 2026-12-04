/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.DivergenceRegularity
public import TauCeti.Analysis.Calculus.GraphFlattening
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Localization
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
public import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic
public import TauCeti.Analysis.Sobolev.Trace.Extension

import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Chart Reflection and Boundary-to-Divergence Infrastructure

This module collects the geometric and analytic helpers needed to transform a Steklov weak equation
near a Lipschitz boundary point into a uniformly elliptic divergence-form equation across the
flattened hyperplane `{t = 0}`:

1. Matrix representation `linToMatrix` of continuous linear operators in an orthonormal basis and
   preservation of `PDE.UniformlyEllipticOn`.
2. Bochner-integral area formula `integral_frontier_inter_eq` on a Lipschitz chart cylinder.
3. 1D fundamental theorem of calculus on normal rays converting a bounded boundary weight on
   `{0} × E` into a divergence-form source `-div F` with `F ∈ L^∞`.
4. Flattened/reflected Sobolev pullbacks (`unflattenWholeL`, `evenReflectTestFunction`,
   `gradient_lipschitzChartLocalizeL_ae_of_supp`) and the reflected operator `reflectedChartOp`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace TauCeti

/-! ### Section 1: Matrix representation of continuous linear operators -/

section LinearMatrix

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {n : ℕ}

/-- Matrix of a continuous linear operator `T : X →L[ℝ] X` in the orthonormal basis induced by
`b : X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`. -/
def linToMatrix (b : X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (T : X →L[ℝ] X) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ⟪b.symm (EuclideanSpace.single i 1), T (b.symm (EuclideanSpace.single j 1))⟫_ℝ

omit [FiniteDimensional ℝ X] in
lemma continuous_linToMatrix (b : X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (linToMatrix b) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact continuous_const.inner
    ((ContinuousLinearMap.apply ℝ X (b.symm (EuclideanSpace.single j 1))).continuous)

omit [FiniteDimensional ℝ X] in
lemma matrixBilinearForm_linToMatrix (b : X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (T : X →L[ℝ] X) (η ξ : EuclideanSpace ℝ (Fin n)) :
    PDE.matrixBilinearForm (linToMatrix b T) η ξ = ⟪b.symm η, T (b.symm ξ)⟫_ℝ := by
  have hη : η = ∑ i : Fin n, η i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr η).symm
  have hξ : ξ = ∑ j : Fin n, ξ j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ξ).symm
  conv_rhs => rw [hη, hξ]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec, linToMatrix, Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

omit [FiniteDimensional ℝ X] in
lemma uniformlyEllipticOn_linToMatrix (b : X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {V : Set X} {A : X → X →L[ℝ] X} {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hcoer : ∀ z ∈ V, ∀ ξ : X, lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, A z ξ⟫_ℝ)
    (hbd : ∀ z ∈ V, ∀ η ξ : X, |⟪η, A z ξ⟫_ℝ| ≤ Lam * ‖η‖ * ‖ξ‖) :
    PDE.UniformlyEllipticOn (b.symm ⁻¹' V) (fun y ↦ linToMatrix b (A (b.symm y))) lam Lam := by
  refine PDE.uniformlyEllipticOn_iff.2 ⟨hlam, hle, fun y hy ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · have hq : (linToMatrix b (A (b.symm y))).toQuadraticForm' ξ =
        PDE.matrixBilinearForm (linToMatrix b (A (b.symm y))) ξ ξ := by
      simp [PDE.matrixBilinearForm_apply, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']
    rw [hq, matrixBilinearForm_linToMatrix]
    simpa only [LinearIsometryEquiv.norm_map] using hcoer (b.symm y) hy (b.symm ξ)
  · have hb : η ⬝ᵥ (linToMatrix b (A (b.symm y)) *ᵥ ξ) =
        PDE.matrixBilinearForm (linToMatrix b (A (b.symm y))) η ξ :=
      (PDE.matrixBilinearForm_apply _ _ _).symm
    rw [hb, matrixBilinearForm_linToMatrix]
    simpa only [LinearIsometryEquiv.norm_map] using hbd (b.symm y) hy (b.symm η) (b.symm ξ)

end LinearMatrix

/-! ### Section 2: Bochner-integral area formula for a Lipschitz chart -/

section AreaFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Geometric Jacobian of the chart boundary parametrization `y ↦ e.symm (φ y, y)`. -/
def chartBoundaryJacobian
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (y : E) : ℝ :=
  (fderiv ℝ (fun z ↦ e.symm (normalGraphEmbedding φ z)) y).normDet

lemma measurable_chartBoundaryJacobian
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) :
    Measurable (chartBoundaryJacobian e φ) :=
  ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ _)

omit [MeasurableSpace E] [BorelSpace E] in
lemma chartBoundaryJacobian_nonneg
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (y : E) :
    0 ≤ chartBoundaryJacobian e φ y :=
  LinearMap.normDet_nonneg _

omit [MeasurableSpace E] [BorelSpace E] in
lemma chartBoundaryJacobian_eq_sqrt_of_differentiableAt
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {φ : E → ℝ} {y : E}
    (hy : DifferentiableAt ℝ φ y) :
    chartBoundaryJacobian e φ y = √(1 + ‖fderiv ℝ φ y‖ ^ 2) := by
  have he_fd : HasFDerivAt e.symm e.symm.linearIsometryEquiv.toContinuousLinearMap
      (normalGraphEmbedding φ y) := by
    have hfun : (e.symm : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =
        fun x ↦ e.symm.linearIsometryEquiv x + e.symm 0 := by
      ext x
      have hm := e.symm.map_vadd (0 : WithLp 2 (ℝ × E)) x
      rw [vadd_eq_add, add_zero, vadd_eq_add] at hm
      exact hm
    rw [hfun]
    exact e.symm.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.add_const (e.symm 0)
  have hcomp : fderiv ℝ (fun z ↦ e.symm (normalGraphEmbedding φ z)) y =
      e.symm.linearIsometryEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (normalGraphEmbedding φ) y) := by
    have h2 : HasFDerivAt (normalGraphEmbedding φ) ((fderiv ℝ φ y).normalGraphL) y :=
      hy.hasFDerivAt.normalGraphEmbedding
    have hc : HasFDerivAt (fun z ↦ e.symm (normalGraphEmbedding φ z))
        (e.symm.linearIsometryEquiv.toContinuousLinearMap.comp (fderiv ℝ φ y).normalGraphL) y :=
      he_fd.comp y h2
    rw [hc.fderiv, hy.fderiv_normalGraphEmbedding]
  have hdet : chartBoundaryJacobian e φ y = (fderiv ℝ (normalGraphEmbedding φ) y).normDet := by
    rw [chartBoundaryJacobian, hcomp]
    change (e.symm.linearIsometryEquiv.toLinearMap ∘ₗ
      (fderiv ℝ (normalGraphEmbedding φ) y).toLinearMap).normDet = _
    rw [LinearMap.normDet_comp]
    have h1 : (e.symm.linearIsometryEquiv.toLinearMap.domRestrict
        (LinearMap.range (fderiv ℝ (normalGraphEmbedding φ) y).toLinearMap)).normDet = 1 :=
      (e.symm.linearIsometryEquiv.toLinearIsometry.comp
        (LinearMap.range
          (fderiv ℝ (normalGraphEmbedding φ) y).toLinearMap).subtypeₗᵢ).normDet_eq_one
    rw [h1, one_mul]
  rw [hdet, hy.normDet_fderiv_normalGraphEmbedding]

lemma chartBoundaryJacobian_le_ae
    {L : ℝ≥0} {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ}
    (hφ : LipschitzWith L φ) :
    ∀ᵐ y ∂(volume : Measure E), chartBoundaryJacobian e φ y ≤ √(1 + (L : ℝ) ^ 2) := by
  filter_upwards [hφ.ae_differentiableAt] with y hy
  rw [chartBoundaryJacobian_eq_sqrt_of_differentiableAt e hy]
  have hnorm : ‖fderiv ℝ φ y‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hφ
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (fderiv ℝ φ y)])

/-- Bochner-integral area formula on a Lipschitz chart cylinder for a measurable integrable
function. -/
lemma integral_frontier_inter_eq
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b)
    {g : WithLp 2 (ℝ × E) → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable g ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier Ω ∩ e ⁻¹' normalCylinder a b))) :
    ∫ x in frontier Ω ∩ e ⁻¹' normalCylinder a b, g x ∂μHE[finrank ℝ E] =
      ∫ y in normalGraphEmbedding φ ⁻¹' normalCylinder a b,
        chartBoundaryJacobian e φ y * g (e.symm (normalGraphEmbedding φ y)) := by
  let S := frontier Ω ∩ e ⁻¹' normalCylinder a b
  let P := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  let ψ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
  have hψ_cont : Continuous ψ :=
    e.symm.continuous.comp h.toIsLipschitzChart.lipschitzWith.normalGraphEmbedding.continuous
  have hf_meas : Measurable (fun y ↦ chartBoundaryJacobian e φ y * g (ψ y)) :=
    (measurable_chartBoundaryJacobian e φ).mul (hg_meas.comp hψ_cont.measurable)
  have hlint_abs : ∫⁻ y in P, ‖chartBoundaryJacobian e φ y * g (ψ y)‖ₑ =
      ∫⁻ x in S, ‖g x‖ₑ ∂μHE[finrank ℝ E] := by
    rw [h.lintegral_frontier_inter_eq (fun x ↦ ‖g x‖ₑ)]
    refine lintegral_congr fun y ↦ ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal (chartBoundaryJacobian_nonneg e φ y)]
    rfl
  have hf_int : Integrable (fun y ↦ chartBoundaryJacobian e φ y * g (ψ y)) (volume.restrict P) :=
    ⟨hf_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, hlint_abs]
      exact hg_int.2⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg_int,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int]
  congr 1
  · congr 1
    rw [h.lintegral_frontier_inter_eq (fun x ↦ ENNReal.ofReal (g x))]
    refine lintegral_congr fun y ↦ ?_
    change ENNReal.ofReal (chartBoundaryJacobian e φ y) * ENNReal.ofReal (g (ψ y)) = _
    rw [← ENNReal.ofReal_mul (chartBoundaryJacobian_nonneg e φ y)]
  · congr 1
    rw [h.lintegral_frontier_inter_eq (fun x ↦ ENNReal.ofReal (-g x))]
    refine lintegral_congr fun y ↦ ?_
    change ENNReal.ofReal (chartBoundaryJacobian e φ y) * ENNReal.ofReal (-g (ψ y)) = _
    rw [← ENNReal.ofReal_mul (chartBoundaryJacobian_nonneg e φ y), mul_neg]

end AreaFormula

/-! ### Section 3: Boundary-to-divergence identity on a half-space -/

section BoundaryToDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Turning a bounded boundary weight `h : E → ℝ` on `{0} × E` into a divergence-form source
`F(t, y) = 1_{t > 0} (h(y), 0)` via the 1D fundamental theorem of calculus on normal rays. -/
lemma integral_mul_testFunction_zero_eq_neg_setIntegral_inner
    {V : Opens (WithLp 2 (ℝ × E))} (χ : 𝓓(V, ℝ))
    {h : E → ℝ} {M : ℝ} (hh_meas : Measurable h) (hh_bd : ∀ y, |h y| ≤ M) :
    let F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
      fun z ↦ if 0 < z.fst then WithLp.toLp 2 (h z.snd, 0) else 0
    ∫ y : E, h y * χ (WithLp.toLp 2 (0, y)) =
      -∫ z in V, ⟪F z, ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z⟫_ℝ := by
  intro F
  have hχ1 : ContDiff ℝ 1 (χ : WithLp 2 (ℝ × E) → ℝ) := χ.contDiff.of_le (by simp)
  have hχc : HasCompactSupport (χ : WithLp 2 (ℝ × E) → ℝ) := χ.hasCompactSupport
  have hχd : Differentiable ℝ (χ : WithLp 2 (ℝ × E) → ℝ) := hχ1.differentiable one_ne_zero
  have hV_eq : ∫ z in V, ⟪F z, ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z⟫_ℝ =
      ∫ z, ⟪F z, ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z⟫_ℝ := by
    rw [← integral_indicator V.isOpen.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ (V : Set (WithLp 2 (ℝ × E)))
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have h0 : ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z = 0 := by
        have hnot : z ∉ tsupport (χ : WithLp 2 (ℝ × E) → ℝ) :=
          fun hmem ↦ hz (χ.tsupport_subset hmem)
        have hzero : (χ : WithLp 2 (ℝ × E) → ℝ) =ᶠ[𝓝 z] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 hnot
        have hf0 : fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) z = 0 := by
          rw [hzero.fderiv_eq]; simp
        simp [gradient, hf0]
      dsimp only
      rw [h0, inner_zero_right]
  have hhalf : ∫ z, ⟪F z, ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z⟫_ℝ =
      ∫ z in normalHalfSpace (E := E) 0,
        h z.snd * fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) z (WithLp.toLp 2 (1, (0 : E))) := by
    rw [← integral_indicator (normalHalfSpace (E := E) 0).isOpen.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : 0 < z.fst
    · have hzH : z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
        (mem_normalHalfSpace 0 z).2 hz
      rw [indicator_of_mem hzH]
      dsimp only [F]
      rw [ite_eq_left hz]
      have hvec : WithLp.toLp 2 (h z.snd, (0 : E)) =
          h z.snd • WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by
        apply (WithLp.ext_iff 2).2; apply Prod.ext <;> simp
      rw [hvec, real_inner_smul_left, real_inner_comm, inner_gradient_left]
    · have hzH : z ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
        simpa [SetLike.mem_coe, mem_normalHalfSpace] using hz
      rw [indicator_of_notMem hzH]
      dsimp only [F]
      rw [ite_eq_right hz, inner_zero_left]
  have hprod : ∫ z in normalHalfSpace (E := E) 0,
        h z.snd * fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) z (WithLp.toLp 2 (1, (0 : E))) =
      ∫ p : ℝ × E, h p.2 * fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 p)
          (WithLp.toLp 2 (1, (0 : E))) ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hH : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
        {z | (0 : ℝ) < (WithLp.ofLp z).1} := Set.ext fun z ↦ by simp
    have hpre : ∫ z in {z : WithLp 2 (ℝ × E) | (0 : ℝ) < (WithLp.ofLp z).1},
          h z.snd *
            fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) z (WithLp.toLp 2 (1, (0 : E))) =
        ∫ p : ℝ × E in Prod.fst ⁻¹' Ioi (0 : ℝ),
          h p.2 * fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 p)
            (WithLp.toLp 2 (1, (0 : E))) ∂(volume.prod volume) := by
      have hset : (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) ⁻¹'
          {z : WithLp 2 (ℝ × E) | (0 : ℝ) < (WithLp.ofLp z).1} =
          Prod.fst ⁻¹' Ioi (0 : ℝ) := by
        ext p; simp
      have hm := ((WithLp.volume_preserving_toLp ℝ E).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding
        (fun z ↦ h z.snd *
          fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) z (WithLp.toLp 2 (1, (0 : E))))
        {z | (0 : ℝ) < (WithLp.ofLp z).1}).symm
      rw [Measure.volume_eq_prod, hset] at hm
      exact hm.trans (integral_congr_ae (Eventually.of_forall fun p ↦ by simp))
    rw [Measure.restrict_prod_eq_prod_univ, Set.prod_univ, hH]
    exact hpre
  have hint : Integrable
      (fun p : ℝ × E ↦ h p.2 * fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 p)
        (WithLp.toLp 2 (1, (0 : E))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hdom :=
      (integrable_fderiv_apply_prod hχ1 hχc 0 (WithLp.toLp 2 (1, (0 : E)))).norm.const_mul M
    refine hdom.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact (hh_meas.comp measurable_snd).aestronglyMeasurable.mul
        (integrable_fderiv_apply_prod hχ1 hχc 0 (WithLp.toLp 2 (1, (0 : E)))).1
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hh_bd p.2) (abs_nonneg _)
  rw [hV_eq, hhalf, hprod, integral_prod_symm _ hint, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [integral_const_mul]
  have he : IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
    (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
      (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y) (isClosedMap_prodMk_right y))
  have hline : ContDiff ℝ 1 (fun t : ℝ ↦ (χ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y))) :=
    hχ1.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
      (contDiff_id.prodMk contDiff_const))
  have hftc : ∫ t in Ioi (0 : ℝ),
      fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))) =
      -(χ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (0, y)) := by
    rw [← (hχc.comp_isClosedEmbedding he).integral_Ioi_deriv_eq hline 0]
    exact integral_congr_ae (Eventually.of_forall fun t ↦
      ((hasDerivAt_comp_toLp_fst (hχd (WithLp.toLp 2 (t, y)))).deriv).symm)
  rw [hftc, mul_neg, neg_neg]

end BoundaryToDivergence

/-! ### Section 4: Flattened Sobolev pullbacks and reflected elliptic operator -/

section ChartReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unflatten a whole-space Sobolev function (precomposition with `graphFlattening φ`). -/
def unflattenWholeL {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 →L[ℝ]
      W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
  W1p.compMeasurePreservingL (M := 1 + K)
    (measurePreserving_graphFlattening φ φ.continuous) (by simp)
    (lipschitzWith_graphFlattening hφ).locallyLipschitz.locallyLipschitzOn
    fun _ _ ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_graphFlattening hφ)

lemma value_unflattenWholeL_ae {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (u : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2) :
    W1p.value (unflattenWholeL hφ u) =ᵐ[volume]
      fun x ↦ W1p.value u (graphFlattening φ φ.continuous x) := by
  rw [unflattenWholeL]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    W1p.value_compMeasurePreservingL_ae (p := 2) (M := 1 + K) (U := ⊤) (V := ⊤)
      (measurePreserving_graphFlattening φ φ.continuous) (by simp)
      (lipschitzWith_graphFlattening hφ).locallyLipschitz.locallyLipschitzOn
      (fun _ _ ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_graphFlattening hφ)) u

lemma gradient_unflattenWholeL_ae {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (u : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2) :
    W1p.gradient (unflattenWholeL hφ u) =ᵐ[volume] fun x ↦
      ContinuousLinearMap.adjoint (fderiv ℝ (graphFlattening φ φ.continuous) x)
        (W1p.gradient u (graphFlattening φ φ.continuous x)) := by
  rw [unflattenWholeL]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    W1p.gradient_compMeasurePreservingL_ae (p := 2) (M := 1 + K) (U := ⊤) (V := ⊤)
      (measurePreserving_graphFlattening φ φ.continuous) (by simp)
      (lipschitzWith_graphFlattening hφ).locallyLipschitz.locallyLipschitzOn
      (fun _ _ ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_graphFlattening hφ)) u

/-- Even reflection of a test function on a reflection-invariant open set `V`. -/
def evenReflectTestFunction {V : Opens (WithLp 2 (ℝ × E))} (χ : 𝓓(V, ℝ)) :
    𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) where
  toFun z := χ z + χ (normalLinearReflection E z)
  contDiff' := χ.contDiff.add (χ.contDiff.comp (normalLinearReflection E).contDiff)
  hasCompactSupport' := χ.hasCompactSupport.add
    (χ.hasCompactSupport.comp_homeomorph (normalLinearReflection E).toHomeomorph)
  tsupport_subset' := subset_univ _

omit [MeasurableSpace E] [BorelSpace E] in
@[simp]
lemma evenReflectTestFunction_apply {V : Opens (WithLp 2 (ℝ × E))} (χ : 𝓓(V, ℝ))
    (z : WithLp 2 (ℝ × E)) :
    (evenReflectTestFunction χ : WithLp 2 (ℝ × E) → ℝ) z =
      χ z + χ (normalLinearReflection E z) := by
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma gradient_evenReflectTestFunction {V : Opens (WithLp 2 (ℝ × E))} (χ : 𝓓(V, ℝ))
    (z : WithLp 2 (ℝ × E)) :
    ∇ (evenReflectTestFunction χ : WithLp 2 (ℝ × E) → ℝ) z =
      ∇ (χ : WithLp 2 (ℝ × E) → ℝ) z +
        normalLinearReflection E
          (∇ (χ : WithLp 2 (ℝ × E) → ℝ) (normalLinearReflection E z)) := by
  set R := normalLinearReflection E
  have hχd : Differentiable ℝ (χ : WithLp 2 (ℝ × E) → ℝ) := χ.contDiff.differentiable (by simp)
  have hfd : HasFDerivAt (evenReflectTestFunction χ : WithLp 2 (ℝ × E) → ℝ)
      (fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) z +
        (fderiv ℝ (χ : WithLp 2 (ℝ × E) → ℝ) (R z)).comp R.toContinuousLinearMap) z :=
    (hχd z).hasFDerivAt.add ((hχd (R z)).hasFDerivAt.comp z R.hasFDerivAt)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, inner_gradient_left,
    inner_normalLinearReflection_left_eq_right, inner_gradient_left]
  rfl

/-- Gradient of `W1p.lipschitzChartLocalizeL` in chart coordinates. -/
lemma gradient_lipschitzChartLocalizeL_ae_of_supp
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω 2) :
    W1p.gradient (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u) =ᵐ[
      volume.restrict (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩)] fun w ↦
        (Ω : Set _).indicator (fun x ↦
          e.linearIsometryEquiv (ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x)) (e.symm w) := by
  let V := chartEpigraph e h.lipschitzWith.continuous
  have hsub : (V : Set _) ∩ tsupport ψ ⊆ (Ω ⊓ V : Opens _) :=
    fun _ hx ↦ ⟨chartEpigraph_inter_tsupport_subset h hs hx, hx.1⟩
  let v := W1p.localizeL (inf_le_right : Ω ⊓ V ≤ V) ψ hψ hM
    (fun x hx ↦ hψM x hx.1) (fun x hx ↦ hgM x hx.1) hsub
    (W1p.restrictL (p := 2) inf_le_left u)
  have hv := (ae_restrict_iff' V.isOpen.measurableSet).1
    (W1p.gradient_localizeL_ae (μ := volume) inf_le_right hψ hM
      (fun x hx ↦ hψM x hx.1) (fun x hx ↦ hgM x hx.1) hsub
      (W1p.restrictL (p := 2) inf_le_left u))
  have hu_val := (ae_restrict_iff' (Ω ⊓ V).isOpen.measurableSet).1
    (W1p.value_restrictL_ae (p := 2) (inf_le_left : Ω ⊓ V ≤ Ω) u)
  have hu_grad := (ae_restrict_iff' (Ω ⊓ V).isOpen.measurableSet).1
    (W1p.gradient_restrictL_ae (p := 2) (inf_le_left : Ω ⊓ V ≤ Ω) u)
  have hcoord : ((normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Opens _) : Set _) =
      e.symm ⁻¹' V := coe_normalEpigraph_eq_preimage e h.lipschitzWith.continuous
  rw [W1p.lipschitzChartLocalizeL_apply]
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.symm hcoord v,
    ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae hv),
    ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae hu_val),
    ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae hu_grad),
    ae_restrict_mem (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩).isOpen.measurableSet]
    with w hw hvw huv hug hwG
  have hwV : e.symm w ∈ V := hcoord.subset hwG
  rw [hw, hvw hwV]
  by_cases hwΩ : e.symm w ∈ Ω
  · have hwU : e.symm w ∈ (Ω ⊓ V : Opens (WithLp 2 (ℝ × E))) := ⟨hwΩ, hwV⟩
    rw [indicator_of_mem hwU, indicator_of_mem hwΩ, huv hwU, hug hwU]
    rfl
  · have hwU : e.symm w ∉ (Ω ⊓ V : Opens (WithLp 2 (ℝ × E))) := fun hx ↦ hwΩ hx.1
    rw [indicator_of_notMem hwU, indicator_of_notMem hwΩ, map_zero]

/-- Flattened and evenly reflected elliptic operator for a Lipschitz graph `φ`:
`A_+(y) = G(y) G(y)^*` for `z.fst ≥ 0` and `R A_+(y) R` for `z.fst < 0`, where
`G(y) = graphFlatteningL (fderiv ℝ φ y)`. -/
def reflectedChartOp (φ : E → ℝ) (z : WithLp 2 (ℝ × E)) :
    WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
  let G := (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap
  let Apos := G.comp G.adjoint
  if 0 ≤ z.fst then Apos
  else (normalLinearReflection E).toContinuousLinearMap.comp
    (Apos.comp (normalLinearReflection E).toContinuousLinearMap)

omit [MeasurableSpace E] [BorelSpace E] in
lemma reflectedChartOp_apply_of_nonneg (φ : E → ℝ) {z : WithLp 2 (ℝ × E)} (hz : 0 ≤ z.fst)
    (v : WithLp 2 (ℝ × E)) :
    reflectedChartOp φ z v =
      (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap
        ((graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap.adjoint v) := by
  dsimp only [reflectedChartOp]
  rw [ite_eq_left hz]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma reflectedChartOp_apply_of_neg (φ : E → ℝ) {z : WithLp 2 (ℝ × E)} (hz : z.fst < 0)
    (v : WithLp 2 (ℝ × E)) :
    reflectedChartOp φ z v =
      normalLinearReflection E
        ((graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap
          ((graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap.adjoint
            (normalLinearReflection E v))) := by
  dsimp only [reflectedChartOp]
  rw [ite_eq_right (not_le.2 hz)]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma reflectedChartOp_coercive {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    (z ξ : WithLp 2 (ℝ × E)) :
    ((1 + (L : ℝ))⁻¹) ^ 2 * ‖ξ‖ ^ 2 ≤ ⟪ξ, reflectedChartOp φ z ξ⟫_ℝ := by
  set G := (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap
  set Ginv := (graphFlatteningL (-fderiv ℝ φ z.snd)).toContinuousLinearMap
  have hnorm_inv : ‖Ginv‖ ≤ 1 + (L : ℝ) := by
    calc ‖Ginv‖ ≤ 1 + ‖-fderiv ℝ φ z.snd‖ := norm_graphFlatteningL_le _
      _ = 1 + ‖fderiv ℝ φ z.snd‖ := by rw [norm_neg]
      _ ≤ 1 + (L : ℝ) := by linarith [norm_fderiv_le_of_lipschitz ℝ (x₀ := z.snd) hφ]
  have hpos_est (w : WithLp 2 (ℝ × E)) :
      ((1 + (L : ℝ))⁻¹) ^ 2 * ‖w‖ ^ 2 ≤ ⟪w, (G.comp G.adjoint) w⟫_ℝ := by
    have hinv_adj' : Ginv.adjoint.comp G.adjoint = ContinuousLinearMap.id ℝ _ := by
      have hcomp' : G.comp Ginv = ContinuousLinearMap.id ℝ _ := by
        ext x; simp [G, Ginv, ← graphFlatteningL_symm]
      rw [← ContinuousLinearMap.adjoint_comp, hcomp', ContinuousLinearMap.adjoint_id]
    have hw_le : ‖w‖ ≤ (1 + (L : ℝ)) * ‖G.adjoint w‖ := by
      calc ‖w‖ = ‖(Ginv.adjoint.comp G.adjoint) w‖ := by rw [hinv_adj']; rfl
        _ = ‖Ginv.adjoint (G.adjoint w)‖ := rfl
        _ ≤ ‖Ginv.adjoint‖ * ‖G.adjoint w‖ := Ginv.adjoint.le_opNorm _
        _ = ‖Ginv‖ * ‖G.adjoint w‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (1 + (L : ℝ)) * ‖G.adjoint w‖ :=
          mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg _)
    have h1L : 0 < 1 + (L : ℝ) := by positivity
    have hdiv : (1 + (L : ℝ))⁻¹ * ‖w‖ ≤ ‖G.adjoint w‖ := by
      rw [inv_mul_le_iff₀ h1L]; exact hw_le
    have hsq : ((1 + (L : ℝ))⁻¹ * ‖w‖) ^ 2 ≤ ‖G.adjoint w‖ ^ 2 := by
      nlinarith [norm_nonneg w, norm_nonneg (G.adjoint w),
        mul_nonneg (inv_nonneg.2 h1L.le) (norm_nonneg w)]
    have hinner : ⟪w, (G.comp G.adjoint) w⟫_ℝ = ‖G.adjoint w‖ ^ 2 := by
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
        real_inner_self_eq_norm_sq]
    rw [hinner]
    linarith [show ((1 + (L : ℝ))⁻¹ * ‖w‖) ^ 2 = ((1 + (L : ℝ))⁻¹) ^ 2 * ‖w‖ ^ 2 by ring]
  dsimp only [reflectedChartOp]
  split_ifs
  · exact hpos_est ξ
  · change _ ≤ ⟪ξ, normalLinearReflection E ((G.comp G.adjoint) (normalLinearReflection E ξ))⟫_ℝ
    rw [real_inner_comm, inner_normalLinearReflection_left_eq_right, real_inner_comm]
    simpa only [LinearIsometryEquiv.norm_map] using hpos_est (normalLinearReflection E ξ)

omit [MeasurableSpace E] [BorelSpace E] in
lemma reflectedChartOp_upper {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ)
    (z η ξ : WithLp 2 (ℝ × E)) :
    |⟪η, reflectedChartOp φ z ξ⟫_ℝ| ≤ (1 + (L : ℝ)) ^ 2 * ‖η‖ * ‖ξ‖ := by
  set G := (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap
  have hG : ‖G‖ ≤ 1 + (L : ℝ) := by
    linarith [norm_graphFlatteningL_le (fderiv ℝ φ z.snd),
      norm_fderiv_le_of_lipschitz ℝ (x₀ := z.snd) hφ]
  have hpos_bd (v w : WithLp 2 (ℝ × E)) :
      |⟪v, (G.comp G.adjoint) w⟫_ℝ| ≤ (1 + (L : ℝ)) ^ 2 * ‖v‖ * ‖w‖ := by
    have hinner : ⟪v, (G.comp G.adjoint) w⟫_ℝ = ⟪G.adjoint v, G.adjoint w⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
    rw [hinner]
    have h1 : ‖G.adjoint v‖ ≤ (1 + (L : ℝ)) * ‖v‖ := by
      calc ‖G.adjoint v‖ ≤ ‖G.adjoint‖ * ‖v‖ := G.adjoint.le_opNorm v
        _ = ‖G‖ * ‖v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (1 + (L : ℝ)) * ‖v‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg v)
    have h2 : ‖G.adjoint w‖ ≤ (1 + (L : ℝ)) * ‖w‖ := by
      calc ‖G.adjoint w‖ ≤ ‖G.adjoint‖ * ‖w‖ := G.adjoint.le_opNorm w
        _ = ‖G‖ * ‖w‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (1 + (L : ℝ)) * ‖w‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg w)
    calc |⟪G.adjoint v, G.adjoint w⟫_ℝ|
        ≤ ‖G.adjoint v‖ * ‖G.adjoint w‖ := abs_real_inner_le_norm _ _
      _ ≤ ((1 + (L : ℝ)) * ‖v‖) * ((1 + (L : ℝ)) * ‖w‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (1 + (L : ℝ)) ^ 2 * ‖v‖ * ‖w‖ := by ring
  dsimp only [reflectedChartOp]
  split_ifs
  · exact hpos_bd η ξ
  · change |⟪η, normalLinearReflection E ((G.comp G.adjoint) (normalLinearReflection E ξ))⟫_ℝ| ≤ _
    rw [real_inner_comm, inner_normalLinearReflection_left_eq_right, real_inner_comm]
    simpa only [LinearIsometryEquiv.norm_map] using
      hpos_bd (normalLinearReflection E η) (normalLinearReflection E ξ)

lemma measurable_reflectedChartOp (φ : E → ℝ) : Measurable (reflectedChartOp φ) := by
  have hG_cont : Continuous (fun L : E →L[ℝ] ℝ ↦ (graphFlatteningL L).toContinuousLinearMap) := by
    have hfun : (fun L : E →L[ℝ] ℝ ↦ (graphFlatteningL L).toContinuousLinearMap) =
        fun L ↦ ContinuousLinearMap.id ℝ _ -
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.inl ℝ ℝ E).comp (L.comp (WithLp.sndL 2 ℝ ℝ E))) := by
      ext L x
      apply (WithLp.ext_iff 2).2
      apply Prod.ext <;> simp
    rw [hfun]
    have h1 : Continuous (fun L : E →L[ℝ] ℝ ↦ L.comp (WithLp.sndL 2 ℝ ℝ E)) :=
      continuous_id.clm_comp_const (WithLp.sndL 2 ℝ ℝ E)
    have h2 : Continuous (fun L : E →L[ℝ] ℝ ↦
        (ContinuousLinearMap.inl ℝ ℝ E).comp (L.comp (WithLp.sndL 2 ℝ ℝ E))) :=
      h1.const_clm_comp (ContinuousLinearMap.inl ℝ ℝ E)
    have h3 : Continuous (fun L : E →L[ℝ] ℝ ↦
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.inl ℝ ℝ E).comp (L.comp (WithLp.sndL 2 ℝ ℝ E)))) :=
      h2.const_clm_comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
    exact continuous_const.sub h3
  have hG_meas : Measurable (fun z : WithLp 2 (ℝ × E) ↦
      (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap) :=
    hG_cont.measurable.comp
      ((measurable_fderiv ℝ φ).comp (WithLp.sndL 2 ℝ ℝ E).continuous.measurable)
  have hApos_meas : Measurable (fun z : WithLp 2 (ℝ × E) ↦
      (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap.comp
        (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap.adjoint) := by
    have hcomp_cont : Continuous (fun p : (WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ×
        (WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ↦ p.1.comp p.2) :=
      continuous_fst.clm_comp continuous_snd
    exact hcomp_cont.measurable.comp
      (hG_meas.prodMk (ContinuousLinearMap.adjoint.continuous.measurable.comp hG_meas))
  have hAneg_meas : Measurable (fun z : WithLp 2 (ℝ × E) ↦
      (normalLinearReflection E).toContinuousLinearMap.comp
        (((graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap.comp
          (graphFlatteningL (fderiv ℝ φ z.snd)).toContinuousLinearMap.adjoint).comp
          (normalLinearReflection E).toContinuousLinearMap)) := by
    have hconj : Continuous (fun T : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) ↦
        (normalLinearReflection E).toContinuousLinearMap.comp
          (T.comp (normalLinearReflection E).toContinuousLinearMap)) :=
      (continuous_id.clm_comp_const (normalLinearReflection E).toContinuousLinearMap).const_clm_comp
        (normalLinearReflection E).toContinuousLinearMap
    exact hconj.measurable.comp hApos_meas
  exact Measurable.ite
    (measurableSet_le measurable_const (WithLp.fstL 2 ℝ ℝ E).continuous.measurable)
    hApos_meas hAneg_meas

/-- The coordinate hyperplane `{z | z.fst = 0}` has zero Lebesgue measure in `ℝ × E`. -/
lemma volume_fst_eq_zero :
    (volume : Measure (WithLp 2 (ℝ × E))) {z | z.fst = 0} = 0 := by
  have hsub : {z : WithLp 2 (ℝ × E) | z.fst = 0} =
      (LinearMap.ker (WithLp.fstₗ 2 ℝ ℝ E) : Set (WithLp 2 (ℝ × E))) := by
    ext z; simp
  rw [hsub]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have hmem : WithLp.toLp 2 ((1 : ℝ), (0 : E)) ∈ LinearMap.ker (WithLp.fstₗ 2 ℝ ℝ E) := by
    rw [htop]; trivial
  simp at hmem

/-- Almost every point `z` in `ℝ × E` has `φ` differentiable at `z.snd`. -/
lemma ae_differentiableAt_snd {L : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith L φ) :
    ∀ᵐ z ∂(volume : Measure (WithLp 2 (ℝ × E))), DifferentiableAt ℝ φ z.snd := by
  have hsnd : MeasurePreserving (WithLp.ofLp : WithLp 2 (ℝ × E) → ℝ × E) volume
      (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using (WithLp.volume_preserving_ofLp ℝ E)
  have hprod : ∀ᵐ p : ℝ × E ∂(volume.prod volume), DifferentiableAt ℝ φ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hφ.ae_differentiableAt
  exact hsnd.quasiMeasurePreserving.ae hprod

end ChartReflection

end TauCeti
