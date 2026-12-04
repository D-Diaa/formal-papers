/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.InformationTheory.FisherInformation.GaussianConvolution
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Kernel.Defs

import PaperLib.Probability.LogSobolev.Entropy
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Cramér–Rao Lower Bounds and Dembo's Fisher Determinant Inequalities

Second-moment and covariance additivity (`memLp_id_two_conv_multivariateGaussian`,
`integral_id_conv_multivariateGaussian`, `covMatrix_conv_multivariateGaussian`,
`posDef_covMatrix_conv_multivariateGaussian`), single-law and measurable-mixture Cramér–Rao bounds
(`inv_covMatrix_le_gaussianConvFisherMatrix`, `posDef_gaussianConvFisherMatrix`,
`inv_covMatrix_le_integral_kernel_gaussianConvFisherMatrix`,
`inv_covMatrix_le_integral_gaussianConvFisherMatrix`), KL finiteness
(`klDiv_conv_multivariateGaussian_ne_top_of_posDef`), and Dembo's relative- and
differential-entropy Fisher determinant inequalities via Gross's Gaussian log-Sobolev inequality.

## References

- A. J. Stam, *Information and Control* **2** (1959), 101–112.
- L. Gross, *Amer. J. Math.* **97** (1975), 1061–1083.
- A. Dembo, T. M. Cover, and J. A. Thomas, *IEEE Trans. Inform. Theory* **37** (1991), 1501–1518.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ContDiff MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
  Topology

namespace InformationTheory

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma lin_mul_inv {M : Matrix ι ι ℝ} (hM : M.PosDef) (v : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply, ← mul_apply_eq_comp, ← map_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), map_one]; rfl

private lemma lin_inv_mul {M : Matrix ι ι ℝ} (hM : M.PosDef) (v : EuclideanSpace ℝ ι) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply, ← mul_apply_eq_comp, ← map_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), map_one]; rfl

private lemma cont_pdf_uncurry (S : Matrix ι ι ℝ) :
    Continuous (fun r : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal r.1 S r.2) := by
  rw [show (fun r : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ multivariateGaussianPDFReal r.1 S r.2)
      = fun r ↦ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        exp (-⟪r.2 - r.1, S⁻¹.toEuclideanLin (r.2 - r.1)⟫ / 2) from
    funext fun r ↦ congrFun (multivariateGaussianPDFReal_def r.1 S) r.2]
  have _ : Continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹) := ContinuousLinearMap.continuous _
  fun_prop

private lemma int_conv_iff {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {f : EuclideanSpace ℝ ι → ℝ} :
    Integrable (fun y ↦ multivariateGaussianConvPDF ν S y * f y) volume ↔
      Integrable f (ν ∗ multivariateGaussian 0 S) := by
  rw [conv_multivariateGaussian_eq_withDensity ν hS, integrable_withDensity_ofReal_iff
    (contDiff_multivariateGaussianConvPDF ν hS).continuous.measurable.aemeasurable
    (ae_of_all _ (multivariateGaussianConvPDF_nonneg ν S))]; rfl

private lemma integral_conv {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (f : EuclideanSpace ℝ ι → ℝ) :
    (∫ y, multivariateGaussianConvPDF ν S y * f y) = ∫ y, f y ∂(ν ∗ multivariateGaussian 0 S) := by
  rw [conv_multivariateGaussian_eq_withDensity ν hS, integral_withDensity_ofReal
    (contDiff_multivariateGaussianConvPDF ν hS).continuous.measurable.aemeasurable
    (ae_of_all _ (multivariateGaussianConvPDF_nonneg ν S))]; rfl

private lemma int_gauss_iff (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    {f : EuclideanSpace ℝ ι → ℝ} :
    Integrable (fun y ↦ multivariateGaussianPDFReal m₀ S₀ y * f y) volume ↔
      Integrable f (multivariateGaussian m₀ S₀) := by
  rw [multivariateGaussian_eq_withDensity hS₀ m₀, multivariateGaussianPDF_def,
    integrable_withDensity_ofReal_iff (measurable_multivariateGaussianPDFReal m₀ S₀).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg m₀ S₀))]; rfl

private lemma integral_gauss (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (f : EuclideanSpace ℝ ι → ℝ) :
    (∫ y, multivariateGaussianPDFReal m₀ S₀ y * f y) =
      ∫ y, f y ∂multivariateGaussian m₀ S₀ := by
  rw [multivariateGaussian_eq_withDensity hS₀ m₀, multivariateGaussianPDF_def,
    integral_withDensity_ofReal (measurable_multivariateGaussianPDFReal m₀ S₀).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg m₀ S₀))]; rfl

private lemma int_inner_mul_gauss (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (a b : EuclideanSpace ℝ ι) :
    Integrable (fun y ↦ ⟪a, y - m⟫ * ⟪b, y - m⟫) (multivariateGaussian m S) ∧
      (∫ y, ⟪a, y - m⟫ * ⟪b, y - m⟫ ∂multivariateGaussian m S) = ⟪a, S.toEuclideanLin b⟫ := by
  have hmem : MemLp id 2 (multivariateGaussian m S) := IsGaussian.memLp_two_id
  have hsub := hmem.sub (memLp_const m)
  refine ⟨((innerSL ℝ a).comp_memLp' hsub).integrable_mul ((innerSL ℝ b).comp_memLp' hsub), ?_⟩
  have hcov := covarianceBilin_apply hmem a b; rw [integral_id_multivariateGaussian'] at hcov
  rw [← hcov, covarianceBilin_multivariateGaussian hS a b, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]; rfl

private lemma le_of_quad {J₁ J₂ : Matrix ι ι ℝ} (h1 : J₁.IsHermitian) (h2 : J₂.IsHermitian)
    (h : ∀ v : EuclideanSpace ℝ ι, ⟪v, J₁.toEuclideanLin v⟫ ≤ ⟪v, J₂.toEuclideanLin v⟫) :
    J₁ ≤ J₂ := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨h2.sub h1, fun x ↦ ?_⟩
  have hdot (M : Matrix ι ι ℝ) :
      star x ⬝ᵥ M.mulVec x = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [Matrix.sub_mulVec, dotProduct_sub, hdot, hdot]; exact sub_nonneg.mpr (h (WithLp.toLp 2 x))

end Helpers

section CovarianceAndCramerRao

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Square-integrability of `id` under `ν ∗ multivariateGaussian 0 S` when `MemLp id 2 ν`. -/
theorem memLp_id_two_conv_multivariateGaussian {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (S : Matrix ι ι ℝ) :
    MemLp id 2 (ν ∗ multivariateGaussian 0 S) := by
  change MemLp id 2 ((ν.prod (multivariateGaussian 0 S)).map (fun p ↦ p.1 + p.2))
  rw [memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hν.comp_measurePreserving measurePreserving_fst).add
    (IsGaussian.memLp_two_id.comp_measurePreserving measurePreserving_snd)

/-- First moment additivity `∫ y, y ∂(ν ∗ multivariateGaussian 0 S) = ∫ u, u ∂ν`. -/
theorem integral_id_conv_multivariateGaussian {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (S : Matrix ι ι ℝ) :
    ∫ y, y ∂(ν ∗ multivariateGaussian 0 S) = ∫ u, u ∂ν := by
  let μp := ν.prod (multivariateGaussian 0 S)
  have h1 : Integrable (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      μp := (hν.comp_measurePreserving measurePreserving_fst).integrable one_le_two
  have h2 : Integrable (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      μp := ((IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)).comp_measurePreserving
    measurePreserving_snd).integrable one_le_two
  change ∫ y, id y ∂(μp.map (fun p ↦ p.1 + p.2)) = _
  rw [integral_map measurable_add.aemeasurable aestronglyMeasurable_id]
  simp only [id_eq]
  rw [integral_add h1 h2,
    show ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, p.1 ∂μp = ∫ u, u ∂ν from by
      change ∫ p, id p.1 ∂μp = ∫ u, id u ∂ν
      rw [← integral_map measurable_fst.aemeasurable aestronglyMeasurable_id,
        (measurePreserving_fst : MeasurePreserving Prod.fst μp ν).map_eq],
    show ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, p.2 ∂μp =
        ∫ z, z ∂multivariateGaussian 0 S from by
      change ∫ p, id p.2 ∂μp = ∫ z, id z ∂multivariateGaussian 0 S
      rw [← integral_map measurable_snd.aemeasurable aestronglyMeasurable_id,
        (measurePreserving_snd :
          MeasurePreserving Prod.snd μp (multivariateGaussian 0 S)).map_eq],
    integral_id_multivariateGaussian, add_zero]

/-- Covariance additivity `covMatrix (ν ∗ multivariateGaussian 0 S) = covMatrix ν + S` when
`MemLp id 2 ν` and `S.PosSemidef`. -/
theorem covMatrix_conv_multivariateGaussian {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    TauCeti.covMatrix (ν ∗ multivariateGaussian 0 S) = TauCeti.covMatrix ν + S := by
  let μp := ν.prod (multivariateGaussian 0 S)
  have hc₁ (k : ι) : MemLp (fun u : EuclideanSpace ℝ ι ↦ u k) 2 ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hν
  have hc₂ (k : ι) : MemLp (fun z : EuclideanSpace ℝ ι ↦ z k) 2 (multivariateGaussian 0 S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' IsGaussian.memLp_two_id
  have hm₁ (k : ι) : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 k) 2 μp :=
    (hc₁ k).comp_measurePreserving measurePreserving_fst
  have hm₂ (k : ι) : MemLp (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 k) 2 μp :=
    (hc₂ k).comp_measurePreserving measurePreserving_snd
  ext i j
  simp only [Matrix.add_apply, TauCeti.covMatrix_apply]
  change cov[EuclideanSpace.proj (𝕜 := ℝ) i, EuclideanSpace.proj (𝕜 := ℝ) j;
    μp.map (fun p ↦ p.1 + p.2)] = _
  rw [covariance_map_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable)
      measurable_add.aemeasurable]
  change cov[(fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 i) + (fun p ↦ p.2 i),
    (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 j) + (fun p ↦ p.2 j); μp] = _
  rw [covariance_add_left (hm₁ i) (hm₂ i) ((hm₁ j).add (hm₂ j)),
    covariance_add_right (hm₁ i) (hm₁ j) (hm₂ j),
    covariance_add_right (hm₂ i) (hm₁ j) (hm₂ j),
    covariance_fst_snd_prod (hc₁ i) (hc₂ j),
    show cov[fun p ↦ p.2.ofLp i, fun p ↦ p.1.ofLp j; μp] =
      cov[fun p ↦ p.1 j, fun p ↦ p.2 i; μp] from covariance_comm _ _,
    covariance_fst_snd_prod (hc₁ j) (hc₂ i), add_zero, zero_add]
  have hmp₁ : Measure.map Prod.fst μp = ν :=
    (measurePreserving_fst : MeasurePreserving Prod.fst μp ν).map_eq
  have hmp₂ : Measure.map Prod.snd μp = multivariateGaussian 0 S :=
    (measurePreserving_snd : MeasurePreserving Prod.snd μp (multivariateGaussian 0 S)).map_eq
  have h11 : cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 i,
      fun p ↦ p.1 j; μp] = cov[fun u ↦ u i, fun u ↦ u j; ν] := by
    have h := (covariance_map_fun (μ := μp) (Z := Prod.fst)
      (X := fun u : EuclideanSpace ℝ ι ↦ u i) (Y := fun u ↦ u j)
      (hmp₁ ▸ (hc₁ i).aestronglyMeasurable) (hmp₁ ▸ (hc₁ j).aestronglyMeasurable)
      measurable_fst.aemeasurable).symm
    exact h.trans (by rw [hmp₁])
  have h22 : cov[fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 i,
      fun p ↦ p.2 j; μp] = cov[fun z ↦ z i, fun z ↦ z j; multivariateGaussian 0 S] := by
    have h := (covariance_map_fun (μ := μp) (Z := Prod.snd)
      (X := fun z : EuclideanSpace ℝ ι ↦ z i) (Y := fun z ↦ z j)
      (hmp₂ ▸ (hc₂ i).aestronglyMeasurable) (hmp₂ ▸ (hc₂ j).aestronglyMeasurable)
      measurable_snd.aemeasurable).symm
    exact h.trans (by rw [hmp₂])
  rw [h11, h22, ← TauCeti.covMatrix_apply ν i j,
    ← TauCeti.covMatrix_apply (multivariateGaussian 0 S) i j,
    covMatrix_multivariateGaussian 0 hS]

/-- Strict positive definiteness of `covMatrix (ν ∗ multivariateGaussian 0 S)` when `MemLp id 2 ν`
and `S.PosDef`. -/
theorem posDef_covMatrix_conv_multivariateGaussian {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (TauCeti.covMatrix (ν ∗ multivariateGaussian 0 S)).PosDef := by
  rw [covMatrix_conv_multivariateGaussian hν hS.posSemidef]
  exact hS.posSemidef_add (TauCeti.posSemidef_covMatrix ν hν)

/-- Score integration-by-parts identity against linear functions for
`multivariateGaussianConvPDF ν S`. -/
theorem integral_inner_sub_mul_fderiv_multivariateGaussianConvPDF {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (u₀ v c : EuclideanSpace ℝ ι) :
    Integrable (fun y ↦ ⟪u₀, y - c⟫ * fderiv ℝ (multivariateGaussianConvPDF ν S) y v) volume ∧
      (∫ y, ⟪u₀, y - c⟫ * fderiv ℝ (multivariateGaussianConvPDF ν S) y v) = -⟪u₀, v⟫ := by
  let b := S⁻¹.toEuclideanLin v
  let F (q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
    ⟪u₀, q.1 - c⟫ * (⟪S⁻¹.toEuclideanLin (q.1 - q.2), v⟫ * multivariateGaussianPDFReal q.2 S q.1)
  have hF_cont : Continuous F := by
    have _ := cont_pdf_uncurry S
    have _ : Continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹) := ContinuousLinearMap.continuous _
    fun_prop
  have h_inv_symm (w : EuclideanSpace ℝ ι) : ⟪S⁻¹.toEuclideanLin w, v⟫ = ⟪b, w⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hS.inv.isHermitian.eq, real_inner_comm]
  have hsplit (y u : EuclideanSpace ℝ ι) :
      ⟪u₀, y - c⟫ * ⟪S⁻¹.toEuclideanLin (y - u), v⟫ =
        ⟪u₀, y - u⟫ * ⟪b, y - u⟫ + ⟪u₀, u - c⟫ * ⟪b, y - u⟫ := by
    rw [h_inv_symm, show y - c = (y - u) + (u - c) from by abel, inner_add_right]; ring
  have h_u (u : EuclideanSpace ℝ ι) : Integrable (fun y ↦ F (y, u)) volume ∧
      (∫ y, F (y, u)) = ⟪u₀, v⟫ ∧
      ∫ y, ‖F (y, u)‖ ≤ (⟪u₀, S.toEuclideanLin u₀⟫ + ⟪b, S.toEuclideanLin b⟫) +
        |⟪u₀, u - c⟫| * (1 + ⟪b, S.toEuclideanLin b⟫) := by
    let Q := multivariateGaussian u S
    have hQ_id : Integrable (fun y : EuclideanSpace ℝ ι ↦ y) Q :=
      IsGaussian.memLp_two_id.integrable one_le_two
    have hQ_sub : Integrable (fun y ↦ y - u) Q := hQ_id.sub (integrable_const u)
    have hQ_ab := int_inner_mul_gauss u hS.posSemidef u₀ b
    have hQ_aa := int_inner_mul_gauss u hS.posSemidef u₀ u₀
    have hQ_bb := int_inner_mul_gauss u hS.posSemidef b b
    have hQ_b : Integrable (fun y ↦ ⟪b, y - u⟫) Q := (innerSL ℝ b).integrable_comp hQ_sub
    have hQ_b_int : ∫ y, ⟪b, y - u⟫ ∂Q = 0 := by
      rw [show (fun y ↦ ⟪b, y - u⟫) = fun y ↦ innerSL ℝ b (y - u) from rfl,
        (innerSL ℝ b).integral_comp_comm hQ_sub, integral_sub hQ_id (integrable_const u),
        integral_id_multivariateGaussian, integral_const]
      simp [probReal_univ]
    have hFu_eq (y : EuclideanSpace ℝ ι) :
        F (y, u) = multivariateGaussianPDFReal u S y *
          (⟪u₀, y - u⟫ * ⟪b, y - u⟫ + ⟪u₀, u - c⟫ * ⟪b, y - u⟫) := by
      dsimp only [F]; rw [← mul_assoc, hsplit y u]; ring
    have hQ_sum : Integrable (fun y ↦ ⟪u₀, y - u⟫ * ⟪b, y - u⟫ + ⟪u₀, u - c⟫ * ⟪b, y - u⟫) Q :=
      hQ_ab.1.add (hQ_b.const_mul _)
    have hFu_int : Integrable (fun y ↦ F (y, u)) volume := by
      simpa only [hFu_eq] using (int_gauss_iff u hS).mpr hQ_sum
    refine ⟨hFu_int, ?_, ?_⟩
    · simp_rw [hFu_eq]; rw [integral_gauss u hS, integral_add hQ_ab.1 (hQ_b.const_mul _),
        integral_const_mul, hQ_b_int, mul_zero, add_zero, hQ_ab.2]
      exact congrArg (⟪u₀, ·⟫) (lin_mul_inv hS v)
    · let bound (y : EuclideanSpace ℝ ι) : ℝ :=
        (⟪u₀, y - u⟫ * ⟪u₀, y - u⟫ + ⟪b, y - u⟫ * ⟪b, y - u⟫) +
          |⟪u₀, u - c⟫| * (1 + ⟪b, y - u⟫ * ⟪b, y - u⟫)
      have hQ_1 : Integrable (fun y ↦ ⟪u₀, y - u⟫ * ⟪u₀, y - u⟫ + ⟪b, y - u⟫ * ⟪b, y - u⟫) Q :=
        hQ_aa.1.add hQ_bb.1
      have hQ_2 : Integrable (fun y ↦ 1 + ⟪b, y - u⟫ * ⟪b, y - u⟫) Q :=
        (integrable_const 1).add hQ_bb.1
      have hQ_bd : Integrable bound Q := hQ_1.add (hQ_2.const_mul _)
      have hbd_le (y : EuclideanSpace ℝ ι) :
          ‖F (y, u)‖ ≤ multivariateGaussianPDFReal u S y * bound y := by
        rw [hFu_eq, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (multivariateGaussianPDFReal_nonneg u S y)]
        refine mul_le_mul_of_nonneg_left ?_ (multivariateGaussianPDFReal_nonneg u S y)
        have h1 : |⟪u₀, y - u⟫ * ⟪b, y - u⟫| ≤
            ⟪u₀, y - u⟫ * ⟪u₀, y - u⟫ + ⟪b, y - u⟫ * ⟪b, y - u⟫ := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (⟪u₀, y - u⟫ - ⟪b, y - u⟫),
            sq_nonneg (⟪u₀, y - u⟫ + ⟪b, y - u⟫)]
        have h2 : |⟪u₀, u - c⟫ * ⟪b, y - u⟫| ≤ |⟪u₀, u - c⟫| * (1 + ⟪b, y - u⟫ * ⟪b, y - u⟫) := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (⟪b, y - u⟫ - 1),
            sq_nonneg (⟪b, y - u⟫ + 1)]
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      calc ∫ y, ‖F (y, u)‖ ≤ ∫ y, multivariateGaussianPDFReal u S y * bound y :=
            integral_mono hFu_int.norm ((int_gauss_iff u hS).mpr hQ_bd) hbd_le
        _ = ∫ y, bound y ∂Q := integral_gauss u hS _
        _ = (⟪u₀, S.toEuclideanLin u₀⟫ + ⟪b, S.toEuclideanLin b⟫) +
              |⟪u₀, u - c⟫| * (1 + ⟪b, S.toEuclideanLin b⟫) := by
            dsimp only [bound]
            rw [integral_add hQ_1 (hQ_2.const_mul _), integral_add hQ_aa.1 hQ_bb.1,
              integral_const_mul, integral_add (integrable_const 1) hQ_bb.1, integral_const,
              hQ_aa.2, hQ_bb.2]
            simp [probReal_univ]
  have h1c : Integrable (fun u ↦ |⟪u₀, u - c⟫|) ν :=
    ((innerSL ℝ u₀).integrable_comp ((hν.integrable one_le_two).sub (integrable_const c))).norm
  have hF_prod : Integrable F (volume.prod ν) := by
    rw [integrable_prod_iff' hF_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u ↦ (h_u u).1, ?_⟩
    have hbd_int : Integrable (fun u ↦ (⟪u₀, S.toEuclideanLin u₀⟫ + ⟪b, S.toEuclideanLin b⟫) +
        |⟪u₀, u - c⟫| * (1 + ⟪b, S.toEuclideanLin b⟫)) ν :=
      (integrable_const _).add (h1c.mul_const _)
    exact hbd_int.mono' (hF_cont.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _)]
        exact (h_u u).2.2)
  have h_eq : (fun y ↦ ⟪u₀, y - c⟫ * fderiv ℝ (multivariateGaussianConvPDF ν S) y v) =
      fun y ↦ -∫ u, F (y, u) ∂ν := funext fun y ↦ by
    rw [fderiv_multivariateGaussianConvPDF_apply ν hS y v, mul_neg, ← integral_const_mul]
  rw [h_eq]
  refine ⟨hF_prod.integral_prod_left.neg, ?_⟩
  rw [integral_neg, ← integral_prod F hF_prod, integral_prod_symm F hF_prod]
  simp_rw [(h_u _).2.1]
  simp [probReal_univ]

private lemma quad_covMatrix_inv_eq {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hcov : (TauCeti.covMatrix P).PosDef) (v : EuclideanSpace ℝ ι) :
    ∫ y, ⟪(TauCeti.covMatrix P)⁻¹.toEuclideanLin v, y - ∫ z, z ∂P⟫ ^ 2 ∂P =
      ⟪v, (TauCeti.covMatrix P)⁻¹.toEuclideanLin v⟫ := by
  let u₀ := (TauCeti.covMatrix P)⁻¹.toEuclideanLin v
  have hcb := covarianceBilin_apply hP u₀ u₀
  change covarianceBilin P u₀ u₀ = ∫ y, (⟪u₀, y - ∫ z, z ∂P⟫ * ⟪u₀, y - ∫ z, z ∂P⟫) ∂P at hcb
  simp_rw [sq]
  rw [← hcb, TauCeti.covarianceBilin_eq_covMatrix P hP u₀ u₀, lin_mul_inv hcov v, real_inner_comm]

private lemma cramer_rao_quad_nonneg {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef) (u₀ v c : EuclideanSpace ℝ ι) :
    0 ≤ (∫ y, ⟪u₀, y - c⟫ ^ 2 ∂(ν ∗ multivariateGaussian 0 S)) - 2 * ⟪u₀, v⟫ +
      ⟪v, (gaussianConvFisherMatrix ν S).toEuclideanLin v⟫ := by
  have _ := isProbabilityMeasure_conv_multivariateGaussian ν S
  have h1 : Integrable (fun y ↦ ⟪u₀, y - c⟫ ^ 2 * multivariateGaussianConvPDF ν S y) volume := by
    simp_rw [mul_comm _ (multivariateGaussianConvPDF ν S _)]
    exact (int_conv_iff hS).mpr (((innerSL ℝ u₀).comp_memLp'
      ((memLp_id_two_conv_multivariateGaussian hν S).sub (memLp_const c))).integrable_sq)
  have h2 := integral_inner_sub_mul_fderiv_multivariateGaussianConvPDF hν hS u₀ v c
  have h3 := integrable_sq_fderiv_log_mul_multivariateGaussianConvPDF ν hS v
  have hnn : 0 ≤ ∫ y, (⟪u₀, y - c⟫ +
      fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y v) ^ 2 *
        multivariateGaussianConvPDF ν S y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (multivariateGaussianConvPDF_nonneg ν S y)
  have hexp : (fun y ↦ (⟪u₀, y - c⟫ +
      fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y v) ^ 2 *
        multivariateGaussianConvPDF ν S y) =
      fun y ↦ (⟪u₀, y - c⟫ ^ 2 * multivariateGaussianConvPDF ν S y +
        2 * (⟪u₀, y - c⟫ * fderiv ℝ (multivariateGaussianConvPDF ν S) y v)) +
        (fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y v) ^ 2 *
          multivariateGaussianConvPDF ν S y := by
    ext y; have hp := multivariateGaussianConvPDF_pos ν hS y
    rw [fderiv_log_multivariateGaussianConvPDF_apply ν hS y v]; field_simp [hp.ne']; ring
  have h12 : Integrable (fun y ↦ ⟪u₀, y - c⟫ ^ 2 * multivariateGaussianConvPDF ν S y +
      2 * (⟪u₀, y - c⟫ * fderiv ℝ (multivariateGaussianConvPDF ν S) y v)) volume :=
    h1.add (h2.1.const_mul 2)
  rw [hexp, integral_add h12 h3.1, integral_add h1 (h2.1.const_mul 2), integral_const_mul, h2.2,
    ← inner_densityFisherMatrix_toEuclideanLin
      (integrable_fderiv_log_mul_multivariateGaussianConvPDF ν hS) v,
    ← gaussianConvFisherMatrix_def] at hnn
  have h1_eq : (∫ y, ⟪u₀, y - c⟫ ^ 2 * multivariateGaussianConvPDF ν S y) =
      ∫ y, ⟪u₀, y - c⟫ ^ 2 ∂(ν ∗ multivariateGaussian 0 S) := by
    simp_rw [mul_comm _ (multivariateGaussianConvPDF ν S _)]; exact integral_conv hS _
  linarith

/-- Multivariate Cramér–Rao semidefinite lower bound
`(covMatrix (ν ∗ multivariateGaussian 0 S))⁻¹ ≤ gaussianConvFisherMatrix ν S`. -/
theorem inv_covMatrix_le_gaussianConvFisherMatrix {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (TauCeti.covMatrix (ν ∗ multivariateGaussian 0 S))⁻¹ ≤ gaussianConvFisherMatrix ν S := by
  have _ := isProbabilityMeasure_conv_multivariateGaussian ν S
  have hcov := posDef_covMatrix_conv_multivariateGaussian hν hS
  refine le_of_quad hcov.inv.isHermitian (isHermitian_gaussianConvFisherMatrix ν S) fun v ↦ ?_
  let u₀ := (TauCeti.covMatrix (ν ∗ multivariateGaussian 0 S))⁻¹.toEuclideanLin v
  have hcr := cramer_rao_quad_nonneg hν hS u₀ v (∫ z, z ∂(ν ∗ multivariateGaussian 0 S))
  have hq := quad_covMatrix_inv_eq (memLp_id_two_conv_multivariateGaussian hν S) hcov v
  dsimp only [u₀] at hcr; rw [hq, real_inner_comm v] at hcr; linarith

/-- Strict positive definiteness of `gaussianConvFisherMatrix ν S` when `MemLp id 2 ν` and
`S.PosDef`. -/
theorem posDef_gaussianConvFisherMatrix {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (gaussianConvFisherMatrix ν S).PosDef := by
  have hres := (posDef_covMatrix_conv_multivariateGaussian hν hS).inv.add_posSemidef
    (Matrix.le_iff.mp (inv_covMatrix_le_gaussianConvFisherMatrix hν hS))
  rwa [add_sub_cancel] at hres

private lemma sm_pdf_kernel {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel Ω (EuclideanSpace ℝ ι)) [IsMarkovKernel κ] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    StronglyMeasurable
      (fun qy : Ω × EuclideanSpace ℝ ι ↦ multivariateGaussianConvPDF (κ qy.1) S qy.2) := by
  have hφ : Measurable (fun p : (Ω × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.2 S p.1.2) := (cont_pdf_uncurry S).measurable.comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  simp_rw [multivariateGaussianConvPDF_of_posDef _ hS]
  exact hφ.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Kernel.comap κ Prod.fst measurable_fst)

/-- Borel measurability of `q ↦ gaussianConvFisherMatrix (κ q) S` for any Markov kernel `κ` and
`S.PosDef`. -/
theorem measurable_gaussianConvFisherMatrix_kernel {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel Ω (EuclideanSpace ℝ ι)) [IsMarkovKernel κ] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Measurable fun q ↦ gaussianConvFisherMatrix (κ q) S := by
  change Measurable fun q (i j : ι) ↦ gaussianConvFisherMatrix (κ q) S i j
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
  simp_rw [gaussianConvFisherMatrix_apply]
  have hφ : Measurable (fun p : (Ω × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.2 S p.1.2) := (cont_pdf_uncurry S).measurable.comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hp_sm := sm_pdf_kernel κ hS
  have hfd_sm (k : ι) : StronglyMeasurable (fun qy : Ω × EuclideanSpace ℝ ι ↦
      fderiv ℝ (multivariateGaussianConvPDF (κ qy.1) S) qy.2 (EuclideanSpace.single k 1)) := by
    simp_rw [fderiv_multivariateGaussianConvPDF_apply _ hS]
    have hg : Measurable (fun p : (Ω × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
        ⟪S⁻¹.toEuclideanLin (p.1.2 - p.2), EuclideanSpace.single k 1⟫) :=
      (continuous_fst.inner continuous_snd).measurable.comp
        (((Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous.measurable.comp
          ((measurable_snd.comp measurable_fst).sub measurable_snd)).prodMk measurable_const)
    exact ((hg.mul hφ).stronglyMeasurable.integral_kernel_prod_right'
      (κ := Kernel.comap κ Prod.fst measurable_fst)).neg
  have hint_sm : StronglyMeasurable (fun qy : Ω × EuclideanSpace ℝ ι ↦
      fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF (κ qy.1) S)
          qy.2 (EuclideanSpace.single i 1) *
        fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF (κ qy.1) S)
          qy.2 (EuclideanSpace.single j 1) *
        multivariateGaussianConvPDF (κ qy.1) S qy.2) := by
    simp_rw [fderiv_log_multivariateGaussianConvPDF_apply _ hS]
    exact (((hfd_sm i).measurable.div hp_sm.measurable).mul
      ((hfd_sm j).measurable.div hp_sm.measurable) |>.mul hp_sm.measurable).stronglyMeasurable
  exact (hint_sm.integral_prod_right' (ν := volume)).measurable

omit [Fintype ι] [DecidableEq ι] in
private lemma abs_entry_le_of_posSemidef_le [Finite ι] {J M : Matrix ι ι ℝ} (hJ : J.PosSemidef)
    (hle : J ≤ M) (i j : ι) : |J i j| ≤ 2⁻¹ * (M i i + M j j) := by
  cases nonempty_fintype ι; classical
  let eᵢ := EuclideanSpace.single i (1 : ℝ); let eⱼ := EuclideanSpace.single j (1 : ℝ)
  have hquad_nn (v : EuclideanSpace ℝ ι) : 0 ≤ ⟪v, J.toEuclideanLin v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact hJ.dotProduct_mulVec_nonneg v.ofLp
  have hdiag (k : ι) : J k k ≤ M k k := by
    have hsub := (Matrix.le_iff.mp hle).diag_nonneg (i := k); simp only [Matrix.sub_apply] at hsub
    linarith
  have hin (a b : ι) :
      ⟪EuclideanSpace.single a (1 : ℝ), J.toEuclideanLin (EuclideanSpace.single b 1)⟫ = J a b := by
    rw [EuclideanSpace.inner_single_left]
    simp [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  have hexp_pm (s : ℝ) : ⟪eᵢ + s • eⱼ, J.toEuclideanLin (eᵢ + s • eⱼ)⟫ =
      J i i + 2 * s * J i j + s ^ 2 * J j j := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial, eᵢ, eⱼ, hin, hJ.isHermitian.isSymm.apply j i]
    ring
  have hp := hquad_nn (eᵢ + (1 : ℝ) • eⱼ); rw [hexp_pm 1] at hp
  have hm := hquad_nn (eᵢ + (-1 : ℝ) • eⱼ); rw [hexp_pm (-1)] at hm
  rw [abs_le]; constructor <;> linarith [hdiag i, hdiag j]

private lemma integrable_and_integral_matrix_of_entries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ} (hM : ∀ i j, Integrable (fun q ↦ M q i j) μ) :
    Integrable M μ ∧ ∀ i j, (∫ q, M q ∂μ) i j = ∫ q, M q i j ∂μ := by
  let E (i j : ι) : Matrix ι ι ℝ := Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0
  have hM_eq : M = fun q ↦ ∑ i : ι, ∑ j : ι, M q i j • E i j := by
    ext q a b; simp [E, Matrix.sum_apply, ite_and]
  refine ⟨by rw [hM_eq]; exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hM i j).smul_const (E i j), fun a b ↦ ?_⟩
  rw [hM_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hM i j).smul_const (E i j)]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hM _ j).smul_const (E _ j), integral_smul_const]
  simp [E, Matrix.sum_apply, ite_and]

/-- Entrywise integrability of `q ↦ gaussianConvFisherMatrix (κ q) S i j` for any Markov kernel `κ`
over a finite measure `μ` and `S.PosDef`. -/
theorem integrable_gaussianConvFisherMatrix_kernel_apply {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (κ : Kernel Ω (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i j : ι) :
    Integrable (fun q ↦ gaussianConvFisherMatrix (κ q) S i j) μ := by
  have hij : Measurable fun q ↦ gaussianConvFisherMatrix (κ q) S i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (measurable_gaussianConvFisherMatrix_kernel κ hS))
  refine (integrable_const (2⁻¹ * (S⁻¹ i i + S⁻¹ j j))).mono' hij.aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_entry_le_of_posSemidef_le (posSemidef_gaussianConvFisherMatrix (κ q) hS)
    (gaussianConvFisherMatrix_le_inv (κ q) hS) i j

/-- Bochner integrability of `q ↦ gaussianConvFisherMatrix (κ q) S` for any Markov kernel `κ` over
a finite measure `μ` and `S.PosDef`. -/
theorem integrable_gaussianConvFisherMatrix_kernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (κ : Kernel Ω (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun q ↦ gaussianConvFisherMatrix (κ q) S) μ :=
  (integrable_and_integral_matrix_of_entries
    (integrable_gaussianConvFisherMatrix_kernel_apply κ hS)).1

/-- Entrywise evaluation of `∫ q, gaussianConvFisherMatrix (κ q) S ∂μ` for a Markov kernel `κ`. -/
@[simp]
theorem integral_gaussianConvFisherMatrix_kernel_apply {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (κ : Kernel Ω (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i j : ι) :
    (∫ q, gaussianConvFisherMatrix (κ q) S ∂μ) i j =
      ∫ q, gaussianConvFisherMatrix (κ q) S i j ∂μ :=
  (integrable_and_integral_matrix_of_entries
    (integrable_gaussianConvFisherMatrix_kernel_apply κ hS)).2 i j

/-- Markov-kernel mixture Cramér–Rao semidefinite lower bound: if `P_Y` is the `μ`-mixture of
`κ q ∗ multivariateGaussian 0 S` with `MemLp id 2 P_Y` and `(covMatrix P_Y).PosDef`, then
`(covMatrix P_Y)⁻¹ ≤ ∫ q, gaussianConvFisherMatrix (κ q) S ∂μ`. -/
theorem inv_covMatrix_le_integral_kernel_gaussianConvFisherMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (κ : Kernel Ω (EuclideanSpace ℝ ι))
    [IsMarkovKernel κ] (hκ2 : ∀ᵐ q ∂μ, MemLp id 2 (κ q)) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {P_Y : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_Y]
    (hmix : ∀ s, MeasurableSet s → P_Y s = ∫⁻ q, (κ q ∗ multivariateGaussian 0 S) s ∂μ)
    (hPY : MemLp id 2 P_Y) (hcov : (TauCeti.covMatrix P_Y).PosDef) :
    (TauCeti.covMatrix P_Y)⁻¹ ≤ ∫ q, gaussianConvFisherMatrix (κ q) S ∂μ := by
  let K : Ω → Measure (EuclideanSpace ℝ ι) := fun q ↦ κ q ∗ multivariateGaussian 0 S
  have hK_meas : Measurable K := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hcs (q : Ω) :
        K q s = ∫⁻ y in s, ENNReal.ofReal (multivariateGaussianConvPDF (κ q) S y) := by
      dsimp only [K]; rw [conv_multivariateGaussian_eq_withDensity (κ q) hS, withDensity_apply _ hs]
    simp_rw [hcs]
    exact (sm_pdf_kernel κ hS).measurable.ennreal_ofReal.lintegral_prod_right'
      (ν := volume.restrict s)
  have hbind : P_Y = μ.bind K := by
    ext s hs; rw [hmix s hs, Measure.bind_apply hs hK_meas.aemeasurable]
  have hentry := integrable_gaussianConvFisherMatrix_kernel_apply (μ := μ) κ hS
  have hsym : (∫ q, gaussianConvFisherMatrix (κ q) S ∂μ).IsHermitian := by
    change (∫ q, gaussianConvFisherMatrix (κ q) S ∂μ).IsSymm
    ext i j; simp only [Matrix.transpose_apply, integral_gaussianConvFisherMatrix_kernel_apply κ hS]
    exact integral_congr_ae (ae_of_all _ fun q ↦
      (isSymm_gaussianConvFisherMatrix (κ q) S).apply i j)
  refine le_of_quad hcov.inv.isHermitian hsym fun v ↦ ?_
  let c := ∫ z, z ∂P_Y; let u₀ := (TauCeti.covMatrix P_Y)⁻¹.toEuclideanLin v
  have hquad_bind : Integrable (fun y ↦ ⟪u₀, y - c⟫ ^ 2) (μ.bind K) :=
    hbind ▸ ((innerSL ℝ u₀).comp_memLp' (hPY.sub (memLp_const c))).integrable_sq
  have hquad_q := Measure.integrable_integral_bind hK_meas hquad_bind
  have hquad_mat (A : Matrix ι ι ℝ) :
      ⟪v, A.toEuclideanLin v⟫ = ∑ i : ι, ∑ j : ι, v i * v j * A i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, mul_comm _ (v i),
      Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_Jv :
      Integrable (fun q ↦ ⟪v, (gaussianConvFisherMatrix (κ q) S).toEuclideanLin v⟫) μ := by
    simp_rw [hquad_mat]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hentry i j).const_mul _
  have hJ_int : ∫ q, ⟪v, (gaussianConvFisherMatrix (κ q) S).toEuclideanLin v⟫ ∂μ =
      ⟪v, (∫ q, gaussianConvFisherMatrix (κ q) S ∂μ).toEuclideanLin v⟫ := by
    simp_rw [hquad_mat, integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      (hentry _ _).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_finsetSum _ fun j _ ↦ (hentry i j).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, integral_gaussianConvFisherMatrix_kernel_apply κ hS i j]
  have hint_le : 0 ≤ ∫ q, ((∫ y, ⟪u₀, y - c⟫ ^ 2 ∂K q) - 2 * ⟪u₀, v⟫ +
      ⟪v, (gaussianConvFisherMatrix (κ q) S).toEuclideanLin v⟫) ∂μ :=
    integral_nonneg_of_ae (hκ2.mono fun q hq ↦ cramer_rao_quad_nonneg hq hS u₀ v c)
  have h12 : Integrable (fun q ↦ (∫ y, ⟪u₀, y - c⟫ ^ 2 ∂K q) - 2 * ⟪u₀, v⟫) μ :=
    hquad_q.sub (integrable_const _)
  rw [integral_add h12 hint_Jv, integral_sub hquad_q (integrable_const _), integral_const,
    ← Measure.integral_bind hK_meas.aemeasurable hquad_bind, ← hbind,
    quad_covMatrix_inv_eq hPY hcov v, hJ_int] at hint_le
  simp only [probReal_univ, one_smul] at hint_le
  dsimp only [u₀] at hint_le; rw [real_inner_comm v] at hint_le; linarith

omit [Fintype ι] [DecidableEq ι] in
private def mkMarkovKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Ω → Measure (EuclideanSpace ℝ ι)}
    (hν_meas : AEMeasurable ν μ) : Kernel Ω (EuclideanSpace ℝ ι) where
  toFun q := by
    classical exact if hν_meas.mk ν q Set.univ = 1 then hν_meas.mk ν q else Measure.dirac 0
  measurable' := by
    classical
    exact Measurable.ite (measurableSet_eq_fun ((Measure.measurable_coe .univ).comp
      hν_meas.measurable_mk) measurable_const) hν_meas.measurable_mk measurable_const

omit [Fintype ι] [DecidableEq ι] in
private instance instIsMarkovKernelMkMarkovKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Ω → Measure (EuclideanSpace ℝ ι)} (hν_meas : AEMeasurable ν μ) :
    IsMarkovKernel (mkMarkovKernel hν_meas) :=
  ⟨fun _ ↦ ⟨by dsimp [mkMarkovKernel]; split_ifs with h <;> simp [h]⟩⟩

/-- Measurable-family Cramér–Rao semidefinite lower bound for an `AEMeasurable` family `ν` of
probability measures on `EuclideanSpace ℝ ι`. -/
theorem inv_covMatrix_le_integral_gaussianConvFisherMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Ω → Measure (EuclideanSpace ℝ ι)}
    (hν_meas : AEMeasurable ν μ) (hν_prob : ∀ᵐ q ∂μ, IsProbabilityMeasure (ν q))
    (hν2 : ∀ᵐ q ∂μ, MemLp id 2 (ν q)) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {P_Y : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_Y]
    (hmix : ∀ s, MeasurableSet s → P_Y s = ∫⁻ q, (ν q ∗ multivariateGaussian 0 S) s ∂μ)
    (hPY : MemLp id 2 P_Y) (hcov : (TauCeti.covMatrix P_Y).PosDef) :
    Integrable (fun q ↦ gaussianConvFisherMatrix (ν q) S) μ ∧
      (TauCeti.covMatrix P_Y)⁻¹ ≤ ∫ q, gaussianConvFisherMatrix (ν q) S ∂μ := by
  have hae : (fun q ↦ (mkMarkovKernel hν_meas) q) =ᵐ[μ] ν := by
    filter_upwards [hν_meas.ae_eq_mk, hν_prob] with q hmk _
    have hu : hν_meas.mk ν q Set.univ = 1 := by rw [← hmk]; exact measure_univ
    dsimp [mkMarkovKernel]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, hmk]
  have hae_J : (fun q ↦ gaussianConvFisherMatrix (mkMarkovKernel hν_meas q) S) =ᵐ[μ]
      fun q ↦ gaussianConvFisherMatrix (ν q) S := hae.mono fun q hq ↦ by
    change mkMarkovKernel hν_meas q = ν q at hq; dsimp only; rw [hq]
  have hκ2 : ∀ᵐ q ∂μ, MemLp id 2 (mkMarkovKernel hν_meas q) := by
    filter_upwards [hae, hν2] with q hq h2; change mkMarkovKernel hν_meas q = ν q at hq; rwa [hq]
  have hmix_κ (s : Set (EuclideanSpace ℝ ι)) (hs : MeasurableSet s) :
      P_Y s = ∫⁻ q, (mkMarkovKernel hν_meas q ∗ multivariateGaussian 0 S) s ∂μ := by
    rw [hmix s hs]
    exact lintegral_congr_ae (hae.mono fun q hq ↦ by
      change mkMarkovKernel hν_meas q = ν q at hq; dsimp only; rw [hq])
  refine ⟨(integrable_gaussianConvFisherMatrix_kernel (mkMarkovKernel hν_meas) hS).congr hae_J, ?_⟩
  rw [← integral_congr_ae hae_J]
  exact inv_covMatrix_le_integral_kernel_gaussianConvFisherMatrix _ hκ2 hS hmix_κ hPY hcov

end CovarianceAndCramerRao

section DemboInequality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lebesgue integrability of
`y ↦ multivariateGaussianConvPDF ν S y * log (multivariateGaussianConvPDF ν S y)` when
`MemLp id 2 ν` and `S.PosDef`. -/
theorem integrable_mul_log_multivariateGaussianConvPDF {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun y ↦
      multivariateGaussianConvPDF ν S y * Real.log (multivariateGaussianConvPDF ν S y)) volume := by
  have _ := isProbabilityMeasure_conv_multivariateGaussian ν S
  have hdetS : 0 < S.det := hS.det_pos
  let cS : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hcS : 0 < cS := by positivity
  have hball : ∃ R : ℝ, 0 ≤ R ∧ 0 < ν.real (Metric.ball 0 R) := by
    have hu : (⋃ n : ℕ, Metric.ball (0 : EuclideanSpace ℝ ι) (n + 1 : ℝ)) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr
        ⟨⌊‖x‖⌋₊, by simp [Metric.mem_ball, dist_zero_right, Nat.lt_floor_add_one]⟩
    have hne : ∃ n : ℕ, ν (Metric.ball 0 (n + 1 : ℝ)) ≠ 0 := by
      by_contra! h0; have h0u : ν Set.univ = 0 := hu ▸ measure_iUnion_null_iff.mpr h0; simp at h0u
    obtain ⟨n, hn⟩ := hne; exact ⟨n + 1, by positivity, ENNReal.toReal_pos hn (measure_ne_top ν _)⟩
  obtain ⟨R, _, hR_pos⟩ := hball
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  have hp_lo (y : EuclideanSpace ℝ ι) :
      ν.real (Metric.ball 0 R) * (cS * exp (-(‖A‖ * (‖y‖ ^ 2 + R ^ 2)))) ≤
        multivariateGaussianConvPDF ν S y := by
    rw [multivariateGaussianConvPDF_of_posDef ν hS y]; have _ := cont_pdf_uncurry S
    have hint_u : Integrable (fun u ↦ multivariateGaussianPDFReal u S y) ν :=
      (integrable_const cS).mono' (by fun_prop) (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg u S y),
          congrFun (multivariateGaussianPDFReal_def u S) y]
        have hq : 0 ≤ ⟪y - u, S⁻¹.toEuclideanLin (y - u)⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
          exact hS.inv.posSemidef.dotProduct_mulVec_nonneg (y - u).ofLp
        exact mul_le_of_le_one_right hcS.le (exp_le_one_iff.mpr (by linarith)))
    have hlow_on : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ ι) R,
        cS * exp (-(‖A‖ * (‖y‖ ^ 2 + R ^ 2))) ≤ multivariateGaussianPDFReal u S y := by
      intro u hu; rw [Metric.mem_ball, dist_zero_right] at hu
      rw [congrFun (multivariateGaussianPDFReal_def u S) y]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hcS.le
      have h1 : ⟪y - u, S⁻¹.toEuclideanLin (y - u)⟫ ≤ ‖y - u‖ * (‖A‖ * ‖y - u‖) :=
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)))
      have htri : ‖y - u‖ ≤ ‖y‖ + R := (norm_sub_le y u).trans (by linarith)
      have h2 : ‖y - u‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 + R ^ 2) := by
        nlinarith [norm_nonneg (y - u), sq_nonneg (‖y‖ - R)]
      nlinarith [norm_nonneg A]
    calc ν.real (Metric.ball 0 R) * (cS * exp (-(‖A‖ * (‖y‖ ^ 2 + R ^ 2))))
        = ∫ _ in Metric.ball 0 R, cS * exp (-(‖A‖ * (‖y‖ ^ 2 + R ^ 2))) ∂ν := by
            rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ u in Metric.ball 0 R, multivariateGaussianPDFReal u S y ∂ν :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_u.integrableOn
              Metric.isOpen_ball.measurableSet hlow_on
      _ ≤ ∫ u, multivariateGaussianPDFReal u S y ∂ν :=
            setIntegral_le_integral hint_u
              (ae_of_all _ fun u ↦ multivariateGaussianPDFReal_nonneg u S y)
  let c₀ := ν.real (Metric.ball 0 R) * cS; have hc₀_pos : 0 < c₀ := mul_pos hR_pos hcS
  let C₁ := |Real.log cS| + |Real.log c₀| + ‖A‖ * R ^ 2
  have hlog_bdd (y : EuclideanSpace ℝ ι) :
      |Real.log (multivariateGaussianConvPDF ν S y)| ≤ C₁ + ‖A‖ * ‖y‖ ^ 2 := by
    have hup : Real.log (multivariateGaussianConvPDF ν S y) ≤ Real.log cS :=
      Real.log_le_log (multivariateGaussianConvPDF_pos ν hS y)
        (multivariateGaussianConvPDF_le ν hS y)
    have hlo :
        Real.log c₀ - ‖A‖ * (‖y‖ ^ 2 + R ^ 2) ≤ Real.log (multivariateGaussianConvPDF ν S y) := by
      have hl := Real.log_le_log (mul_pos hc₀_pos (exp_pos _))
        (by simpa only [c₀, mul_assoc] using hp_lo y)
      rwa [Real.log_mul hc₀_pos.ne' (exp_pos _).ne', Real.log_exp] at hl
    have hma : ‖A‖ * (‖y‖ ^ 2 + R ^ 2) = ‖A‖ * ‖y‖ ^ 2 + ‖A‖ * R ^ 2 := mul_add _ _ _
    rw [abs_le]; constructor <;> linarith [neg_abs_le (Real.log c₀), le_abs_self (Real.log cS),
      abs_nonneg (Real.log c₀), abs_nonneg (Real.log cS), mul_nonneg (norm_nonneg A) (sq_nonneg R),
      mul_nonneg (norm_nonneg A) (sq_nonneg ‖y‖), hma]
  have hmeas_p := (contDiff_multivariateGaussianConvPDF ν hS).continuous.measurable
  refine ((int_conv_iff hS).mpr ((integrable_const C₁).add
    (((memLp_id_two_conv_multivariateGaussian hν S).integrable_norm_pow (by norm_num)).const_mul
      ‖A‖))).mono' (hmeas_p.mul (Measurable.log hmeas_p)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multivariateGaussianConvPDF_nonneg ν S y)]
  exact mul_le_mul_of_nonneg_left (hlog_bdd y) (multivariateGaussianConvPDF_nonneg ν S y)

private lemma log_gauss {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (m₀ y : EuclideanSpace ℝ ι) :
    Real.log (multivariateGaussianPDFReal m₀ S₀ y) =
      -2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) +
        Real.log S₀.det + ⟪y - m₀, S₀⁻¹.toEuclideanLin (y - m₀)⟫) := by
  have hdetS₀ : 0 < S₀.det := hS₀.det_pos; have h2pi : 0 < 2 * π := by positivity
  rw [congrFun (multivariateGaussianPDFReal_def m₀ S₀) y,
    Real.log_mul (mul_pos (rpow_pos_of_pos h2pi _) (rpow_pos_of_pos hS₀.det_pos _)).ne'
      (exp_pos _).ne',
    Real.log_mul (rpow_pos_of_pos h2pi _).ne' (rpow_pos_of_pos hS₀.det_pos _).ne',
    Real.log_rpow h2pi, Real.log_rpow hS₀.det_pos, Real.log_exp]; ring

private lemma entropy_div_gauss {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef) (m₀ : EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    let g := fun y ↦ multivariateGaussianConvPDF ν S y / multivariateGaussianPDFReal m₀ S₀ y
    let Q₀ := multivariateGaussian m₀ S₀
    Integrable g Q₀ ∧ Integrable (fun y ↦ g y * Real.log (g y)) Q₀ ∧ (∫ y, g y ∂Q₀ = 1) ∧
      (ν ∗ multivariateGaussian 0 S = Q₀.withDensity fun y ↦ ENNReal.ofReal (g y)) ∧
      Q₀.entropy g = -shannonDiffEntropy (multivariateGaussianConvPDF ν S) +
        2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S₀.det +
          ∫ y, ⟪y - m₀, S₀⁻¹.toEuclideanLin (y - m₀)⟫ ∂(ν ∗ multivariateGaussian 0 S)) := by
  intro g Q₀; have _ := isProbabilityMeasure_conv_multivariateGaussian ν S
  have hP2 := memLp_id_two_conv_multivariateGaussian hν S
  have hmul :
      (fun y ↦ multivariateGaussianPDFReal m₀ S₀ y * g y) = multivariateGaussianConvPDF ν S :=
    funext fun y ↦ mul_div_cancel₀ _ (multivariateGaussianPDFReal_pos hS₀.det_pos m₀ y).ne'
  have hg_int : Integrable g Q₀ := by
    rw [← int_gauss_iff m₀ hS₀, hmul]
    exact (isProbabilityDensity_multivariateGaussianConvPDF ν hS).2.1
  have hg_one : ∫ y, g y ∂Q₀ = 1 := by
    rw [← integral_gauss m₀ hS₀, hmul]
    exact (isProbabilityDensity_multivariateGaussianConvPDF ν hS).2.2
  have hwd : ν ∗ multivariateGaussian 0 S = Q₀.withDensity fun y ↦ ENNReal.ofReal (g y) := by
    dsimp only [Q₀]
    have hg_m : Measurable (fun y ↦ ENNReal.ofReal (g y)) :=
      ((contDiff_multivariateGaussianConvPDF ν hS).continuous.measurable.div
        (measurable_multivariateGaussianPDFReal m₀ S₀)).ennreal_ofReal
    rw [conv_multivariateGaussian_eq_withDensity ν hS, multivariateGaussian_eq_withDensity hS₀ m₀,
      multivariateGaussianPDF_def, ← withDensity_mul volume
        ((measurable_multivariateGaussianPDFReal m₀ S₀).ennreal_ofReal) hg_m]
    refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hp := multivariateGaussianPDFReal_pos hS₀.det_pos m₀ y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hp.le]
    dsimp only [g]; rw [mul_div_cancel₀ _ hp.ne']
  have hqP := integrable_inner_toEuclideanLin_sub_of_memLp_two hP2 S₀⁻¹ m₀
  have hp_logφ : Integrable (fun y ↦ multivariateGaussianConvPDF ν S y *
      Real.log (multivariateGaussianPDFReal m₀ S₀ y)) volume := by
    rw [int_conv_iff hS]; simp_rw [log_gauss hS₀ m₀]
    exact ((integrable_const _).add hqP).const_mul (-2⁻¹)
  have hp_logp := integrable_mul_log_multivariateGaussianConvPDF hν hS
  have hglog_eq (y) : multivariateGaussianPDFReal m₀ S₀ y * (g y * Real.log (g y)) =
      multivariateGaussianConvPDF ν S y * Real.log (multivariateGaussianConvPDF ν S y) -
        multivariateGaussianConvPDF ν S y * Real.log (multivariateGaussianPDFReal m₀ S₀ y) := by
    have hp := multivariateGaussianPDFReal_pos hS₀.det_pos m₀ y
    dsimp only [g]
    rw [Real.log_div (multivariateGaussianConvPDF_pos ν hS y).ne' hp.ne']; field_simp [hp.ne']
  have hglog_int : Integrable (fun y ↦ g y * Real.log (g y)) Q₀ := by
    rw [← int_gauss_iff m₀ hS₀]; simp_rw [hglog_eq]; exact hp_logp.sub hp_logφ
  refine ⟨hg_int, hglog_int, hg_one, hwd, ?_⟩
  rw [Measure.entropy_def, hg_one, Real.log_one, mul_zero, sub_zero, ← integral_gauss m₀ hS₀]
  simp_rw [hglog_eq]; rw [integral_sub hp_logp hp_logφ,
    integral_conv hS (fun y ↦ Real.log (multivariateGaussianPDFReal m₀ S₀ y))]
  simp_rw [log_gauss hS₀ m₀]; rw [integral_const_mul, integral_add (integrable_const _) hqP,
    integral_const, shannonDiffEntropy_def]; simp only [probReal_univ, one_smul]; ring

private lemma klDiv_conv_eq_ofReal {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef) (m₀ : EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    klDiv (ν ∗ multivariateGaussian 0 S) (multivariateGaussian m₀ S₀) =
      ENNReal.ofReal (-shannonDiffEntropy (multivariateGaussianConvPDF ν S) +
        2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S₀.det +
          ∫ y, ⟪y - m₀, S₀⁻¹.toEuclideanLin (y - m₀)⟫ ∂(ν ∗ multivariateGaussian 0 S))) ∧
      0 ≤ -shannonDiffEntropy (multivariateGaussianConvPDF ν S) +
        2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S₀.det +
          ∫ y, ⟪y - m₀, S₀⁻¹.toEuclideanLin (y - m₀)⟫ ∂(ν ∗ multivariateGaussian 0 S)) := by
  obtain ⟨hg_int, hglog_int, hg_one, hwd, hent_val⟩ := entropy_div_gauss hν hS m₀ hS₀
  have hg_nn : 0 ≤ᵐ[multivariateGaussian m₀ S₀] fun y ↦
      multivariateGaussianConvPDF ν S y / multivariateGaussianPDFReal m₀ S₀ y :=
    ae_of_all _ fun y ↦ div_nonneg (multivariateGaussianConvPDF_nonneg ν S y)
      (multivariateGaussianPDFReal_nonneg m₀ S₀ y)
  have hkl := Measure.klDiv_withDensity_eq_ofReal_entropy hg_nn hg_int hglog_int hg_one
  have hent_nn := Measure.entropy_nonneg hg_nn hg_int hglog_int
  rw [← hwd, hent_val] at hkl; rw [hent_val] at hent_nn; exact ⟨hkl, hent_nn⟩

/-- Finiteness of `klDiv (ν ∗ multivariateGaussian 0 S) (multivariateGaussian m₀ S₀)` when
`MemLp id 2 ν`, `S.PosDef`, and `S₀.PosDef`. -/
theorem klDiv_conv_multivariateGaussian_ne_top_of_posDef {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    klDiv (ν ∗ multivariateGaussian 0 S) (multivariateGaussian m₀ S₀) ≠ ⊤ := by
  rw [(klDiv_conv_eq_ofReal hν hS m₀ hS₀).1]; exact ENNReal.ofReal_ne_top

/-- Exact representation of `(klDiv P (multivariateGaussian m₀ S₀)).toReal` in terms of
`shannonDiffEntropy (multivariateGaussianConvPDF ν S)` and the quadratic moment under `P`. -/
theorem toReal_klDiv_conv_multivariateGaussian_eq {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (klDiv (ν ∗ multivariateGaussian 0 S) (multivariateGaussian m₀ S₀)).toReal =
      -shannonDiffEntropy (multivariateGaussianConvPDF ν S) +
        2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S₀.det +
          ∫ y, ⟪y - m₀, S₀⁻¹.toEuclideanLin (y - m₀)⟫ ∂(ν ∗ multivariateGaussian 0 S)) := by
  obtain ⟨hkl, hnn⟩ := klDiv_conv_eq_ofReal hν hS m₀ hS₀; rw [hkl, ENNReal.toReal_ofReal hnn]

/-- Non-Gaussianness / moment-matched Gaussian KL identity:
`D(P ‖ N(m_P, covMatrix P)) = 2⁻¹ * log ((2πe)^d * det(covMatrix P)) - h(p)` where
`p = multivariateGaussianConvPDF ν S`. -/
theorem toReal_klDiv_conv_multivariateGaussian_covMatrix_eq_sub_shannonDiffEntropy
    {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let P := ν ∗ multivariateGaussian 0 S
    (klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))).toReal =
      2⁻¹ * Real.log ((2 * π * Real.exp 1) ^ Fintype.card ι * (TauCeti.covMatrix P).det) -
        shannonDiffEntropy (multivariateGaussianConvPDF ν S) := by
  intro P; have _ := isProbabilityMeasure_conv_multivariateGaussian ν S
  have hP2 := memLp_id_two_conv_multivariateGaussian hν S
  have hcov := posDef_covMatrix_conv_multivariateGaussian hν hS
  have htr : ∫ y, ⟪y - ∫ z, z ∂P, (TauCeti.covMatrix P)⁻¹.toEuclideanLin (y - ∫ z, z ∂P)⟫ ∂P =
      Fintype.card ι := by
    rw [integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _),
      TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix P hP2,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hcov.det_pos.ne'), Matrix.trace_one]
  have h2pie : 0 < 2 * π * Real.exp 1 := by positivity
  rw [toReal_klDiv_conv_multivariateGaussian_eq hν hS (∫ y, y ∂P) hcov, htr,
    Real.log_mul (pow_pos h2pie _).ne' hcov.det_pos.ne', Real.log_pow,
    Real.log_mul (by positivity) (exp_pos 1).ne', Real.log_exp]; ring

/-- Dembo's multivariate differential-entropy Fisher determinant inequality (via Gross's standard
Gaussian logarithmic Sobolev inequality):
`2⁻¹ * log ((2πe)^d * det ((gaussianConvFisherMatrix ν S)⁻¹)) ≤ shannonDiffEntropy p`. -/
theorem shannonDiffEntropy_multivariateGaussianConvPDF_ge_log_det_fisherMatrix
    {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    2⁻¹ * Real.log ((2 * π * Real.exp 1) ^ Fintype.card ι *
        ((gaussianConvFisherMatrix ν S)⁻¹).det) ≤
      shannonDiffEntropy (multivariateGaussianConvPDF ν S) := by
  have _ := isProbabilityMeasure_conv_multivariateGaussian ν S
  have hP2 := memLp_id_two_conv_multivariateGaussian hν S
  set J := gaussianConvFisherMatrix ν S; have hJ := posDef_gaussianConvFisherMatrix hν hS
  have hJinv : J⁻¹.PosDef := hJ.inv
  have hJ_inv_inv : J⁻¹⁻¹ = J :=
    Matrix.nonsing_inv_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ.det_pos.ne')
  let φ₁ := multivariateGaussianPDFReal 0 J⁻¹
  let f : EuclideanSpace ℝ ι → ℝ := fun y ↦
    exp (2⁻¹ * (Real.log (multivariateGaussianConvPDF ν S y) - Real.log (φ₁ y)))
  have hφ₁_sm : ContDiff ℝ ∞ φ₁ := by
    have h0 := contDiff_multivariateGaussianConvPDF (Measure.dirac (0 : EuclideanSpace ℝ ι)) hJinv
    rwa [multivariateGaussianConvPDF_dirac 0 hJinv] at h0
  have hf_sm : ContDiff ℝ ∞ f := Real.contDiff_exp.comp (contDiff_const.mul
    (((contDiff_multivariateGaussianConvPDF ν hS).log
      fun y ↦ (multivariateGaussianConvPDF_pos ν hS y).ne').sub
      (hφ₁_sm.log fun y ↦ (multivariateGaussianPDFReal_pos hJinv.det_pos 0 y).ne')))
  have hf_sq (y : EuclideanSpace ℝ ι) : f y ^ 2 = multivariateGaussianConvPDF ν S y / φ₁ y := by
    have hp := multivariateGaussianConvPDF_pos ν hS y
    have hφ := multivariateGaussianPDFReal_pos hJinv.det_pos 0 y
    dsimp [f]; rw [sq, ← exp_add, ← Real.log_div hp.ne' hφ.ne', ← two_mul, ← mul_assoc,
      mul_inv_cancel₀ two_ne_zero, one_mul, exp_log (div_pos hp hφ)]
  let sp : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦
    ∑ i : ι, fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y (EuclideanSpace.single i 1) •
      EuclideanSpace.single i 1
  have hsp_inner (y v : EuclideanSpace ℝ ι) :
      ⟪sp y, v⟫ = fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y v := by
    have hv : v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    dsimp [sp]; rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [inner_smul_left, EuclideanSpace.inner_single_left, smul_eq_mul, mul_comm]
  have hf_fderiv (y : EuclideanSpace ℝ ι) :
      fderiv ℝ f y = (2⁻¹ * f y) • innerSL ℝ (sp y + J.toEuclideanLin y) := by
    have hd_p : HasFDerivAt (fun z ↦ Real.log (multivariateGaussianConvPDF ν S z))
        (fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y) y :=
      (((contDiff_multivariateGaussianConvPDF ν hS).log fun z ↦
        (multivariateGaussianConvPDF_pos ν hS z).ne').differentiable (by simp) y).hasFDerivAt
    have hq : HasFDerivAt (fun z ↦ ⟪z, J.toEuclideanLin z⟫)
        ((2 : ℝ) • innerSL ℝ (J.toEuclideanLin y)) y := by
      refine ((hasFDerivAt_id y).inner ℝ
        (Matrix.toEuclideanCLM (𝕜 := ℝ) J).hasFDerivAt).congr_fderiv ?_
      ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      change ⟪y, J.toEuclideanLin v⟫ + ⟪v, J.toEuclideanLin y⟫ = _
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hJ.isHermitian.eq, real_inner_comm v]; ring
    have hd_φ : HasFDerivAt (fun z ↦ Real.log (φ₁ z)) (-innerSL ℝ (J.toEuclideanLin y)) y := by
      rw [show (fun z ↦ Real.log (φ₁ z)) = fun z ↦ -2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π)
          + Real.log J⁻¹.det + ⟪z, J.toEuclideanLin z⟫) from
        funext fun z ↦ by simpa [φ₁, sub_zero, hJ_inv_inv] using log_gauss hJinv 0 z]
      convert (((hasFDerivAt_const _ y).add hq).const_mul (-2⁻¹)) using 1; ext v; simp
    have hd_f : HasFDerivAt f
        (exp (2⁻¹ * (Real.log (multivariateGaussianConvPDF ν S y) - Real.log (φ₁ y))) •
          (2⁻¹ : ℝ) • (fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y -
            -innerSL ℝ (J.toEuclideanLin y))) y :=
      (Real.hasDerivAt_exp _).comp_hasFDerivAt y ((hd_p.sub hd_φ).const_mul 2⁻¹)
    rw [hd_f.fderiv]; ext v; simp only [smul_apply, sub_apply, neg_apply, innerSL_apply_apply,
      smul_eq_mul, ← hsp_inner y v, inner_add_left]; dsimp [f]; ring
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt J⁻¹)
  have hQ₁ : multivariateGaussian 0 J⁻¹ = (stdGaussian (EuclideanSpace ℝ ι)).map T :=
    multivariateGaussian_zero_eq_map_stdGaussian_sqrt J⁻¹
  have hT_sq (u : EuclideanSpace ℝ ι) : ‖T u‖ ^ 2 = ⟪u, J⁻¹.toEuclideanLin u⟫ := by
    have hR : (CFC.sqrt J⁻¹).IsHermitian :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg J⁻¹)).isHermitian
    rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanCLM_apply, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hR.eq, ← Matrix.toEuclideanCLM_apply,
      ← Matrix.toEuclideanCLM_apply, ← mul_apply_eq_comp, ← map_mul,
      CFC.sqrt_mul_sqrt_self J⁻¹ hJinv.posSemidef.nonneg]; rfl
  have hT_comp (y : EuclideanSpace ℝ ι) : ‖(fderiv ℝ f y).comp T‖ ^ 2 =
      4⁻¹ * (multivariateGaussianConvPDF ν S y / φ₁ y) *
        ⟪sp y + J.toEuclideanLin y, J⁻¹.toEuclideanLin (sp y + J.toEuclideanLin y)⟫ := by
    have hcomp_eq : (fderiv ℝ f y).comp T =
        innerSL ℝ ((2⁻¹ * f y) • T (sp y + J.toEuclideanLin y)) := by
      ext w; rw [ContinuousLinearMap.comp_apply, hf_fderiv y]
      have hR : (CFC.sqrt J⁻¹).IsHermitian :=
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg J⁻¹)).isHermitian
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
        starRingEnd_apply, star_trivial, T, Matrix.toEuclideanCLM_apply]
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hR.eq]
    rw [hcomp_eq, innerSL_apply_norm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hT_sq,
      ← hf_sq y]; ring
  let g := f ∘ T; have hg_sm : ContDiff ℝ ∞ g := hf_sm.comp T.contDiff
  have hq_sp : Integrable (fun y ↦
      ⟪sp y, J⁻¹.toEuclideanLin (sp y)⟫ * multivariateGaussianConvPDF ν S y) volume ∧
      (∫ y, ⟪sp y, J⁻¹.toEuclideanLin (sp y)⟫ * multivariateGaussianConvPDF ν S y) =
        Fintype.card ι := by
    let entry (i j : ι) (y : EuclideanSpace ℝ ι) :=
      J⁻¹ i j *
        (fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y (EuclideanSpace.single i 1) *
        fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y (EuclideanSpace.single j 1) *
        multivariateGaussianConvPDF ν S y)
    have hexp (y) : ⟪sp y, J⁻¹.toEuclideanLin (sp y)⟫ * multivariateGaussianConvPDF ν S y =
        ∑ i : ι, ∑ j : ι, entry i j y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [entry, sp, Finset.sum_apply, Pi.single_apply]; ring
    rw [funext hexp]
    have hint_ij (i j : ι) :=
      (integrable_fderiv_log_mul_multivariateGaussianConvPDF ν hS i j).const_mul (J⁻¹ i j)
    refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    have hsum : (∑ i : ι, ∫ y, ∑ j : ι, entry i j y) = (J⁻¹ * J).trace := by
      simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, ← gaussianConvFisherMatrix_apply,
          (isSymm_gaussianConvFisherMatrix ν S).apply j i]
    rw [hsum, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ.det_pos.ne'), Matrix.trace_one]
  have hq_cross : Integrable (fun y ↦ (2 * ⟪sp y, y⟫) * multivariateGaussianConvPDF ν S y) volume ∧
      (∫ y, (2 * ⟪sp y, y⟫) * multivariateGaussianConvPDF ν S y) = -2 * (Fintype.card ι : ℝ) := by
    have hexp (y : EuclideanSpace ℝ ι) :
        (2 * ⟪sp y, y⟫) * multivariateGaussianConvPDF ν S y = ∑ i : ι,
        2 * (⟪EuclideanSpace.single i 1, y - 0⟫ *
          fderiv ℝ (multivariateGaussianConvPDF ν S) y (EuclideanSpace.single i 1)) := by
      have hp := multivariateGaussianConvPDF_pos ν hS y
      have hlin : fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y y = ∑ i : ι, y i *
          fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y (EuclideanSpace.single i 1) := by
        have hy : y = ∑ i : ι, y i • EuclideanSpace.single i (1 : ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        simpa [map_sum, map_smul, smul_eq_mul] using
          congrArg (fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y) hy
      rw [hsp_inner y y, hlin, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_log_multivariateGaussianConvPDF_apply ν hS y, EuclideanSpace.inner_single_left,
        sub_zero, starRingEnd_apply, star_trivial]; field_simp [hp.ne']
    rw [funext hexp]
    have hibp := fun i : ι ↦ integral_inner_sub_mul_fderiv_multivariateGaussianConvPDF hν hS
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) 0
    refine ⟨integrable_finsetSum _ fun i _ ↦ (hibp i).1.const_mul 2, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ (hibp i).1.const_mul 2]
    have hsum : (∑ i : ι, ∫ y, 2 * (⟪EuclideanSpace.single i 1, y - 0⟫ *
        fderiv ℝ (multivariateGaussianConvPDF ν S) y (EuclideanSpace.single i 1))) =
        ∑ _i : ι, (-2 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_const_mul, (hibp i).2, EuclideanSpace.inner_single_left]; simp
    rw [hsum, Finset.sum_const, Finset.card_univ]; simp; ring
  have hq_Jy : Integrable (fun y ↦
      ⟪y, J.toEuclideanLin y⟫ * multivariateGaussianConvPDF ν S y) volume ∧
      (∫ y, ⟪y, J.toEuclideanLin y⟫ * multivariateGaussianConvPDF ν S y) =
        ∫ y, ⟪y, J.toEuclideanLin y⟫ ∂(ν ∗ multivariateGaussian 0 S) := by
    simp_rw [mul_comm _ (multivariateGaussianConvPDF ν S _)]
    exact ⟨(int_conv_iff hS).mpr
        (by simpa [sub_zero] using integrable_inner_toEuclideanLin_sub_of_memLp_two hP2 J 0),
      integral_conv hS _⟩
  let ψ : EuclideanSpace ℝ ι → ℝ := fun y ↦ ‖(fderiv ℝ f y).comp T‖ ^ 2
  have hψ_quad (y : EuclideanSpace ℝ ι) : φ₁ y * ψ y =
      4⁻¹ * ((⟪sp y, J⁻¹.toEuclideanLin (sp y)⟫ * multivariateGaussianConvPDF ν S y +
        (2 * ⟪sp y, y⟫) * multivariateGaussianConvPDF ν S y) +
        ⟪y, J.toEuclideanLin y⟫ * multivariateGaussianConvPDF ν S y) := by
    have hφ_pos : 0 < φ₁ y := multivariateGaussianPDFReal_pos hJinv.det_pos 0 y
    have hsym : ⟪J.toEuclideanLin y, J⁻¹.toEuclideanLin (sp y)⟫ = ⟪sp y, y⟫ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hJ.isHermitian.eq, lin_mul_inv hJ, real_inner_comm]
    dsimp [ψ]; rw [hT_comp, map_add, lin_inv_mul hJ, inner_add_left, inner_add_right,
      inner_add_right, hsym, real_inner_comm (J.toEuclideanLin y) y]; field_simp [hφ_pos.ne']; ring
  have hψ_Q₁ : Integrable ψ (multivariateGaussian 0 J⁻¹) ∧ ∫ y, ψ y ∂multivariateGaussian 0 J⁻¹ =
      4⁻¹ * (-(Fintype.card ι : ℝ) +
        ∫ y, ⟪y, J.toEuclideanLin y⟫ ∂(ν ∗ multivariateGaussian 0 S)) := by
    rw [← int_gauss_iff 0 hJinv, ← integral_gauss 0 hJinv, funext hψ_quad]
    refine ⟨((hq_sp.1.add hq_cross.1).add hq_Jy.1).const_mul 4⁻¹, ?_⟩
    have h12 : Integrable (fun y ↦
        ⟪sp y, J⁻¹.toEuclideanLin (sp y)⟫ * multivariateGaussianConvPDF ν S y +
        (2 * ⟪sp y, y⟫) * multivariateGaussianConvPDF ν S y) volume := hq_sp.1.add hq_cross.1
    rw [integral_const_mul, integral_add h12 hq_Jy.1, integral_add hq_sp.1 hq_cross.1,
      hq_sp.2, hq_cross.2, hq_Jy.2]; ring
  have hg_der (z : EuclideanSpace ℝ ι) : ‖fderiv ℝ g z‖ ^ 2 = ψ (T z) := by
    dsimp only [ψ]; rw [(fderiv_comp z (hf_sm.differentiable (by simp) (T z))
      T.differentiableAt).trans (by rw [T.fderiv])]
  have hg_grad : MemLp (fun z ↦ ‖fderiv ℝ g z‖) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [memLp_two_iff_integrable_sq_norm
      (hg_sm.continuous_fderiv (by simp)).norm.aestronglyMeasurable]
    exact ((hQ₁ ▸ hψ_Q₁.1).comp_measurable T.measurable).congr
      (ae_of_all _ fun z ↦ by simp [Function.comp, hg_der z])
  have hg_dir : ∫ z, ‖fderiv ℝ g z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      4⁻¹ * (-(Fintype.card ι : ℝ) +
        ∫ y, ⟪y, J.toEuclideanLin y⟫ ∂(ν ∗ multivariateGaussian 0 S)) := by
    have hψ_cont : Continuous fun y ↦ ‖(fderiv ℝ f y).comp T‖ ^ 2 :=
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) ℝ).flip
        T).continuous.comp (hf_sm.continuous_fderiv (by simp))).norm.pow 2
    simp_rw [hg_der]
    rw [← integral_map T.measurable.aemeasurable hψ_cont.aestronglyMeasurable, ← hQ₁, hψ_Q₁.2]
  obtain ⟨hg₁_Q₁, hg₁log_Q₁, _, _, hent_Q₁⟩ := entropy_div_gauss hν hS 0 hJinv
  have hg2 : (fun z ↦ g z ^ 2) = (fun y ↦ multivariateGaussianConvPDF ν S y / φ₁ y) ∘ T :=
    funext fun z ↦ hf_sq (T z)
  have hg2log : Integrable (fun z ↦ g z ^ 2 * Real.log (g z ^ 2))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [show (fun z ↦ g z ^ 2 * Real.log (g z ^ 2)) = (fun y ↦
        (multivariateGaussianConvPDF ν S y / φ₁ y) *
          Real.log (multivariateGaussianConvPDF ν S y / φ₁ y)) ∘ T from
      funext fun z ↦ by dsimp [g, Function.comp]; rw [hf_sq (T z)]]
    exact (hQ₁ ▸ hg₁log_Q₁).comp_measurable T.measurable
  have hlsi := (Measure.LogSobolevInequality_def _ _).mp
    (logSobolevInequality_stdGaussian (EuclideanSpace ℝ ι)) g hg_sm hg_grad
    (hg2 ▸ (hQ₁ ▸ hg₁_Q₁).comp_measurable T.measurable) hg2log
  rw [hg2, ← Measure.entropy_map_of_aestronglyMeasurable T.measurable.aemeasurable
    (hQ₁ ▸ hg₁_Q₁.aestronglyMeasurable) (hQ₁ ▸ hg₁log_Q₁.aestronglyMeasurable), ← hQ₁,
    hg_dir, mul_one] at hlsi
  have h2pie : 0 < 2 * π * Real.exp 1 := by positivity
  simp only [sub_zero, hJ_inv_inv] at hent_Q₁; rw [hent_Q₁] at hlsi
  rw [Real.log_mul (pow_pos h2pie _).ne' hJinv.det_pos.ne', Real.log_pow,
    Real.log_mul (by positivity) (exp_pos 1).ne', Real.log_exp]
  linarith

/-- Dembo's multivariate relative-entropy Fisher determinant inequality against an arbitrary
reference Gaussian `multivariateGaussian m₀ S₀`. -/
theorem toReal_klDiv_conv_multivariateGaussian_le_of_posDef {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (klDiv (ν ∗ multivariateGaussian 0 S) (multivariateGaussian m₀ S₀)).toReal ≤
      2⁻¹ * (Real.log (S₀.det * (gaussianConvFisherMatrix ν S).det) - Fintype.card ι +
        ∫ y, ⟪y - m₀, S₀⁻¹.toEuclideanLin (y - m₀)⟫ ∂(ν ∗ multivariateGaussian 0 S)) := by
  have hJ := posDef_gaussianConvFisherMatrix hν hS
  have hent := shannonDiffEntropy_multivariateGaussianConvPDF_ge_log_det_fisherMatrix hν hS
  have h2pie : 0 < 2 * π * Real.exp 1 := by positivity
  rw [Real.log_mul (pow_pos h2pie _).ne' hJ.inv.det_pos.ne', Real.log_pow,
    Real.log_mul (by positivity) (exp_pos 1).ne', Real.log_exp, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', Real.log_inv] at hent
  rw [toReal_klDiv_conv_multivariateGaussian_eq hν hS m₀ hS₀,
    Real.log_mul hS₀.det_pos.ne' hJ.det_pos.ne']
  linarith

/-- Dembo's moment-matched relative-entropy Fisher determinant bound:
`(klDiv P (multivariateGaussian m_P (covMatrix P))).toReal ≤
  2⁻¹ * log (det (sqrt(covMatrix P) * J * sqrt(covMatrix P)))`. -/
theorem toReal_klDiv_conv_multivariateGaussian_le_log_det_fisherMatrix
    {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let P := ν ∗ multivariateGaussian 0 S
    (klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))).toReal ≤
      2⁻¹ * Real.log
        (CFC.sqrt (TauCeti.covMatrix P) * gaussianConvFisherMatrix ν S *
          CFC.sqrt (TauCeti.covMatrix P)).det := by
  intro P; dsimp only [P]
  have _ := isProbabilityMeasure_conv_multivariateGaussian ν S
  have hP2 := memLp_id_two_conv_multivariateGaussian hν S
  have hcov := posDef_covMatrix_conv_multivariateGaussian hν hS
  have hle := toReal_klDiv_conv_multivariateGaussian_le_of_posDef hν hS
    (∫ y, y ∂(ν ∗ multivariateGaussian 0 S)) hcov
  have htr : ∫ y, ⟪y - ∫ z, z ∂(ν ∗ multivariateGaussian 0 S),
      (TauCeti.covMatrix (ν ∗ multivariateGaussian 0 S))⁻¹.toEuclideanLin
        (y - ∫ z, z ∂(ν ∗ multivariateGaussian 0 S))⟫ ∂(ν ∗ multivariateGaussian 0 S) =
      Fintype.card ι := by
    rw [integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _),
      TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix _ hP2,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hcov.det_pos.ne'), Matrix.trace_one]
  rw [htr] at hle
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    CFC.sqrt_mul_sqrt_self _ hcov.posSemidef.nonneg]; linarith

/-- Product-determinant form of `toReal_klDiv_conv_multivariateGaussian_le_log_det_fisherMatrix`. -/
theorem toReal_klDiv_conv_multivariateGaussian_le_log_det_covMatrix_mul_fisherMatrix
    {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let P := ν ∗ multivariateGaussian 0 S
    (klDiv P (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))).toReal ≤
      2⁻¹ * Real.log ((TauCeti.covMatrix P).det * (gaussianConvFisherMatrix ν S).det) := by
  intro P; dsimp only [P]
  have hcov := posDef_covMatrix_conv_multivariateGaussian hν hS
  have hle := toReal_klDiv_conv_multivariateGaussian_le_log_det_fisherMatrix hν hS
  dsimp only at hle
  rwa [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    CFC.sqrt_mul_sqrt_self _ hcov.posSemidef.nonneg] at hle

end DemboInequality

section DemboWitnesses

/-- Two-dimensional Gaussian baseline equality in Dembo's differential-entropy bound:
`shannonDiffEntropy (multivariateGaussianConvPDF (Measure.dirac 0) 1) = log (2 * π * exp 1)`. -/
theorem shannonDiffEntropy_multivariateGaussianConvPDF_dirac_zero_one_fin2 :
    shannonDiffEntropy
      (multivariateGaussianConvPDF (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)))
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Real.log (2 * π * Real.exp 1) := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  have hν₀ : MemLp id 2 ν₀ := memLp_dirac (by simp)
  have hconv : ν₀ ∗ multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [conv_multivariateGaussian_eq_withDensity ν₀ Matrix.PosDef.one,
      multivariateGaussianConvPDF_dirac 0 Matrix.PosDef.one,
      multivariateGaussian_eq_withDensity Matrix.PosDef.one 0, multivariateGaussianPDF_def]
  have hid := toReal_klDiv_conv_multivariateGaussian_covMatrix_eq_sub_shannonDiffEntropy
    hν₀ Matrix.PosDef.one
  dsimp only at hid
  rw [hconv, integral_id_multivariateGaussian,
    covMatrix_multivariateGaussian 0 Matrix.PosDef.one.posSemidef,
    klDiv_self, ENNReal.toReal_zero] at hid
  simp only [Matrix.det_one, mul_one, Fintype.card_fin, Real.log_pow, Nat.cast_ofNat] at hid
  linarith

/-- Strict entropy gain of the two-dimensional bimodal Gaussian mixture over the standard Gaussian
baseline:
`log (2 * π * exp 1) < shannonDiffEntropy (multivariateGaussianConvPDF bimodalDiracFin2 1)`. -/
theorem shannonDiffEntropy_multivariateGaussianConvPDF_bimodalDiracFin2_gt :
    Real.log (2 * π * Real.exp 1) <
      shannonDiffEntropy
        (multivariateGaussianConvPDF bimodalDiracFin2 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hν₁ : MemLp id 2 bimodalDiracFin2 := by
    rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, bimodalDiracFin2_def]
    have hd (u : EuclideanSpace ℝ (Fin 2)) :
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) (Measure.dirac u) :=
      integrable_dirac eNorm_lt_top
    exact (hd (-e₀)).smul_measure_nnreal.add_measure (hd e₀).smul_measure_nnreal
  set J := gaussianConvFisherMatrix bimodalDiracFin2 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hJ : J.PosDef := posDef_gaussianConvFisherMatrix hν₁ Matrix.PosDef.one
  have hlt_log :=
    Matrix.log_det_lt_trace_sub_card hJ gaussianConvFisherMatrix_bimodalDiracFin2_ne_one
  have hdiag (i : Fin 2) : J i i ≤ 1 := by
    have hsub := (Matrix.le_iff.mp gaussianConvFisherMatrix_bimodalDiracFin2_le_one).diag_nonneg
      (i := i)
    simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hsub; linarith
  have htr_le : J.trace ≤ 2 := by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
    linarith [hdiag 0, hdiag 1]
  have hlog_inv_pos : 0 < Real.log J⁻¹.det := by
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hlt_log
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]; linarith
  have hdembo :=
    shannonDiffEntropy_multivariateGaussianConvPDF_ge_log_det_fisherMatrix hν₁ Matrix.PosDef.one
  have h2pie : 0 < 2 * π * Real.exp 1 := by positivity
  rw [Real.log_mul (pow_pos h2pie _).ne' hJ.inv.det_pos.ne', Fintype.card_fin, Real.log_pow,
    Nat.cast_ofNat] at hdembo; linarith

end DemboWitnesses

end InformationTheory
