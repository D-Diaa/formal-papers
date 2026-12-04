/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Euclidean
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Fisher Information Matrix and Convolution Precision Bounds for Gaussian-Convolved Measures

Smooth Lebesgue probability density `multivariateGaussianConvPDF`, mutual absolute continuity with
Lebesgue measure (`conv_multivariateGaussian_absolutelyContinuous_volume`), multivariate location
Fisher information matrix `densityFisherMatrix` / `gaussianConvFisherMatrix`, Gaussian baseline
`S⁻¹`, and Loewner upper bound `gaussianConvFisherMatrix ν S ≤ S⁻¹` for
`ν ∗ multivariateGaussian 0 S`.

## References
- A. J. Stam, *Information and Control* **2** (1959), 101–112.
- A. Dembo, T. M. Cover, and J. A. Thomas, *IEEE Trans. Inform. Theory* **37** (1991), 1501–1518.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ContDiff MatrixOrder RealInnerProductSpace Topology

namespace InformationTheory

private lemma one_add_mul_exp_neg_le_one (r : ℝ) : (1 + r) * exp (-r) ≤ 1 := by
  have hexp : 1 + r ≤ exp r := by linarith [add_one_le_exp r]
  exact (mul_le_mul_of_nonneg_right hexp (exp_nonneg _)).trans_eq
    (by rw [← exp_add, add_neg_cancel, exp_zero])

section GaussianConvPDF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-valued Lebesgue density of `ν ∗ multivariateGaussian 0 S` when `S.PosDef`, else `0`. -/
def multivariateGaussianConvPDF (ν : Measure (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ := by
  classical exact if S.PosDef then ∫ u, multivariateGaussianPDFReal u S y ∂ν else 0

/-- Definitional unfolding of `multivariateGaussianConvPDF` under any `Decidable S.PosDef`
instance. -/
lemma multivariateGaussianConvPDF_def (ν : Measure (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    [Decidable S.PosDef] (y : EuclideanSpace ℝ ι) : multivariateGaussianConvPDF ν S y =
      if S.PosDef then ∫ u, multivariateGaussianPDFReal u S y ∂ν else 0 := by
  dsimp [multivariateGaussianConvPDF]; congr!

@[simp, grind =]
lemma multivariateGaussianConvPDF_of_posDef (ν : Measure (EuclideanSpace ℝ ι)) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (y : EuclideanSpace ℝ ι) :
    multivariateGaussianConvPDF ν S y = ∫ u, multivariateGaussianPDFReal u S y ∂ν := by
  classical simp [multivariateGaussianConvPDF, hS]

@[simp, grind =]
lemma multivariateGaussianConvPDF_of_not_posDef (ν : Measure (EuclideanSpace ℝ ι))
    {S : Matrix ι ι ℝ} (hS : ¬ S.PosDef) (y : EuclideanSpace ℝ ι) :
    multivariateGaussianConvPDF ν S y = 0 := by
  classical simp [multivariateGaussianConvPDF, hS]

/-- `multivariateGaussianConvPDF` is nonnegative at every point and every covariance matrix. -/
theorem multivariateGaussianConvPDF_nonneg (ν : Measure (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : 0 ≤ multivariateGaussianConvPDF ν S y := by
  by_cases hS : S.PosDef
  · rw [multivariateGaussianConvPDF_of_posDef ν hS]
    exact integral_nonneg fun u ↦ multivariateGaussianPDFReal_nonneg u S y
  · rw [multivariateGaussianConvPDF_of_not_posDef ν hS]

private lemma inner_inv_toEuclideanLin_eq_sqrt {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (a b : EuclideanSpace ℝ ι) : ⟪S⁻¹.toEuclideanLin a, b⟫ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ a,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ b⟫ := by
  have hR : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hSinv : S⁻¹ = (CFC.sqrt S)⁻¹ * 1 * ((CFC.sqrt S)⁻¹).conjTranspose := by
    rw [mul_one, hR.isHermitian.inv.eq, ← Matrix.mul_inv_rev,
      CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  rw [real_inner_comm, ← Matrix.toEuclideanCLM_apply, hSinv,
    Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose]
  simp [hR.isHermitian.inv.isSymm.eq, real_inner_comm]

private lemma multivariateGaussianPDFReal_eq_mul_exp_norm {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (u y : EuclideanSpace ℝ ι) : multivariateGaussianPDFReal u S y =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        exp (-(2⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (y - u)‖ ^ 2)) := by
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (y - u)‖ ^ 2 =
      ⟪y - u, S⁻¹.toEuclideanLin (y - u)⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_inv_toEuclideanLin_eq_sqrt hS, real_inner_comm]
  rw [multivariateGaussianPDFReal_def, hnorm]; ring_nf

private lemma contDiff_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (u : EuclideanSpace ℝ ι) : ContDiff ℝ ∞ (multivariateGaussianPDFReal u S) := by
  rw [funext (multivariateGaussianPDFReal_eq_mul_exp_norm hS u)]
  exact contDiff_const.mul ((Real.contDiff_exp.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).neg)).comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹).contDiff.comp (contDiff_id.sub
      contDiff_const)))

private lemma continuous_multivariateGaussianPDFReal_uncurry (S : Matrix ι ι ℝ) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.1 S p.2) := by
  rw [show (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ multivariateGaussianPDFReal p.1 S p.2)
      = fun p ↦ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        exp (-⟪p.2 - p.1, S⁻¹.toEuclideanLin (p.2 - p.1)⟫ / 2) from
    funext fun p ↦ congrFun (multivariateGaussianPDFReal_def p.1 S) p.2]
  have _ : Continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹) := ContinuousLinearMap.continuous _
  fun_prop

private lemma multivariateGaussianPDFReal_le_peak {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (u y : EuclideanSpace ℝ ι) : multivariateGaussianPDFReal u S y ≤
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  have hdet : 0 < S.det := hS.det_pos; rw [multivariateGaussianPDFReal_eq_mul_exp_norm hS]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private lemma integrable_multivariateGaussianPDFReal_left (ν : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ ι) :
    Integrable (fun u ↦ multivariateGaussianPDFReal u S y) ν :=
  (integrable_const _).mono' (((continuous_multivariateGaussianPDFReal_uncurry S).comp
    (continuous_id.prodMk continuous_const)).aestronglyMeasurable) (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg u S y)]
      exact multivariateGaussianPDFReal_le_peak hS u y)

/-- Uniform peak bound on `multivariateGaussianConvPDF ν S` for a probability measure `ν` and
`S.PosDef`. -/
theorem multivariateGaussianConvPDF_le (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ ι) :
    multivariateGaussianConvPDF ν S y ≤
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [multivariateGaussianConvPDF_of_posDef ν hS]
  simpa using integral_mono (integrable_multivariateGaussianPDFReal_left ν hS y)
    (integrable_const _) fun u ↦ multivariateGaussianPDFReal_le_peak hS u y

/-- Strict positivity of `multivariateGaussianConvPDF ν S` everywhere for probability `ν` and
`S.PosDef`. -/
theorem multivariateGaussianConvPDF_pos (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ ι) :
    0 < multivariateGaussianConvPDF ν S y := by
  rw [multivariateGaussianConvPDF_of_posDef ν hS, integral_pos_iff_support_of_nonneg
    (fun u ↦ multivariateGaussianPDFReal_nonneg u S y)
    (integrable_multivariateGaussianPDFReal_left ν hS y)]
  simp [show Function.support (fun u ↦ multivariateGaussianPDFReal u S y) = Set.univ from
    Set.eq_univ_iff_forall.mpr fun u ↦ (multivariateGaussianPDFReal_pos hS.det_pos u y).ne']

/-- At `Measure.dirac m`, `multivariateGaussianConvPDF` coincides with
`multivariateGaussianPDFReal m S`. -/
theorem multivariateGaussianConvPDF_dirac (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    multivariateGaussianConvPDF (Measure.dirac m) S = multivariateGaussianPDFReal m S :=
  funext fun y ↦ by rw [multivariateGaussianConvPDF_of_posDef _ hS, integral_dirac]

private lemma exists_norm_iteratedFDeriv_multivariateGaussianPDFReal_le
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u y : EuclideanSpace ℝ ι,
      ‖iteratedFDeriv ℝ k (multivariateGaussianPDFReal u S) y‖ ≤ B := by
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_exp_neg_mul_norm_sq_le (E := EuclideanSpace ℝ ι) k
  have hdet : 0 < S.det := hS.det_pos
  set cS : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hcS : 0 ≤ cS := by positivity
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  let G : EuclideanSpace ℝ ι → ℝ := fun ξ ↦ exp (-(2⁻¹ * ‖ξ‖ ^ 2))
  have hG_sm : ContDiff ℝ ∞ G :=
    Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).neg)
  have hG_bdd (ξ : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ k G ξ‖ ≤ |C| * √(2⁻¹) ^ k := by
    have hb := hC (2⁻¹) (by positivity) ξ
    have hC_nn : 0 ≤ C := nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (exp_pos _)) (by positivity)
    rw [abs_of_nonneg hC_nn]; exact hb.trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        zero_le_two)))
  refine ⟨cS * (|C| * √(2⁻¹) ^ k * ‖L‖ ^ k), by positivity, fun u y ↦ ?_⟩
  have hsub : ContDiffAt ℝ k (fun z ↦ (G ∘ L) (z - u)) y :=
    (((hG_sm.comp L.contDiff).comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le (by simp)
  have hfun : multivariateGaussianPDFReal u S = cS • fun z ↦ (G ∘ L) (z - u) := funext fun z ↦ by
    simpa [cS, G, L, smul_eq_mul] using multivariateGaussianPDFReal_eq_mul_exp_norm hS u z
  rw [hfun, iteratedFDeriv_const_smul_apply hsub, iteratedFDeriv_comp_sub,
    L.iteratedFDeriv_comp_right hG_sm (y - u) (by simp), norm_smul, Real.norm_of_nonneg hcS]
  refine mul_le_mul_of_nonneg_left
    ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_) hcS
  rw [Finset.prod_const, Finset.card_fin]
  exact mul_le_mul_of_nonneg_right (hG_bdd _) (by positivity)

/-- Smoothness (`ContDiff ℝ ∞`) of `multivariateGaussianConvPDF ν S` for finite `ν` and
`S.PosDef`. -/
theorem contDiff_multivariateGaussianConvPDF (ν : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ContDiff ℝ ∞ (multivariateGaussianConvPDF ν S) := by
  rw [funext (multivariateGaussianConvPDF_of_posDef ν hS), ← contDiffOn_univ]
  choose B _ hB using exists_norm_iteratedFDeriv_multivariateGaussianPDFReal_le hS
  refine (hasFTaylorSeriesUpToOn_integral_of_le_bound (n := ∞) (bound := fun k _ ↦ B k)
    (p := fun y u ↦ ftaylorSeries ℝ (multivariateGaussianPDFReal u S) y) isOpen_univ ?_
    (ae_of_all _ fun u y _ k _ ↦ hB k u y) (fun k _ ↦ integrable_const (B k))
    (ae_of_all _ fun u ↦ (contDiff_multivariateGaussianPDFReal hS u).ftaylorSeries
      |>.hasFTaylorSeriesUpToOn _)).contDiffOn
  intro y _ k _
  have hpt : (fun u ↦ ftaylorSeries ℝ (multivariateGaussianPDFReal u S) y k) =
      fun u ↦ iteratedFDeriv ℝ k (multivariateGaussianPDFReal 0 S) (y - u) := funext fun u ↦ by
    change iteratedFDeriv ℝ k (multivariateGaussianPDFReal u S) y = _
    rw [show multivariateGaussianPDFReal u S = fun z ↦ multivariateGaussianPDFReal 0 S (z - u) from
      funext fun z ↦ by simp [multivariateGaussianPDFReal_def], iteratedFDeriv_comp_sub]
  rw [hpt]; exact (((contDiff_multivariateGaussianPDFReal hS 0).continuous_iteratedFDeriv
    (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable

/-- Differentiability of `multivariateGaussianConvPDF ν S` for any finite measure `ν` and
`S.PosDef`. -/
theorem differentiable_multivariateGaussianConvPDF (ν : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Differentiable ℝ (multivariateGaussianConvPDF ν S) :=
  (contDiff_multivariateGaussianConvPDF ν hS).differentiable (by simp)

private lemma hasFDerivAt_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (u y : EuclideanSpace ℝ ι) : HasFDerivAt (multivariateGaussianPDFReal u S)
      (-(multivariateGaussianPDFReal u S y • innerSL ℝ (S⁻¹.toEuclideanLin (y - u)))) y := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z - u) (.id ℝ _) y :=
    ((hasFDerivAt_id y).sub (hasFDerivAt_const u y)).congr_fderiv (sub_zero _)
  have hq : HasFDerivAt (fun z ↦ ⟪z - u, S⁻¹.toEuclideanLin (z - u)⟫)
      ((2 : ℝ) • innerSL ℝ (S⁻¹.toEuclideanLin (y - u))) y := by
    refine (h1.inner ℝ ((A.hasFDerivAt.comp y h1).congr_fderiv A.comp_id)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, A]
    change ⟪y - u, S⁻¹.toEuclideanLin v⟫ + ⟪v, S⁻¹.toEuclideanLin (y - u)⟫ = _
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hS.inv.isHermitian.eq, real_inner_comm v]; ring
  have hq_half : HasFDerivAt (fun z ↦ -⟪z - u, S⁻¹.toEuclideanLin (z - u)⟫ / 2)
      (-innerSL ℝ (S⁻¹.toEuclideanLin (y - u))) y := by
    convert (hq.neg).mul_const (2⁻¹ : ℝ) using 1 <;> [ext z; ext v] <;> simp [div_eq_mul_inv]
  rw [multivariateGaussianPDFReal_def u S]
  refine (((Real.hasDerivAt_exp _).comp_hasFDerivAt y hq_half).const_mul _).congr_fderiv ?_
  ext v; simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

private lemma norm_inner_mul_multivariateGaussianPDFReal_le {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (u y v : EuclideanSpace ℝ ι) :
    |⟪S⁻¹.toEuclideanLin (y - u), v⟫| * multivariateGaussianPDFReal u S y ≤
      (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ v‖) *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) := by
  have hdet : 0 < S.det := hS.det_pos
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹; let z := L (y - u); let w := L v
  have hz : ‖z‖ * exp (-(2⁻¹ * ‖z‖ ^ 2)) ≤ 2 := by
    have hlin : ‖z‖ ≤ 2 * (1 + 2⁻¹ * ‖z‖ ^ 2) := by nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
    nlinarith [one_add_mul_exp_neg_le_one (2⁻¹ * ‖z‖ ^ 2), exp_nonneg (-(2⁻¹ * ‖z‖ ^ 2))]
  rw [inner_inv_toEuclideanLin_eq_sqrt hS, multivariateGaussianPDFReal_eq_mul_exp_norm hS]
  set cS : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hcS : 0 ≤ cS := by positivity
  linarith [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm z w)
      (mul_nonneg hcS (exp_nonneg (-(2⁻¹ * ‖z‖ ^ 2)))),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (norm_nonneg w)) hcS]

/-- Fréchet derivative of `multivariateGaussianConvPDF ν S` at `y` along `v` under the integral
sign. -/
theorem fderiv_multivariateGaussianConvPDF_apply (ν : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ν]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (y v : EuclideanSpace ℝ ι) :
    fderiv ℝ (multivariateGaussianConvPDF ν S) y v =
      -∫ u, ⟪S⁻¹.toEuclideanLin (y - u), v⟫ * multivariateGaussianPDFReal u S y ∂ν := by
  have hdet : 0 < S.det := hS.det_pos
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  let B₁ : ℝ := 2 * ‖L‖ * ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  let F' (z u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    -(multivariateGaussianPDFReal u S z • innerSL ℝ (S⁻¹.toEuclideanLin (z - u)))
  have hcont_F' (z : EuclideanSpace ℝ ι) : Continuous (F' z) := by
    have _ := continuous_multivariateGaussianPDFReal_uncurry S
    have _ : Continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹) := ContinuousLinearMap.continuous _
    fun_prop
  have hnorm_F' (z u : EuclideanSpace ℝ ι) : ‖F' z u‖ ≤ B₁ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have _ : 0 ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by positivity
    rw [show ‖F' z u w‖ = |⟪S⁻¹.toEuclideanLin (z - u), w⟫| * multivariateGaussianPDFReal u S z by
      simp only [F', neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_neg, abs_mul, abs_of_nonneg (multivariateGaussianPDFReal_nonneg u S z), mul_comm]]
    exact (norm_inner_mul_multivariateGaussianPDFReal_le hS u z w).trans
      (by dsimp [B₁]; nlinarith [L.le_opNorm w])
  have hderiv : HasFDerivAt (multivariateGaussianConvPDF ν S) (∫ u, F' y u ∂ν) y := by
    rw [funext (multivariateGaussianConvPDF_of_posDef ν hS)]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (bound := fun _ ↦ B₁)
      Filter.univ_mem (Filter.Eventually.of_forall fun z ↦
        ((continuous_multivariateGaussianPDFReal_uncurry S).comp
          (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (integrable_multivariateGaussianPDFReal_left ν hS y) (hcont_F' y).aestronglyMeasurable
      (ae_of_all _ fun u z _ ↦ hnorm_F' z u) (integrable_const B₁)
      (ae_of_all _ fun u z _ ↦ hasFDerivAt_multivariateGaussianPDFReal hS u z)
  have hint_F' : Integrable (F' y) ν :=
    (integrable_const B₁).mono' (hcont_F' y).aestronglyMeasurable (ae_of_all _ (hnorm_F' y))
  let ev : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  rw [hderiv.fderiv]; change ev (∫ u, F' y u ∂ν) = _
  rw [← ev.integral_comp_comm hint_F', ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by
    simp only [ev, F', ContinuousLinearMap.apply_apply, neg_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, mul_comm])

private lemma map_add_left_multivariateGaussian_zero (u : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (multivariateGaussian 0 S).map (u + ·) = multivariateGaussian u S := by
  ext s hs
  rw [Measure.map_apply (measurable_const_add u) hs, multivariateGaussian_eq_withDensity hS 0,
    multivariateGaussian_eq_withDensity hS u, withDensity_apply _ (measurable_const_add u hs),
    withDensity_apply _ hs, setLIntegral_congr_fun (measurable_const_add u hs) (f := _)
      (g := fun z ↦ multivariateGaussianPDF u S (u + z)) fun z _ ↦ by
      simp [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]]
  exact (measurePreserving_add_left volume u).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft u) _ s

/-- Presentation of `ν ∗ multivariateGaussian 0 S` as `volume.withDensity` of
`multivariateGaussianConvPDF`. -/
theorem conv_multivariateGaussian_eq_withDensity (ν : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ν ∗ multivariateGaussian 0 S =
      volume.withDensity fun y ↦ ENNReal.ofReal (multivariateGaussianConvPDF ν S y) := by
  ext s hs
  have hprod : (ν ∗ multivariateGaussian 0 S) s =
      ∫⁻ u, (multivariateGaussian 0 S) ((u + ·) ⁻¹' s) ∂ν := by
    change ((ν.prod (multivariateGaussian 0 S)).map (fun p ↦ p.1 + p.2)) s = _
    rw [Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]; rfl
  have hshift (u) : (multivariateGaussian 0 S) ((u + ·) ⁻¹' s) =
      ∫⁻ y in s, ENNReal.ofReal (multivariateGaussianPDFReal u S y) := by
    rw [← Measure.map_apply (measurable_const_add u) hs,
      map_add_left_multivariateGaussian_zero u hS, multivariateGaussian_eq_withDensity hS u,
      withDensity_apply _ hs, multivariateGaussianPDF_def]
  rw [hprod]; simp_rw [hshift]
  rw [lintegral_lintegral_swap
      ((continuous_multivariateGaussianPDFReal_uncurry S).measurable.ennreal_ofReal.aemeasurable),
    withDensity_apply _ hs]
  exact setLIntegral_congr_fun hs fun y _ ↦ by
    rw [multivariateGaussianConvPDF_of_posDef ν hS y,
      ofReal_integral_eq_lintegral_ofReal (integrable_multivariateGaussianPDFReal_left ν hS y)
        (ae_of_all _ fun u ↦ multivariateGaussianPDFReal_nonneg u S y)]

/-- `ν ∗ multivariateGaussian 0 S` is a probability measure when `ν` is a probability measure. -/
theorem isProbabilityMeasure_conv_multivariateGaussian (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] (S : Matrix ι ι ℝ) :
    IsProbabilityMeasure (ν ∗ multivariateGaussian 0 S) := by
  change IsProbabilityMeasure ((ν.prod (multivariateGaussian 0 S)).map (fun p ↦ p.1 + p.2))
  exact ⟨by rw [Measure.map_apply measurable_add .univ]; simp⟩

/-- `multivariateGaussianConvPDF ν S` is a Lebesgue probability density for probability `ν` and
`S.PosDef`. -/
theorem isProbabilityDensity_multivariateGaussianConvPDF (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsProbabilityDensity (multivariateGaussianConvPDF ν S) := by
  have _ := isProbabilityMeasure_conv_multivariateGaussian ν S
  have hm : AEMeasurable (multivariateGaussianConvPDF ν S) volume :=
    (contDiff_multivariateGaussianConvPDF ν hS).continuous.measurable.aemeasurable
  have hnn := ae_of_all volume (multivariateGaussianConvPDF_nonneg ν S)
  have hc : Integrable (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) (ν ∗ multivariateGaussian 0 S) :=
    integrable_const 1
  rw [conv_multivariateGaussian_eq_withDensity ν hS, integrable_withDensity_ofReal_iff hm hnn] at hc
  refine ⟨multivariateGaussianConvPDF_nonneg ν S, by simpa using hc, ?_⟩
  have hi := integral_withDensity_ofReal hm hnn (fun _ ↦ (1 : ℝ))
  rw [← conv_multivariateGaussian_eq_withDensity ν hS, integral_const] at hi
  simpa [probReal_univ] using hi.symm

/-- Absolute continuity `ν ∗ multivariateGaussian 0 S ≪ volume` for finite `ν` and `S.PosDef`. -/
theorem conv_multivariateGaussian_absolutelyContinuous_volume
    (ν : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ν ∗ multivariateGaussian 0 S ≪ volume :=
  (conv_multivariateGaussian_eq_withDensity ν hS) ▸ withDensity_absolutelyContinuous _ _

/-- Reverse absolute continuity `volume ≪ ν ∗ multivariateGaussian 0 S` for probability `ν`. -/
theorem volume_absolutelyContinuous_conv_multivariateGaussian
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (volume : Measure (EuclideanSpace ℝ ι)) ≪ ν ∗ multivariateGaussian 0 S :=
  (conv_multivariateGaussian_eq_withDensity ν hS) ▸ absolutelyContinuous_withDensity_ofReal
    (contDiff_multivariateGaussianConvPDF ν hS).continuous.measurable.aemeasurable
    (Filter.Eventually.of_forall (multivariateGaussianConvPDF_pos ν hS))

end GaussianConvPDF

section FisherMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multivariate location Fisher information matrix of a Lebesgue density `p`. -/
def densityFisherMatrix (p : EuclideanSpace ℝ ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ y, fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single i 1) *
    fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single j 1) * p y

/-- Unapplied definitional unfolding of `densityFisherMatrix`. -/
theorem densityFisherMatrix_def (p : EuclideanSpace ℝ ι → ℝ) :
    densityFisherMatrix p = Matrix.of fun i j ↦
      ∫ y, fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single i 1) *
        fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single j 1) * p y := (rfl)

@[simp, grind =]
theorem densityFisherMatrix_apply (p : EuclideanSpace ℝ ι → ℝ) (i j : ι) :
    densityFisherMatrix p i j = ∫ y, fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single i 1) *
      fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single j 1) * p y := (rfl)

/-- Multivariate Fisher information matrix of `multivariateGaussianConvPDF ν S`. -/
def gaussianConvFisherMatrix (ν : Measure (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) :
    Matrix ι ι ℝ := densityFisherMatrix (multivariateGaussianConvPDF ν S)

/-- Unapplied definitional unfolding of `gaussianConvFisherMatrix`. -/
theorem gaussianConvFisherMatrix_def (ν : Measure (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) :
    gaussianConvFisherMatrix ν S = densityFisherMatrix (multivariateGaussianConvPDF ν S) := (rfl)

@[simp, grind =]
theorem gaussianConvFisherMatrix_apply (ν : Measure (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (i j : ι) : gaussianConvFisherMatrix ν S i j =
      ∫ y, fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y (EuclideanSpace.single i 1) *
        fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y (EuclideanSpace.single j 1) *
        multivariateGaussianConvPDF ν S y := (rfl)

/-- Every density Fisher information matrix is symmetric. -/
theorem isSymm_densityFisherMatrix (p : EuclideanSpace ℝ ι → ℝ) :
    (densityFisherMatrix p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, densityFisherMatrix_apply]; congr 1; ext y; ring

/-- Every density Fisher information matrix is Hermitian. -/
theorem isHermitian_densityFisherMatrix (p : EuclideanSpace ℝ ι → ℝ) :
    (densityFisherMatrix p).IsHermitian := isSymm_densityFisherMatrix p

/-- Every Gaussian-convolution Fisher information matrix is symmetric. -/
theorem isSymm_gaussianConvFisherMatrix (ν : Measure (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) :
    (gaussianConvFisherMatrix ν S).IsSymm := isSymm_densityFisherMatrix _

/-- Every Gaussian-convolution Fisher information matrix is Hermitian. -/
theorem isHermitian_gaussianConvFisherMatrix (ν : Measure (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) :
    (gaussianConvFisherMatrix ν S).IsHermitian := isHermitian_densityFisherMatrix _

private lemma inner_inv_comm {S : Matrix ι ι ℝ} (hS : S.PosDef) (a b : EuclideanSpace ℝ ι) :
    ⟪S⁻¹.toEuclideanLin b, a⟫ = ⟪S⁻¹.toEuclideanLin a, b⟫ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hS.inv.isHermitian.eq, real_inner_comm]

private lemma star_dotProduct_mulVec_eq_inner (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    star x ⬝ᵥ M.mulVec x = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

/-- Quadratic-form representation of `densityFisherMatrix p` for integrable entries. -/
theorem inner_densityFisherMatrix_toEuclideanLin {p : EuclideanSpace ℝ ι → ℝ}
    (hint : ∀ i j : ι, Integrable (fun y ↦
      fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single i 1) *
        fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single j 1) * p y) volume)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, (densityFisherMatrix p).toEuclideanLin v⟫ =
      ∫ y, (fderiv ℝ (Real.log ∘ p) y v) ^ 2 * p y := by
  have hv : v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hinner : ⟪v, (densityFisherMatrix p).toEuclideanLin v⟫ =
      ∑ i : ι, ∑ j : ι, v i * v j * densityFisherMatrix p i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, mul_comm _ (v i),
      Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hinner]; simp_rw [densityFisherMatrix_apply, ← integral_const_mul]
  have hsum_int :
      (∑ i : ι, ∑ j : ι, ∫ y, v i * v j * (fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single i 1) *
          fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single j 1) * p y)) =
      ∫ y, ∑ i : ι, ∑ j : ι, v i * v j * (fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single i 1) *
          fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single j 1) * p y) := by
    symm
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _
  rw [hsum_int]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  have hlin : fderiv ℝ (Real.log ∘ p) y v =
      ∑ i : ι, v i * fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv]; simp [map_sum, map_smul, smul_eq_mul]
  rw [hlin, sq, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of `densityFisherMatrix p` for `0 ≤ p` and integrable entries. -/
theorem posSemidef_densityFisherMatrix {p : EuclideanSpace ℝ ι → ℝ} (hp : ∀ y, 0 ≤ p y)
    (hint : ∀ i j : ι, Integrable (fun y ↦
      fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single i 1) *
        fderiv ℝ (Real.log ∘ p) y (EuclideanSpace.single j 1) * p y) volume) :
    (densityFisherMatrix p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_densityFisherMatrix p, fun x ↦ ?_⟩
  rw [star_dotProduct_mulVec_eq_inner, inner_densityFisherMatrix_toEuclideanLin hint]
  exact integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hp y)

private lemma integral_inner_inv_mul_inner_inv_multivariateGaussian
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (v w : EuclideanSpace ℝ ι) :
    Integrable (fun y ↦ ⟪S⁻¹.toEuclideanLin (y - m), v⟫ * ⟪S⁻¹.toEuclideanLin (y - m), w⟫)
      (multivariateGaussian m S) ∧
    (∫ y, ⟪S⁻¹.toEuclideanLin (y - m), v⟫ * ⟪S⁻¹.toEuclideanLin (y - m), w⟫
      ∂multivariateGaussian m S) = ⟪v, S⁻¹.toEuclideanLin w⟫ := by
  have hmem : MemLp id 2 (multivariateGaussian m S) := IsGaussian.memLp_two_id
  let u₁ := S⁻¹.toEuclideanLin v; let u₂ := S⁻¹.toEuclideanLin w
  have hsub := hmem.sub (memLp_const m)
  simp_rw [fun y ↦ inner_inv_comm hS v (y - m), fun y ↦ inner_inv_comm hS w (y - m)]
  refine ⟨((innerSL ℝ u₁).comp_memLp' hsub).integrable_mul ((innerSL ℝ u₂).comp_memLp' hsub), ?_⟩
  have hcov := covarianceBilin_apply hmem u₁ u₂; rw [integral_id_multivariateGaussian'] at hcov
  rw [← hcov, covarianceBilin_multivariateGaussian hS.posSemidef u₁ u₂]
  have hmulVec (a : EuclideanSpace ℝ ι) : (S⁻¹.toEuclideanLin a).ofLp = S⁻¹.mulVec a.ofLp := rfl
  rw [hmulVec v, hmulVec w, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), Matrix.one_mulVec,
    ← hmulVec v, ← star_trivial w.ofLp, ← EuclideanSpace.inner_eq_star_dotProduct,
    real_inner_comm, inner_inv_comm hS w v, real_inner_comm]

/-- Exact precision baseline `densityFisherMatrix (multivariateGaussianPDFReal m S) = S⁻¹`. -/
theorem densityFisherMatrix_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    densityFisherMatrix (multivariateGaussianPDFReal m S) = S⁻¹ := by
  let φ := multivariateGaussianPDFReal m S
  have hscore (y v : EuclideanSpace ℝ ι) :
      fderiv ℝ (Real.log ∘ φ) y v = -⟪S⁻¹.toEuclideanLin (y - m), v⟫ := by
    have hpos : 0 < φ y := multivariateGaussianPDFReal_pos hS.det_pos m y
    rw [((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt y
      (hasFDerivAt_multivariateGaussianPDFReal hS m y)).fderiv]
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hpos.ne']; rw [map_sub]
  ext i j
  rw [densityFisherMatrix_apply, show (fun y ↦
      fderiv ℝ (Real.log ∘ φ) y (EuclideanSpace.single i 1) *
        fderiv ℝ (Real.log ∘ φ) y (EuclideanSpace.single j 1) * φ y) =
      fun y ↦ φ y • (⟪S⁻¹.toEuclideanLin (y - m), EuclideanSpace.single i 1⟫ *
        ⟪S⁻¹.toEuclideanLin (y - m), EuclideanSpace.single j 1⟫) from
      funext fun y ↦ by rw [hscore, hscore, smul_eq_mul]; ring,
    ← integral_withDensity_ofReal (measurable_multivariateGaussianPDFReal m S).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S)),
    show (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) = multivariateGaussian m S by
      rw [multivariateGaussian_eq_withDensity hS m, multivariateGaussianPDF_def],
    (integral_inner_inv_mul_inner_inv_multivariateGaussian m hS _ _).2,
    EuclideanSpace.inner_single_left]
  simp [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]

/-- At `Measure.dirac m`, `gaussianConvFisherMatrix` equals `S⁻¹` when `S.PosDef`. -/
theorem gaussianConvFisherMatrix_dirac (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : gaussianConvFisherMatrix (Measure.dirac m) S = S⁻¹ := by
  rw [gaussianConvFisherMatrix_def, multivariateGaussianConvPDF_dirac m hS,
    densityFisherMatrix_multivariateGaussianPDFReal m hS]

/-- Logarithmic derivative formula `fderiv (log ∘ p) = fderiv p / p` for
`multivariateGaussianConvPDF`. -/
theorem fderiv_log_multivariateGaussianConvPDF_apply (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) (y v : EuclideanSpace ℝ ι) :
    fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y v =
      fderiv ℝ (multivariateGaussianConvPDF ν S) y v / multivariateGaussianConvPDF ν S y := by
  have hpos : 0 < multivariateGaussianConvPDF ν S y := multivariateGaussianConvPDF_pos ν hS y
  rw [((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt y
    (differentiable_multivariateGaussianConvPDF ν hS y).hasFDerivAt).fderiv,
    smul_apply, smul_eq_mul, div_eq_inv_mul]

private lemma integrable_and_sq_fderiv_div_multivariateGaussianConvPDF_le
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (y v : EuclideanSpace ℝ ι) :
    Integrable (fun u ↦ ⟪S⁻¹.toEuclideanLin (y - u), v⟫ ^ 2 * multivariateGaussianPDFReal u S y) ν ∧
    (fderiv ℝ (multivariateGaussianConvPDF ν S) y v) ^ 2 / multivariateGaussianConvPDF ν S y ≤
      ∫ u, ⟪S⁻¹.toEuclideanLin (y - u), v⟫ ^ 2 * multivariateGaussianPDFReal u S y ∂ν := by
  let φ (u : EuclideanSpace ℝ ι) := multivariateGaussianPDFReal u S y
  let g (u : EuclideanSpace ℝ ι) := ⟪S⁻¹.toEuclideanLin (y - u), v⟫
  have hφ_cont : Continuous φ :=
    (continuous_multivariateGaussianPDFReal_uncurry S).comp (continuous_id.prodMk continuous_const)
  have hg_cont : Continuous g :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous.comp
      (continuous_const.sub continuous_id)).inner continuous_const
  have hbound : ∀ u, ⟪S⁻¹.toEuclideanLin (y - u), v⟫ ^ 2 * φ u ≤
      (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ v‖ ^ 2) *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) := fun u ↦ by
    have hdet : 0 < S.det := hS.det_pos
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹; let z := L (y - u); let w := L v
    have hz : ‖z‖ ^ 2 * exp (-(2⁻¹ * ‖z‖ ^ 2)) ≤ 2 := by
      nlinarith [one_add_mul_exp_neg_le_one (2⁻¹ * ‖z‖ ^ 2), exp_nonneg (-(2⁻¹ * ‖z‖ ^ 2))]
    have hcs : ⟪z, w⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_real_inner_le_norm z w, abs_nonneg ⟪z, w⟫, norm_nonneg z, norm_nonneg w]
    dsimp only [φ]
    rw [inner_inv_toEuclideanLin_eq_sqrt hS, multivariateGaussianPDFReal_eq_mul_exp_norm hS]
    set cS : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    have hcS : 0 ≤ cS := by positivity
    linarith [mul_le_mul_of_nonneg_right hcs (mul_nonneg hcS (exp_nonneg (-(2⁻¹ * ‖z‖ ^ 2)))),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (sq_nonneg ‖w‖)) hcS]
  have hint₂ : Integrable (fun u ↦ g u ^ 2 * φ u) ν :=
    (integrable_const _).mono' ((hg_cont.pow 2).mul hφ_cont).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (multivariateGaussianPDFReal_nonneg u S y))]
        exact hbound u)
  refine ⟨hint₂, ?_⟩
  have hint₀ : Integrable φ ν := integrable_multivariateGaussianPDFReal_left ν hS y
  have hint₁ : Integrable (fun u ↦ g u * φ u) ν :=
    (hint₀.add hint₂).mono' (hg_cont.mul hφ_cont).aestronglyMeasurable (ae_of_all _ fun u ↦ by
      have hφ_nn := multivariateGaussianPDFReal_nonneg u S y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ_nn]; simp only [Pi.add_apply]; dsimp only [φ]
      nlinarith [sq_nonneg (|g u| - 1), sq_abs (g u)])
  have hp_pos := multivariateGaussianConvPDF_pos ν hS y
  let a : ℝ := fderiv ℝ (multivariateGaussianConvPDF ν S) y v / multivariateGaussianConvPDF ν S y
  have hnn : 0 ≤ ∫ u, (g u + a) ^ 2 * φ u ∂ν :=
    integral_nonneg fun u ↦ mul_nonneg (sq_nonneg _) (multivariateGaussianPDFReal_nonneg u S y)
  have h12 : Integrable (fun u ↦ g u ^ 2 * φ u + 2 * a * (g u * φ u)) ν :=
    hint₂.add (hint₁.const_mul (2 * a))
  rw [show (fun u ↦ (g u + a) ^ 2 * φ u) =
      fun u ↦ (g u ^ 2 * φ u + 2 * a * (g u * φ u)) + a ^ 2 * φ u by ext u; ring,
    integral_add h12 (hint₀.const_mul (a ^ 2)), integral_add hint₂ (hint₁.const_mul (2 * a)),
    integral_const_mul, integral_const_mul,
    show ∫ u, g u * φ u ∂ν = -fderiv ℝ (multivariateGaussianConvPDF ν S) y v by
      rw [fderiv_multivariateGaussianConvPDF_apply ν hS y v, neg_neg],
    ← multivariateGaussianConvPDF_of_posDef ν hS y] at hnn
  have halg :
      2 * a * -fderiv ℝ (multivariateGaussianConvPDF ν S) y v +
        a ^ 2 * multivariateGaussianConvPDF ν S y =
      -((fderiv ℝ (multivariateGaussianConvPDF ν S) y v) ^ 2 /
        multivariateGaussianConvPDF ν S y) := by
    dsimp [a]; field_simp [hp_pos.ne']; ring
  linarith

private lemma integrable_and_integral_posterior_score_sq (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) (v : EuclideanSpace ℝ ι) :
    Integrable (fun y ↦ ∫ u, ⟪S⁻¹.toEuclideanLin (y - u), v⟫ ^ 2 *
      multivariateGaussianPDFReal u S y ∂ν) volume ∧
    (∫ y, (∫ u, ⟪S⁻¹.toEuclideanLin (y - u), v⟫ ^ 2 *
      multivariateGaussianPDFReal u S y ∂ν) ∂volume) = ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  let H (q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
    ⟪S⁻¹.toEuclideanLin (q.1 - q.2), v⟫ ^ 2 * multivariateGaussianPDFReal q.2 S q.1
  have hH_cont : Continuous H := by
    have _ := continuous_multivariateGaussianPDFReal_uncurry S
    have _ : Continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹) := ContinuousLinearMap.continuous _
    fun_prop
  have h_u (u : EuclideanSpace ℝ ι) : Integrable (fun y ↦ H (y, u)) volume ∧
      ∫ y, H (y, u) ∂volume = ⟪v, S⁻¹.toEuclideanLin v⟫ := by
    have hgauss := integral_inner_inv_mul_inner_inv_multivariateGaussian u hS v v
    have hm : AEMeasurable (multivariateGaussianPDFReal u S) volume :=
      (measurable_multivariateGaussianPDFReal u S).aemeasurable
    have hnn := ae_of_all volume (multivariateGaussianPDFReal_nonneg u S)
    have hwd : (volume.withDensity fun y ↦ ENNReal.ofReal (multivariateGaussianPDFReal u S y)) =
        multivariateGaussian u S := by
      rw [multivariateGaussian_eq_withDensity hS u, multivariateGaussianPDF_def]
    have heq : (fun y ↦ multivariateGaussianPDFReal u S y •
        ⟪S⁻¹.toEuclideanLin (y - u), v⟫ ^ 2) = fun y ↦ H (y, u) :=
      funext fun y ↦ by simp [H, smul_eq_mul, mul_comm]
    refine ⟨heq ▸ (integrable_withDensity_ofReal_iff hm hnn).mp (by
      rw [hwd]; simp_rw [sq]; exact hgauss.1), ?_⟩
    rw [← heq, ← integral_withDensity_ofReal hm hnn, hwd]; simp_rw [sq]; exact hgauss.2
  have hprod : Integrable H (volume.prod ν) := by
    rw [integrable_prod_iff' hH_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u ↦ (h_u u).1, ?_⟩
    have hn (u) : ∫ y, ‖H (y, u)‖ = ∫ y, H (y, u) := integral_congr_ae (ae_of_all _ fun y ↦
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (multivariateGaussianPDFReal_nonneg u S y)))
    simp_rw [hn, (h_u _).2]; exact integrable_const _
  refine ⟨hprod.integral_prod_left, ?_⟩; change (∫ y, ∫ u, H (y, u) ∂ν) = _
  rw [← integral_prod H hprod, integral_prod_symm H hprod]; simp_rw [(h_u _).2]; simp

/-- Directional score square integrability and quadratic bound for
`multivariateGaussianConvPDF ν S`. -/
theorem integrable_sq_fderiv_log_mul_multivariateGaussianConvPDF
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ ι) :
    Integrable (fun y ↦ (fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y v) ^ 2 *
      multivariateGaussianConvPDF ν S y) volume ∧
    (∫ y, (fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y v) ^ 2 *
      multivariateGaussianConvPDF ν S y) ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  let p := multivariateGaussianConvPDF ν S
  have hrew : (fun y ↦ (fderiv ℝ (Real.log ∘ p) y v) ^ 2 * p y) =
      fun y ↦ (fderiv ℝ p y v) ^ 2 / p y := funext fun y ↦ by
    have hp := multivariateGaussianConvPDF_pos ν hS y
    rw [fderiv_log_multivariateGaussianConvPDF_apply ν hS y v]
    change (fderiv ℝ p y v / p y) ^ 2 * p y = (fderiv ℝ p y v) ^ 2 / p y; field_simp [hp.ne']
  have hcont : Continuous (fun y ↦ (fderiv ℝ p y v) ^ 2 / p y) :=
    ((((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((contDiff_multivariateGaussianConvPDF ν hS).continuous_fderiv (by simp))).pow 2)).div
      (contDiff_multivariateGaussianConvPDF ν hS).continuous
      fun y ↦ (multivariateGaussianConvPDF_pos ν hS y).ne'
  have hpost := integrable_and_integral_posterior_score_sq ν hS v
  have hint_quot := hpost.1.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (multivariateGaussianConvPDF_nonneg ν S y))]
    exact (integrable_and_sq_fderiv_div_multivariateGaussianConvPDF_le ν hS y v).2)
  rw [hrew]; exact ⟨hint_quot, (integral_mono hint_quot hpost.1 fun y ↦
    (integrable_and_sq_fderiv_div_multivariateGaussianConvPDF_le ν hS y v).2).trans_eq hpost.2⟩

/-- Coordinate entry integrability of `gaussianConvFisherMatrix ν S`. -/
theorem integrable_fderiv_log_mul_multivariateGaussianConvPDF (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) (i j : ι) :
    Integrable (fun y ↦
      fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y (EuclideanSpace.single i 1) *
        fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y (EuclideanSpace.single j 1) *
        multivariateGaussianConvPDF ν S y) volume := by
  let eᵢ := EuclideanSpace.single i (1 : ℝ); let eⱼ := EuclideanSpace.single j (1 : ℝ)
  rw [show (fun y ↦ fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y eᵢ *
      fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y eⱼ *
      multivariateGaussianConvPDF ν S y) = fun y ↦ 2⁻¹ *
      ((fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y (eᵢ + eⱼ)) ^ 2 *
        multivariateGaussianConvPDF ν S y -
        (fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y eᵢ) ^ 2 *
        multivariateGaussianConvPDF ν S y -
        (fderiv ℝ (Real.log ∘ multivariateGaussianConvPDF ν S) y eⱼ) ^ 2 *
        multivariateGaussianConvPDF ν S y) by
    ext y; rw [map_add]; ring]
  exact ((((integrable_sq_fderiv_log_mul_multivariateGaussianConvPDF ν hS (eᵢ + eⱼ)).1.sub
    (integrable_sq_fderiv_log_mul_multivariateGaussianConvPDF ν hS eᵢ).1).sub
    (integrable_sq_fderiv_log_mul_multivariateGaussianConvPDF ν hS eⱼ).1)).const_mul 2⁻¹

/-- Positive semidefiniteness of `gaussianConvFisherMatrix ν S` for probability `ν` and
`S.PosDef`. -/
theorem posSemidef_gaussianConvFisherMatrix (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (gaussianConvFisherMatrix ν S).PosSemidef :=
  posSemidef_densityFisherMatrix (multivariateGaussianConvPDF_nonneg ν S)
    (integrable_fderiv_log_mul_multivariateGaussianConvPDF ν hS)

/-- Nonparametric Loewner upper bound `gaussianConvFisherMatrix ν S ≤ S⁻¹`. -/
theorem gaussianConvFisherMatrix_le_inv (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianConvFisherMatrix ν S ≤ S⁻¹ := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hS.inv.isHermitian.sub (isHermitian_gaussianConvFisherMatrix ν S), fun x ↦ ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, star_dotProduct_mulVec_eq_inner,
    star_dotProduct_mulVec_eq_inner, gaussianConvFisherMatrix_def,
    inner_densityFisherMatrix_toEuclideanLin
      (integrable_fderiv_log_mul_multivariateGaussianConvPDF ν hS)]
  exact sub_nonneg.mpr (integrable_sq_fderiv_log_mul_multivariateGaussianConvPDF ν hS _).2

end FisherMatrix

section Witnesses

/-- Symmetric two-point Dirac mixture `(2⁻¹ : ℝ≥0) • δ_{-e₀} + (2⁻¹ : ℝ≥0) • δ_{e₀}` on `Fin 2`. -/
def bimodalDiracFin2 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2⁻¹ : ℝ≥0) • Measure.dirac (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (2⁻¹ : ℝ≥0) • Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Unapplied definitional unfolding of `bimodalDiracFin2`. -/
theorem bimodalDiracFin2_def : bimodalDiracFin2 =
    (2⁻¹ : ℝ≥0) • Measure.dirac (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (2⁻¹ : ℝ≥0) • Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := (rfl)

@[simp, grind =]
theorem bimodalDiracFin2_apply (s : Set (EuclideanSpace ℝ (Fin 2))) : bimodalDiracFin2 s =
    (2⁻¹ : ℝ≥0) • Measure.dirac (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) s +
      (2⁻¹ : ℝ≥0) • Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) s := by
  rw [bimodalDiracFin2_def, add_apply, smul_apply, smul_apply]

instance instIsProbabilityMeasureBimodalDiracFin2 : IsProbabilityMeasure bimodalDiracFin2 where
  measure_univ := by
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    rw [bimodalDiracFin2_apply, measure_univ, measure_univ, ← add_smul, hhalf, one_smul]

private lemma integral_bimodalDiracFin2 (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ u, f u ∂bimodalDiracFin2 = 2⁻¹ * f (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      2⁻¹ * f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hd (u) : Integrable f (Measure.dirac u) := integrable_dirac eNorm_lt_top
  rw [bimodalDiracFin2_def, integral_add_measure (hd (-e₀)).smul_measure_nnreal
      (hd e₀).smul_measure_nnreal, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac]; simp [NNReal.smul_def, e₀]

/-- Two-dimensional Gaussian baseline `gaussianConvFisherMatrix (Measure.dirac 0) 1 = 1`. -/
theorem gaussianConvFisherMatrix_dirac_zero_one_fin2 :
    gaussianConvFisherMatrix (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) 1 = 1 := by
  rw [gaussianConvFisherMatrix_dirac 0 Matrix.PosDef.one, inv_one]

/-- Loewner upper bound `gaussianConvFisherMatrix bimodalDiracFin2 1 ≤ 1` on `Fin 2`. -/
theorem gaussianConvFisherMatrix_bimodalDiracFin2_le_one :
    gaussianConvFisherMatrix bimodalDiracFin2 1 ≤ 1 := by
  simpa using gaussianConvFisherMatrix_le_inv bimodalDiracFin2 Matrix.PosDef.one

/-- Strict diagonal deficit `gaussianConvFisherMatrix bimodalDiracFin2 1 0 0 < 1` at the origin. -/
theorem gaussianConvFisherMatrix_bimodalDiracFin2_apply_zero_lt_one :
    gaussianConvFisherMatrix bimodalDiracFin2 1 0 0 < 1 := by
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let p := multivariateGaussianConvPDF bimodalDiracFin2 1
  let G (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    ∫ u, ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (y - u), e₀⟫ ^ 2 *
      multivariateGaussianPDFReal u 1 y ∂bimodalDiracFin2
  let Q (y : EuclideanSpace ℝ (Fin 2)) : ℝ := (fderiv ℝ p y e₀) ^ 2 / p y
  have hG_eval (y : EuclideanSpace ℝ (Fin 2)) : G y =
      2⁻¹ * ((y 0 + 1) ^ 2 * multivariateGaussianPDFReal (-e₀) 1 y) +
      2⁻¹ * ((y 0 - 1) ^ 2 * multivariateGaussianPDFReal e₀ 1 y) := by
    dsimp only [G]; rw [integral_bimodalDiracFin2]
    simp [e₀, EuclideanSpace.inner_single_right, sub_neg_eq_add]
  have hG_cont : Continuous G := by
    rw [funext hG_eval]
    have _ := continuous_multivariateGaussianPDFReal_uncurry (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have _ : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      (EuclideanSpace.proj 0).continuous
    fun_prop
  have hQ_cont : Continuous Q :=
    ((((ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp
      ((contDiff_multivariateGaussianConvPDF bimodalDiracFin2 hS).continuous_fderiv
        (by simp))).pow 2)).div
      (contDiff_multivariateGaussianConvPDF bimodalDiracFin2 hS).continuous
      fun y ↦ (multivariateGaussianConvPDF_pos bimodalDiracFin2 hS y).ne'
  have hQ_eq : Q = fun y ↦ (fderiv ℝ (Real.log ∘ p) y e₀) ^ 2 * p y := funext fun y ↦ by
    have hp := multivariateGaussianConvPDF_pos bimodalDiracFin2 hS y
    rw [fderiv_log_multivariateGaussianConvPDF_apply bimodalDiracFin2 hS y e₀]
    change (fderiv ℝ p y e₀) ^ 2 / p y = (fderiv ℝ p y e₀ / p y) ^ 2 * p y; field_simp [hp.ne']
  have hG_int := (integrable_and_integral_posterior_score_sq bimodalDiracFin2 hS e₀).1
  have hQ_int : Integrable Q volume :=
    hQ_eq ▸ (integrable_sq_fderiv_log_mul_multivariateGaussianConvPDF bimodalDiracFin2 hS e₀).1
  have hD0_pos : 0 < G 0 - Q 0 := by
    have hφ : multivariateGaussianPDFReal (-e₀) 1 0 = multivariateGaussianPDFReal e₀ 1 0 := by
      simp [multivariateGaussianPDFReal_def]
    have hfd0 : fderiv ℝ p 0 e₀ = 0 := by
      rw [fderiv_multivariateGaussianConvPDF_apply bimodalDiracFin2 hS 0 e₀,
        integral_bimodalDiracFin2, hφ]
      simp [e₀]
    rw [show G 0 = multivariateGaussianPDFReal e₀ 1 0 by
        rw [hG_eval 0, hφ, show ((0 : EuclideanSpace ℝ (Fin 2)) 0 : ℝ) = 0 from rfl]; ring,
      show Q 0 = 0 by simp [Q, hfd0], sub_zero]
    exact multivariateGaussianPDFReal_pos hS.det_pos e₀ 0
  have hint_pos : 0 < ∫ y, (G y - Q y) := (integral_pos_iff_support_of_nonneg (fun y ↦
      sub_nonneg.mpr
        (integrable_and_sq_fderiv_div_multivariateGaussianConvPDF_le bimodalDiracFin2 hS y e₀).2)
      (hG_int.sub hQ_int)).mpr
    (((hG_cont.sub hQ_cont).isOpen_support).measure_pos volume ⟨0, hD0_pos.ne'⟩)
  rw [integral_sub hG_int hQ_int,
    (integrable_and_integral_posterior_score_sq bimodalDiracFin2 hS e₀).2,
    show ⟪e₀, (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin e₀⟫ = 1 by simp [e₀],
    show ∫ y, Q y = gaussianConvFisherMatrix bimodalDiracFin2 1 0 0 by
      rw [hQ_eq, gaussianConvFisherMatrix_apply]; congr 1; ext y; dsimp [p, e₀]; ring] at hint_pos
  linarith

/-- Strict Loewner gap `gaussianConvFisherMatrix bimodalDiracFin2 1 ≠ 1` on `Fin 2`. -/
theorem gaussianConvFisherMatrix_bimodalDiracFin2_ne_one :
    gaussianConvFisherMatrix bimodalDiracFin2 1 ≠ 1 := fun h ↦
  gaussianConvFisherMatrix_bimodalDiracFin2_apply_zero_lt_one.ne
    (by simpa [Matrix.one_apply_eq] using congrFun (congrFun h 0) 0)

end Witnesses

end InformationTheory
