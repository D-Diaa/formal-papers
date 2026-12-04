/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Moments.Covariance
import TauCeti.Topology.Instances.Matrix

/-!
# Fisher--Rao Information Geometry of Multivariate Gaussians and Positive Definite Matrices

This module under standard Lean axioms develops the differential entropy and Fisher--Rao
information geometry of multivariate Gaussian distributions on `EuclideanSpace ℝ ι`, together
with the Fisher--Rao Riemannian metric, geodesic distance, determinant log-linearity, and
geodesic length minimality on the positive definite cone `Matrix.PosDefMatrix n`.

## Main declarations

* `ProbabilityTheory.integrable_log_multivariateGaussianPDFReal`,
  `ProbabilityTheory.gaussianDifferentialEntropy`: closed-form differential entropy
  `(d / 2) + (d / 2) * log (2π) + (1 / 2) * log (det S)` for nondegenerate Gaussians.
* `ProbabilityTheory.gaussianFisherRaoMetric_eq`: the Fisher--Rao information metric identity for
  `C^2` parameterizations `(μ(θ), S(θ))` with `(S θ₀).PosDef`.
* `Matrix.PosDefMatrix.fisherMetric`, `Matrix.PosDefMatrix.fisherDist`,
  `Matrix.PosDefMatrix.fisherDistSq`: the Fisher--Rao SPD metric `(1 / 2) * traceMetric` and its
  induced Riemannian distance `(1 / √2) * dist`, with metric properties, congruence/inversion
  invariance, eigenvalue and `P⁻¹ * Q` spectral formulas, and constant geodesic speed.
* `Matrix.PosDefMatrix.det_geodesic`, `Matrix.PosDefMatrix.det_geodesic_eq_of_det_eq`:
  log-linearity of determinants along affine-invariant geodesics.
* `Matrix.PosDefMatrix.dist_le_integral_sqrt_traceMetric`,
  `Matrix.PosDefMatrix.fisherDist_le_integral_sqrt_fisherMetric`,
  `Matrix.PosDefMatrix.integral_sqrt_fisherMetric_geodesic`: geodesic length minimality among
  `C^1` curves in `PosDefMatrix n`, with exact equality along `geodesic P Q`.
* Concrete witnesses on `Fin 2` and `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped MatrixOrder RealInnerProductSpace

/-! ### 1. Gaussian Differential Entropy and Fisher--Rao Metric Identity -/

namespace ProbabilityTheory

section GaussianEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma log_multivariateGaussianPDFReal_eq (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hdet : 0 < S.det) (x : EuclideanSpace ℝ ι) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) =
      -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log S.det -
        (1 / 2 : ℝ) * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have h1 : (0 : ℝ) < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
  have h2 : (0 : ℝ) < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
  have h3 : (0 : ℝ) < Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) := Real.exp_pos _
  rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]
  ring

/-- The log-density of a nondegenerate multivariate Gaussian is integrable under its own law. -/
theorem integrable_log_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    Integrable (fun x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x))
      (multivariateGaussian m S) := by
  have hsub : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - m) 2 (multivariateGaussian m S) :=
    IsGaussian.memLp_two_id.sub (memLp_const m)
  have hquad : Integrable (fun x : EuclideanSpace ℝ ι ↦
      ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) (multivariateGaussian m S) := by
    simpa only [real_inner_comm] using hsub.integrable_inner_toEuclideanLin S⁻¹
  simp_rw [log_multivariateGaussianPDFReal_eq m hS.det_pos]
  exact ((integrable_const _).sub ((integrable_const _).mul_const _)).sub
    (hquad.const_mul _)

/-- **Multivariate Gaussian differential entropy**: for `m : EuclideanSpace ℝ ι` and a positive
definite covariance matrix `S : Matrix ι ι ℝ`,
`-∫ x, log (p(x; m, S)) ∂N(m, S) = d / 2 + (d / 2) * log (2π) + (1 / 2) * log (det S)`. -/
theorem gaussianDifferentialEntropy (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    -∫ x, Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)
        ∂(multivariateGaussian m S) =
      (Fintype.card ι : ℝ) / 2 +
        (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * Real.log S.det := by
  let μ := multivariateGaussian m S
  have hμ_eq : multivariateGaussian m S = μ := rfl
  have hsub : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - m) 2 μ :=
    IsGaussian.memLp_two_id.sub (memLp_const m)
  have hquad_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
      ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) μ := by
    simpa only [real_inner_comm] using hsub.integrable_inner_toEuclideanLin S⁻¹
  have hint_quad : ∫ x, ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ∂μ = (Fintype.card ι : ℝ) := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) =
        fun x ↦ ⟪S⁻¹.toEuclideanLin (x - ∫ y, y ∂μ), x - ∫ y, y ∂μ⟫ := by
      funext x
      rw [integral_id_multivariateGaussian, real_inner_comm]
    rw [heq, TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
        μ IsGaussian.memLp_two_id S⁻¹,
      TauCeti.Probability.covMatrix_multivariateGaussian m hS.posSemidef,
      Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), Matrix.trace_one]
  let C : ℝ := -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
    (1 / 2 : ℝ) * Real.log S.det
  have hlog_eq (x : EuclideanSpace ℝ ι) :
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x) =
        C - (1 / 2 : ℝ) * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    rw [log_multivariateGaussianPDFReal_eq m hS.det_pos]
  rw [hμ_eq]
  simp_rw [hlog_eq]
  rw [integral_sub (integrable_const C) (hquad_int.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hint_quad]
  dsimp only [C]
  ring

end GaussianEntropy

section GaussianFisherRao

private def matToPiCLM (ι : Type*) : Matrix ι ι ℝ →L[ℝ] (ι → ι → ℝ) :=
  { toLinearMap := (Matrix.ofLinearEquiv ℝ).symm.toLinearMap
    cont := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j }

private def piToMatCLM (ι : Type*) : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
  { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
    cont := continuous_id.matrixOf }

private lemma matToPiCLM_piToMatCLM {ι : Type*} (A : ι → ι → ℝ) :
    matToPiCLM ι (piToMatCLM ι A) = A := rfl

private lemma piToMatCLM_matToPiCLM {ι : Type*} (A : Matrix ι ι ℝ) :
    piToMatCLM ι (matToPiCLM ι A) = A := rfl

private def piMulCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ι → ℝ) →L[ℝ] (ι → ι → ℝ) →L[ℝ] (ι → ι → ℝ) :=
  let mulLeft (A : ι → ι → ℝ) : (ι → ι → ℝ) →L[ℝ] (ι → ι → ℝ) :=
    let m : (ι → ι → ℝ) →ₗ[ℝ] (ι → ι → ℝ) :=
      { toFun := fun B ↦ matToPiCLM ι (piToMatCLM ι A * piToMatCLM ι B)
        map_add' := fun B C ↦ by simp only [map_add, Matrix.mul_add]
        map_smul' := fun c B ↦ by simp only [map_smul, Matrix.mul_smul, RingHom.id_apply] }
    { toLinearMap := m
      cont := LinearMap.continuous_of_finiteDimensional m }
  let L : (ι → ι → ℝ) →ₗ[ℝ] ((ι → ι → ℝ) →L[ℝ] (ι → ι → ℝ)) :=
    { toFun := mulLeft
      map_add' := fun A B ↦ by
        ext C i j
        simp [mulLeft, map_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by
        ext C i j
        simp [mulLeft, map_smul] }
  { toLinearMap := L
    cont := LinearMap.continuous_of_finiteDimensional L }

private lemma piMulCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ι → ℝ) :
    piMulCLM ι A B = matToPiCLM ι (piToMatCLM ι A * piToMatCLM ι B) := rfl

private def piTraceCLM (ι : Type*) [Fintype ι] : (ι → ι → ℝ) →L[ℝ] ℝ :=
  { toLinearMap := (Matrix.traceLinearMap ι ℝ ℝ).comp (piToMatCLM ι).toLinearMap
    cont := continuous_id.matrix_trace.comp (piToMatCLM ι).continuous }

private lemma piTraceCLM_apply {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) :
    piTraceCLM ι A = (piToMatCLM ι A).trace := rfl

private def piToEuclCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ι → ℝ) →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  let toCLM (A : ι → ι → ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    { toLinearMap := (piToMatCLM ι A).toEuclideanLin
      cont := LinearMap.continuous_of_finiteDimensional _ }
  let L : (ι → ι → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    { toFun := toCLM
      map_add' := fun A B ↦ by ext x i; simp [toCLM, map_add]
      map_smul' := fun c A ↦ by ext x i; simp [toCLM, map_smul] }
  { toLinearMap := L
    cont := LinearMap.continuous_of_finiteDimensional L }

private lemma piToEuclCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℝ)
    (x : EuclideanSpace ℝ ι) : piToEuclCLM ι A x = (piToMatCLM ι A).toEuclideanLin x := rfl

private lemma clm_comp_hasFDerivAt {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    (L : F →L[ℝ] G) {f : E → F} {f' : E →L[ℝ] F} {θ : E} (hf : HasFDerivAt f f' θ) :
    HasFDerivAt (fun x ↦ L (f x)) (L.comp f') θ := by
  rw [hasFDerivAt_iff_isLittleOTVS]
  have hsub : (fun x' ↦ L (f x') - L (f θ) - (L.comp f') (x' - θ)) =
      fun x' ↦ L (f x' - f θ - f' (x' - θ)) := by
    funext x'; simp [map_sub]
  rw [hsub]
  exact L.isBigOTVS_comp.trans_isLittleOTVS hf.isLittleOTVS

private lemma hasFDerivAt_piDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℝ) (hdet : IsUnit (piToMatCLM ι M).det) :
    HasFDerivAt (fun N : ι → ι → ℝ ↦ (piToMatCLM ι N).det)
      ((piToMatCLM ι M).det • (piTraceCLM ι).comp
        (piMulCLM ι (matToPiCLM ι (piToMatCLM ι M)⁻¹))) M := by
  open scoped Matrix.Norms.Operator in
  · let toMat : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
      { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
        cont := LinearMap.continuous_of_finiteDimensional _ }
    have hdet_mat := Matrix.hasFDerivAt_det (A := piToMatCLM ι M) hdet
    have hcomp : HasFDerivAt (fun N : ι → ι → ℝ ↦ (toMat N).det)
        (((piToMatCLM ι M).det •
          (⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
            (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) (piToMatCLM ι M)⁻¹)).comp toMat) M :=
      hdet_mat.comp M toMat.hasFDerivAt
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
    change (piToMatCLM ι M).det * ((piToMatCLM ι M)⁻¹ * (piToMatCLM ι V)).trace =
      (piToMatCLM ι M).det * ((piToMatCLM ι M)⁻¹ * (piToMatCLM ι V)).trace
    rfl

private lemma hasFDerivAt_piInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℝ) (hdet : IsUnit (piToMatCLM ι M).det) :
    HasFDerivAt (fun N : ι → ι → ℝ ↦ matToPiCLM ι (piToMatCLM ι N)⁻¹)
      (-((piMulCLM ι (matToPiCLM ι (piToMatCLM ι M)⁻¹)).comp
        ((piMulCLM ι).flip (matToPiCLM ι (piToMatCLM ι M)⁻¹)))) M := by
  open scoped Matrix.Norms.Operator in
  · let toMat : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
      { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
        cont := LinearMap.continuous_of_finiteDimensional _ }
    let ofMat : Matrix ι ι ℝ →L[ℝ] (ι → ι → ℝ) :=
      { toLinearMap := (Matrix.ofLinearEquiv ℝ).symm.toLinearMap
        cont := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j }
    have hinv_mat : HasFDerivAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ)
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ)
          (piToMatCLM ι M)⁻¹ (piToMatCLM ι M)⁻¹) (piToMatCLM ι M) := by
      obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (piToMatCLM ι M)).mpr hdet
      have hfun : (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) = Ring.inverse :=
        funext Matrix.nonsing_inv_eq_ringInverse
      rw [hfun]
      simpa only [hu, Matrix.coe_units_inv, hfun] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
    have hcomp : HasFDerivAt (fun N ↦ ofMat (toMat N)⁻¹)
        (ofMat.comp ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ)
          (piToMatCLM ι M)⁻¹ (piToMatCLM ι M)⁻¹).comp toMat)) M :=
      ofMat.hasFDerivAt.comp M (hinv_mat.comp M toMat.hasFDerivAt)
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
    change ofMat (-((toMat M)⁻¹ * toMat V * (toMat M)⁻¹)) =
      -(piMulCLM ι (matToPiCLM ι (piToMatCLM ι M)⁻¹)
        (piMulCLM ι V (matToPiCLM ι (piToMatCLM ι M)⁻¹)))
    simp only [map_neg, piMulCLM_apply, piToMatCLM_matToPiCLM, Matrix.mul_assoc]
    rfl

private lemma fderiv_log_multivariateGaussianPDFReal_apply {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {μ : E → EuclideanSpace ℝ ι} {S : E → Matrix ι ι ℝ} {θ : E}
    (hμ : DifferentiableAt ℝ μ θ) (hS : DifferentiableAt ℝ S θ) (hdet : 0 < (S θ).det)
    (x : EuclideanSpace ℝ ι) (v : E) :
    fderiv ℝ (fun η ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ η) (S η) x))
        θ v =
      -(1 / 2 : ℝ) * ((S θ)⁻¹ * fderiv ℝ S θ v).trace +
        (1 / 2 : ℝ) * ⟪fderiv ℝ μ θ v, (S θ)⁻¹.toEuclideanLin (x - μ θ)⟫ +
        (1 / 2 : ℝ) * ⟪x - μ θ, (S θ)⁻¹.toEuclideanLin (fderiv ℝ μ θ v)⟫ +
        (1 / 2 : ℝ) *
          ⟪x - μ θ, ((S θ)⁻¹ * fderiv ℝ S θ v * (S θ)⁻¹).toEuclideanLin (x - μ θ)⟫ := by
  have hcont_det : ContinuousAt (fun η ↦ (S η).det) θ :=
    continuous_id.matrix_det.continuousAt.comp hS.continuousAt
  have hev_det : ∀ᶠ η in 𝓝 θ, 0 < (S η).det := hcont_det.eventually (Ioi_mem_nhds hdet)
  have hev_eq : (fun η ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ η) (S η) x)) =ᶠ[𝓝 θ]
      fun η ↦ -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log (S η).det -
        (1 / 2 : ℝ) * ⟪x - μ η, (S η)⁻¹.toEuclideanLin (x - μ η)⟫ :=
    hev_det.mono fun η hη ↦ log_multivariateGaussianPDFReal_eq (μ η) hη x
  have hunit : IsUnit (S θ).det := isUnit_iff_ne_zero.mpr hdet.ne'
  have hSpi_fd : HasFDerivAt (fun η ↦ matToPiCLM ι (S η))
      ((matToPiCLM ι).comp (fderiv ℝ S θ)) θ :=
    clm_comp_hasFDerivAt (matToPiCLM ι) hS.hasFDerivAt
  have hdet_fd : HasFDerivAt (fun η ↦ (S η).det) _ θ :=
    (hasFDerivAt_piDet (matToPiCLM ι (S θ)) hunit).comp θ hSpi_fd
  have hlogdet_fd := hdet_fd.log hdet.ne'
  have hinv_pi_fd : HasFDerivAt (fun η ↦ matToPiCLM ι (S η)⁻¹)
      ((-((piMulCLM ι (matToPiCLM ι (S θ)⁻¹)).comp
        ((piMulCLM ι).flip (matToPiCLM ι (S θ)⁻¹)))).comp
        ((matToPiCLM ι).comp (fderiv ℝ S θ))) θ :=
    (hasFDerivAt_piInv (matToPiCLM ι (S θ)) hunit).comp θ hSpi_fd
  have hr_fd : HasFDerivAt (fun η ↦ x - μ η) (-fderiv ℝ μ θ) θ := hμ.hasFDerivAt.const_sub x
  have hA_fd := (piToEuclCLM ι).hasFDerivAt.comp θ hinv_pi_fd
  have hAr_fd := hA_fd.clm_apply hr_fd
  have hquad_fd := hr_fd.inner ℝ hAr_fd
  have htotal_fd :=
    (((hasFDerivAt_const (-((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi)) θ).sub
      (hlogdet_fd.const_mul (1 / 2 : ℝ))).sub (hquad_fd.const_mul (1 / 2 : ℝ)))
  have hfd := (htotal_fd.congr_of_eventuallyEq hev_eq).fderiv
  have hv := DFunLike.congr_fun hfd v
  simp only [sub_apply, zero_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Function.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, neg_apply, piTraceCLM_apply, piMulCLM_apply,
    ContinuousLinearMap.flip_apply, piToEuclCLM_apply, piToMatCLM_matToPiCLM] at hv
  rw [hv, inv_mul_cancel_left₀ hdet.ne']
  simp only [map_neg, LinearMap.neg_apply, piToMatCLM_matToPiCLM, inner_add_right, inner_neg_left,
    inner_neg_right, ← Matrix.mul_assoc]
  ring

private lemma integral_clm_sub_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    ∫ x, L (x - m) ∂(multivariateGaussian m S) = 0 := by
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ x - m) (multivariateGaussian m S) :=
    IsGaussian.integrable_id.sub (integrable_const m)
  rw [L.integral_comp_comm hint,
    integral_sub IsGaussian.integrable_fun_id (integrable_const m),
    integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul, sub_self,
    map_zero]

/-- **Gaussian Fisher--Rao information metric identity**: for `C^2` parameterizations
`μ : E → EuclideanSpace ℝ ι` and `S : E → Matrix ι ι ℝ` near `θ₀ : E` with `(S θ₀).PosDef`,
the negative expected Hessian of the log-density equals
`⟪Dμ v, (S θ₀)⁻¹ (Dμ w)⟫ + (1 / 2) * tr((S θ₀)⁻¹ (DS v) (S θ₀)⁻¹ (DS w))`. -/
theorem gaussianFisherRaoMetric_eq {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {μ : E → EuclideanSpace ℝ ι} {S : E → Matrix ι ι ℝ} {θ₀ : E}
    (hμ : ContDiffAt ℝ 2 μ θ₀) (hS : ∀ i j, ContDiffAt ℝ 2 (fun θ ↦ S θ i j) θ₀)
    (hS₀ : (S θ₀).PosDef) (v w : E) :
    -∫ x, fderiv ℝ (fun θ ↦ fderiv ℝ (fun η ↦
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ η) (S η) x)) θ v) θ₀ w
        ∂(multivariateGaussian (μ θ₀) (S θ₀)) =
      ⟪fderiv ℝ μ θ₀ v, (S θ₀)⁻¹.toEuclideanLin (fderiv ℝ μ θ₀ w)⟫ +
        (1 / 2 : ℝ) * ((S θ₀)⁻¹ * fderiv ℝ S θ₀ v * (S θ₀)⁻¹ * fderiv ℝ S θ₀ w).trace := by
  let Spi : E → (ι → ι → ℝ) := fun θ ↦ matToPiCLM ι (S θ)
  have hSpi : ContDiffAt ℝ 2 Spi θ₀ :=
    contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hS i j
  have hev_μ : ∀ᶠ θ in 𝓝 θ₀, DifferentiableAt ℝ μ θ :=
    (hμ.eventually (by simp)).mono fun θ h ↦ h.differentiableAt (by simp)
  have hev_S : ∀ᶠ θ in 𝓝 θ₀, DifferentiableAt ℝ S θ :=
    (hSpi.eventually (by simp)).mono fun θ h ↦
      (clm_comp_hasFDerivAt (piToMatCLM ι)
        (h.differentiableAt (by simp)).hasFDerivAt).differentiableAt
  have hS_cont : ContinuousAt S θ₀ :=
    (piToMatCLM ι).continuous.continuousAt.comp hSpi.continuousAt
  have hev_det : ∀ᶠ θ in 𝓝 θ₀, 0 < (S θ).det :=
    (continuous_id.matrix_det.continuousAt.comp hS_cont).eventually (Ioi_mem_nhds hS₀.det_pos)
  have hev_all : ∀ᶠ θ in 𝓝 θ₀,
      DifferentiableAt ℝ μ θ ∧ DifferentiableAt ℝ S θ ∧ 0 < (S θ).det :=
    hev_μ.and (hev_S.and hev_det)
  have hdiff_μv : DifferentiableAt ℝ (fun θ ↦ fderiv ℝ μ θ v) θ₀ :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) v).hasFDerivAt.comp θ₀
      ((hμ.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt).differentiableAt
  have hSpi_fd_diff : DifferentiableAt ℝ (fderiv ℝ Spi) θ₀ :=
    (hSpi.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hVpi_diff : DifferentiableAt ℝ (fun θ ↦ fderiv ℝ Spi θ v) θ₀ :=
    ((ContinuousLinearMap.apply ℝ (ι → ι → ℝ) v).hasFDerivAt.comp θ₀
      hSpi_fd_diff.hasFDerivAt).differentiableAt
  have hfd_S_eq : (fun θ ↦ fderiv ℝ S θ v) =ᶠ[𝓝 θ₀]
      fun θ ↦ piToMatCLM ι (fderiv ℝ Spi θ v) := by
    filter_upwards [hSpi.eventually (by simp)] with θ hθ
    have hd : DifferentiableAt ℝ Spi θ := hθ.differentiableAt (by simp)
    have hcomp := (clm_comp_hasFDerivAt (piToMatCLM ι) hd.hasFDerivAt).fderiv
    exact DFunLike.congr_fun hcomp v
  have hV_mat_fd : HasFDerivAt (fun θ ↦ fderiv ℝ S θ v)
      ((piToMatCLM ι).comp (fderiv ℝ (fun θ ↦ fderiv ℝ Spi θ v) θ₀)) θ₀ :=
    (clm_comp_hasFDerivAt (piToMatCLM ι) hVpi_diff.hasFDerivAt).congr_of_eventuallyEq hfd_S_eq
  have hμ₀ : DifferentiableAt ℝ μ θ₀ := hμ.differentiableAt (by simp)
  have hSpi₀ : DifferentiableAt ℝ Spi θ₀ := hSpi.differentiableAt (by simp)
  have hunit₀ : IsUnit (S θ₀).det := isUnit_iff_ne_zero.mpr hS₀.det_pos.ne'
  have hinv_pi₀ : HasFDerivAt (fun θ ↦ matToPiCLM ι (S θ)⁻¹)
      ((-((piMulCLM ι (matToPiCLM ι (S θ₀)⁻¹)).comp
        ((piMulCLM ι).flip (matToPiCLM ι (S θ₀)⁻¹)))).comp (fderiv ℝ Spi θ₀)) θ₀ :=
    (hasFDerivAt_piInv (Spi θ₀) hunit₀).comp θ₀ hSpi₀.hasFDerivAt
  have hfd_S₀_eq : fderiv ℝ S θ₀ = (piToMatCLM ι).comp (fderiv ℝ Spi θ₀) :=
    (clm_comp_hasFDerivAt (piToMatCLM ι) hSpi₀.hasFDerivAt).fderiv
  have hV2_eq : fderiv ℝ (fun θ ↦ fderiv ℝ S θ v) θ₀ w =
      piToMatCLM ι (fderiv ℝ (fun θ ↦ fderiv ℝ Spi θ v) θ₀ w) :=
    DFunLike.congr_fun hV_mat_fd.fderiv w
  let m₀ := μ θ₀
  let S₀ := S θ₀
  let u₁ := fderiv ℝ μ θ₀ v
  let u₂ := fderiv ℝ μ θ₀ w
  let u₃ := fderiv ℝ (fun θ ↦ fderiv ℝ μ θ v) θ₀ w
  let V₁ := fderiv ℝ S θ₀ v
  let W₁ := fderiv ℝ S θ₀ w
  let V₂ := fderiv ℝ (fun θ ↦ fderiv ℝ S θ v) θ₀ w
  let A_w : Matrix ι ι ℝ := -(S₀⁻¹ * W₁ * S₀⁻¹)
  let M : Matrix ι ι ℝ := A_w * V₁ * S₀⁻¹ + S₀⁻¹ * V₂ * S₀⁻¹ + S₀⁻¹ * V₁ * A_w
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      fderiv ℝ (fun θ ↦ fderiv ℝ (fun η ↦
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ η) (S η) x)) θ v) θ₀ w =
        -(1 / 2 : ℝ) * ((A_w * V₁).trace + (S₀⁻¹ * V₂).trace) -
          (1 / 2 : ℝ) * ⟪u₁, S₀⁻¹.toEuclideanLin u₂⟫ -
          (1 / 2 : ℝ) * ⟪u₂, S₀⁻¹.toEuclideanLin u₁⟫ +
          (1 / 2 : ℝ) * (⟪u₃, S₀⁻¹.toEuclideanLin (x - m₀)⟫ +
            ⟪u₁, A_w.toEuclideanLin (x - m₀)⟫ +
            ⟪x - m₀, A_w.toEuclideanLin u₁⟫ +
            ⟪x - m₀, S₀⁻¹.toEuclideanLin u₃⟫ -
            ⟪u₂, (S₀⁻¹ * V₁ * S₀⁻¹).toEuclideanLin (x - m₀)⟫ -
            ⟪x - m₀, (S₀⁻¹ * V₁ * S₀⁻¹).toEuclideanLin u₂⟫) +
          (1 / 2 : ℝ) * ⟪x - m₀, M.toEuclideanLin (x - m₀)⟫ := by
    intro x
    have hev_x : (fun θ ↦ fderiv ℝ (fun η ↦
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ η) (S η) x)) θ v) =ᶠ[𝓝 θ₀]
        fun θ ↦ -(1 / 2 : ℝ) * (piTraceCLM ι (piMulCLM ι (matToPiCLM ι (S θ)⁻¹)
            (fderiv ℝ Spi θ v))) +
          (1 / 2 : ℝ) * ⟪fderiv ℝ μ θ v, piToEuclCLM ι (matToPiCLM ι (S θ)⁻¹) (x - μ θ)⟫ +
          (1 / 2 : ℝ) * ⟪x - μ θ, piToEuclCLM ι (matToPiCLM ι (S θ)⁻¹) (fderiv ℝ μ θ v)⟫ +
          (1 / 2 : ℝ) * ⟪x - μ θ, piToEuclCLM ι (piMulCLM ι (piMulCLM ι
            (matToPiCLM ι (S θ)⁻¹) (fderiv ℝ Spi θ v)) (matToPiCLM ι (S θ)⁻¹)) (x - μ θ)⟫ := by
      filter_upwards [hev_all, hSpi.eventually (by simp)] with θ ⟨h1, h2, h3⟩ h4
      have hfd_θ : fderiv ℝ S θ v = piToMatCLM ι (fderiv ℝ Spi θ v) :=
        DFunLike.congr_fun
          (clm_comp_hasFDerivAt (piToMatCLM ι) (h4.differentiableAt (by simp)).hasFDerivAt).fderiv
          v
      rw [fderiv_log_multivariateGaussianPDFReal_apply h1 h2 h3 x v, hfd_θ]
      simp only [piTraceCLM_apply, piMulCLM_apply, piToEuclCLM_apply, piToMatCLM_matToPiCLM]
    have hr_fd : HasFDerivAt (fun θ ↦ x - μ θ) (-fderiv ℝ μ θ₀) θ₀ := hμ₀.hasFDerivAt.const_sub x
    have hV_fd : HasFDerivAt (fun θ ↦ fderiv ℝ Spi θ v)
        (fderiv ℝ (fun θ ↦ fderiv ℝ Spi θ v) θ₀) θ₀ := hVpi_diff.hasFDerivAt
    have hu_fd : HasFDerivAt (fun θ ↦ fderiv ℝ μ θ v)
        (fderiv ℝ (fun θ ↦ fderiv ℝ μ θ v) θ₀) θ₀ := hdiff_μv.hasFDerivAt
    have hSV_fd := ((piMulCLM ι).hasFDerivAt.comp θ₀ hinv_pi₀).clm_apply hV_fd
    have htr_fd := ((piTraceCLM ι).hasFDerivAt.comp θ₀ hSV_fd).const_mul (-(1 / 2 : ℝ))
    have hinv_euc := (piToEuclCLM ι).hasFDerivAt.comp θ₀ hinv_pi₀
    have ht2_fd := (hu_fd.inner ℝ (hinv_euc.clm_apply hr_fd)).const_mul (1 / 2 : ℝ)
    have ht3_fd := (hr_fd.inner ℝ (hinv_euc.clm_apply hu_fd)).const_mul (1 / 2 : ℝ)
    have hB_fd := ((piMulCLM ι).hasFDerivAt.comp θ₀ hSV_fd).clm_apply hinv_pi₀
    have hBeuc_fd := (piToEuclCLM ι).hasFDerivAt.comp θ₀ hB_fd
    have ht4_fd := (hr_fd.inner ℝ (hBeuc_fd.clm_apply hr_fd)).const_mul (1 / 2 : ℝ)
    have htotal := ((htr_fd.add ht2_fd).add ht3_fd).add ht4_fd
    have hw := DFunLike.congr_fun (htotal.congr_of_eventuallyEq hev_x).fderiv w
    have hV1_pi : piToMatCLM ι (fderiv ℝ Spi θ₀ v) = V₁ := by
      change piToMatCLM ι (fderiv ℝ Spi θ₀ v) = fderiv ℝ S θ₀ v
      rw [hfd_S₀_eq]; rfl
    have hW1_pi : piToMatCLM ι (fderiv ℝ Spi θ₀ w) = W₁ := by
      change piToMatCLM ι (fderiv ℝ Spi θ₀ w) = fderiv ℝ S θ₀ w
      rw [hfd_S₀_eq]; rfl
    have hV2_pi : piToMatCLM ι (fderiv ℝ (fun θ ↦ fderiv ℝ Spi θ v) θ₀ w) = V₂ :=
      hV2_eq.symm
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      Function.comp_apply, piTraceCLM_apply, piMulCLM_apply, piToEuclCLM_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, neg_apply,
      ContinuousLinearMap.flip_apply, piToMatCLM_matToPiCLM, map_neg, map_add, hV1_pi, hW1_pi,
      hV2_pi] at hw
    rw [hw]
    dsimp only [m₀, S₀, u₁, u₂, u₃, V₁, W₁, V₂, A_w, M]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, map_add, map_sub, map_neg,
      LinearMap.add_apply, LinearMap.neg_apply, inner_add_right, inner_sub_right, inner_neg_left,
      inner_neg_right, ← Matrix.mul_assoc]
    ring
  let P := multivariateGaussian m₀ S₀
  have hP_eq : multivariateGaussian (μ θ₀) (S θ₀) = P := rfl
  let L_lin : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • ((innerSL ℝ u₃).comp (piToEuclCLM ι (matToPiCLM ι S₀⁻¹)) +
      (innerSL ℝ u₁).comp (piToEuclCLM ι (matToPiCLM ι A_w)) +
      innerSL ℝ (A_w.toEuclideanLin u₁) +
      innerSL ℝ (S₀⁻¹.toEuclideanLin u₃) -
      (innerSL ℝ u₂).comp (piToEuclCLM ι (matToPiCLM ι (S₀⁻¹ * V₁ * S₀⁻¹))) -
      innerSL ℝ ((S₀⁻¹ * V₁ * S₀⁻¹).toEuclideanLin u₂))
  have hL_apply (x : EuclideanSpace ℝ ι) :
      L_lin (x - m₀) = (1 / 2 : ℝ) * (⟪u₃, S₀⁻¹.toEuclideanLin (x - m₀)⟫ +
        ⟪u₁, A_w.toEuclideanLin (x - m₀)⟫ +
        ⟪x - m₀, A_w.toEuclideanLin u₁⟫ +
        ⟪x - m₀, S₀⁻¹.toEuclideanLin u₃⟫ -
        ⟪u₂, (S₀⁻¹ * V₁ * S₀⁻¹).toEuclideanLin (x - m₀)⟫ -
        ⟪x - m₀, (S₀⁻¹ * V₁ * S₀⁻¹).toEuclideanLin u₂⟫) := by
    simp only [L_lin, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, piToEuclCLM_apply, piToMatCLM_matToPiCLM, smul_eq_mul]
    rw [real_inner_comm (A_w.toEuclideanLin u₁) (x - m₀),
      real_inner_comm (S₀⁻¹.toEuclideanLin u₃) (x - m₀),
      real_inner_comm ((S₀⁻¹ * V₁ * S₀⁻¹).toEuclideanLin u₂) (x - m₀)]
  let C : ℝ := -(1 / 2 : ℝ) * ((A_w * V₁).trace + (S₀⁻¹ * V₂).trace) -
    (1 / 2 : ℝ) * ⟪u₁, S₀⁻¹.toEuclideanLin u₂⟫ -
    (1 / 2 : ℝ) * ⟪u₂, S₀⁻¹.toEuclideanLin u₁⟫
  have hsub_mem : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - m₀) 2 P :=
    IsGaussian.memLp_two_id.sub (memLp_const m₀)
  have hL_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ L_lin (x - m₀)) P :=
    L_lin.integrable_comp (IsGaussian.integrable_id.sub (integrable_const m₀))
  have hM_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ⟪x - m₀, M.toEuclideanLin (x - m₀)⟫) P := by
    have hq : Integrable
        (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m₀, M.toEuclideanLin (x - m₀)⟫) P := by
      simpa only [real_inner_comm] using hsub_mem.integrable_inner_toEuclideanLin M
    exact hq.const_mul _
  have hint_M : ∫ x, ⟪x - m₀, M.toEuclideanLin (x - m₀)⟫ ∂P = (M * S₀).trace := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m₀, M.toEuclideanLin (x - m₀)⟫) =
        fun x ↦ ⟪M.toEuclideanLin (x - ∫ y, y ∂P), x - ∫ y, y ∂P⟫ := by
      funext x
      rw [integral_id_multivariateGaussian, real_inner_comm]
    rw [heq, TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
        P IsGaussian.memLp_two_id M,
      TauCeti.Probability.covMatrix_multivariateGaussian m₀ hS₀.posSemidef]
  have hsymm : ⟪u₂, S₀⁻¹.toEuclideanLin u₁⟫ = ⟪u₁, S₀⁻¹.toEuclideanLin u₂⟫ := by
    have hs : S₀⁻¹.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.inv.1
    exact (real_inner_comm _ _).trans (hs u₁ u₂)
  have hMS : (M * S₀).trace = -(S₀⁻¹ * W₁ * S₀⁻¹ * V₁).trace + (S₀⁻¹ * V₂).trace -
      (S₀⁻¹ * V₁ * S₀⁻¹ * W₁).trace := by
    have hinv_mul : S₀⁻¹ * S₀ = 1 :=
      Matrix.nonsing_inv_mul S₀ (isUnit_iff_ne_zero.mpr hS₀.det_pos.ne')
    have htr1 : ((A_w * V₁ * S₀⁻¹) * S₀).trace = -(S₀⁻¹ * W₁ * S₀⁻¹ * V₁).trace := by
      rw [Matrix.mul_assoc (A_w * V₁), hinv_mul, Matrix.mul_one]
      simp only [A_w, Matrix.neg_mul, Matrix.trace_neg]
    have htr2 : ((S₀⁻¹ * V₂ * S₀⁻¹) * S₀).trace = (S₀⁻¹ * V₂).trace := by
      rw [Matrix.mul_assoc (S₀⁻¹ * V₂), hinv_mul, Matrix.mul_one]
    have htr3 : ((S₀⁻¹ * V₁ * A_w) * S₀).trace = -(S₀⁻¹ * V₁ * S₀⁻¹ * W₁).trace := by
      simp only [A_w, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
      congr 1
      rw [Matrix.mul_assoc (S₀⁻¹ * V₁), Matrix.mul_assoc (S₀⁻¹ * W₁), hinv_mul, Matrix.mul_one,
        ← Matrix.mul_assoc]
    simp only [M, Matrix.add_mul, Matrix.trace_add, htr1, htr2, htr3]
    ring
  have hAwV1 : (A_w * V₁).trace = -(S₀⁻¹ * W₁ * S₀⁻¹ * V₁).trace := by
    simp only [A_w, Matrix.neg_mul, Matrix.trace_neg]
  rw [hP_eq]
  have hfun_eq : (fun x ↦ fderiv ℝ (fun θ ↦ fderiv ℝ (fun η ↦
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ η) (S η) x)) θ v) θ₀ w) =
      fun x ↦ (C + L_lin (x - m₀)) + (1 / 2 : ℝ) * ⟪x - m₀, M.toEuclideanLin (x - m₀)⟫ := by
    funext x
    rw [hpt x, hL_apply x]
  have hint1 : ∫ x, (C + L_lin (x - m₀)) + (1 / 2 : ℝ) * ⟪x - m₀, M.toEuclideanLin (x - m₀)⟫ ∂P =
      ∫ x, C + L_lin (x - m₀) ∂P + ∫ x, (1 / 2 : ℝ) * ⟪x - m₀, M.toEuclideanLin (x - m₀)⟫ ∂P :=
    integral_add ((integrable_const C).add hL_int) hM_int
  have hint2 : ∫ x, C + L_lin (x - m₀) ∂P = ∫ x, C ∂P + ∫ x, L_lin (x - m₀) ∂P :=
    integral_add (integrable_const C) hL_int
  rw [hfun_eq, hint1, hint2, integral_const, probReal_univ, one_smul,
    integral_clm_sub_multivariateGaussian m₀ S₀ L_lin, add_zero, integral_const_mul, hint_M,
    hMS]
  simp only [C, hAwV1, hsymm]
  ring

end GaussianFisherRao

section GaussianWitness

/-- Concrete differential entropy witness on `EuclideanSpace ℝ (Fin 2)` with covariance
`diag(exp 2, 1)`. -/
theorem witness_gaussianDifferentialEntropy_fin_two :
    let m : EuclideanSpace ℝ (Fin 2) := 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.exp 2, 1]
    (-∫ x, Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)
        ∂(multivariateGaussian m S)) =
      2 + Real.log (2 * Real.pi) := by
  intro m S
  have hS : S.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [Real.exp_pos]
  rw [gaussianDifferentialEntropy m hS]
  have hdet : S.det = Real.exp 2 := by
    simp [S, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [hdet, Real.log_exp]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ring

end GaussianWitness

end ProbabilityTheory

/-! ### 2. Fisher--Rao Metric, Distance, and Spectral Formulas on `PosDefMatrix n` -/

namespace Matrix.PosDefMatrix

section FisherRaoSPD

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Fisher--Rao Riemannian metric on the positive definite cone `PosDefMatrix n`:
`g_Q^{FR}(X, Y) = (1 / 2) * tr(Q⁻¹ * X * Q⁻¹ * Y)`. -/
def fisherMetric (Q : PosDefMatrix n) (X Y : Matrix n n ℝ) : ℝ :=
  (1 / 2 : ℝ) * traceMetric Q X Y

/-- Unfolding lemma for `fisherMetric`. -/
@[simp]
theorem fisherMetric_def (Q : PosDefMatrix n) (X Y : Matrix n n ℝ) :
    fisherMetric Q X Y = (1 / 2 : ℝ) * traceMetric Q X Y := by
  unfold fisherMetric; rfl

/-- The Fisher--Rao Riemannian inner product is symmetric on symmetric tangent matrices. -/
theorem fisherMetric_symm (Q : PosDefMatrix n) {X Y : Matrix n n ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    fisherMetric Q X Y = fisherMetric Q Y X := by
  rw [fisherMetric_def, fisherMetric_def, traceMetric_symm Q hX hY]

/-- `Q.invSqrt * Q.invSqrt = Q⁻¹` as matrices. -/
theorem invSqrt_mul_invSqrt (Q : PosDefMatrix n) :
    (Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ) = (Q : Matrix n n ℝ)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← sqrt_mul_sqrt Q, Matrix.mul_assoc (Q.sqrt : Matrix n n ℝ),
    ← Matrix.mul_assoc (Q.sqrt : Matrix n n ℝ) (Q.invSqrt : Matrix n n ℝ),
    sqrt_mul_invSqrt, Matrix.one_mul, sqrt_mul_invSqrt]

/-- On symmetric tangent matrices `X`, `traceMetric Q X X = frobNormSq (Q^(-1/2) * X * Q^(-1/2))`.
-/
theorem traceMetric_eq_frobNormSq (Q : PosDefMatrix n) {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    traceMetric Q X X =
      frobNormSq ((Q.invSqrt : Matrix n n ℝ) * X * (Q.invSqrt : Matrix n n ℝ)) := by
  have hQt : (Q.invSqrt : Matrix n n ℝ)ᵀ = (Q.invSqrt : Matrix n n ℝ) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Q.invSqrt.prop.1.eq
  have hXt : Xᵀ = X := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hX.eq
  rw [frobNormSq_eq_trace_transpose_mul, traceMetric_def]
  simp only [Matrix.transpose_mul, hQt, hXt]
  rw [← invSqrt_mul_invSqrt Q]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (Q.invSqrt : Matrix n n ℝ)]
  simp only [Matrix.mul_assoc]

/-- The trace metric quadratic form is nonnegative on symmetric tangent matrices. -/
theorem traceMetric_nonneg (Q : PosDefMatrix n) {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    0 ≤ traceMetric Q X X := by
  rw [traceMetric_eq_frobNormSq Q hX]
  exact frobNormSq_nonneg _

/-- The Fisher--Rao metric quadratic form is nonnegative on symmetric tangent matrices. -/
theorem fisherMetric_nonneg (Q : PosDefMatrix n) {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    0 ≤ fisherMetric Q X X :=
  mul_nonneg (by positivity) (traceMetric_nonneg Q hX)

/-- The Fisher--Rao geodesic distance between centered Gaussians with covariances `P` and `Q`:
`d_FR(P, Q) = (1 / √2) * dist P Q`. -/
def fisherDist (P Q : PosDefMatrix n) : ℝ :=
  (1 / Real.sqrt 2) * dist P Q

/-- Unfolding lemma for `fisherDist`. -/
theorem fisherDist_def (P Q : PosDefMatrix n) :
    fisherDist P Q = (1 / Real.sqrt 2) * dist P Q := by
  unfold fisherDist; rfl

/-- The squared Fisher--Rao geodesic distance: `d_FR(P, Q)^2 = (1 / 2) * dist P Q ^ 2`. -/
def fisherDistSq (P Q : PosDefMatrix n) : ℝ :=
  (1 / 2 : ℝ) * dist P Q ^ 2

/-- Unfolding lemma for `fisherDistSq`. -/
theorem fisherDistSq_def (P Q : PosDefMatrix n) :
    fisherDistSq P Q = (1 / 2 : ℝ) * dist P Q ^ 2 := by
  unfold fisherDistSq; rfl

/-- The square of `fisherDist P Q` equals `fisherDistSq P Q`. -/
@[simp]
theorem fisherDist_sq (P Q : PosDefMatrix n) :
    fisherDist P Q ^ 2 = fisherDistSq P Q := by
  rw [fisherDist_def, fisherDistSq_def, mul_pow, one_div, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- Nonnegativity of `fisherDist`. -/
theorem fisherDist_nonneg (P Q : PosDefMatrix n) : 0 ≤ fisherDist P Q :=
  mul_nonneg (by positivity) dist_nonneg

/-- `fisherDist P P = 0`. -/
@[simp]
theorem fisherDist_self (P : PosDefMatrix n) : fisherDist P P = 0 := by
  rw [fisherDist_def, dist_self, mul_zero]

/-- Symmetry of `fisherDist`. -/
theorem fisherDist_comm (P Q : PosDefMatrix n) : fisherDist P Q = fisherDist Q P := by
  rw [fisherDist_def, fisherDist_def, dist_comm]

/-- Triangle inequality for `fisherDist`. -/
theorem fisherDist_triangle (P Q R : PosDefMatrix n) :
    fisherDist P R ≤ fisherDist P Q + fisherDist Q R := by
  rw [fisherDist_def, fisherDist_def, fisherDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle P Q R) (by positivity)

/-- Definiteness of `fisherDist`: `fisherDist P Q = 0 ↔ P = Q`. -/
theorem fisherDist_eq_zero_iff (P Q : PosDefMatrix n) : fisherDist P Q = 0 ↔ P = Q := by
  have hpos : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [fisherDist_def, mul_eq_zero, or_iff_right_of_imp (fun h ↦ (hpos h).elim), dist_eq_zero]

/-- Congruence invariance of the Fisher--Rao distance under `Q ↦ Aᵀ * Q * A`. -/
theorem fisherDist_congr (A : Matrix n n ℝ) (hA : IsUnit A) (P Q : PosDefMatrix n) :
    fisherDist (congr A hA P) (congr A hA Q) = fisherDist P Q := by
  rw [fisherDist_def, fisherDist_def, dist_congr]

/-- Inversion invariance of the Fisher--Rao distance. -/
theorem fisherDist_inv (P Q : PosDefMatrix n) : fisherDist P⁻¹ Q⁻¹ = fisherDist P Q := by
  rw [fisherDist_def, fisherDist_def, dist_inv]

/-- The matrix `P^(-1/2) * Q * P^(-1/2)` is symmetric positive definite. -/
theorem posDef_invSqrt_mul_mul_invSqrt (P Q : PosDefMatrix n) :
    ((P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ)).PosDef := by
  simpa only [P.invSqrt.prop.1.eq] using
    Q.prop.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit P.invSqrt.prop.isUnit)

/-- Spectral formula for the squared Fisher--Rao distance in terms of eigenvalues of
`P^(-1/2) * Q * P^(-1/2)`. -/
theorem fisherDistSq_eq_half_sum_sq_log_eigenvalues (P Q : PosDefMatrix n) :
    fisherDistSq P Q =
      (1 / 2 : ℝ) * ∑ i, Real.log ((posDef_invSqrt_mul_mul_invSqrt P Q).1.eigenvalues i) ^ 2 := by
  let M : PosDefMatrix n :=
    ⟨(P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ),
      posDef_invSqrt_mul_mul_invSqrt P Q⟩
  have hdist : dist P Q = dist M 1 := by
    rw [dist_def, dist_one_right_eq_frobNorm]
    rfl
  rw [fisherDistSq_def, hdist, dist_one_right M,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Similarity invariance of the characteristic polynomial:
`charpoly (P⁻¹ * Q) = charpoly (P^(-1/2) * Q * P^(-1/2))`. -/
theorem charpoly_inv_mul_eq (P Q : PosDefMatrix n) :
    ((P : Matrix n n ℝ)⁻¹ * (Q : Matrix n n ℝ)).charpoly =
      ((P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) *
        (P.invSqrt : Matrix n n ℝ)).charpoly := by
  rw [Matrix.charpoly_mul_comm, ← invSqrt_mul_invSqrt P, ← Matrix.mul_assoc,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]

/-- Spectral formula for the squared Fisher--Rao distance in terms of the characteristic roots
of `P⁻¹ * Q`. -/
theorem fisherDistSq_eq_half_sum_sq_log_inv_mul (P Q : PosDefMatrix n) :
    fisherDistSq P Q =
      (1 / 2 : ℝ) *
        ((((P : Matrix n n ℝ)⁻¹ * (Q : Matrix n n ℝ)).charpoly.roots).map
          (fun r ↦ Real.log r ^ 2)).sum := by
  have hroots := (posDef_invSqrt_mul_mul_invSqrt P Q).1.roots_charpoly_eq_eigenvalues
  rw [fisherDistSq_eq_half_sum_sq_log_eigenvalues, charpoly_inv_mul_eq, hroots, Multiset.map_map]
  congr 1

/-- If `charpoly (P⁻¹ * Q) = ∏ i, (X - C (μ i))`, then
`fisherDistSq P Q = (1 / 2) * ∑ i, log (μ i) ^ 2`. -/
theorem fisherDistSq_eq_half_sum_sq_log_of_charpoly_eq (P Q : PosDefMatrix n) {μ : n → ℝ}
    (hcp : ((P : Matrix n n ℝ)⁻¹ * (Q : Matrix n n ℝ)).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C (μ i))) :
    fisherDistSq P Q = (1 / 2 : ℝ) * ∑ i : n, Real.log (μ i) ^ 2 := by
  have hprod : (∏ i : n, (Polynomial.X - Polynomial.C (μ i))) =
      ((Finset.univ.val.map μ).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]
    rfl
  rw [fisherDistSq_eq_half_sum_sq_log_inv_mul, hcp, hprod,
    Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  congr 1

/-- Constant Fisher--Rao geodesic speed:
`g_{γ(t)}^{FR}(γ'(t), γ'(t)) = d_FR(P, Q)^2` for all `t : ℝ`. -/
theorem fisherMetric_geodesic_speed (P Q : PosDefMatrix n) (t : ℝ) :
    fisherMetric (geodesic P Q t)
      (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t)
      (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t) =
      fisherDistSq P Q := by
  rw [fisherMetric_def, geodesic_speed, fisherDistSq_def]

end FisherRaoSPD

/-! ### 3. Determinant Along Geodesics -/

section GeodesicDeterminant

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Determinant log-linearity along affine-invariant geodesics**:
`det (geodesic P Q t) = (det P) ^ (1 - t) * (det Q) ^ t` for every `t : ℝ`. -/
theorem det_geodesic (P Q : PosDefMatrix n) (t : ℝ) :
    (geodesic P Q t : Matrix n n ℝ).det =
      (P : Matrix n n ℝ).det ^ (1 - t) * (Q : Matrix n n ℝ).det ^ t := by
  open scoped Matrix.Norms.L2Operator in
  · let M : Matrix n n ℝ :=
      (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
        (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
    let H : Matrix n n ℝ := cfc Real.log M
    have hM : M.PosDef := posDef_invSqrt_mul_mul_invSqrt P Q
    have hP_sqrt :
        ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)).det * ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ)).det =
          (P : Matrix n n ℝ).det := by
      rw [← Matrix.det_mul, ← coe_sqrt, sqrt_mul_sqrt]
    have hM_det : M.det = (P : Matrix n n ℝ).det⁻¹ * (Q : Matrix n n ℝ).det := by
      have hinv_det :
          ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))).det *
              ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))).det =
            (P : Matrix n n ℝ).det⁻¹ := by
        rw [← Matrix.det_mul, ← coe_invSqrt, invSqrt_mul_invSqrt, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv']
      change ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
        (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))).det = _
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hinv_det]
    have hexp_H : Real.exp H.trace = M.det := by
      rw [Real.exp_eq_exp_ℝ, ← Matrix.det_exp, hM.exp_cfc_log]
    have hlogM : Real.log M.det = H.trace := by
      rw [← hexp_H, Real.log_exp]
    have hexp_tH : (NormedSpace.exp (t • H)).det = M.det ^ t := by
      rw [Matrix.det_exp, Matrix.trace_smul, smul_eq_mul, ← Real.exp_eq_exp_ℝ, ← hlogM,
        mul_comm, ← Real.rpow_def_of_pos hM.det_pos]
    rw [coe_geodesic]
    change ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * NormedSpace.exp (t • H) *
      (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)).det = _
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hP_sqrt, hexp_tH, hM_det,
      Real.mul_rpow (inv_nonneg.mpr P.prop.det_pos.le) Q.prop.det_pos.le,
      Real.inv_rpow P.prop.det_pos.le, ← Real.rpow_neg P.prop.det_pos.le, ← mul_assoc]
    conv_lhs =>
      lhs
      lhs
      rw [← Real.rpow_one (P : Matrix n n ℝ).det]
    rw [← Real.rpow_add P.prop.det_pos, sub_eq_add_neg]

/-- Constant determinant along geodesics joining matrices of equal determinant. -/
theorem det_geodesic_eq_of_det_eq {P Q : PosDefMatrix n}
    (hdet : (P : Matrix n n ℝ).det = (Q : Matrix n n ℝ).det) (t : ℝ) :
    (geodesic P Q t : Matrix n n ℝ).det = (P : Matrix n n ℝ).det := by
  rw [det_geodesic, ← hdet, ← Real.rpow_add P.prop.det_pos]
  simp

end GeodesicDeterminant

/-! ### 4. Geodesic Length Minimality on `PosDefMatrix n` -/

section GeodesicLengthMinimality

open Matrix

private lemma continuous_frobNorm {n : Type*} [Fintype n] :
    Continuous (frobNorm : Matrix n n ℝ → ℝ) := by
  have hfun : (frobNorm : Matrix n n ℝ → ℝ) = fun A ↦ √(Aᵀ * A).trace := by
    funext A
    rw [frobNorm_def, frobNormSq_eq_trace_transpose_mul]
  rw [hfun]
  exact Real.continuous_sqrt.comp
    (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_trace

private lemma frobNorm_smul_real {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  have hsq : frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
    rw [frobNormSq_def, frobNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (c * A i j) ^ 2 = c ^ 2 * A i j ^ 2
    ring
  rw [frobNorm_def, frobNorm_def, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma clm_comp_hasDerivWithinAt {F G : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousSMul ℝ G]
    (L : F →L[ℝ] G) {f : ℝ → F} {f' : F} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun u ↦ L (f u)) (L f') s t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_iff_isLittleOTVS] at hf ⊢
  have hsub : (fun x' ↦ L (f x') - L (f t) -
      (ContinuousLinearMap.toSpanSingleton ℝ (L f')) (x' - t)) =
      fun x' ↦ L (f x' - f t - (ContinuousLinearMap.toSpanSingleton ℝ f') (x' - t)) := by
    funext x'
    simp [map_sub, map_smul]
  rw [hsub]
  exact L.isBigOTVS_comp.trans_isLittleOTVS hf

private lemma isHermitian_derivWithin_posDef {n : Type*} {a b : ℝ} (hab : a < b)
    {γ : ℝ → PosDefMatrix n} {γ' : ℝ → Matrix n n ℝ}
    (hγ_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ (γ s : Matrix n n ℝ)) (γ' t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : (γ' t).IsHermitian := by
  rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  let e_ij : Matrix n n ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun A ↦ A i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_id.matrix_elem i j }
  let e_ji : Matrix n n ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun A ↦ A j i
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_id.matrix_elem j i }
  have hij : HasDerivWithinAt (fun s ↦ (γ s : Matrix n n ℝ) i j) ((γ' t) i j) (Icc a b) t :=
    clm_comp_hasDerivWithinAt e_ij (hγ_deriv t ht)
  have hji : HasDerivWithinAt (fun s ↦ (γ s : Matrix n n ℝ) j i) ((γ' t) j i) (Icc a b) t :=
    clm_comp_hasDerivWithinAt e_ji (hγ_deriv t ht)
  have heq : (fun s ↦ (γ s : Matrix n n ℝ) j i) = fun s ↦ (γ s : Matrix n n ℝ) i j := by
    funext s
    have hsym : ((γ s : Matrix n n ℝ))ᵀ = (γ s : Matrix n n ℝ) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (γ s).prop.1.eq
    exact congr_fun (congr_fun hsym i) j
  have hji' : HasDerivWithinAt (fun s ↦ (γ s : Matrix n n ℝ) i j) ((γ' t) j i) (Icc a b) t :=
    heq ▸ hji
  have hud := uniqueDiffOn_Icc hab t ht
  exact (hji'.derivWithin hud).symm.trans (hij.derivWithin hud)

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_inv_posDefMatrix :
    Continuous (Inv.inv : PosDefMatrix n → PosDefMatrix n) :=
  continuous_iff_continuousAt.mpr fun P ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {Q} hQ ↦ by
      simpa only [dist_inv] using hQ⟩

private lemma hasDerivWithinAt_cfc_log_conj {γ : ℝ → PosDefMatrix n} {γ' : ℝ → Matrix n n ℝ}
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hγ : HasDerivWithinAt (fun u ↦ (γ u : Matrix n n ℝ)) (γ' t) s t) :
    HasDerivWithinAt
      (fun u ↦ cfc Real.log (((γ t).invSqrt : Matrix n n ℝ) * (γ u : Matrix n n ℝ) *
        ((γ t).invSqrt : Matrix n n ℝ)))
      (((γ t).invSqrt : Matrix n n ℝ) * γ' t * ((γ t).invSqrt : Matrix n n ℝ)) s t := by
  open scoped Matrix.Norms.L2Operator in
  · let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
    let R_inv_h : Matrix n n ℝ := ((γ t).invSqrt : Matrix n n ℝ)
    let M : ℝ → Matrix n n ℝ := fun u ↦ R_inv_h * (γ u : Matrix n n ℝ) * R_inv_h
    have hM_t : M t = 1 := by
      change R_inv_h * (γ t : Matrix n n ℝ) * R_inv_h = 1
      calc
        R_inv_h * (γ t : Matrix n n ℝ) * R_inv_h
            = R_inv_h * ((γ t).sqrt : Matrix n n ℝ) * ((γ t).sqrt : Matrix n n ℝ) * R_inv_h := by
              rw [← sqrt_mul_sqrt (γ t)]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [invSqrt_mul_sqrt, Matrix.one_mul, sqrt_mul_invSqrt]
    have hM_deriv : HasDerivWithinAt M (R_inv_h * γ' t * R_inv_h) s t := by
      let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
        ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) R_inv_h R_inv_h
      exact L.hasFDerivAt.comp_hasDerivWithinAt t hγ
    have hexp0 := TauCeti.hasStrictFDerivAt_exp (𝕂 := ℝ) (0 : Matrix n n ℝ)
    rw [TauCeti.expFDeriv_zero] at hexp0
    have hexp : HasStrictFDerivAt (NormedSpace.exp : Matrix n n ℝ → Matrix n n ℝ)
        (ContinuousLinearEquiv.refl ℝ (Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ) 0 :=
      hexp0
    let g := hexp.localInverse _ _ 0
    have hg_deriv := hexp.to_localInverse.hasFDerivAt
    rw [NormedSpace.exp_zero, ← hM_t] at hg_deriv
    have hM_pos : ∀ u, (M u).PosDef := fun u ↦ posDef_invSqrt_mul_mul_invSqrt (γ t) (γ u)
    have hlog_cont : ContinuousWithinAt (fun u ↦ cfc Real.log (M u)) s t :=
      ((Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℝ) (k := 0)).continuousOn.continuousWithinAt
        (hM_pos t)).comp hM_deriv.continuousWithinAt fun u _ ↦ hM_pos u
    have hlog_t : cfc Real.log (M t) = 0 := by
      rw [hM_t, ← NormedSpace.exp_zero (𝔸 := Matrix n n ℝ)]
      exact Matrix.IsHermitian.cfc_log_exp Matrix.isHermitian_zero
    have hev : (fun u ↦ cfc Real.log (M u)) =ᶠ[𝓝[s] t] fun u ↦ g (M u) := by
      have h1 : ∀ᶠ u in 𝓝[s] t,
          g (NormedSpace.exp (cfc Real.log (M u))) = cfc Real.log (M u) :=
        hlog_cont.tendsto.eventually (by rw [hlog_t]; exact hexp.eventually_left_inverse)
      exact h1.mono fun u hu ↦ by
        dsimp only
        rw [← hu, (hM_pos u).exp_cfc_log]
    have hcomp := hg_deriv.comp_hasDerivWithinAt t hM_deriv
    simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.id_apply] at hcomp
    exact hcomp.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin ht)

private lemma eventually_dist_le_sqrt_traceMetric_mul {a b : ℝ} (hab : a < b)
    {γ : ℝ → PosDefMatrix n} {γ' : ℝ → Matrix n n ℝ}
    (hγ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ (γ s : Matrix n n ℝ)) (γ' t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc a b, |s - t| < δ →
      dist (γ t) (γ s) ≤ (√(traceMetric (γ t) (γ' t) (γ' t)) + ε) * |s - t| := by
  open scoped Matrix.Norms.L2Operator in
  · let R_inv_h : Matrix n n ℝ := ((γ t).invSqrt : Matrix n n ℝ)
    let F : ℝ → Matrix n n ℝ :=
      fun u ↦ cfc Real.log (R_inv_h * (γ u : Matrix n n ℝ) * R_inv_h)
    let F' : Matrix n n ℝ := R_inv_h * γ' t * R_inv_h
    have hF : HasDerivWithinAt F F' (Icc a b) t :=
      hasDerivWithinAt_cfc_log_conj ht (hγ_deriv t ht)
    have hFt : F t = 0 := by
      have h1 : R_inv_h * (γ t : Matrix n n ℝ) * R_inv_h = 1 := by
        calc
          R_inv_h * (γ t : Matrix n n ℝ) * R_inv_h
              = R_inv_h * ((γ t).sqrt : Matrix n n ℝ) *
                  ((γ t).sqrt : Matrix n n ℝ) * R_inv_h := by
                rw [← sqrt_mul_sqrt (γ t)]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [invSqrt_mul_sqrt, Matrix.one_mul, sqrt_mul_invSqrt]
      change cfc Real.log (R_inv_h * (γ t : Matrix n n ℝ) * R_inv_h) = 0
      rw [h1, ← NormedSpace.exp_zero (𝔸 := Matrix n n ℝ)]
      exact Matrix.IsHermitian.cfc_log_exp Matrix.isHermitian_zero
    have hF'_norm : frobNorm F' = √(traceMetric (γ t) (γ' t) (γ' t)) := by
      rw [traceMetric_eq_frobNormSq (γ t) (isHermitian_derivWithin_posDef hab hγ_deriv ht),
        frobNorm_def]
    have htend : Tendsto (fun s ↦ frobNorm (slope F t s)) (𝓝[Icc a b \ {t}] t)
        (𝓝 (frobNorm F')) :=
      (continuous_frobNorm.tendsto F').comp (hasDerivWithinAt_iff_tendsto_slope.mp hF)
    rw [hF'_norm] at htend
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
    refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
    by_cases hst : s = t
    · subst hst; simp
    · have hs_mem : s ∈ Icc a b \ {t} := ⟨hs, hst⟩
      have hslope_dist := hδ hs_mem (by simpa only [Real.dist_eq] using hdist)
      rw [Real.dist_eq] at hslope_dist
      have hslope_le : frobNorm (slope F t s) ≤ √(traceMetric (γ t) (γ' t) (γ' t)) + ε := by
        linarith [(abs_lt.mp hslope_dist).2]
      have hslope_eq : frobNorm (slope F t s) = |s - t|⁻¹ * dist (γ t) (γ s) := by
        rw [slope_def_module, hFt, sub_zero, frobNorm_smul_real, abs_inv, dist_def, ← coe_invSqrt]
      have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
      rw [hslope_eq] at hslope_le
      calc
        dist (γ t) (γ s) = |s - t| * (|s - t|⁻¹ * dist (γ t) (γ s)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        _ ≤ |s - t| * (√(traceMetric (γ t) (γ' t) (γ' t)) + ε) :=
          mul_le_mul_of_nonneg_left hslope_le hpos.le
        _ = (√(traceMetric (γ t) (γ' t) (γ' t)) + ε) * |s - t| := mul_comm _ _

/-- **Geodesic length minimality on `PosDefMatrix n` (trace metric)**: for any `a ≤ b` and any
`C^1` curve `γ : ℝ → PosDefMatrix n` on `[a, b]`,
`dist (γ a) (γ b) ≤ ∫ t in a..b, √(traceMetric (γ t) (γ' t) (γ' t))`. -/
theorem dist_le_integral_sqrt_traceMetric {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → PosDefMatrix n} {γ' : ℝ → Matrix n n ℝ}
    (hγ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ (γ s : Matrix n n ℝ)) (γ' t) (Icc a b) t)
    (hγ'_cont : ContinuousOn γ' (Icc a b)) :
    dist (γ a) (γ b) ≤ ∫ t in a..b, √(traceMetric (γ t) (γ' t) (γ' t)) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  let v : ℝ → ℝ := fun t ↦ √(traceMetric (γ t) (γ' t) (γ' t))
  have hγ_coe_cont : ContinuousOn (fun s ↦ (γ s : Matrix n n ℝ)) (Icc a b) := by
    open scoped Matrix.Norms.L2Operator in
    exact fun t ht ↦ (hγ_deriv t ht).continuousWithinAt
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    isEmbedding_coe.continuousOn_iff.mpr hγ_coe_cont
  have hγ_inv_cont : ContinuousOn (fun s ↦ ((γ s)⁻¹ : Matrix n n ℝ)) (Icc a b) := by
    have h1 : ContinuousOn (fun s ↦ (γ s)⁻¹) (Icc a b) :=
      continuous_inv_posDefMatrix.comp_continuousOn hγ_cont
    exact isEmbedding_coe.continuous.comp_continuousOn h1
  have hv_cont : ContinuousOn v (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict] at hγ_inv_cont hγ'_cont ⊢
    have htr : Continuous fun t : Icc a b ↦
        traceMetric (γ t) (γ' t) (γ' t) := by
      simp_rw [traceMetric_def, ← coe_inv]
      exact (((hγ_inv_cont.matrix_mul hγ'_cont).matrix_mul hγ_inv_cont).matrix_mul
        hγ'_cont).matrix_trace
    exact Real.continuous_sqrt.comp htr
  have hv_int : IntervalIntegrable v MeasureTheory.volume a b :=
    hv_cont.intervalIntegrable_of_Icc hab
  let I : ℝ → ℝ := fun s ↦ ∫ u in a..s, v u
  have hI_cont : ContinuousOn I (Icc a b) := by
    have h1 : MeasureTheory.IntegrableOn v (uIcc a b) MeasureTheory.volume := by
      rw [uIcc_of_le hab]
      exact hv_cont.integrableOn_Icc
    simpa only [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval h1
  have hε_bound : ∀ ε : ℝ, 0 < ε → dist (γ a) (γ b) ≤ I b + ε * (b - a) := by
    intro ε hε
    let S : Set ℝ := { s ∈ Icc a b | dist (γ a) (γ s) ≤ I s + ε * (s - a) }
    have ha_mem : a ∈ S := by
      refine ⟨left_mem_Icc.mpr hab, ?_⟩
      simp [I]
    have hS_ne : S.Nonempty := ⟨a, ha_mem⟩
    have hS_bdd : BddAbove S := ⟨b, fun s hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := by
      have hdist_cont : ContinuousOn (fun s ↦ dist (γ a) (γ s)) (Icc a b) :=
        (continuous_const.dist continuous_id).comp_continuousOn hγ_cont
      have hdiff_cont : ContinuousOn (fun s ↦ I s + ε * (s - a) - dist (γ a) (γ s)) (Icc a b) :=
        (hI_cont.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
          hdist_cont
      have hS_eq : S = Icc a b ∩ (fun s ↦ I s + ε * (s - a) - dist (γ a) (γ s)) ⁻¹' Ici 0 := by
        ext s
        simp [S, sub_nonneg]
      rw [hS_eq]
      exact hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let c := sSup S
    have hc_mem : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hc_Icc : c ∈ Icc a b := hc_mem.1
    have hc_bound : dist (γ a) (γ c) ≤ I c + ε * (c - a) := hc_mem.2
    have hcb : c = b := by
      by_contra hne
      have hcb_lt : c < b := lt_of_le_of_ne hc_Icc.2 hne
      obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ :=
        eventually_dist_le_sqrt_traceMetric_mul hab_lt hγ_deriv hc_Icc (half_pos hε)
      obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ :=
        Metric.continuousWithinAt_iff.mp (hv_cont c hc_Icc) (ε / 2) (half_pos hε)
      let s : ℝ := (c + min b (c + min δ₁ δ₂)) / 2
      have hmin_gt : c < min b (c + min δ₁ δ₂) := lt_min hcb_lt (by linarith [lt_min hδ₁ hδ₂])
      have hcs : c < s := by dsimp only [s]; linarith
      have hs_lt : s < min b (c + min δ₁ δ₂) := by dsimp only [s]; linarith
      have hsb : s ≤ b := (hs_lt.trans_le (min_le_left _ _)).le
      have hs_Icc : s ∈ Icc a b := ⟨hc_Icc.1.trans hcs.le, hsb⟩
      have hs_d1 : |s - c| < δ₁ := by
        rw [abs_of_pos (sub_pos.mpr hcs)]
        have hs1 := hs_lt.trans_le (min_le_right _ _)
        linarith [min_le_left δ₁ δ₂]
      have hs_d2 : |s - c| < δ₂ := by
        rw [abs_of_pos (sub_pos.mpr hcs)]
        have hs1 := hs_lt.trans_le (min_le_right _ _)
        linarith [min_le_right δ₁ δ₂]
      have hdist_cs : dist (γ c) (γ s) ≤ (v c + ε / 2) * (s - c) := by
        have h1 := hδ₁_prop s hs_Icc hs_d1
        rwa [abs_of_pos (sub_pos.mpr hcs)] at h1
      have hv_low : ∀ u ∈ Icc c s, v c - ε / 2 ≤ v u := by
        intro u hu
        have hu_Icc : u ∈ Icc a b := ⟨hc_Icc.1.trans hu.1, hu.2.trans hsb⟩
        have hu_dist : dist u c < δ₂ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
          linarith [hu.2, abs_of_pos (sub_pos.mpr hcs)]
        have hvd := hδ₂_prop hu_Icc hu_dist
        rw [Real.dist_eq] at hvd
        linarith [(abs_lt.mp hvd).1]
      have hv_ac : IntervalIntegrable v MeasureTheory.volume a c :=
        hv_int.mono_set
          (by rw [uIcc_of_le hc_Icc.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hc_Icc.2)
      have hv_cs : IntervalIntegrable v MeasureTheory.volume c s :=
        hv_int.mono_set
          (by rw [uIcc_of_le hcs.le, uIcc_of_le hab]; exact Icc_subset_Icc hc_Icc.1 hsb)
      have hI_diff : (v c - ε / 2) * (s - c) ≤ I s - I c := by
        have hmono : ∫ _u in c..s, (v c - ε / 2) ≤ ∫ u in c..s, v u :=
          intervalIntegral.integral_mono_on hcs.le intervalIntegrable_const hv_cs hv_low
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
        have hadd : I c + ∫ u in c..s, v u = I s :=
          intervalIntegral.integral_add_adjacent_intervals hv_ac hv_cs
        linarith
      have hs_mem : s ∈ S := by
        refine ⟨hs_Icc, ?_⟩
        calc
          dist (γ a) (γ s) ≤ dist (γ a) (γ c) + dist (γ c) (γ s) := dist_triangle _ _ _
          _ ≤ (I c + ε * (c - a)) + (v c + ε / 2) * (s - c) := add_le_add hc_bound hdist_cs
          _ = (I c + ε * (c - a)) + ((v c - ε / 2) * (s - c) + ε * (s - c)) := by ring
          _ ≤ (I c + ε * (c - a)) + ((I s - I c) + ε * (s - c)) := by linarith
          _ = I s + ε * (s - a) := by ring
      exact not_le_of_gt hcs (le_csSup hS_bdd hs_mem)
    simpa only [hcb] using hc_bound
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < dist (γ a) (γ b) - I b := sub_pos.mpr hlt
  let ε : ℝ := (dist (γ a) (γ b) - I b) / (2 * (b - a))
  have hε : 0 < ε := div_pos hdiff (mul_pos two_pos (sub_pos.mpr hab_lt))
  have hb := hε_bound ε hε
  have hmul : ε * (b - a) = (dist (γ a) (γ b) - I b) / 2 := by
    dsimp only [ε]
    field_simp [(sub_pos.mpr hab_lt).ne']
  linarith

/-- **Geodesic length minimality on `PosDefMatrix n` (Fisher--Rao metric)**: for any `a ≤ b` and
any `C^1` curve `γ : ℝ → PosDefMatrix n` on `[a, b]`,
`fisherDist (γ a) (γ b) ≤ ∫ t in a..b, √(fisherMetric (γ t) (γ' t) (γ' t))`. -/
theorem fisherDist_le_integral_sqrt_fisherMetric {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → PosDefMatrix n} {γ' : ℝ → Matrix n n ℝ}
    (hγ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ (γ s : Matrix n n ℝ)) (γ' t) (Icc a b) t)
    (hγ'_cont : ContinuousOn γ' (Icc a b)) :
    fisherDist (γ a) (γ b) ≤ ∫ t in a..b, √(fisherMetric (γ t) (γ' t) (γ' t)) := by
  have hmain := dist_le_integral_sqrt_traceMetric hab hγ_deriv hγ'_cont
  have hscale : (1 / Real.sqrt 2) * ∫ t in a..b, √(traceMetric (γ t) (γ' t) (γ' t)) =
      ∫ t in a..b, √(fisherMetric (γ t) (γ' t) (γ' t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [fisherMetric_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [fisherDist_def, ← hscale]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

/-- **Geodesic length minimality for `Matrix n n ℝ`-valued positive definite curves**:
if `γ : ℝ → Matrix n n ℝ` has `(γ t).PosDef` on `[a, b]` and derivative `γ'` on `[a, b]`, then
`dist ⟨γ a, _⟩ ⟨γ b, _⟩ ≤ ∫ t in a..b, √(((γ t)⁻¹ * γ' t * (γ t)⁻¹ * γ' t).trace)`. -/
theorem dist_le_integral_sqrt_traceMetric_of_posDef {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → Matrix n n ℝ}
    (hγ_pos : ∀ t ∈ Icc a b, (γ t).PosDef)
    (hγ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (hγ'_cont : ContinuousOn γ' (Icc a b)) :
    dist (⟨γ a, hγ_pos a (left_mem_Icc.mpr hab)⟩ : PosDefMatrix n)
        (⟨γ b, hγ_pos b (right_mem_Icc.mpr hab)⟩ : PosDefMatrix n) ≤
      ∫ t in a..b, √(((γ t)⁻¹ * γ' t * (γ t)⁻¹ * γ' t).trace) := by
  let γ_pd : ℝ → PosDefMatrix n := fun t ↦
    if h : t ∈ Icc a b then ⟨γ t, hγ_pos t h⟩ else 1
  have hγ_pd_coe : EqOn (fun s ↦ (γ_pd s : Matrix n n ℝ)) γ (Icc a b) := by
    intro s hs
    simp only [γ_pd, hs, ↓reduceDIte, coe_mk]
  have hderiv_pd : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ (γ_pd s : Matrix n n ℝ)) (γ' t) (Icc a b) t := by
    intro t ht
    open scoped Matrix.Norms.L2Operator in
    exact (hγ_deriv t ht).congr hγ_pd_coe (hγ_pd_coe ht)
  have ha_eq : γ_pd a = ⟨γ a, hγ_pos a (left_mem_Icc.mpr hab)⟩ := by
    ext1; exact hγ_pd_coe (left_mem_Icc.mpr hab)
  have hb_eq : γ_pd b = ⟨γ b, hγ_pos b (right_mem_Icc.mpr hab)⟩ := by
    ext1; exact hγ_pd_coe (right_mem_Icc.mpr hab)
  have hmain := dist_le_integral_sqrt_traceMetric hab hderiv_pd hγ'_cont
  rw [ha_eq, hb_eq] at hmain
  refine hmain.trans_eq (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [uIcc_of_le hab] at ht
  simp only [traceMetric_def, hγ_pd_coe ht]

/-- **Fisher--Rao geodesic length minimality for `Matrix n n ℝ`-valued positive definite curves**:
`fisherDist ⟨γ a, _⟩ ⟨γ b, _⟩ ≤ ∫ t in a..b, √((1 / 2) * ((γ t)⁻¹ * γ' t * (γ t)⁻¹ * γ' t).trace)`.
-/
theorem fisherDist_le_integral_sqrt_fisherMetric_of_posDef {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → Matrix n n ℝ}
    (hγ_pos : ∀ t ∈ Icc a b, (γ t).PosDef)
    (hγ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (hγ'_cont : ContinuousOn γ' (Icc a b)) :
    fisherDist ⟨γ a, hγ_pos a (left_mem_Icc.mpr hab)⟩
        ⟨γ b, hγ_pos b (right_mem_Icc.mpr hab)⟩ ≤
      ∫ t in a..b, √((1 / 2 : ℝ) * ((γ t)⁻¹ * γ' t * (γ t)⁻¹ * γ' t).trace) := by
  have hmain := dist_le_integral_sqrt_traceMetric_of_posDef hab hγ_pos hγ_deriv hγ'_cont
  have hscale :
      (1 / Real.sqrt 2) * ∫ t in a..b, √(((γ t)⁻¹ * γ' t * (γ t)⁻¹ * γ' t).trace) =
        ∫ t in a..b, √((1 / 2 : ℝ) * ((γ t)⁻¹ * γ' t * (γ t)⁻¹ * γ' t).trace) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_div (by norm_num),
      Real.sqrt_one]
  rw [fisherDist_def, ← hscale]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

/-- Derivative of the affine-invariant geodesic `t ↦ (geodesic P Q t : Matrix n n ℝ)`. -/
theorem hasDerivAt_geodesic (P Q : PosDefMatrix n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ))
      ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) *
        (NormedSpace.exp (t • cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) *
          (Q : Matrix n n ℝ) * (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))) *
          cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
            (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))) *
        (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) t := by
  open scoped Matrix.Norms.L2Operator in
  · let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
    let H := cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
      (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
    simpa only [coe_geodesic] using
      ((hasDerivAt_exp_smul_const H t).const_mul ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ))).mul_const
        ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ))

/-- The affine-invariant geodesic achieves exact equality in `dist_le_integral_sqrt_traceMetric`.
-/
theorem integral_sqrt_traceMetric_geodesic (P Q : PosDefMatrix n) :
    ∫ t in (0 : ℝ)..1, √(traceMetric (geodesic P Q t)
        (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t)
        (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t)) = dist P Q := by
  have hcongr : ∀ t : ℝ, √(traceMetric (geodesic P Q t)
      (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t)
      (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t)) = dist P Q := fun t ↦ by
    rw [geodesic_speed, Real.sqrt_sq dist_nonneg]
  simp_rw [hcongr]
  simp

/-- The affine-invariant geodesic achieves exact equality in
`fisherDist_le_integral_sqrt_fisherMetric`. -/
theorem integral_sqrt_fisherMetric_geodesic (P Q : PosDefMatrix n) :
    ∫ t in (0 : ℝ)..1, √(fisherMetric (geodesic P Q t)
        (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t)
        (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t)) = fisherDist P Q := by
  have hcongr : ∀ t : ℝ, √(fisherMetric (geodesic P Q t)
      (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t)
      (deriv (fun s : ℝ ↦ (geodesic P Q s : Matrix n n ℝ)) t)) = fisherDist P Q := fun t ↦ by
    rw [fisherMetric_geodesic_speed, ← fisherDist_sq, Real.sqrt_sq (fisherDist_nonneg P Q)]
  simp_rw [hcongr]
  simp

end GeodesicLengthMinimality

/-! ### 5. Nontrivial Witnesses on `PosDefMatrix (Fin 2)` -/

section Witnesses

open Matrix

/-- Concrete witness on `PosDefMatrix (Fin 2)`: `diag(exp 2, 1)` has Fisher--Rao distance `√2`
from `1` and squared distance `2`. -/
theorem witness_fisherDist_diag_exp_two :
    let P : PosDefMatrix (Fin 2) :=
      ⟨diagonal ![Real.exp 2, 1], PosDef.diagonal fun i ↦ by
        fin_cases i <;> simp [Real.exp_pos]⟩
    fisherDist P 1 = Real.sqrt 2 ∧ fisherDistSq P 1 = 2 := by
  intro P
  have hdist : dist P 1 = 2 := by
    rw [dist_one_right_eq_frobNorm, coe_mk]
    have hexp : diagonal ![Real.exp 2, 1] =
        NormedSpace.exp (diagonal (![2, 0] : Fin 2 → ℝ)) := by
      rw [Matrix.exp_diagonal]
      congr 1
      ext i
      fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
    rw [hexp, IsHermitian.cfc_log_exp
      (isHermitian_diagonal_of_self_adjoint ![2, 0] (IsSelfAdjoint.all _)),
      frobNorm_def, frobNormSq_def]
    simp [Fin.sum_univ_two]
  have hfd : fisherDist P 1 = Real.sqrt 2 := by
    rw [fisherDist_def, hdist]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    linarith
  have hfdsq : fisherDistSq P 1 = 2 := by
    rw [fisherDistSq_def, hdist]
    norm_num
  exact ⟨hfd, hfdsq⟩

/-- Concrete determinant-geodesic witness on `PosDefMatrix (Fin 2)`: along the geodesic from
`diag(exp 2, 1)` to `diag(1, exp 4)`, the midpoint has determinant `exp 3`, while between
equal-determinant endpoints `diag(exp 2, 1)` and `diag(exp 1, exp 1)` the determinant is
constant `exp 2`. -/
theorem witness_det_geodesic_fin_two :
    let P : PosDefMatrix (Fin 2) :=
      ⟨diagonal ![Real.exp 2, 1], PosDef.diagonal fun i ↦ by
        fin_cases i <;> simp [Real.exp_pos]⟩
    let Q₁ : PosDefMatrix (Fin 2) :=
      ⟨diagonal ![1, Real.exp 4], PosDef.diagonal fun i ↦ by
        fin_cases i <;> simp [Real.exp_pos]⟩
    let Q₂ : PosDefMatrix (Fin 2) :=
      ⟨diagonal ![Real.exp 1, Real.exp 1], PosDef.diagonal fun i ↦ by
        fin_cases i <;> simp [Real.exp_pos]⟩
    (geodesic P Q₁ (1 / 2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = Real.exp 3 ∧
      ∀ t : ℝ, (geodesic P Q₂ t : Matrix (Fin 2) (Fin 2) ℝ).det = Real.exp 2 := by
  intro P Q₁ Q₂
  have hP : (P : Matrix (Fin 2) (Fin 2) ℝ).det = Real.exp 2 := by
    simp [P, det_diagonal, Fin.prod_univ_two]
  have hQ1 : (Q₁ : Matrix (Fin 2) (Fin 2) ℝ).det = Real.exp 4 := by
    simp [Q₁, det_diagonal, Fin.prod_univ_two]
  have hQ2 : (Q₂ : Matrix (Fin 2) (Fin 2) ℝ).det = Real.exp 2 := by
    simp [Q₂, det_diagonal, Fin.prod_univ_two, ← Real.exp_add]
    norm_num
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [det_geodesic, hP, hQ1, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    norm_num
  · rw [det_geodesic_eq_of_det_eq (hP.trans hQ2.symm) t, hP]

end Witnesses

end Matrix.PosDefMatrix
