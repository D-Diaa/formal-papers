/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Gaussian.Covariance.GradientNorm
public import PaperLib.Probability.Gaussian.Covariance.Interpolation

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Anisotropic Gaussian Concentration, Tilted MGF Bounds, and Separation Witnesses

This module establishes anisotropic Gaussian moment-generating function bounds, tilted exponential
covariance inequalities, Chernoff concentration inequalities, spectral and coordinate-maximum
specializations, and explicit planar correlation and kernel-degeneracy witnesses on
`multivariateGaussian μ S` for positive-semidefinite covariance matrices `S`:

1. **Variational and diagonal variance identities**: directional second-moment identity, unit-sphere
   variational representation of `maxEigenvalueQuad S`, and coordinate-variance supremum formula for
   `covGradSupSq S coordMax`.
2. **Tilted exponential covariance inequality and sub-Gaussian MGF bounds**: pullback along
   `z ↦ μ + (CFC.sqrt S).toEuclideanLin z` yielding `HasSubgaussianMGF` with proxy
   `covGradSupSq S f`, global exponential and tilted-moment integrability, parametric MGF
   derivative, and `E[(f(X) - E[f(X)]) exp(t f(X))] ≤ t * covGradSupSq S f * E[exp(t f(X))]`.
3. **Anisotropic Gaussian concentration and Chernoff infimum**: degenerate almost-sure constancy
   when `covGradSupSq S f = 0`, quadratic Chernoff infimum evaluation, Markov–Chernoff infimum
   bound, and one-sided and two-sided sub-Gaussian tail bounds.
4. **Spectral weak-second-moment and coordinate-maximum concentration**: isotropic spectral MGF and
   tail bounds governed by `maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2`, and strong
   diagonal-variance MGF, degenerate constancy, and tail bounds for `coordMax`.
5. **Separation, sharpness, and kernel-degeneracy witnesses**: planar correlation matrix
   `planarCorrMatrix ρ` strictly separating `covGradSupSq` (`= 1`) from `maxEigenvalueQuad`
   (`= 1 + ρ`) on `(0, 1)`, exact linear-functional MGF sharpness, and kernel-direction vanishing.

## Main declarations

* `PaperLib.ProbabilityTheory.integral_inner_sub_sq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.maxEigenvalueQuad_eq_sSup_integral_sub_sq`,
  `PaperLib.ProbabilityTheory.covGradSupSq_coordMax_eq_sup_variance`.
* `PaperLib.ProbabilityTheory.hasSubgaussianMGF_multivariateGaussian_sub_integral`,
  `PaperLib.ProbabilityTheory.mgf_multivariateGaussian_sub_integral_le`,
  `PaperLib.ProbabilityTheory.integrable_exp_mul_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.integrable_mul_exp_mul_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.hasDerivAt_mgf_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.covariance_exp_mul_le_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.integral_mul_exp_le_multivariateGaussian_of_integral_eq_zero`.
* `PaperLib.ProbabilityTheory.ae_eq_const_multivariateGaussian_of_covGradSupSq_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_eq_eval_mean_of_covGradSupSq_eq_zero`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_integral_ge_eq_zero_of_covGradSupSq_eq_zero`,
  `PaperLib.ProbabilityTheory.sInf_exp_neg_mul_add_quad_eq`,
  `PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_sInf_mgf`,
  `PaperLib.ProbabilityTheory.measureReal_multivariateGaussian_sub_integral_ge_le`,
  `PaperLib.ProbabilityTheory.measureReal_multivariateGaussian_sub_integral_le_neg_le`,
  `PaperLib.ProbabilityTheory.measureReal_multivariateGaussian_abs_sub_integral_ge_le`.
* `PaperLib.ProbabilityTheory.mgf_sub_integral_le_maxEigenvalueQuad`,
  `PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_maxEigenvalueQuad`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_integral_ge_le_maxEigenvalueQuad`,
  `PaperLib.ProbabilityTheory.mgf_coordMax_sub_integral_le`,
  `PaperLib.ProbabilityTheory.ae_coordMax_eq_of_sup_diag_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_coordMax_eq_of_sup_diag_eq_zero`,
  `PaperLib.ProbabilityTheory.measureReal_coordMax_sub_integral_ge_le`,
  `PaperLib.ProbabilityTheory.measureReal_coordMax_abs_sub_integral_ge_le`.
* `PaperLib.ProbabilityTheory.planarCorrMatrix`,
  `PaperLib.ProbabilityTheory.planarCorrMatrix_def`,
  `PaperLib.ProbabilityTheory.planarCorrMatrix_apply`,
  `PaperLib.ProbabilityTheory.posDef_planarCorrMatrix`,
  `PaperLib.ProbabilityTheory.maxEigenvalueQuad_planarCorrMatrix`,
  `PaperLib.ProbabilityTheory.covGradSupSq_planarCorrMatrix_coordMax`,
  `PaperLib.ProbabilityTheory.exp_neg_sq_div_covGradSupSq_planarCorrMatrix_lt`,
  `PaperLib.ProbabilityTheory.covGradSupSq_inner_left`,
  `PaperLib.ProbabilityTheory.mgf_inner_sub_integral_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.covGradSupSq_comp_inner_eq_zero_of_ker`.

## References

* S. G. Bobkov, F. Götze, and C. Houdré, *On Gaussian and Bernoulli Covariance Representations*,
  Bernoulli 7 (2001), 439–451, doi:10.2307/3318495.
* S. Kwapień, *A Remark on the Median and the Expectation of Convex Functions of Gaussian Vectors*,
  Probability in Banach Spaces, 9, Birkhäuser, 1994, 271–272, doi:10.1007/978-1-4612-0253-0_17.
* K. Tanguy, *Some superconcentration inequalities for extrema of stationary Gaussian processes*,
  Statistics & Probability Letters 106 (2015), 239–246, doi:10.1016/j.spl.2015.07.028.
* S. Chatterjee, *Superconcentration and Related Topics*, Springer, 2014,
  doi:10.1007/978-3-319-03886-5.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
-/

public section

noncomputable section

open EuclideanSpace Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set
  WithLp
open scoped BigOperators ENNReal Gradient MatrixOrder NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Variational and Diagonal Variance Identities on `multivariateGaussian μ S` -/

section VariationalVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under `multivariateGaussian μ S` with positive-semidefinite `S`, the centered directional
second moment `∫ x, ⟪x - μ, u⟫_ℝ ^ 2 ∂multivariateGaussian μ S` equals
`⟪S.toEuclideanLin u, u⟫_ℝ`. -/
theorem integral_inner_sub_sq_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (u : EuclideanSpace ℝ ι) :
    ∫ x, ⟪x - μ, u⟫_ℝ ^ 2 ∂multivariateGaussian μ S = ⟪S.toEuclideanLin u, u⟫_ℝ := by
  have hmean : ∫ x, ⟪u, x⟫_ℝ ∂multivariateGaussian μ S = ⟪u, μ⟫_ℝ := by
    simpa using (innerSL ℝ u).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian μ S))
  have hvar : variance (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫_ℝ) (multivariateGaussian μ S) =
      ⟪S.toEuclideanLin u, u⟫_ℝ := by
    rw [← covariance_self (by fun_prop), ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS, ← Matrix.inner_toEuclideanCLM S u u,
      Matrix.toEuclideanCLM_apply, real_inner_comm]
  rw [← hvar, variance_eq_integral (by fun_prop), hmean]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [← inner_sub_right, real_inner_comm]

/-- Variational representation of `maxEigenvalueQuad S` as the supremum of centered directional
variances `∫ x, ⟪x - μ, u⟫_ℝ ^ 2 ∂multivariateGaussian μ S` over the Euclidean unit sphere. -/
theorem maxEigenvalueQuad_eq_sSup_integral_sub_sq (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    maxEigenvalueQuad S =
      sSup ((fun u : EuclideanSpace ℝ ι ↦ ∫ x, ⟪x - μ, u⟫_ℝ ^ 2 ∂multivariateGaussian μ S) ''
        Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  rw [maxEigenvalueQuad_def]; simp_rw [integral_inner_sub_sq_multivariateGaussian μ hS]

/-- On a nonempty finite index type, `covGradSupSq S coordMax` equals the maximum coordinate
variance `max_i Var(X_i)` under `multivariateGaussian μ S`. -/
theorem covGradSupSq_coordMax_eq_sup_variance [Nonempty ι] (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    covGradSupSq S coordMax =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦
        variance (fun x : EuclideanSpace ℝ ι ↦ x i) (multivariateGaussian μ S)) := by
  rw [covGradSupSq_coordMax_eq_sup_diag hS]; simp_rw [variance_eval_multivariateGaussian hS]

end VariationalVariance

/-! ### 2. Tilted Exponential Covariance Inequality and Centered Sub-Gaussian MGF Bound -/

section TiltedMGF

private lemma multivariateGaussian_eq_map_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussian μ S =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ μ + (CFC.sqrt S).toEuclideanLin z) := by
  simp only [multivariateGaussian, Matrix.toEuclideanCLM_apply]

@[fun_prop]
private lemma measurable_const_add_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) :
    Measurable (fun z : EuclideanSpace ℝ ι ↦ μ + M.toEuclideanLin z) := by
  rw [show (fun z : EuclideanSpace ℝ ι ↦ μ + M.toEuclideanLin z) =
      fun z ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) M z from funext fun _ ↦ by
    rw [Matrix.toEuclideanCLM_apply]]
  fun_prop

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin]

@[fun_prop]
private lemma measurable_gradient_comp_eucl {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (f : EuclideanSpace ℝ ι → ℝ) {φ : α → EuclideanSpace ℝ ι} (hφ : Measurable φ) :
    Measurable (fun a ↦ gradient f (φ a)) :=
  (TauCeti.measurable_gradient f).comp hφ

private lemma gradient_exp_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (t : ℝ) (g : E → ℝ) (y : E) :
    gradient (fun z ↦ Real.exp (t * g z)) y = (t * Real.exp (t * g y)) • gradient g y := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [gradient]
  · by_cases hd : DifferentiableAt ℝ g y
    · have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (t * u)) (t * Real.exp (t * g y)) (g y) := by
        simpa [mul_comm] using ((hasDerivAt_id (g y)).const_mul t).exp
      have hcomp : HasFDerivAt (fun z ↦ Real.exp (t * g z))
          ((t * Real.exp (t * g y)) • fderiv ℝ g y) y :=
        hexp.comp_hasFDerivAt y hd.hasFDerivAt
      rw [gradient, hcomp.fderiv, map_smul, ← gradient]
    · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ Real.exp (t * g z)) y := fun hd' ↦ hd <| by
        rw [show g = fun z ↦ Real.log (Real.exp (t * g z)) * t⁻¹ from funext fun _ ↦ by
          rw [Real.log_exp, mul_comm, inv_mul_cancel_left₀ ht]]
        exact (hd'.log (Real.exp_pos _).ne').mul_const t⁻¹
      rw [gradient_eq_zero_of_not_differentiableAt hd,
        gradient_eq_zero_of_not_differentiableAt hnd, smul_zero]

private lemma abs_symmTrunc_le_abs {α : Type*} (n : ℕ) (f : α → ℝ) (x : α) :
    |symmTrunc n f x| ≤ |f x| := by
  have h := abs_symmTrunc_sub_le n (fun b : Bool ↦ bif b then f x else 0) true false
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have htrue : symmTrunc n (fun b : Bool ↦ bif b then f x else 0) true = symmTrunc n f x := by
    simp [symmTrunc_apply]
  have hfalse : symmTrunc n (fun b : Bool ↦ bif b then f x else 0) false = 0 := by
    simp only [Bool.cond_false, symmTrunc_apply, min_eq_left hn, max_eq_left (neg_nonpos.mpr hn)]
  simpa [htrue, hfalse] using h

private lemma exp_mul_symmTrunc_le_one_add_exp {α : Type*} (n : ℕ) (f : α → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (x : α) : Real.exp (t * symmTrunc n f x) ≤ 1 + Real.exp (t * f x) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rcases le_total (f x) 0 with hfx | hfx
  · have hle0 : symmTrunc n f x ≤ 0 := by
      rw [symmTrunc_apply]; exact max_le ((min_le_left _ _).trans hfx) (neg_nonpos.mpr hn)
    linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hle0),
      Real.exp_pos (t * f x)]
  · have hle : symmTrunc n f x ≤ f x := by
      rw [symmTrunc_apply]; exact max_le (min_le_left _ _) ((neg_nonpos.mpr hn).trans hfx)
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ht)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Anisotropic Gaussian sub-Gaussian MGF theorem**: for positive-semidefinite `S` and
`K`-Lipschitz `f`, the centered observable `x ↦ f x - ∫ y, f y ∂multivariateGaussian μ S` satisfies
`HasSubgaussianMGF` under `multivariateGaussian μ S` with proxy
`Real.toNNReal (covGradSupSq S f)`. -/
theorem hasSubgaussianMGF_multivariateGaussian_sub_integral (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂multivariateGaussian μ S)
      (Real.toNNReal (covGradSupSq S f)) (multivariateGaussian μ S) := by
  let E := EuclideanSpace ℝ ι
  let φ : E → E := fun z ↦ μ + (CFC.sqrt S).toEuclideanLin z
  let g : E → ℝ := fun z ↦ f (φ z)
  let m : ℝ := ∫ y, f y ∂multivariateGaussian μ S
  have hφ_meas : Measurable φ := measurable_const_add_toEuclideanLin μ (CFC.sqrt S)
  have hsub_std := hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith
    (lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf)
  have hparam : Real.toNNReal (Real.sqrt (covGradSupSq S f)) ^ 2 =
      Real.toNNReal (covGradSupSq S f) := NNReal.coe_injective <| by
    rw [NNReal.coe_pow, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      Real.coe_toNNReal _ (covGradSupSq_nonneg S f), Real.sq_sqrt (covGradSupSq_nonneg S f)]
  rw [hparam] at hsub_std
  have hmean : m = ∫ z, g z ∂stdGaussian E := by
    dsimp only [m]
    rw [multivariateGaussian_eq_map_sqrt μ S,
      integral_map hφ_meas.aemeasurable hf.continuous.aestronglyMeasurable]
  have hsub_m : HasSubgaussianMGF (fun z ↦ f (φ z) - m)
      (Real.toNNReal (covGradSupSq S f)) (stdGaussian E) :=
    hsub_std.congr (.of_forall fun z ↦ by dsimp only [g]; rw [hmean])
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [show multivariateGaussian μ S = (stdGaussian E).map φ from
      multivariateGaussian_eq_map_sqrt μ S]
    exact (integrable_map_measure (f := φ) (g := fun x ↦ Real.exp (t * (f x - m)))
      ((Real.continuous_exp.comp
        (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable)
      hφ_meas.aemeasurable).mpr (hsub_m.integrable_exp_mul t)
  · change ∫ x, Real.exp (t * (f x - m)) ∂multivariateGaussian μ S ≤ _
    rw [show multivariateGaussian μ S = (stdGaussian E).map φ from
        multivariateGaussian_eq_map_sqrt μ S,
      integral_map hφ_meas.aemeasurable (f := fun x ↦ Real.exp (t * (f x - m)))
        ((Real.continuous_exp.comp
          (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable)]
    exact hsub_m.mgf_le t

/-- **Centered anisotropic Gaussian MGF bound**: for positive-semidefinite `S`, `K`-Lipschitz `f`,
and every `t : ℝ`,
`∫ x, exp (t * (f x - E[f])) ∂multivariateGaussian μ S ≤ exp (t ^ 2 * covGradSupSq S f / 2)`. -/
theorem mgf_multivariateGaussian_sub_integral_le (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂multivariateGaussian μ S)) ∂multivariateGaussian μ S ≤
      Real.exp (t ^ 2 * covGradSupSq S f / 2) := by
  have hle := (hasSubgaussianMGF_multivariateGaussian_sub_integral μ hS hf).mgf_le t
  rw [mgf, Real.coe_toNNReal _ (covGradSupSq_nonneg S f)] at hle
  exact hle.trans_eq (by ring_nf)

/-- Every `K`-Lipschitz function `f` has integrable exponential moments `exp (t * f x)` of all
real orders `t` under `multivariateGaussian μ S` for positive-semidefinite `S`. -/
theorem integrable_exp_mul_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * f x)) (multivariateGaussian μ S) := by
  let m : ℝ := ∫ y, f y ∂multivariateGaussian μ S
  have hint := (hasSubgaussianMGF_multivariateGaussian_sub_integral μ hS hf).integrable_exp_mul t
  refine (hint.const_mul (Real.exp (t * m))).congr (.of_forall fun x ↦ ?_)
  dsimp only; rw [← Real.exp_add]; congr 1; ring

/-- For positive-semidefinite `S`, `K`-Lipschitz `f`, and every `t : ℝ`, the first tilted moment
integrand `x ↦ f x * exp (t * f x)` is integrable under `multivariateGaussian μ S`. -/
theorem integrable_mul_exp_mul_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (t : ℝ) :
    Integrable (fun x ↦ f x * Real.exp (t * f x)) (multivariateGaussian μ S) := by
  have huniv : integrableExpSet f (multivariateGaussian μ S) = Set.univ := by
    ext s; simpa [integrableExpSet] using integrable_exp_mul_multivariateGaussian μ hS hf s
  have ht : t ∈ interior (integrableExpSet f (multivariateGaussian μ S)) := by simp [huniv]
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1

/-- Parametric differentiation of the MGF of a `K`-Lipschitz observable `f` under
`multivariateGaussian μ S`:
`d/ds (∫ x, exp (s * f x) ∂multivariateGaussian μ S)|_{s = t} =
  ∫ x, f x * exp (t * f x) ∂multivariateGaussian μ S`. -/
theorem hasDerivAt_mgf_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, Real.exp (s * f x) ∂multivariateGaussian μ S)
      (∫ x, f x * Real.exp (t * f x) ∂multivariateGaussian μ S) t := by
  have huniv : integrableExpSet f (multivariateGaussian μ S) = Set.univ := by
    ext s; simpa [integrableExpSet] using integrable_exp_mul_multivariateGaussian μ hS hf s
  have ht : t ∈ interior (integrableExpSet f (multivariateGaussian μ S)) := by simp [huniv]
  exact hasDerivAt_mgf (X := f) (μ := multivariateGaussian μ S) ht

/-- **Tilted exponential covariance inequality**: for positive-semidefinite `S`, `K`-Lipschitz `f`,
and `0 ≤ t`,
`∫ x, (f x - ∫ y, f y ∂multivariateGaussian μ S) * exp (t * f x) ∂multivariateGaussian μ S ≤
  t * covGradSupSq S f * ∫ x, exp (t * f x) ∂multivariateGaussian μ S`. -/
theorem covariance_exp_mul_le_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (f x - ∫ y, f y ∂multivariateGaussian μ S) * Real.exp (t * f x)
        ∂multivariateGaussian μ S ≤
      t * covGradSupSq S f * ∫ x, Real.exp (t * f x) ∂multivariateGaussian μ S := by
  let E := EuclideanSpace ℝ ι
  let γ : Measure E := stdGaussian E
  let ν : Measure E := multivariateGaussian μ S
  let V : ℝ := covGradSupSq S f
  have hV : 0 ≤ V := covGradSupSq_nonneg S f
  let m : ℝ := ∫ y, f y ∂ν
  let φ : E → E := fun z ↦ μ + (CFC.sqrt S).toEuclideanLin z
  have hφ_meas : Measurable φ := measurable_const_add_toEuclideanLin μ (CFC.sqrt S)
  let h : E → ℝ := fun z ↦ f (φ z) - m
  let L : ℝ≥0 := Real.toNNReal (Real.sqrt V)
  have hL_sq : (L : ℝ) * (L : ℝ) = V := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg V), ← sq, Real.sq_sqrt hV]
  have hh_lip : LipschitzWith L h := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa only [h, Real.dist_eq, sub_sub_sub_cancel_right] using
      (lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf).dist_le_mul z₁ z₂
  have hh_mean : ∫ z, h z ∂γ = 0 := by
    have hf_int : Integrable f ν :=
      ((hasSubgaussianMGF_multivariateGaussian_sub_integral μ hS hf).integrable.add
        (integrable_const m)).congr (.of_forall fun x ↦ sub_add_cancel (f x) m)
    have hg_int : Integrable (fun z ↦ f (φ z)) γ :=
      (integrable_map_measure hf.continuous.aestronglyMeasurable hφ_meas.aemeasurable).mp
        (by rwa [← multivariateGaussian_eq_map_sqrt μ S])
    have hg_eq : ∫ z, f (φ z) ∂γ = m := by
      dsimp only [m, ν]
      rw [multivariateGaussian_eq_map_sqrt μ S,
        integral_map hφ_meas.aemeasurable hf.continuous.aestronglyMeasurable]
    rw [integral_sub hg_int (integrable_const m), hg_eq]; simp [γ]
  have hsub_h : HasSubgaussianMGF h (L ^ 2) γ :=
    (hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hh_lip).congr
      (.of_forall fun z ↦ by dsimp only; rw [hh_mean, sub_zero])
  have htrunc_step (n : ℕ) :
      ∫ z, symmTrunc n h z * Real.exp (t * symmTrunc n h z) ∂γ -
          (∫ z, symmTrunc n h z ∂γ) * ∫ z, Real.exp (t * symmTrunc n h z) ∂γ ≤
        t * V * ∫ z, Real.exp (t * symmTrunc n h z) ∂γ := by
    let hn_fn : E → ℝ := symmTrunc n h
    let ψn : E → ℝ := fun z ↦ Real.exp (t * hn_fn z)
    have hhn_lip : LipschitzWith L hn_fn := lipschitzWith_symmTrunc hh_lip n
    let Mexp : ℝ := Real.exp (t * (n : ℝ))
    let Kn : ℝ≥0 := Real.toNNReal (Mexp * t * (L : ℝ))
    have hKn_nn : 0 ≤ Mexp * t * (L : ℝ) := by positivity
    have hhn_le (z : E) : t * hn_fn z ≤ t * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by
        dsimp only [hn_fn]; rw [symmTrunc_apply]
        exact max_le (min_le_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) n])) ht
    have hψn_lip : LipschitzWith Kn ψn := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [Real.coe_toNNReal _ hKn_nn, Real.dist_eq]
      have hd_exp : ∀ u ∈ Set.Iic (t * (n : ℝ)), ‖deriv Real.exp u‖ ≤ Mexp := fun u hu ↦ by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
        exact Real.exp_le_exp.mpr hu
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun u _ ↦ Real.differentiableAt_exp) hd_exp (convex_Iic (t * (n : ℝ)))
        (hhn_le z₂) (hhn_le z₁)
      have habs : |t * hn_fn z₁ - t * hn_fn z₂| = t * dist (hn_fn z₁) (hn_fn z₂) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg ht, Real.dist_eq]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, habs] at hmvt
      calc |ψn z₁ - ψn z₂| ≤ Mexp * (t * dist (hn_fn z₁) (hn_fn z₂)) := hmvt
        _ ≤ Mexp * (t * ((L : ℝ) * dist z₁ z₂)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hhn_lip.dist_le_mul z₁ z₂) ht) (Real.exp_pos _).le
        _ = Mexp * t * (L : ℝ) * dist z₁ z₂ := by ring
    have hcov := covariance_multivariateGaussian_eq_integral_inner_gradient_of_posDef
      (0 : E) Matrix.PosDef.one hhn_lip hψn_lip
    rw [multivariateGaussian_zero_one] at hcov
    change ∫ z, hn_fn z * ψn z ∂γ - (∫ z, hn_fn z ∂γ) * ∫ z, ψn z ∂γ ≤ t * V * ∫ z, ψn z ∂γ
    rw [hcov]
    have hgrad_bd (w : EuclideanSpace ℝ (ι ⊕ ι)) :
        ‖⟪gradient hn_fn (sumEquivProd w).1, gradient ψn (sumEquivProd w).2⟫_ℝ‖ ≤
          (L : ℝ) * (Kn : ℝ) := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (norm_gradient_le_of_lipschitzWith hhn_lip _)
          (norm_gradient_le_of_lipschitzWith hψn_lip _) (norm_nonneg _) L.coe_nonneg)
    have hpt (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
        ∫ w, ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient hn_fn (sumEquivProd w).1),
            gradient ψn (sumEquivProd w).2⟫_ℝ ∂gaussianInterpLaw 0 1 α ≤
          t * V * ∫ z, ψn z ∂γ := by
      have hmp2 := measurePreserving_snd_gaussianInterpLaw (0 : E) Matrix.PosSemidef.one
        ⟨by linarith [hα.1], hα.2⟩
      have hint_lhs : Integrable
          (fun w ↦ ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient hn_fn (sumEquivProd w).1),
            gradient ψn (sumEquivProd w).2⟫_ℝ) (gaussianInterpLaw 0 1 α) := by
        simp_rw [toEuclideanLin_one_apply]
        exact Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
          ((L : ℝ) * (Kn : ℝ)) (.of_forall hgrad_bd)
      have h1 : Integrable ψn (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
        rw [multivariateGaussian_zero_one]
        refine Integrable.of_bound hψn_lip.continuous.aestronglyMeasurable Mexp
          (.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hhn_le z)
      have hint_rhs := (hmp2.integrable_comp_of_integrable h1).const_mul (t * V)
      refine (integral_mono hint_lhs hint_rhs fun w ↦ ?_).trans_eq ?_
      · dsimp only [ψn]
        rw [toEuclideanLin_one_apply,
          gradient_exp_const_mul t hn_fn (sumEquivProd w).2, real_inner_smul_right]
        have hcs :
            ⟪gradient hn_fn (sumEquivProd w).1, gradient hn_fn (sumEquivProd w).2⟫_ℝ ≤ V :=
          (real_inner_le_norm _ _).trans <|
            (mul_le_mul (norm_gradient_le_of_lipschitzWith hhn_lip _)
              (norm_gradient_le_of_lipschitzWith hhn_lip _) (norm_nonneg _) L.coe_nonneg).trans_eq
              hL_sq
        calc t * Real.exp (t * hn_fn (sumEquivProd w).2) *
              ⟪gradient hn_fn (sumEquivProd w).1, gradient hn_fn (sumEquivProd w).2⟫_ℝ
            ≤ t * Real.exp (t * hn_fn (sumEquivProd w).2) * V :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg ht (Real.exp_pos _).le)
          _ = t * V * Real.exp (t * hn_fn (sumEquivProd w).2) := by ring
      · rw [integral_const_mul]; congr 1
        simpa only [Function.comp_apply, multivariateGaussian_zero_one] using
          hmp2.hasLaw.integral_comp hψn_lip.continuous.aestronglyMeasurable
    have hJ_int : IntervalIntegrable
        (fun α ↦ ∫ w, ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient hn_fn (sumEquivProd w).1),
          gradient ψn (sumEquivProd w).2⟫_ℝ ∂gaussianInterpLaw 0 1 α) volume 0 1 := by
      simp_rw [toEuclideanLin_one_apply]
      have hsm := (by fun_prop : Measurable fun q : ℝ × (E × E) ↦
          ⟪gradient hn_fn q.2.1,
            gradient ψn (q.1 • q.2.1 + Real.sqrt (1 - q.1 ^ 2) • q.2.2)⟫_ℝ)
          |>.stronglyMeasurable.integral_prod_right' (ν := γ.prod γ)
      have haesm : AEStronglyMeasurable
          (fun α ↦ ∫ w, ⟪gradient hn_fn (sumEquivProd w).1,
            gradient ψn (sumEquivProd w).2⟫_ℝ ∂gaussianInterpLaw 0 1 α)
          (volume.restrict (Set.Ioc 0 1)) := by
        refine hsm.aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem measurableSet_Ioc fun α hα ↦ ?_)
        have hmap := map_stdGaussian_prod_eq_gaussianInterpLaw (0 : E) Matrix.PosSemidef.one
          ⟨by linarith [hα.1], hα.2⟩
        have hsqrt1 : (CFC.sqrt (1 : Matrix ι ι ℝ)).toEuclideanLin = LinearMap.id := by
          rw [CFC.sqrt_one]; ext v i; simp
        simp only [zero_add, hsqrt1, LinearMap.id_apply] at hmap
        dsimp only
        rw [← hmap, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
        exact integral_congr_ae (.of_forall fun _ ↦ by simp)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.of_bound haesm ((L : ℝ) * (Kn : ℝ))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun α _ ↦ ?_)
      have : IsProbabilityMeasure (gaussianInterpLaw (0 : E) 1 α) := by
        rw [gaussianInterpLaw_def]; infer_instance
      simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
        (μ := gaussianInterpLaw (0 : E) 1 α)
        (f := fun w ↦ ⟪gradient hn_fn (sumEquivProd w).1, gradient ψn (sumEquivProd w).2⟫_ℝ)
        (C := (L : ℝ) * (Kn : ℝ)) (.of_forall hgrad_bd)
    exact (intervalIntegral.integral_mono_on zero_le_one hJ_int intervalIntegrable_const
      hpt).trans_eq (by simp)
  have hpt_lim (z : E) : Tendsto (fun n : ℕ ↦ symmTrunc n h z) atTop (𝓝 (h z)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge |h z|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    obtain ⟨hlow, hhigh⟩ := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
    rw [symmTrunc_apply, min_eq_left hhigh, max_eq_left hlow]
  have hexp_lim : Tendsto (fun n : ℕ ↦ ∫ z, Real.exp (t * symmTrunc n h z) ∂γ) atTop
      (𝓝 (∫ z, Real.exp (t * h z) ∂γ)) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ 1 + Real.exp (t * h z))
      (fun n ↦ (Real.continuous_exp.comp
        (continuous_const.mul (lipschitzWith_symmTrunc hh_lip n).continuous)).aestronglyMeasurable)
      ((integrable_const 1).add (hsub_h.integrable_exp_mul t))
      (fun n ↦ .of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact exp_mul_symmTrunc_le_one_add_exp n h ht z)
      (.of_forall fun z ↦ (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (hpt_lim z)))
  have hmul_lim : Tendsto
      (fun n : ℕ ↦ ∫ z, symmTrunc n h z * Real.exp (t * symmTrunc n h z) ∂γ) atTop
      (𝓝 (∫ z, h z * Real.exp (t * h z) ∂γ)) := by
    have hm1 : MemLp (fun z ↦ |h z|) 2 γ := by simpa using (hsub_h.memLp 2).norm
    have hm2 : MemLp (fun z ↦ 1 + Real.exp (t * h z)) 2 γ :=
      (memLp_const (1 : ℝ)).add (by simpa using hsub_h.memLp_exp_mul t 2)
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ |h z| * (1 + Real.exp (t * h z)))
      (fun n ↦ ((lipschitzWith_symmTrunc hh_lip n).continuous.mul
        (Real.continuous_exp.comp (continuous_const.mul
          (lipschitzWith_symmTrunc hh_lip n).continuous))).aestronglyMeasurable)
      (hm1.integrable_mul hm2)
      (fun n ↦ .of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (abs_symmTrunc_le_abs n h z) (exp_mul_symmTrunc_le_one_add_exp n h ht z)
          (Real.exp_pos _).le (abs_nonneg _))
      (.of_forall fun z ↦ (hpt_lim z).mul
        ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (hpt_lim z))))
  have hlhs_lim := hmul_lim.sub ((tendsto_integral_symmTrunc hsub_h.integrable).mul hexp_lim)
  have hlim_ineq := le_of_tendsto_of_tendsto hlhs_lim (hexp_lim.const_mul (t * V))
    (.of_forall htrunc_step)
  rw [hh_mean, zero_mul, sub_zero] at hlim_ineq
  have hmul_exp := mul_le_mul_of_nonneg_left hlim_ineq (Real.exp_pos (t * m)).le
  have hlhs_eq : Real.exp (t * m) * ∫ z, h z * Real.exp (t * h z) ∂γ =
      ∫ x, (f x - m) * Real.exp (t * f x) ∂ν := by
    rw [← integral_const_mul, show ν = γ.map φ from multivariateGaussian_eq_map_sqrt μ S,
      integral_map hφ_meas.aemeasurable (f := fun x ↦ (f x - m) * Real.exp (t * f x))
        (((hf.continuous.sub continuous_const).mul
          (Real.continuous_exp.comp (continuous_const.mul hf.continuous))).aestronglyMeasurable)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [h]; rw [mul_left_comm (Real.exp (t * m)), ← Real.exp_add]; congr 2; ring
  have hrhs_eq : Real.exp (t * m) * (t * V * ∫ z, Real.exp (t * h z) ∂γ) =
      t * V * ∫ x, Real.exp (t * f x) ∂ν := by
    rw [mul_left_comm (Real.exp (t * m)), ← integral_const_mul,
      show ν = γ.map φ from multivariateGaussian_eq_map_sqrt μ S,
      integral_map hφ_meas.aemeasurable (f := fun x ↦ Real.exp (t * f x))
        (Real.continuous_exp.comp (continuous_const.mul hf.continuous)).aestronglyMeasurable]
    congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [h]; rw [← Real.exp_add]; congr 1; ring
  rwa [hlhs_eq, hrhs_eq] at hmul_exp

/-- Centered specialization of `covariance_exp_mul_le_multivariateGaussian`: when
`∫ y, f y ∂multivariateGaussian μ S = 0` and `0 ≤ t`,
`∫ x, f x * exp (t * f x) ∂multivariateGaussian μ S ≤
  t * covGradSupSq S f * ∫ x, exp (t * f x) ∂multivariateGaussian μ S`. -/
theorem integral_mul_exp_le_multivariateGaussian_of_integral_eq_zero (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hmean : ∫ y, f y ∂multivariateGaussian μ S = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, f x * Real.exp (t * f x) ∂multivariateGaussian μ S ≤
      t * covGradSupSq S f * ∫ x, Real.exp (t * f x) ∂multivariateGaussian μ S := by
  simpa only [hmean, sub_zero] using covariance_exp_mul_le_multivariateGaussian μ hS hf ht

end TiltedMGF

/-! ### 3. Anisotropic Gaussian Concentration and Chernoff Infimum -/

section AnisotropicConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Degenerate almost-sure constancy**: if `S` is positive semidefinite, `f` is `K`-Lipschitz,
and `covGradSupSq S f = 0`, then `f = f μ` almost everywhere under `multivariateGaussian μ S`. -/
theorem ae_eq_const_multivariateGaussian_of_covGradSupSq_eq_zero (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (h0 : covGradSupSq S f = 0) :
    f =ᵐ[multivariateGaussian μ S] fun _ ↦ f μ := by
  let E := EuclideanSpace ℝ ι; let φ : E → E := fun z ↦ μ + (CFC.sqrt S).toEuclideanLin z
  have hg_lip := lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf
  rw [h0, Real.sqrt_zero, Real.toNNReal_zero] at hg_lip
  have hg_const (z : E) : f (φ z) = f μ := by
    have hd : dist (f (φ z)) (f (φ 0)) ≤ ((0 : ℝ≥0) : ℝ) * dist z 0 := hg_lip.dist_le_mul z 0
    have hφ0 : φ 0 = μ := by simp [φ]
    rwa [hφ0, NNReal.coe_zero, zero_mul, dist_le_zero] at hd
  have hmeas : MeasurableSet {x : E | f x ≠ f μ} :=
    (isClosed_eq hf.continuous continuous_const).measurableSet.compl
  rw [Filter.EventuallyEq, ae_iff, multivariateGaussian_eq_map_sqrt μ S,
    Measure.map_apply (measurable_const_add_toEuclideanLin μ (CFC.sqrt S)) hmeas]
  convert measure_empty (μ := stdGaussian E)
  ext z; exact ⟨fun hz ↦ absurd (hg_const z) hz, False.elim⟩

/-- Under `S.PosSemidef`, `LipschitzWith K f`, and `covGradSupSq S f = 0`, the expectation of `f`
under `multivariateGaussian μ S` equals `f μ`. -/
theorem integral_eq_eval_mean_of_covGradSupSq_eq_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (h0 : covGradSupSq S f = 0) : ∫ x, f x ∂multivariateGaussian μ S = f μ := by
  rw [integral_congr_ae (ae_eq_const_multivariateGaussian_of_covGradSupSq_eq_zero μ hS hf h0)]; simp

/-- Under `S.PosSemidef`, `LipschitzWith K f`, `covGradSupSq S f = 0`, and `0 < x`, the two-sided
deviation event `{y | x ≤ |f y - ∫ z, f z ∂multivariateGaussian μ S|}` has probability `0`. -/
theorem measureReal_abs_sub_integral_ge_eq_zero_of_covGradSupSq_eq_zero (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (h0 : covGradSupSq S f = 0) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real {y | x ≤ |f y - ∫ z, f z ∂multivariateGaussian μ S|} = 0 := by
  rw [integral_eq_eval_mean_of_covGradSupSq_eq_zero μ hS hf h0]
  have hnull := ae_iff.mp (ae_eq_const_multivariateGaussian_of_covGradSupSq_eq_zero μ hS hf h0)
  have hsub : {y | x ≤ |f y - f μ|} ⊆ {y | f y ≠ f μ} := fun y hy heq ↦ by
    simp only [mem_ofPred_eq, heq, sub_self, abs_zero] at hy; linarith
  simp [Measure.real, measure_mono_null hsub hnull]

/-- Exact evaluation of the Gaussian Chernoff infimum: for `0 < V` and `0 < x`,
`sInf ((fun t ↦ exp (-t * x) * exp (t ^ 2 * V / 2)) '' Set.Ioi 0) = exp (-x ^ 2 / (2 * V))`. -/
theorem sInf_exp_neg_mul_add_quad_eq {V x : ℝ} (hV : 0 < V) (hx : 0 < x) :
    sInf ((fun t : ℝ ↦ Real.exp (-t * x) * Real.exp (t ^ 2 * V / 2)) '' Set.Ioi 0) =
      Real.exp (-x ^ 2 / (2 * V)) := by
  refine IsLeast.csInf_eq ⟨⟨x / V, div_pos hx hV, ?_⟩, ?_⟩
  · dsimp only; rw [← Real.exp_add]; congr 1; field_simp [hV.ne']; ring
  · rintro _ ⟨t, _, rfl⟩; dsimp only; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : -t * x + t ^ 2 * V / 2 - (-x ^ 2 / (2 * V)) = V / 2 * (t - x / V) ^ 2 := by
      field_simp [hV.ne']; ring
    linarith [show 0 ≤ V / 2 * (t - x / V) ^ 2 by positivity]

/-- Markov–Chernoff upper-tail infimum inequality on `multivariateGaussian μ S`: for every `x : ℝ`,
the upper deviation probability is bounded by the infimum over `t > 0` of
`exp (-t * x) * E[exp (t * (f - E[f]))]`. -/
theorem measureReal_sub_integral_ge_le_sInf_mgf (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (x : ℝ) :
    (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      sInf ((fun t : ℝ ↦ Real.exp (-t * x) *
        ∫ y, Real.exp (t * (f y - ∫ z, f z ∂multivariateGaussian μ S))
          ∂multivariateGaussian μ S) '' Set.Ioi 0) := by
  have hsub := hasSubgaussianMGF_multivariateGaussian_sub_integral μ hS hf
  refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ fun _ ⟨t, ht, h_eq⟩ ↦ h_eq ▸ ?_
  simpa only [mgf] using measure_ge_le_exp_mul_mgf x ht.le (hsub.integrable_exp_mul t)

/-- **Anisotropic Gaussian upper-tail concentration inequality**: when `0 < covGradSupSq S f` and
`0 ≤ x`, `(multivariateGaussian μ S).real {y | x ≤ f y - E[f]} ≤
  exp (-x ^ 2 / (2 * covGradSupSq S f))`. -/
theorem measureReal_multivariateGaussian_sub_integral_ge_le (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (hpos : 0 < covGradSupSq S f) {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) := by
  let V : ℝ := covGradSupSq S f; let t : ℝ := x / V
  have hsub := hasSubgaussianMGF_multivariateGaussian_sub_integral μ hS hf
  calc (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S}
      ≤ Real.exp (-t * x) *
          mgf (fun y ↦ f y - ∫ z, f z ∂multivariateGaussian μ S) (multivariateGaussian μ S) t :=
        measure_ge_le_exp_mul_mgf x (div_nonneg hx hpos.le) (hsub.integrable_exp_mul t)
    _ ≤ Real.exp (-t * x) * Real.exp (t ^ 2 * V / 2) :=
        mul_le_mul_of_nonneg_left (mgf_multivariateGaussian_sub_integral_le μ hS hf t)
          (Real.exp_pos _).le
    _ = Real.exp (-x ^ 2 / (2 * V)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]; field_simp [hpos.ne']; ring

/-- **Anisotropic Gaussian lower-tail concentration inequality**: when `0 < covGradSupSq S f` and
`0 ≤ x`, `(multivariateGaussian μ S).real {y | f y - E[f] ≤ -x} ≤
  exp (-x ^ 2 / (2 * covGradSupSq S f))`. -/
theorem measureReal_multivariateGaussian_sub_integral_le_neg_le (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (hpos : 0 < covGradSupSq S f) {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {y | f y - ∫ z, f z ∂multivariateGaussian μ S ≤ -x} ≤
      Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) := by
  have hpos' : 0 < covGradSupSq S (-f) := by rwa [covGradSupSq_neg]
  have hupper := measureReal_multivariateGaussian_sub_integral_ge_le μ hS hf.neg hpos' hx
  rw [covGradSupSq_neg] at hupper
  refine (le_of_eq (congrArg _ ?_)).trans hupper
  ext y; simp only [mem_ofPred_eq, Pi.neg_apply, integral_neg]; constructor <;> intro h <;> linarith

/-- **Anisotropic Gaussian two-sided concentration inequality**: when `0 < covGradSupSq S f` and
`0 ≤ x`, `(multivariateGaussian μ S).real {y | x ≤ |f y - E[f]|} ≤
  2 * exp (-x ^ 2 / (2 * covGradSupSq S f))`. -/
theorem measureReal_multivariateGaussian_abs_sub_integral_ge_le (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (hpos : 0 < covGradSupSq S f) {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {y | x ≤ |f y - ∫ z, f z ∂multivariateGaussian μ S|} ≤
      2 * Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) := by
  let ν := multivariateGaussian μ S; let m := ∫ z, f z ∂ν
  have hset : {y | x ≤ |f y - m|} ⊆ {y | x ≤ f y - m} ∪ {y | f y - m ≤ -x} := fun y hy ↦ by
    rw [mem_ofPred_eq, le_abs'] at hy
    exact hy.elim (fun h1 ↦ Or.inr (by simp only [mem_ofPred_eq]; linarith)) Or.inl
  calc ν.real {y | x ≤ |f y - m|}
      ≤ ν.real {y | x ≤ f y - m} + ν.real {y | f y - m ≤ -x} :=
        (measureReal_mono hset).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) +
          Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) :=
        add_le_add (measureReal_multivariateGaussian_sub_integral_ge_le μ hS hf hpos hx)
          (measureReal_multivariateGaussian_sub_integral_le_neg_le μ hS hf hpos hx)
    _ = 2 * Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) := by ring

end AnisotropicConcentration

/-! ### 4. Spectral Weak-Second-Moment and Coordinate-Maximum Concentration -/

section SpectralAndCoordMaxConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Spectral weak-second-moment MGF bound**: on a nonempty finite index type, for `S.PosSemidef`,
`LipschitzWith K f`, and every `t : ℝ`,
`∫ x, exp (t * (f x - E[f])) ∂multivariateGaussian μ S ≤
  exp (t ^ 2 * (maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2) / 2)`. -/
theorem mgf_sub_integral_le_maxEigenvalueQuad (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂multivariateGaussian μ S)) ∂multivariateGaussian μ S ≤
      Real.exp (t ^ 2 * (maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2) / 2) :=
  (mgf_multivariateGaussian_sub_integral_le μ hS hf t).trans <| Real.exp_le_exp.mpr <|
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (covGradSupSq_le_maxEigenvalueQuad_mul hS hf) (sq_nonneg t))
      zero_le_two

/-- **Spectral weak-second-moment upper-tail bound**: when
`0 < maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2` and `0 ≤ x`,
`(multivariateGaussian μ S).real {y | x ≤ f y - E[f]} ≤
  exp (-x ^ 2 / (2 * (maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2)))`. -/
theorem measureReal_sub_integral_ge_le_maxEigenvalueQuad (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hpos : 0 < maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      Real.exp (-x ^ 2 / (2 * (maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2))) := by
  let W : ℝ := maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2; let t : ℝ := x / W
  have hsub := hasSubgaussianMGF_multivariateGaussian_sub_integral μ hS hf
  calc (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S}
      ≤ Real.exp (-t * x) *
          mgf (fun y ↦ f y - ∫ z, f z ∂multivariateGaussian μ S) (multivariateGaussian μ S) t :=
        measure_ge_le_exp_mul_mgf x (div_nonneg hx hpos.le) (hsub.integrable_exp_mul t)
    _ ≤ Real.exp (-t * x) * Real.exp (t ^ 2 * W / 2) :=
        mul_le_mul_of_nonneg_left (mgf_sub_integral_le_maxEigenvalueQuad μ hS hf t)
          (Real.exp_pos _).le
    _ = Real.exp (-x ^ 2 / (2 * W)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]; field_simp [hpos.ne']; ring

/-- **Spectral weak-second-moment two-sided tail bound**: when
`0 < maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2` and `0 ≤ x`,
`(multivariateGaussian μ S).real {y | x ≤ |f y - E[f]|} ≤
  2 * exp (-x ^ 2 / (2 * (maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2)))`. -/
theorem measureReal_abs_sub_integral_ge_le_maxEigenvalueQuad (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (hpos : 0 < maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2)
    {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {y | x ≤ |f y - ∫ z, f z ∂multivariateGaussian μ S|} ≤
      2 * Real.exp (-x ^ 2 / (2 * (maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2))) := by
  let ν := multivariateGaussian μ S; let m := ∫ z, f z ∂ν
  let W := maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2
  have hneg_eq : (⨆ y, ‖gradient (-f) y‖ ^ 2) = ⨆ y, ‖gradient f y‖ ^ 2 := by
    simp_rw [TauCeti.gradient_neg, norm_neg]
  have hlower : ν.real {y | f y - m ≤ -x} ≤ Real.exp (-x ^ 2 / (2 * W)) := by
    have h1 := measureReal_sub_integral_ge_le_maxEigenvalueQuad μ hS hf.neg
      (by rwa [hneg_eq] : 0 < maxEigenvalueQuad S * ⨆ y, ‖gradient (-f) y‖ ^ 2) hx
    rw [hneg_eq] at h1; refine (le_of_eq (congrArg _ ?_)).trans h1
    ext y; simp only [mem_ofPred_eq, Pi.neg_apply, integral_neg, m]
    constructor <;> intro h <;> linarith
  have hset : {y | x ≤ |f y - m|} ⊆ {y | x ≤ f y - m} ∪ {y | f y - m ≤ -x} := fun y hy ↦ by
    rw [mem_ofPred_eq, le_abs'] at hy
    exact hy.elim (fun h1 ↦ Or.inr (by simp only [mem_ofPred_eq]; linarith)) Or.inl
  calc ν.real {y | x ≤ |f y - m|}
      ≤ ν.real {y | x ≤ f y - m} + ν.real {y | f y - m ≤ -x} :=
        (measureReal_mono hset).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-x ^ 2 / (2 * W)) + Real.exp (-x ^ 2 / (2 * W)) :=
        add_le_add (measureReal_sub_integral_ge_le_maxEigenvalueQuad μ hS hf hpos hx) hlower
    _ = 2 * Real.exp (-x ^ 2 / (2 * W)) := by ring

/-- **Strong-second-moment MGF bound for the Gaussian coordinate maximum**: for `S.PosSemidef` and
every `t : ℝ`, `∫ x, exp (t * (coordMax x - E[coordMax])) ∂multivariateGaussian μ S ≤
  exp (t ^ 2 * (max_i S_{ii}) / 2)`. -/
theorem mgf_coordMax_sub_integral_le (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : ℝ) :
    ∫ x, Real.exp (t * (coordMax x - ∫ y, coordMax y ∂multivariateGaussian μ S))
        ∂multivariateGaussian μ S ≤
      Real.exp (t ^ 2 * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i) / 2) :=
  covGradSupSq_coordMax_eq_sup_diag hS ▸
    mgf_multivariateGaussian_sub_integral_le μ hS lipschitzWith_coordMax t

/-- If `max_i S_{ii} = 0` for positive-semidefinite `S`, then `coordMax = coordMax μ` almost
everywhere under `multivariateGaussian μ S`. -/
theorem ae_coordMax_eq_of_sup_diag_eq_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (h0 : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i) = 0) :
    coordMax =ᵐ[multivariateGaussian μ S] fun _ ↦ coordMax μ :=
  ae_eq_const_multivariateGaussian_of_covGradSupSq_eq_zero μ hS lipschitzWith_coordMax
    ((covGradSupSq_coordMax_eq_sup_diag hS).trans h0)

/-- If `max_i S_{ii} = 0` for positive-semidefinite `S`, then
`∫ x, coordMax x ∂multivariateGaussian μ S = coordMax μ`. -/
theorem integral_coordMax_eq_of_sup_diag_eq_zero (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (h0 : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i) = 0) :
    ∫ x, coordMax x ∂multivariateGaussian μ S = coordMax μ :=
  integral_eq_eval_mean_of_covGradSupSq_eq_zero μ hS lipschitzWith_coordMax
    ((covGradSupSq_coordMax_eq_sup_diag hS).trans h0)

/-- **Strong-second-moment upper-tail bound for the Gaussian coordinate maximum**: when
`0 < max_i S_{ii}` and `0 ≤ x`, `(multivariateGaussian μ S).real {y | x ≤ coordMax y - E[coordMax]}
  ≤ exp (-x ^ 2 / (2 * max_i S_{ii}))`. -/
theorem measureReal_coordMax_sub_integral_ge_le (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hpos : 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i)
    {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {y | x ≤ coordMax y - ∫ z, coordMax z ∂multivariateGaussian μ S}
      ≤ Real.exp (-x ^ 2 / (2 * Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i)) := by
  rw [← covGradSupSq_coordMax_eq_sup_diag hS] at hpos ⊢
  exact measureReal_multivariateGaussian_sub_integral_ge_le μ hS lipschitzWith_coordMax hpos hx

/-- **Strong-second-moment two-sided tail bound for the Gaussian coordinate maximum**: when
`0 < max_i S_{ii}` and `0 ≤ x`,
`(multivariateGaussian μ S).real {y | x ≤ |coordMax y - E[coordMax]|} ≤
  2 * exp (-x ^ 2 / (2 * max_i S_{ii}))`. -/
theorem measureReal_coordMax_abs_sub_integral_ge_le (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hpos : 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i)
    {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real
        {y | x ≤ |coordMax y - ∫ z, coordMax z ∂multivariateGaussian μ S|} ≤
      2 * Real.exp (-x ^ 2 / (2 * Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i)) := by
  rw [← covGradSupSq_coordMax_eq_sup_diag hS] at hpos ⊢
  exact measureReal_multivariateGaussian_abs_sub_integral_ge_le μ hS lipschitzWith_coordMax hpos hx

end SpectralAndCoordMaxConcentration

/-! ### 5. Separation, Sharpness, and Kernel-Degeneracy Witnesses -/

section Witnesses

/-- Planar correlation matrix `[[1, ρ], [ρ, 1]]` on `Fin 2`. -/
def planarCorrMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.planarCorrMatrix`. -/
theorem planarCorrMatrix_def (ρ : ℝ) :
    planarCorrMatrix ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.planarCorrMatrix`. -/
@[simp, grind =]
theorem planarCorrMatrix_apply (ρ : ℝ) (i j : Fin 2) :
    planarCorrMatrix ρ i j = if i = j then 1 else ρ := by rfl

/-- For `ρ ∈ (-1, 1)`, the planar correlation matrix `planarCorrMatrix ρ` is symmetric positive
definite. -/
theorem posDef_planarCorrMatrix {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (planarCorrMatrix ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; simp [planarCorrMatrix_apply, eq_comm]) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h0; apply hx; ext i; fin_cases i; exacts [h0.1, h0.2]
  have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := hne.elim
    (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
    (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hquad : star x ⬝ᵥ planarCorrMatrix ρ *ᵥ x =
      (1 + ρ) / 2 * (x 0 + x 1) ^ 2 + (1 - ρ) / 2 * (x 0 - x 1) ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, planarCorrMatrix_apply,
      ↓reduceIte, Fin.isValue, h01, h10]
    ring
  rw [hquad]
  let c : ℝ := min ((1 + ρ) / 2) ((1 - ρ) / 2)
  have hc_pos : 0 < c := lt_min (by linarith [hρ.1]) (by linarith [hρ.2])
  have hsum_sq : (x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2 = 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
  calc 0 < c * (2 * (x 0 ^ 2 + x 1 ^ 2)) := by positivity
    _ = c * (x 0 + x 1) ^ 2 + c * (x 0 - x 1) ^ 2 := by rw [← mul_add, hsum_sq]
    _ ≤ (1 + ρ) / 2 * (x 0 + x 1) ^ 2 + (1 - ρ) / 2 * (x 0 - x 1) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- For `0 ≤ ρ`, the largest eigenvalue (unit-sphere Rayleigh supremum) of `planarCorrMatrix ρ`
equals `1 + ρ`. -/
theorem maxEigenvalueQuad_planarCorrMatrix {ρ : ℝ} (hρ : 0 ≤ ρ) :
    maxEigenvalueQuad (planarCorrMatrix ρ) = 1 + ρ := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hquad_eval (u : E₂) :
      ⟪(planarCorrMatrix ρ).toEuclideanLin u, u⟫_ℝ =
        u 0 ^ 2 + 2 * ρ * u 0 * u 1 + u 1 ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, planarCorrMatrix_apply,
      ↓reduceIte, Fin.isValue, h01, h10]
    ring
  rw [maxEigenvalueQuad_def]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · let u₀ : E₂ := toLp 2 fun _ : Fin 2 ↦ 1 / Real.sqrt 2
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hu₀_sphere : u₀ ∈ Metric.sphere (0 : E₂) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖u₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [u₀]; linarith
      nlinarith [norm_nonneg u₀]
    refine ⟨u₀, hu₀_sphere, ?_⟩
    dsimp only; rw [hquad_eval u₀]; dsimp [u₀]
    have hmul2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by rw [← sq, hsq2]
    linear_combination 2 * hsq2 + 2 * ρ * hmul2
  · rintro _ ⟨u, hu, rfl⟩
    have hunorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hu, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    dsimp only; rw [hquad_eval u]; nlinarith [sq_nonneg (u 0 - u 1)]

/-- For `ρ ∈ (-1, 1)`, the strong diagonal second moment
`covGradSupSq (planarCorrMatrix ρ) coordMax` equals `1`. -/
@[simp]
theorem covGradSupSq_planarCorrMatrix_coordMax {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    covGradSupSq (planarCorrMatrix ρ) coordMax = 1 := by
  rw [covGradSupSq_coordMax_eq_sup_diag (posDef_planarCorrMatrix hρ).posSemidef]; simp

/-- Strict separation of anisotropic vs. spectral Gaussian tail bounds for the planar correlated
maximum: for `ρ ∈ (0, 1)` and `0 < x`,
`exp (-x ^ 2 / (2 * covGradSupSq (planarCorrMatrix ρ) coordMax)) <
  exp (-x ^ 2 / (2 * maxEigenvalueQuad (planarCorrMatrix ρ)))`. -/
theorem exp_neg_sq_div_covGradSupSq_planarCorrMatrix_lt {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : 0 < x) :
    Real.exp (-x ^ 2 / (2 * covGradSupSq (planarCorrMatrix ρ) coordMax)) <
      Real.exp (-x ^ 2 / (2 * maxEigenvalueQuad (planarCorrMatrix ρ))) := by
  rw [covGradSupSq_planarCorrMatrix_coordMax ⟨by linarith [hρ.1], hρ.2⟩,
    maxEigenvalueQuad_planarCorrMatrix hρ.1.le]
  refine Real.exp_lt_exp.mpr ?_
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left (sq_pos_of_pos hx) (by positivity) (by linarith [hρ.1])

section GeneralWitnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For positive-semidefinite `S` and any vector `v : EuclideanSpace ℝ ι`, the covariance-weighted
squared gradient norm of the linear functional `x ↦ ⟪v, x⟫_ℝ` equals `⟪v, S.toEuclideanLin v⟫_ℝ`. -/
@[simp]
theorem covGradSupSq_inner_left {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (v : EuclideanSpace ℝ ι) :
    covGradSupSq S (fun x ↦ ⟪v, x⟫_ℝ) = ⟪v, S.toEuclideanLin v⟫_ℝ := by
  have hgrad (x : EuclideanSpace ℝ ι) : gradient (fun y ↦ ⟪v, y⟫_ℝ) x = v :=
    HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
      (toDual ℝ (EuclideanSpace ℝ ι) v).hasFDerivAt)
  rw [covGradSupSq_def]
  simp_rw [hgrad, norm_sqrt_toEuclideanLin_sq_eq_inner hS, ciSup_const]

/-- **Linear functional MGF sharpness**: for positive-semidefinite `S`, every `v`, and every
`t : ℝ`, the centered MGF bound of `mgf_multivariateGaussian_sub_integral_le` holds with exact
equality on `x ↦ ⟪v, x⟫_ℝ`. -/
theorem mgf_inner_sub_integral_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (v : EuclideanSpace ℝ ι) (t : ℝ) :
    ∫ x, Real.exp (t * (⟪v, x⟫_ℝ - ∫ y, ⟪v, y⟫_ℝ ∂multivariateGaussian μ S))
        ∂multivariateGaussian μ S =
      Real.exp (t ^ 2 * covGradSupSq S (fun x ↦ ⟪v, x⟫_ℝ) / 2) := by
  have hmean : ∫ y, ⟪v, y⟫_ℝ ∂multivariateGaussian μ S = ⟪v, μ⟫_ℝ := by
    simpa using (innerSL ℝ v).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian μ S))
  have hsplit : (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (t * (⟪v, x⟫_ℝ - ∫ y, ⟪v, y⟫_ℝ ∂multivariateGaussian μ S))) =
      fun x ↦ Real.exp (-t * ⟪v, μ⟫_ℝ) * Real.exp (t * ⟪v, x⟫_ℝ) := funext fun x ↦ by
    rw [hmean, ← Real.exp_add]; congr 1; ring
  rw [hsplit, integral_const_mul, ← mgf,
    TauCeti.Probability.mgf_inner_multivariateGaussian μ v hS t, ← Real.exp_add,
    covGradSupSq_inner_left hS v]
  congr 1; ring

/-- **Kernel-direction degenerate vanishing**: if `S` is positive semidefinite with a nonzero
kernel vector `w ≠ 0` (`S.toEuclideanLin w = 0`) and `ψ : ℝ → ℝ` is a non-constant `K`-Lipschitz
function, then `f x := ψ ⟪w, x⟫_ℝ` has strictly positive unweighted Euclidean gradient norm
`0 < gradSupENorm f`, vanishing covariance-weighted gradient norm `covGradSupSq S f = 0`, and
satisfies `f =ᵐ[multivariateGaussian μ S] fun _ ↦ ψ ⟪w, μ⟫_ℝ`. -/
theorem covGradSupSq_comp_inner_eq_zero_of_ker (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {w : EuclideanSpace ℝ ι} (hw : w ≠ 0)
    (hker : S.toEuclideanLin w = 0) {K : ℝ≥0} {ψ : ℝ → ℝ} (hψ : LipschitzWith K ψ)
    (hnc : ∃ a b, ψ a ≠ ψ b) :
    0 < gradSupENorm (fun x : EuclideanSpace ℝ ι ↦ ψ ⟪w, x⟫_ℝ) ∧
      covGradSupSq S (fun x : EuclideanSpace ℝ ι ↦ ψ ⟪w, x⟫_ℝ) = 0 ∧
      ((fun x : EuclideanSpace ℝ ι ↦ ψ ⟪w, x⟫_ℝ) =ᵐ[multivariateGaussian μ S]
        fun _ ↦ ψ ⟪w, μ⟫_ℝ) := by
  let E := EuclideanSpace ℝ ι
  let f : E → ℝ := fun x ↦ ψ ⟪w, x⟫_ℝ
  have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hf_lip : LipschitzWith (K * Real.toNNReal ‖w‖) f :=
    hψ.comp <| LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal _ (norm_nonneg w), Real.dist_eq, dist_eq_norm, ← inner_sub_right]
      exact abs_real_inner_le_norm w (x - y)
  have hgrad_collinear (x : E) : ∃ c : ℝ, gradient f x = c • w := by
    by_cases hd : DifferentiableAt ℝ f x
    · let c : ℝ := ⟪gradient f x, w⟫_ℝ / ‖w‖ ^ 2
      let u : E := gradient f x - c • w
      have hwu : ⟪w, u⟫_ℝ = 0 := by
        dsimp only [u, c]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_comm w, div_mul_cancel₀ _ hw_sq_ne, sub_self]
      have hfu : ⟪gradient f x, u⟫_ℝ = 0 := by
        have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
        have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • u) := by
          simpa only [zero_smul, add_zero] using hd.hasFDerivAt
        have hcomp := hfd.comp_hasDerivAt 0 hcurve
        have hconst : (f ∘ fun t : ℝ ↦ x + t • u) = fun _ ↦ ψ ⟪w, x⟫_ℝ := funext fun t ↦ by
          simp [f, inner_add_right, real_inner_smul_right, hwu]
        rw [hconst] at hcomp; rw [inner_gradient_left]
        exact tendsto_nhds_unique hcomp.tendsto_slope_zero (hasDerivAt_const 0 _).tendsto_slope_zero
      have hu0 : u = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        rw [← real_inner_self_eq_norm_sq]; dsimp only [u]
        rw [inner_sub_left, real_inner_smul_left, hfu, hwu, mul_zero, sub_zero]
      exact ⟨c, sub_eq_zero.mp hu0⟩
    · exact ⟨0, by rw [gradient_eq_zero_of_not_differentiableAt hd, zero_smul]⟩
  have hsqrt_ker : (CFC.sqrt S).toEuclideanLin w = 0 := by
    have hsq := norm_sqrt_toEuclideanLin_sq_eq_inner hS w
    rw [hker, inner_zero_right] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hcov0 : covGradSupSq S f = 0 := by
    rw [covGradSupSq_def]
    have hpt (x : E) : ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2 = 0 := by
      obtain ⟨c, hc⟩ := hgrad_collinear x
      rw [hc, map_smul, hsqrt_ker, smul_zero, norm_zero, zero_pow two_ne_zero]
    simp_rw [hpt, ciSup_const]
  have hgrad_pos : 0 < gradSupENorm f := by
    obtain ⟨a, b, hab⟩ := hnc
    have hψ_ac : AbsolutelyContinuousOnInterval ψ a b :=
      (hψ.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
    have hex_r : ∃ r₀ : ℝ, DifferentiableAt ℝ ψ r₀ ∧ deriv ψ r₀ ≠ 0 := by
      by_contra! hall
      have hint_ne : ∫ r in a..b, deriv ψ r ≠ 0 := by
        rw [hψ_ac.integral_deriv_eq_sub]; exact sub_ne_zero.mpr hab.symm
      exact hint_ne <| by
        rw [intervalIntegral.integral_congr_ae
          (hψ.ae_differentiableAt.mono fun r hr _ ↦ hall r hr), intervalIntegral.integral_zero]
    obtain ⟨r₀, hr₀_diff, hr₀_ne⟩ := hex_r
    let x₀ : E := (r₀ / ‖w‖ ^ 2) • w
    have hwx₀ : ⟪w, x₀⟫_ℝ = r₀ := by
      dsimp only [x₀]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hw_sq_ne]
    have h1 : HasDerivAt ψ (deriv ψ r₀) ⟪w, x₀⟫_ℝ := hwx₀ ▸ hr₀_diff.hasDerivAt
    have h2 : HasGradientAt (fun x : E ↦ ⟪w, x⟫_ℝ) w x₀ :=
      hasGradientAt_iff_hasFDerivAt.mpr (toDual ℝ E w).hasFDerivAt
    have hgrad_x₀ : gradient f x₀ = deriv ψ r₀ • w := (h1.comp_hasGradientAt h2).gradient
    have hne0 : gradient f x₀ ≠ 0 := hgrad_x₀ ▸ smul_ne_zero hr₀_ne hw
    rw [gradSupENorm_def]
    exact (ENNReal.coe_pos.mpr (nnNorm_pos.mpr hne0)).trans_le
      (le_iSup (fun x : E ↦ (‖gradient f x‖₊ : ℝ≥0∞)) x₀)
  exact ⟨hgrad_pos, hcov0,
    ae_eq_const_multivariateGaussian_of_covGradSupSq_eq_zero μ hS hf_lip hcov0⟩
end GeneralWitnesses
end Witnesses
end PaperLib.ProbabilityTheory
