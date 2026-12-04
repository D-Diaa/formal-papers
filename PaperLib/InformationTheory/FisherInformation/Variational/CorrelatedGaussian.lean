/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.FisherInformation.Variational.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Variational Fisher Information for a Correlated Bivariate Gaussian

This module analyzes the explicit non-product correlated two-dimensional Gaussian density
(`InformationTheory.correlatedGaussian2D`) along the non-axis unit direction
`InformationTheory.correlatedGaussianDir` (`e = (3/5, 4/5)`), establishing:

- Joint satisfiability of every variational Fisher regularity hypothesis (`C²`, strictly positive,
  probability density, finite Fisher information, integrable Hessian norm, and finite second
  moment).
- Exact identification of the hyperplane marginal density with `N(0, 13/5)` and marginal location
  Fisher information `5 / 13`.
- Smooth `C^∞` attainment by `InformationTheory.correlatedGaussianOptField` (`p⋆ = (7/13, 11/13)`),
  strictly separated from the constant unit vector field `fun _ ↦ e` (energy `2 / 5 > 5 / 13`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

namespace InformationTheory

section CorrelatedGaussianWitness

/-- Non-product correlated 2D Gaussian density
`w(x) = (2π)⁻¹ exp(-(x₀² + (x₁ - x₀)²)/2)` with covariance `Σ = [[1, 1], [1, 2]]`. -/
noncomputable def correlatedGaussian2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-2⁻¹ * (x.ofLp 0 ^ 2 + (x.ofLp 1 - x.ofLp 0) ^ 2))

/-- Definitional unfolding of `InformationTheory.correlatedGaussian2D`. -/
lemma correlatedGaussian2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    correlatedGaussian2D x =
      (2 * Real.pi)⁻¹ * Real.exp (-2⁻¹ * (x.ofLp 0 ^ 2 + (x.ofLp 1 - x.ofLp 0) ^ 2)) := by rfl

/-- Pointwise evaluation of `InformationTheory.correlatedGaussian2D`. -/
@[grind =]
theorem correlatedGaussian2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    correlatedGaussian2D x =
      (2 * Real.pi)⁻¹ * Real.exp (-2⁻¹ * (x.ofLp 0 ^ 2 + (x.ofLp 1 - x.ofLp 0) ^ 2)) := by rfl

/-- Non-axis unit direction `e = (3/5, 4/5)` on `ℝ²`. -/
noncomputable def correlatedGaussianDir : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 / 5, 4 / 5]

/-- Definitional unfolding of `InformationTheory.correlatedGaussianDir`. -/
lemma correlatedGaussianDir_def :
    correlatedGaussianDir = WithLp.toLp 2 ![3 / 5, 4 / 5] := by rfl

/-- Exact optimal constant `C^∞` vector field `p⋆ = (7/13, 11/13)` for `correlatedGaussian2D`
along `e = (3/5, 4/5)`. -/
noncomputable def correlatedGaussianOptField :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![7 / 13, 11 / 13]

/-- Definitional unfolding of `InformationTheory.correlatedGaussianOptField`. -/
lemma correlatedGaussianOptField_def :
    correlatedGaussianOptField = fun _ ↦ WithLp.toLp 2 ![7 / 13, 11 / 13] := by rfl

/-- Pointwise evaluation of `InformationTheory.correlatedGaussianOptField`. -/
@[simp, grind =]
theorem correlatedGaussianOptField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    correlatedGaussianOptField x = WithLp.toLp 2 ![7 / 13, 11 / 13] := by rfl

private noncomputable def cgProj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private noncomputable def cgProj10 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap) - cgProj0

private lemma cgProj0_apply (x : EuclideanSpace ℝ (Fin 2)) : cgProj0 x = x.ofLp 0 := rfl

private lemma cgProj10_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cgProj10 x = x.ofLp 1 - x.ofLp 0 := rfl

private noncomputable def cgHessLin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  -(cgProj0.smulRight cgProj0 + cgProj10.smulRight cgProj10)

private lemma cgHessLin_apply (x u : EuclideanSpace ℝ (Fin 2)) :
    cgHessLin x u = -(x.ofLp 0 * u.ofLp 0 + (x.ofLp 1 - x.ofLp 0) * (u.ofLp 1 - u.ofLp 0)) := by
  simp [cgHessLin, cgProj0_apply, cgProj10_apply]

/-- Unit-norm property `‖e‖ = 1` for `correlatedGaussianDir = (3/5, 4/5)`. -/
theorem norm_correlatedGaussianDir : ‖correlatedGaussianDir‖ = 1 := by
  have hsq : ‖correlatedGaussianDir‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, correlatedGaussianDir_def]
    norm_num
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg correlatedGaussianDir])

/-- Normalization `⟪correlatedGaussianOptField x, correlatedGaussianDir⟫ = 1`. -/
theorem inner_correlatedGaussianOptField_dir (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪correlatedGaussianOptField x, correlatedGaussianDir⟫_ℝ = 1 := by
  rw [correlatedGaussianOptField_apply, correlatedGaussianDir_def, PiLp.inner_apply,
    Fin.sum_univ_two]
  norm_num

/-- Strict positivity of `correlatedGaussian2D`. -/
theorem correlatedGaussian2D_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < correlatedGaussian2D x := by
  rw [correlatedGaussian2D_def]
  exact mul_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos)) (Real.exp_pos _)

/-- Smoothness `ContDiff ℝ ∞ correlatedGaussian2D`. -/
theorem contDiff_correlatedGaussian2D : ContDiff ℝ ∞ correlatedGaussian2D := by
  have heq : correlatedGaussian2D = fun x ↦
      (2 * Real.pi)⁻¹ * Real.exp (-2⁻¹ * (cgProj0 x ^ 2 + cgProj10 x ^ 2)) := by
    ext x; rw [correlatedGaussian2D_apply, cgProj0_apply, cgProj10_apply]
  rw [heq]
  exact contDiff_const.mul
    ((contDiff_const.mul ((cgProj0.contDiff.pow 2).add (cgProj10.contDiff.pow 2))).exp)

private lemma hasFDerivAt_correlatedGaussian2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt correlatedGaussian2D (correlatedGaussian2D x • cgHessLin x) x := by
  have hsq0 : HasFDerivAt (fun y ↦ cgProj0 y ^ 2) ((2 * cgProj0 x) • cgProj0) x := by
    have hmul := (cgProj0.hasFDerivAt (x := x)).mul (cgProj0.hasFDerivAt (x := x))
    refine (hmul.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ sq (cgProj0 y))
    ext u; simp [smul_eq_mul]; ring
  have hsq1 : HasFDerivAt (fun y ↦ cgProj10 y ^ 2) ((2 * cgProj10 x) • cgProj10) x := by
    have hmul := (cgProj10.hasFDerivAt (x := x)).mul (cgProj10.hasFDerivAt (x := x))
    refine (hmul.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ sq (cgProj10 y))
    ext u; simp [smul_eq_mul]; ring
  have hq : HasFDerivAt (fun y ↦ -2⁻¹ * (cgProj0 y ^ 2 + cgProj10 y ^ 2)) (cgHessLin x) x := by
    refine ((hsq0.add hsq1).const_mul (-2⁻¹)).congr_fderiv ?_
    ext u
    simp [cgHessLin_apply, cgProj0_apply, cgProj10_apply]
    ring
  have hw : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (2 * Real.pi)⁻¹ * Real.exp (-2⁻¹ * (cgProj0 y ^ 2 + cgProj10 y ^ 2)))
      (((2 * Real.pi)⁻¹ * Real.exp (-2⁻¹ * (cgProj0 x ^ 2 + cgProj10 x ^ 2))) • cgHessLin x)
      x := by
    refine (hq.exp.const_mul (2 * Real.pi)⁻¹).congr_fderiv ?_
    ext u
    simp [smul_eq_mul]
    ring
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.pi)⁻¹ * Real.exp (-2⁻¹ * (cgProj0 y ^ 2 + cgProj10 y ^ 2))) =
      correlatedGaussian2D := by
    ext y; rw [correlatedGaussian2D_apply, cgProj0_apply, cgProj10_apply]
  have hcoef : (2 * Real.pi)⁻¹ * Real.exp (-2⁻¹ * (cgProj0 x ^ 2 + cgProj10 x ^ 2)) =
      correlatedGaussian2D x := by
    rw [correlatedGaussian2D_apply, cgProj0_apply, cgProj10_apply]
  rw [hfn, hcoef] at hw
  exact hw

private lemma shear_integral_eq_prod_gaussian {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f)
    (hf_int : Integrable (fun u : ℝ × ℝ ↦ f (WithLp.toLp 2 ![u.1, u.1 + u.2]))
      (volume.prod volume)) :
    Integrable f volume ∧
      ∫ x, f x = ∫ u₀ : ℝ, ∫ u₁ : ℝ, f (WithLp.toLp 2 ![u₀, u₀ + u₁]) := by
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp : MeasurePreserving e2 volume (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have he2_symm (u : ℝ × ℝ) : e2.symm u = WithLp.toLp 2 ![u.1, u.2] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  let φ : ℝ × ℝ → ℝ := fun u ↦ f (WithLp.toLp 2 ![u.1, u.2])
  have hφ_cont : Continuous φ := by
    have heq : φ = f ∘ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘
        fun u : ℝ × ℝ ↦ ![u.1, u.2] := rfl
    rw [heq]
    refine hf_cont.comp ((ContinuousLinearEquiv.continuous _).comp ?_)
    exact continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have hslice_eq (u₀ u₁ : ℝ) :
      f (WithLp.toLp 2 ![u₀, u₀ + u₁]) = φ (u₀, u₀ + u₁) := rfl
  have hprod_int : Integrable φ (volume.prod volume) := by
    rw [integrable_prod_iff hφ_cont.aestronglyMeasurable]
    have hnorm_eq (u₀ : ℝ) :
        ∫ x₁ : ℝ, ‖φ (u₀, x₁)‖ = ∫ u₁ : ℝ, ‖f (WithLp.toLp 2 ![u₀, u₀ + u₁])‖ := by
      simpa [hslice_eq] using
        (integral_add_left_eq_self (fun x₁ : ℝ ↦ ‖φ (u₀, x₁)‖) u₀).symm
    have hnorm_int : Integrable (fun u₀ : ℝ ↦ ∫ x₁ : ℝ, ‖φ (u₀, x₁)‖) volume := by
      simp_rw [hnorm_eq]
      exact ((integrable_prod_iff hf_int.aestronglyMeasurable).mp hf_int).2
    refine ⟨?_, hnorm_int⟩
    filter_upwards [hf_int.prod_right_ae] with u₀ hu₀
    simpa [φ] using hu₀.comp_add_left (-u₀)
  have hf_vol : Integrable f volume := by
    have hcomp : φ = f ∘ e2.symm := funext fun u ↦ by rw [Function.comp_apply, he2_symm]
    rw [hcomp] at hprod_int
    exact (hmp.symm.integrable_comp_emb e2.symm.measurableEmbedding).mp hprod_int
  refine ⟨hf_vol, ?_⟩
  calc ∫ x, f x = ∫ u : ℝ × ℝ, φ u := by
        rw [← hmp.symm.integral_comp' f]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [he2_symm]
    _ = ∫ u₀ : ℝ, ∫ x₁ : ℝ, φ (u₀, x₁) := integral_prod φ hprod_int
    _ = ∫ u₀ : ℝ, ∫ u₁ : ℝ, f (WithLp.toLp 2 ![u₀, u₀ + u₁]) := by
        refine integral_congr_ae (ae_of_all _ fun u₀ ↦ ?_)
        exact (integral_add_left_eq_self (fun x₁ : ℝ ↦ φ (u₀, x₁)) u₀).symm

private lemma correlatedGaussian2D_shear_apply (u₀ u₁ : ℝ) :
    correlatedGaussian2D (WithLp.toLp 2 ![u₀, u₀ + u₁]) =
      gaussianPDFReal 0 1 u₀ * gaussianPDFReal 0 1 u₁ := by
  rw [correlatedGaussian2D_apply, TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have h1 : (WithLp.toLp 2 ![u₀, u₀ + u₁]).ofLp 0 = u₀ := rfl
  have h2 : (WithLp.toLp 2 ![u₀, u₀ + u₁]).ofLp 1 = u₀ + u₁ := rfl
  rw [h1, h2]
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [mul_mul_mul_comm, hpi, ← Real.exp_add]
  congr 2
  ring

private lemma integrable_gaussianPDFReal_sq :
    Integrable (fun u : ℝ ↦ u ^ 2 * gaussianPDFReal 0 1 u) volume ∧
      ∫ u : ℝ, u ^ 2 * gaussianPDFReal 0 1 u = 1 := by
  have hm : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have hsmul : Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u • u ^ 2) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp hm
  have hint : Integrable (fun u : ℝ ↦ u ^ 2 * gaussianPDFReal 0 1 u) volume :=
    hsmul.congr (ae_of_all _ fun u ↦ by simp [smul_eq_mul, mul_comm])
  have heq : ∫ u : ℝ, u ^ 2 * gaussianPDFReal 0 1 u = 1 := by
    calc ∫ u : ℝ, u ^ 2 * gaussianPDFReal 0 1 u
        = ∫ u : ℝ, gaussianPDFReal 0 1 u • u ^ 2 := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); simp [smul_eq_mul, mul_comm]
      _ = ∫ u : ℝ, u ^ 2 ∂gaussianReal 0 1 :=
          (integral_gaussianReal_eq_integral_smul one_ne_zero).symm
      _ = 1 := by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  exact ⟨hint, heq⟩

private lemma integrable_gaussianPDFReal_id :
    Integrable (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) volume ∧
      ∫ u : ℝ, u * gaussianPDFReal 0 1 u = 0 := by
  have hm : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have hsmul : Integrable (fun u : ℝ ↦ gaussianPDFReal 0 1 u • u) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp hm
  have hint : Integrable (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) volume :=
    hsmul.congr (ae_of_all _ fun u ↦ by simp [smul_eq_mul, mul_comm])
  have heq : ∫ u : ℝ, u * gaussianPDFReal 0 1 u = 0 := by
    calc ∫ u : ℝ, u * gaussianPDFReal 0 1 u
        = ∫ u : ℝ, gaussianPDFReal 0 1 u • u := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); simp [smul_eq_mul, mul_comm]
      _ = ∫ u : ℝ, u ∂gaussianReal 0 1 :=
          (integral_gaussianReal_eq_integral_smul one_ne_zero).symm
      _ = 0 := by simp [integral_id_gaussianReal]
  exact ⟨hint, heq⟩

/-- Normalization `∫ x, correlatedGaussian2D x = 1` and global integrability. -/
theorem integrable_correlatedGaussian2D_and_integral :
    Integrable correlatedGaussian2D volume ∧ ∫ x, correlatedGaussian2D x = 1 := by
  have hprod : Integrable (fun u : ℝ × ℝ ↦ correlatedGaussian2D (WithLp.toLp 2 ![u.1, u.1 + u.2]))
      (volume.prod volume) := by
    have heq : (fun u : ℝ × ℝ ↦ correlatedGaussian2D (WithLp.toLp 2 ![u.1, u.1 + u.2])) =
        fun u ↦ gaussianPDFReal 0 1 u.1 * gaussianPDFReal 0 1 u.2 :=
      funext fun u ↦ correlatedGaussian2D_shear_apply u.1 u.2
    rw [heq]
    exact (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
  obtain ⟨hint, heq_int⟩ :=
    shear_integral_eq_prod_gaussian contDiff_correlatedGaussian2D.continuous hprod
  refine ⟨hint, ?_⟩
  rw [heq_int]
  simp_rw [correlatedGaussian2D_shear_apply, integral_const_mul,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero]

/-- Finite second moment `∫ ‖x‖² correlatedGaussian2D(x) < ∞`. -/
theorem integrable_norm_sq_mul_correlatedGaussian2D :
    Integrable (fun x ↦ ‖x‖ ^ 2 * correlatedGaussian2D x) volume := by
  have hg0 := integrable_gaussianPDFReal 0 1
  have hg2 := integrable_gaussianPDFReal_sq.1
  have hprod_bound : Integrable (fun u : ℝ × ℝ ↦
      3 * ((u.1 ^ 2 * gaussianPDFReal 0 1 u.1) * gaussianPDFReal 0 1 u.2 +
        gaussianPDFReal 0 1 u.1 * (u.2 ^ 2 * gaussianPDFReal 0 1 u.2))) (volume.prod volume) :=
    ((hg2.mul_prod hg0).add (hg0.mul_prod hg2)).const_mul 3
  have hshear_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x‖ ^ 2 * correlatedGaussian2D x) :=
    ((continuous_norm (E := EuclideanSpace ℝ (Fin 2))).pow 2).mul
      contDiff_correlatedGaussian2D.continuous
  have hshear_int : Integrable (fun u : ℝ × ℝ ↦
      ‖WithLp.toLp 2 ![u.1, u.1 + u.2]‖ ^ 2 *
        correlatedGaussian2D (WithLp.toLp 2 ![u.1, u.1 + u.2])) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ × ℝ ↦
        ‖WithLp.toLp 2 ![u.1, u.1 + u.2]‖ ^ 2 *
          correlatedGaussian2D (WithLp.toLp 2 ![u.1, u.1 + u.2])) (volume.prod volume) := by
      have harg : Continuous fun u : ℝ × ℝ ↦ WithLp.toLp 2 ![u.1, u.1 + u.2] := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact continuous_fst
        · exact continuous_fst.add continuous_snd
      exact (hshear_cont.comp harg).aestronglyMeasurable
    refine hprod_bound.mono' hmeas (ae_of_all _ fun u ↦ ?_)
    have hn : ‖WithLp.toLp 2 ![u.1, u.1 + u.2]‖ ^ 2 = u.1 ^ 2 + (u.1 + u.2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hpos1 : 0 ≤ gaussianPDFReal 0 1 u.1 := gaussianPDFReal_nonneg 0 1 u.1
    have hpos2 : 0 ≤ gaussianPDFReal 0 1 u.2 := gaussianPDFReal_nonneg 0 1 u.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (correlatedGaussian2D_pos _).le), hn,
      correlatedGaussian2D_shear_apply]
    have hsq3 : u.1 ^ 2 + (u.1 + u.2) ^ 2 ≤ 3 * (u.1 ^ 2 + u.2 ^ 2) := by
      nlinarith [sq_nonneg (u.1 - u.2)]
    calc (u.1 ^ 2 + (u.1 + u.2) ^ 2) * (gaussianPDFReal 0 1 u.1 * gaussianPDFReal 0 1 u.2)
        ≤ 3 * (u.1 ^ 2 + u.2 ^ 2) * (gaussianPDFReal 0 1 u.1 * gaussianPDFReal 0 1 u.2) :=
          mul_le_mul_of_nonneg_right hsq3 (mul_nonneg hpos1 hpos2)
      _ = 3 * ((u.1 ^ 2 * gaussianPDFReal 0 1 u.1) * gaussianPDFReal 0 1 u.2 +
            gaussianPDFReal 0 1 u.1 * (u.2 ^ 2 * gaussianPDFReal 0 1 u.2)) := by ring
  exact (shear_integral_eq_prod_gaussian hshear_cont hshear_int).1

/-- Integrability of the Fisher integrand `‖∇ w‖² / w` and Hessian norm `‖Hess(w)‖` for
`w = correlatedGaussian2D`. -/
theorem integrable_fisher_and_hessian_correlatedGaussian2D :
    Integrable (fun x ↦ ‖∇ correlatedGaussian2D x‖ ^ 2 / correlatedGaussian2D x) volume ∧
      Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ correlatedGaussian2D) x‖) volume := by
  have hw_int := integrable_correlatedGaussian2D_and_integral.1
  have hw_sq := integrable_norm_sq_mul_correlatedGaussian2D
  have hw_c2 := contDiff_correlatedGaussian2D
  have hfd_eq (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ correlatedGaussian2D x = correlatedGaussian2D x • cgHessLin x :=
    (hasFDerivAt_correlatedGaussian2D x).fderiv
  have hinfo : Integrable
      (fun x ↦ ‖∇ correlatedGaussian2D x‖ ^ 2 / correlatedGaussian2D x) volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ ‖∇ correlatedGaussian2D x‖ ^ 2 / correlatedGaussian2D x) volume :=
      (((hw_c2.continuous_gradient (by simp)).norm.pow 2).div hw_c2.continuous
        fun x ↦ (correlatedGaussian2D_pos x).ne').aestronglyMeasurable
    refine (hw_sq.const_mul (‖cgHessLin‖ ^ 2)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
    have hwx := correlatedGaussian2D_pos x
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hwx.le), TauCeti.norm_gradient_eq_norm_fderiv,
      hfd_eq x, norm_smul, Real.norm_of_nonneg hwx.le]
    have hbound : ‖cgHessLin x‖ ≤ ‖cgHessLin‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
    have hsq_b : ‖cgHessLin x‖ ^ 2 ≤ (‖cgHessLin‖ * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    calc (correlatedGaussian2D x * ‖cgHessLin x‖) ^ 2 / correlatedGaussian2D x
        = correlatedGaussian2D x * ‖cgHessLin x‖ ^ 2 := by field_simp [hwx.ne']
      _ ≤ correlatedGaussian2D x * (‖cgHessLin‖ * ‖x‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_b hwx.le
      _ = ‖cgHessLin‖ ^ 2 * (‖x‖ ^ 2 * correlatedGaussian2D x) := by ring
  have hhess : Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ correlatedGaussian2D) x‖) volume := by
    have hcont : Continuous (fun x ↦ ‖fderiv ℝ (fderiv ℝ correlatedGaussian2D) x‖) :=
      ((hw_c2.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero).norm
    refine (((hw_int.const_mul ‖cgHessLin‖).add
      (hw_sq.const_mul (‖cgHessLin‖ ^ 2))).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_))
    have hfd_fun : fderiv ℝ correlatedGaussian2D = fun y ↦ correlatedGaussian2D y • cgHessLin y :=
      funext hfd_eq
    have h2 : HasFDerivAt (fderiv ℝ correlatedGaussian2D)
        (correlatedGaussian2D x • cgHessLin +
          (correlatedGaussian2D x • cgHessLin x).smulRight (cgHessLin x)) x := by
      rw [hfd_fun]
      exact (hasFDerivAt_correlatedGaussian2D x).smul (cgHessLin.hasFDerivAt (x := x))
    rw [Real.norm_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ correlatedGaussian2D) x)), h2.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg cgHessLin)
          (correlatedGaussian2D_pos x).le)
        (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (correlatedGaussian2D_pos x).le)))
      fun u ↦ ?_
    have hwx := correlatedGaussian2D_pos x
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have hb1 : ‖correlatedGaussian2D x • cgHessLin u‖ ≤
        ‖cgHessLin‖ * correlatedGaussian2D x * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hwx.le]
      calc correlatedGaussian2D x * ‖cgHessLin u‖
          ≤ correlatedGaussian2D x * (‖cgHessLin‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm cgHessLin u) hwx.le
        _ = ‖cgHessLin‖ * correlatedGaussian2D x * ‖u‖ := by ring
    have hb2 : ‖(correlatedGaussian2D x * cgHessLin x u) • cgHessLin x‖ ≤
        ‖cgHessLin‖ ^ 2 * (‖x‖ ^ 2 * correlatedGaussian2D x) * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hwx]
      have hx1 : |cgHessLin x u| ≤ ‖cgHessLin‖ * ‖x‖ * ‖u‖ := by
        calc |cgHessLin x u| = ‖cgHessLin x u‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖cgHessLin x‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖cgHessLin‖ * ‖x‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      have hx2 : ‖cgHessLin x‖ ≤ ‖cgHessLin‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      calc correlatedGaussian2D x * |cgHessLin x u| * ‖cgHessLin x‖
          ≤ correlatedGaussian2D x * (‖cgHessLin‖ * ‖x‖ * ‖u‖) * (‖cgHessLin‖ * ‖x‖) := by
            gcongr
        _ = ‖cgHessLin‖ ^ 2 * (‖x‖ ^ 2 * correlatedGaussian2D x) * ‖u‖ := by ring
    calc ‖correlatedGaussian2D x • cgHessLin u +
          (correlatedGaussian2D x * cgHessLin x u) • cgHessLin x‖
        ≤ ‖correlatedGaussian2D x • cgHessLin u‖ +
            ‖(correlatedGaussian2D x * cgHessLin x u) • cgHessLin x‖ := norm_add_le _ _
      _ ≤ (‖cgHessLin‖ * correlatedGaussian2D x +
            ‖cgHessLin‖ ^ 2 * (‖x‖ ^ 2 * correlatedGaussian2D x)) * ‖u‖ := by linarith
  exact ⟨hinfo, hhess⟩

/-- Exact marginal hyperplane density `sliceDensity correlatedGaussian2D correlatedGaussianDir t =
gaussianPDFReal 0 (13 / 5) t` and marginal location Fisher information `5 / 13`. -/
theorem sliceDensity_and_locationFisherInfo_correlatedGaussian2D :
    (∀ t : ℝ, sliceDensity correlatedGaussian2D correlatedGaussianDir t =
      gaussianPDFReal 0 (13 / 5) t) ∧
      locationFisherInfo (volume.withDensity fun t ↦
        ENNReal.ofReal (sliceDensity correlatedGaussian2D correlatedGaussianDir t)) =
          (5 / 13 : ℝ≥0∞) := by
  have he : ‖correlatedGaussianDir‖ = 1 := norm_correlatedGaussianDir
  have hslice (t : ℝ) :
      sliceDensity correlatedGaussian2D correlatedGaussianDir t =
        gaussianPDFReal 0 (13 / 5) t := by
    let e_perp :=
      (orthogonalHyperplaneEquivReal correlatedGaussianDir he).toHomeomorph.toMeasurableEquiv
    have hmp_perp : MeasurePreserving e_perp volume volume :=
      (orthogonalHyperplaneEquivReal correlatedGaussianDir he).measurePreserving
    rw [sliceDensity_apply, ← hmp_perp.integral_comp'
      (fun y : ↥(orthogonalHyperplane correlatedGaussianDir) ↦
        correlatedGaussian2D (t • correlatedGaussianDir + y.1))]
    have hcomp : (fun s : ℝ ↦
        correlatedGaussian2D (t • correlatedGaussianDir + (e_perp s).1)) =
        fun s : ℝ ↦ ((2 * Real.pi)⁻¹ *
          Real.exp (-(t ^ 2 / (2 * ((13 / 5 : ℝ≥0) : ℝ))))) *
          Real.exp (-(13 / 10 : ℝ) * (s - t / 13) ^ 2) := by
      ext s
      have he_eq : (e_perp s : EuclideanSpace ℝ (Fin 2)) =
          (orthogonalHyperplaneEquivReal correlatedGaussianDir he s :
            EuclideanSpace ℝ (Fin 2)) := rfl
      rw [he_eq, correlatedGaussian2D_apply, orthogonalHyperplaneEquivReal_apply,
        correlatedGaussianDir_def]
      have h0 : (t • WithLp.toLp 2 ![3 / 5, 4 / 5] +
          s • perpUnit2 (WithLp.toLp 2 ![3 / 5, 4 / 5])).ofLp 0 =
          (3 * t - 4 * s) / 5 := by
        simp [perpUnit2_ofLp_zero]; ring
      have h1 : (t • WithLp.toLp 2 ![3 / 5, 4 / 5] +
          s • perpUnit2 (WithLp.toLp 2 ![3 / 5, 4 / 5])).ofLp 1 =
          (4 * t + 3 * s) / 5 := by
        simp [perpUnit2_ofLp_one]; ring
      rw [h0, h1, mul_assoc (2 * Real.pi)⁻¹, ← Real.exp_add]
      congr 2
      norm_num
      ring
    rw [hcomp, integral_const_mul,
      integral_sub_right_eq_self (fun s : ℝ ↦ Real.exp (-(13 / 10 : ℝ) * s ^ 2)) (t / 13),
      integral_gaussian (13 / 10), gaussianPDFReal]
    have hc_eq : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / (13 / 10)) =
        (Real.sqrt (2 * Real.pi * ((13 / 5 : ℝ≥0) : ℝ)))⁻¹ := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
      norm_num
    rw [sub_zero]
    calc (2 * Real.pi)⁻¹ * Real.exp (-(t ^ 2 / (2 * ((13 / 5 : ℝ≥0) : ℝ)))) *
          Real.sqrt (Real.pi / (13 / 10))
        = ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / (13 / 10))) *
            Real.exp (-t ^ 2 / (2 * ((13 / 5 : ℝ≥0) : ℝ))) := by
          rw [neg_div]; ring
      _ = (Real.sqrt (2 * Real.pi * ((13 / 5 : ℝ≥0) : ℝ)))⁻¹ *
            Real.exp (-t ^ 2 / (2 * ((13 / 5 : ℝ≥0) : ℝ))) := by rw [hc_eq]
  have hmeas_eq : (volume.withDensity fun t ↦
      ENNReal.ofReal (sliceDensity correlatedGaussian2D correlatedGaussianDir t)) =
      gaussianReal 0 (13 / 5) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num)]
    congr 1 with t
    rw [hslice t, gaussianPDF]
  refine ⟨hslice, ?_⟩
  rw [hmeas_eq, locationFisherInfo_gaussianReal 0 (13 / 5)]
  have hinv : ((13 / 5 : ℝ≥0)⁻¹ : ℝ≥0) = (5 / 13 : ℝ≥0) := by
    apply NNReal.eq; norm_num
  rw [← ENNReal.coe_inv (by norm_num), hinv, ENNReal.coe_div (by norm_num)]
  simp

/-- Exact evaluation of the variational energy `∫ (div(w v) / w)² * w` for any constant vector
field `fun _ ↦ v` on `correlatedGaussian2D`: it equals `v₀² + (v₁ - v₀)²`. -/
theorem integral_div_correlatedGaussian2D_const (v : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x ↦
      (TauCeti.PDE.pointwiseDiv (fun y ↦ correlatedGaussian2D y • v) x /
        correlatedGaussian2D x) ^ 2 * correlatedGaussian2D x) volume ∧
      ∫ x, (TauCeti.PDE.pointwiseDiv (fun y ↦ correlatedGaussian2D y • v) x /
          correlatedGaussian2D x) ^ 2 * correlatedGaussian2D x =
        v.ofLp 0 ^ 2 + (v.ofLp 1 - v.ofLp 0) ^ 2 := by
  have hfd_eq (x : EuclideanSpace ℝ (Fin 2)) :
      TauCeti.PDE.pointwiseDiv (fun y ↦ correlatedGaussian2D y • v) x / correlatedGaussian2D x =
        cgHessLin x v := by
    rw [MeasureTheory.pointwiseDiv_smul_const
      (contDiff_correlatedGaussian2D.differentiable (by simp) x),
      (hasFDerivAt_correlatedGaussian2D x).fderiv, smul_apply, smul_eq_mul,
      mul_div_cancel_left₀ _ (correlatedGaussian2D_pos x).ne']
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.pointwiseDiv (fun y ↦ correlatedGaussian2D y • v) x /
        correlatedGaussian2D x) ^ 2 * correlatedGaussian2D x) =
      fun x ↦ cgHessLin x v ^ 2 * correlatedGaussian2D x := by
    ext x; rw [hfd_eq x]
  have hshear_val (u₀ u₁ : ℝ) :
      cgHessLin (WithLp.toLp 2 ![u₀, u₀ + u₁]) v ^ 2 *
        correlatedGaussian2D (WithLp.toLp 2 ![u₀, u₀ + u₁]) =
        (v.ofLp 0 ^ 2 * (u₀ ^ 2 * gaussianPDFReal 0 1 u₀)) * gaussianPDFReal 0 1 u₁ +
          (2 * v.ofLp 0 * (v.ofLp 1 - v.ofLp 0) * (u₀ * gaussianPDFReal 0 1 u₀)) *
            (u₁ * gaussianPDFReal 0 1 u₁) +
          gaussianPDFReal 0 1 u₀ *
            ((v.ofLp 1 - v.ofLp 0) ^ 2 * (u₁ ^ 2 * gaussianPDFReal 0 1 u₁)) := by
    rw [cgHessLin_apply, correlatedGaussian2D_shear_apply]
    have h0 : (WithLp.toLp 2 ![u₀, u₀ + u₁]).ofLp 0 = u₀ := rfl
    have h1 : (WithLp.toLp 2 ![u₀, u₀ + u₁]).ofLp 1 = u₀ + u₁ := rfl
    rw [h0, h1]
    ring
  have hg0 := integrable_gaussianPDFReal 0 1
  have hg1 := integrable_gaussianPDFReal_id.1
  have hg2 := integrable_gaussianPDFReal_sq.1
  have hprod : Integrable (fun u : ℝ × ℝ ↦
      cgHessLin (WithLp.toLp 2 ![u.1, u.1 + u.2]) v ^ 2 *
        correlatedGaussian2D (WithLp.toLp 2 ![u.1, u.1 + u.2])) (volume.prod volume) := by
    have heq_p : (fun u : ℝ × ℝ ↦
        cgHessLin (WithLp.toLp 2 ![u.1, u.1 + u.2]) v ^ 2 *
          correlatedGaussian2D (WithLp.toLp 2 ![u.1, u.1 + u.2])) =
        fun u ↦ (v.ofLp 0 ^ 2 * (u.1 ^ 2 * gaussianPDFReal 0 1 u.1)) * gaussianPDFReal 0 1 u.2 +
          (2 * v.ofLp 0 * (v.ofLp 1 - v.ofLp 0) * (u.1 * gaussianPDFReal 0 1 u.1)) *
            (u.2 * gaussianPDFReal 0 1 u.2) +
          gaussianPDFReal 0 1 u.1 *
            ((v.ofLp 1 - v.ofLp 0) ^ 2 * (u.2 ^ 2 * gaussianPDFReal 0 1 u.2)) :=
      funext fun u ↦ hshear_val u.1 u.2
    rw [heq_p]
    exact (((hg2.const_mul _).mul_prod hg0).add ((hg1.const_mul _).mul_prod hg1)).add
      (hg0.mul_prod (hg2.const_mul _))
  have hcont : Continuous (fun x ↦ cgHessLin x v ^ 2 * correlatedGaussian2D x) :=
    ((((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp cgHessLin.continuous).pow 2).mul
      contDiff_correlatedGaussian2D.continuous)
  obtain ⟨hint, heq_int⟩ := shear_integral_eq_prod_gaussian hcont hprod
  rw [← heq] at hint heq_int
  refine ⟨hint, ?_⟩
  rw [heq_int]
  have hinner (u₀ : ℝ) :
      (∫ u₁ : ℝ, cgHessLin (WithLp.toLp 2 ![u₀, u₀ + u₁]) v ^ 2 *
        correlatedGaussian2D (WithLp.toLp 2 ![u₀, u₀ + u₁])) =
        v.ofLp 0 ^ 2 * (u₀ ^ 2 * gaussianPDFReal 0 1 u₀) +
          (v.ofLp 1 - v.ofLp 0) ^ 2 * gaussianPDFReal 0 1 u₀ := by
    simp_rw [hshear_val]
    have hi1 : Integrable (fun u₁ ↦ (v.ofLp 0 ^ 2 * (u₀ ^ 2 * gaussianPDFReal 0 1 u₀)) *
        gaussianPDFReal 0 1 u₁) volume := hg0.const_mul _
    have hi2 : Integrable (fun u₁ ↦
        (2 * v.ofLp 0 * (v.ofLp 1 - v.ofLp 0) * (u₀ * gaussianPDFReal 0 1 u₀)) *
          (u₁ * gaussianPDFReal 0 1 u₁)) volume := hg1.const_mul _
    have hi3 : Integrable (fun u₁ ↦ gaussianPDFReal 0 1 u₀ *
        ((v.ofLp 1 - v.ofLp 0) ^ 2 * (u₁ ^ 2 * gaussianPDFReal 0 1 u₁))) volume :=
      (hg2.const_mul _).const_mul _
    rw [integral_add _ hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, integrable_gaussianPDFReal_id.2,
      integrable_gaussianPDFReal_sq.2]
    · ring
    · exact hi1.add hi2
  simp_rw [hinner]
  rw [integral_add _ _, integral_const_mul, integral_const_mul,
    integrable_gaussianPDFReal_sq.2, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  · ring
  · exact hg2.const_mul _
  · exact hg0.const_mul _

/-- **Correlated bivariate Gaussian variational Fisher evaluation and strict separation**: the
non-product correlated 2D Gaussian `w = correlatedGaussian2D` and non-axis unit direction
`e = (3/5, 4/5)` satisfy every variational Fisher regularity, normalization, Fisher-info, Hessian,
and finite second-moment hypothesis; the marginal Fisher information is `5/13`;
`p⋆ = (7/13, 11/13)` is a smooth `C^∞` admissible vector field attaining exact equality `5/13`;
and the constant unit field `fun _ ↦ e` is admissible and strictly suboptimal (`5/13 < 2/5`). -/
theorem correlatedGaussian2D_variational :
    ContDiff ℝ 2 correlatedGaussian2D ∧
      (∀ x, 0 < correlatedGaussian2D x) ∧
      ∫ x, correlatedGaussian2D x = 1 ∧
      Integrable (fun x ↦ ‖∇ correlatedGaussian2D x‖ ^ 2 / correlatedGaussian2D x) volume ∧
      Integrable (fun x ↦ ‖fderiv ℝ (fderiv ℝ correlatedGaussian2D) x‖) volume ∧
      Integrable (fun x ↦ ‖x‖ ^ 2 * correlatedGaussian2D x) volume ∧
      ‖correlatedGaussianDir‖ = 1 ∧
      locationFisherInfo (volume.withDensity fun t ↦
        ENNReal.ofReal (sliceDensity correlatedGaussian2D correlatedGaussianDir t)) =
          (5 / 13 : ℝ≥0∞) ∧
      ContDiff ℝ 1 correlatedGaussianOptField ∧
      (∀ x, ⟪correlatedGaussianOptField x, correlatedGaussianDir⟫_ℝ = 1) ∧
      Integrable (fun x ↦ ‖correlatedGaussianOptField x‖ * correlatedGaussian2D x) volume ∧
      Integrable (fun x ↦ (TauCeti.PDE.pointwiseDiv
        (fun y ↦ correlatedGaussian2D y • correlatedGaussianOptField y) x /
          correlatedGaussian2D x) ^ 2 * correlatedGaussian2D x) volume ∧
      ∫ x, (TauCeti.PDE.pointwiseDiv
        (fun y ↦ correlatedGaussian2D y • correlatedGaussianOptField y) x /
          correlatedGaussian2D x) ^ 2 * correlatedGaussian2D x = 5 / 13 ∧
      ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ correlatedGaussianDir) ∧
      (∀ _ : EuclideanSpace ℝ (Fin 2), ⟪correlatedGaussianDir, correlatedGaussianDir⟫_ℝ = 1) ∧
      Integrable (fun x ↦ ‖correlatedGaussianDir‖ * correlatedGaussian2D x) volume ∧
      Integrable (fun x ↦ (TauCeti.PDE.pointwiseDiv
        (fun y ↦ correlatedGaussian2D y • correlatedGaussianDir) x /
          correlatedGaussian2D x) ^ 2 * correlatedGaussian2D x) volume ∧
      (5 / 13 : ℝ) < ∫ x, (TauCeti.PDE.pointwiseDiv
        (fun y ↦ correlatedGaussian2D y • correlatedGaussianDir) x /
          correlatedGaussian2D x) ^ 2 * correlatedGaussian2D x := by
  have hw_int := integrable_correlatedGaussian2D_and_integral
  have hw_fh := integrable_fisher_and_hessian_correlatedGaussian2D
  have hopt := integral_div_correlatedGaussian2D_const (WithLp.toLp 2 ![7 / 13, 11 / 13])
  have hsub := integral_div_correlatedGaussian2D_const correlatedGaussianDir
  have he : ‖correlatedGaussianDir‖ = 1 := norm_correlatedGaussianDir
  have hopt_val : (WithLp.toLp 2 ![7 / 13, 11 / 13] : EuclideanSpace ℝ (Fin 2)).ofLp 0 ^ 2 +
      ((WithLp.toLp 2 ![7 / 13, 11 / 13] : EuclideanSpace ℝ (Fin 2)).ofLp 1 -
        (WithLp.toLp 2 ![7 / 13, 11 / 13] : EuclideanSpace ℝ (Fin 2)).ofLp 0) ^ 2 = 5 / 13 := by
    norm_num
  have hsub_val : correlatedGaussianDir.ofLp 0 ^ 2 +
      (correlatedGaussianDir.ofLp 1 - correlatedGaussianDir.ofLp 0) ^ 2 = 2 / 5 := by
    rw [correlatedGaussianDir_def]; norm_num
  have hopt_int_n : Integrable (fun x ↦
      ‖correlatedGaussianOptField x‖ * correlatedGaussian2D x) volume := by
    simpa only [correlatedGaussianOptField_apply] using hw_int.1.const_mul
      ‖(WithLp.toLp 2 ![7 / 13, 11 / 13] : EuclideanSpace ℝ (Fin 2))‖
  have hsub_int_n : Integrable (fun x ↦
      ‖correlatedGaussianDir‖ * correlatedGaussian2D x) volume := by
    simpa [he] using hw_int.1
  refine ⟨contDiff_correlatedGaussian2D.of_le (by simp), correlatedGaussian2D_pos, hw_int.2,
    hw_fh.1, hw_fh.2, integrable_norm_sq_mul_correlatedGaussian2D, he,
    sliceDensity_and_locationFisherInfo_correlatedGaussian2D.2,
    contDiff_const, inner_correlatedGaussianOptField_dir, hopt_int_n, ?_, ?_,
    contDiff_const, fun _ ↦ by rw [real_inner_self_eq_norm_sq, he, one_pow],
    hsub_int_n, hsub.1, ?_⟩
  · simpa only [correlatedGaussianOptField_apply] using hopt.1
  · simpa only [correlatedGaussianOptField_apply, hopt_val] using hopt.2
  · rw [hsub.2, hsub_val]; norm_num

end CorrelatedGaussianWitness

end InformationTheory
