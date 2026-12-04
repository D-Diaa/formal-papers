/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.MeasureConvolutionAlgebra
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Bochner's Fourier–Stieltjes Bounded-Variation Limit Theorem

Defines the Fourier–Stieltjes transform `MeasureTheory.signedFourierStieltjes` on finite signed
Borel measures on `ℝ` via `MeasureTheory.fourierStieltjesReal` from
`PaperLib.Analysis.Fourier.MeasureConvolutionAlgebra`, develops Cartesian decomposition,
Gaussian mollification, and $L^1$ inversion identities, and proves Bochner's (1934)
bounded-variation limit theorem: if a sequence of finite signed or complex measures on `ℝ` has
uniformly bounded total variation `≤ B` and its Fourier–Stieltjes transforms converge uniformly on
every compact interval `[-R, R]` to a function `w : ℝ → ℂ`, then `w` is the Fourier–Stieltjes
transform of a unique finite signed (respectively complex) Borel measure of variation at most `B`.
Also supplies a nontrivial convergence witness and sharpness counterexamples showing neither the
uniform bounded-variation bound nor uniform convergence on compact intervals can be weakened.

## Main declarations

* `MeasureTheory.signedFourierStieltjes`: Fourier–Stieltjes transform on `SignedMeasure ℝ` via
  `MeasureTheory.fourierStieltjesReal` and `VectorMeasure.scalarMeasureOfReal`, with Jordan and
  Cartesian splits (`MeasureTheory.fourierStieltjesReal_eq_re_add_I_mul_im`,
  `MeasureTheory.signedFourierStieltjes_re_of_fourierStieltjesReal`,
  `MeasureTheory.signedFourierStieltjes_im_of_fourierStieltjesReal`), uniform total-variation bound,
  continuity, and uniqueness (`MeasureTheory.eq_of_signedFourierStieltjes_eq`).
* `MeasureTheory.fourierGaussianMollify`: Gaussian-regularized inverse Fourier integral,
  convolution identity (`MeasureTheory.fourierGaussianMollify_fourierStieltjesReal_eq`),
  uniform $L^1$ bound
  (`MeasureTheory.lintegral_enorm_fourierGaussianMollify_fourierStieltjesReal_le`,
  `MeasureTheory.integrable_fourierGaussianMollify_of_tendstoUniformlyOn_Icc`),
  and $L^1$ inversion (`MeasureTheory.fourier_fourierGaussianMollify_eq`).
* `MeasureTheory.exists_complexMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc`,
  `MeasureTheory.existsUnique_complexMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc`,
  `MeasureTheory.exists_signedMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc`,
  `MeasureTheory.existsUnique_signedMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc`:
  Bochner's bounded-variation limit theorems.
* `MeasureTheory.signedFourierStieltjes_dirac_inv_succ_witness`,
  `MeasureTheory.totalVariation_smul_dirac_zero`,
  `MeasureTheory.exists_tendstoUniformlyOn_Icc_unbounded_variation_not_fourierStieltjes`,
  `MeasureTheory.not_exists_signedMeasure_fourierStieltjes_eq_of_tendsto_gaussianReal`:
  non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open Complex Filter Set TopologicalSpace Topology
open scoped ENNReal NNReal Topology FourierTransform BoundedContinuousFunction ZeroAtInfty
  SchwartzMap OnePoint

namespace MeasureTheory

/-! ### 1. Fourier–Stieltjes transforms on `SignedMeasure ℝ` and Cartesian decomposition -/

section FourierStieltjesAPI

/-- Fourier–Stieltjes transform of a finite signed Borel measure `μ` on `ℝ`, defined via its
canonical complexification `VectorMeasure.scalarMeasureOfReal μ` and `fourierStieltjesReal`. -/
def signedFourierStieltjes (μ : SignedMeasure ℝ) (t : ℝ) : ℂ :=
  fourierStieltjesReal (VectorMeasure.scalarMeasureOfReal μ) t

theorem signedFourierStieltjes_def (μ : SignedMeasure ℝ) (t : ℝ) :
    signedFourierStieltjes μ t =
      fourierStieltjesReal (VectorMeasure.scalarMeasureOfReal μ) t := by
  rw [signedFourierStieltjes]

@[grind =]
theorem signedFourierStieltjes_apply (μ : SignedMeasure ℝ) (t : ℝ) :
    signedFourierStieltjes μ t =
      ∫ᵛ x, cexp ((t * x : ℝ) * I)
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal μ] := by
  rw [signedFourierStieltjes_def, fourierStieltjesReal_apply]

private lemma scalarMeasureOfReal_eq_toComplexMeasure (σ : SignedMeasure ℝ) :
    (VectorMeasure.scalarMeasureOfReal σ : ComplexMeasure ℝ) = σ.toComplexMeasure 0 := by
  ext s hs; simp [SignedMeasure.toComplexMeasure_apply, Complex.ext_iff]

private lemma scalarMeasureOfReal_toSignedMeasure (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    (VectorMeasure.scalarMeasureOfReal ρ.toSignedMeasure : ComplexMeasure ℝ) =
      ρ.withDensityᵥ (fun _ ↦ (1 : ℂ)) := by
  ext s hs; simp [Measure.toSignedMeasure_apply_measurable hs, withDensityᵥ_one_apply hs]

private lemma complexMeasure_re_add_I_im (μ : ComplexMeasure ℝ) :
    VectorMeasure.scalarMeasureOfReal μ.re + I • VectorMeasure.scalarMeasureOfReal μ.im = μ := by
  have h := VectorMeasure.scalarMeasureOfReal_realPart_add_I_smul_imagPart (X := ℝ) (𝕜 := ℂ) μ
  rwa [VectorMeasure.scalarMeasureRealPart_eq_re, VectorMeasure.scalarMeasureImagPart_eq_im] at h

/-- For a finite nonnegative measure `ρ` on `ℝ`, `signedFourierStieltjes ρ.toSignedMeasure`
agrees with `charFun ρ`. -/
@[simp] theorem signedFourierStieltjes_toSignedMeasure (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (t : ℝ) : signedFourierStieltjes ρ.toSignedMeasure t = charFun ρ t := by
  rw [signedFourierStieltjes_def, scalarMeasureOfReal_eq_toComplexMeasure,
    fourierStieltjesReal_toSignedMeasure_toComplexMeasure]

/-- Jordan split of `signedFourierStieltjes μ` as the difference of characteristic functions of
its positive and negative Jordan parts. -/
theorem signedFourierStieltjes_eq_charFun_posPart_sub_negPart (μ : SignedMeasure ℝ) (t : ℝ) :
    signedFourierStieltjes μ t =
      charFun μ.toJordanDecomposition.posPart t - charFun μ.toJordanDecomposition.negPart t := by
  conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
  rw [signedFourierStieltjes_def, JordanDecomposition.toSignedMeasure, map_sub,
    fourierStieltjesReal_sub, ← signedFourierStieltjes_def, ← signedFourierStieltjes_def,
    signedFourierStieltjes_toSignedMeasure, signedFourierStieltjes_toSignedMeasure]

@[simp] theorem signedFourierStieltjes_zero (t : ℝ) : signedFourierStieltjes 0 t = 0 := by
  rw [signedFourierStieltjes_def, map_zero, fourierStieltjesReal_zero]

@[simp] theorem signedFourierStieltjes_neg (μ : SignedMeasure ℝ) (t : ℝ) :
    signedFourierStieltjes (-μ) t = -signedFourierStieltjes μ t := by
  rw [signedFourierStieltjes_def, map_neg, fourierStieltjesReal_neg]; rfl

theorem signedFourierStieltjes_add (μ ν : SignedMeasure ℝ) (t : ℝ) :
    signedFourierStieltjes (μ + ν) t =
      signedFourierStieltjes μ t + signedFourierStieltjes ν t := by
  rw [signedFourierStieltjes_def, map_add, fourierStieltjesReal_add]; rfl

theorem signedFourierStieltjes_sub (μ ν : SignedMeasure ℝ) (t : ℝ) :
    signedFourierStieltjes (μ - ν) t =
      signedFourierStieltjes μ t - signedFourierStieltjes ν t := by
  rw [signedFourierStieltjes_def, map_sub, fourierStieltjesReal_sub]; rfl

@[simp] theorem signedFourierStieltjes_smul (c : ℝ) (μ : SignedMeasure ℝ) (t : ℝ) :
    signedFourierStieltjes (c • μ) t = (c : ℂ) * signedFourierStieltjes μ t := by
  rw [signedFourierStieltjes_def, map_smul, show (c • (VectorMeasure.scalarMeasureOfReal μ :
    ComplexMeasure ℝ)) = (c : ℂ) • VectorMeasure.scalarMeasureOfReal μ from rfl,
    fourierStieltjesReal_smul]; rfl

@[simp] theorem signedFourierStieltjes_zero_arg (μ : SignedMeasure ℝ) :
    signedFourierStieltjes μ 0 = (μ Set.univ : ℂ) := by
  rw [signedFourierStieltjes_def, fourierStieltjesReal_zero_arg,
    VectorMeasure.scalarMeasureOfReal_apply, ← RCLike.algebraMap_eq_ofReal,
    Complex.coe_algebraMap]

/-- Conjugate symmetry of `signedFourierStieltjes` for finite signed measures on `ℝ`. -/
theorem signedFourierStieltjes_neg_arg (μ : SignedMeasure ℝ) (t : ℝ) :
    signedFourierStieltjes μ (-t) = star (signedFourierStieltjes μ t) := by
  simp only [signedFourierStieltjes_eq_charFun_posPart_sub_negPart, charFun_neg]
  exact (star_sub _ _).symm

/-- Decomposition of `fourierStieltjesReal μ` into its real and imaginary signed parts. -/
theorem fourierStieltjesReal_eq_re_add_I_mul_im (μ : ComplexMeasure ℝ) (t : ℝ) :
    fourierStieltjesReal μ t =
      signedFourierStieltjes μ.re t + I * signedFourierStieltjes μ.im t := by
  conv_lhs => rw [← complexMeasure_re_add_I_im μ]
  rw [fourierStieltjesReal_add, fourierStieltjesReal_smul]; rfl

/-- Extracting `signedFourierStieltjes μ.re` by conjugate symmetrization. -/
theorem signedFourierStieltjes_re_of_fourierStieltjesReal (μ : ComplexMeasure ℝ) (t : ℝ) :
    signedFourierStieltjes μ.re t =
      (fourierStieltjesReal μ t + star (fourierStieltjesReal μ (-t))) / 2 := by
  rw [fourierStieltjesReal_eq_re_add_I_mul_im μ t,
    fourierStieltjesReal_eq_re_add_I_mul_im μ (-t), signedFourierStieltjes_neg_arg,
    signedFourierStieltjes_neg_arg, star_add, star_mul', star_star, star_star,
    show star I = -I by simp]; ring

/-- Extracting `signedFourierStieltjes μ.im` by conjugate antisymmetrization. -/
theorem signedFourierStieltjes_im_of_fourierStieltjesReal (μ : ComplexMeasure ℝ) (t : ℝ) :
    signedFourierStieltjes μ.im t =
      (fourierStieltjesReal μ t - star (fourierStieltjesReal μ (-t))) / (2 * I) := by
  rw [fourierStieltjesReal_eq_re_add_I_mul_im μ t,
    fourierStieltjesReal_eq_re_add_I_mul_im μ (-t), signedFourierStieltjes_neg_arg,
    signedFourierStieltjes_neg_arg, star_add, star_mul', star_star, star_star,
    show star I = -I by simp]
  field_simp [show (2 : ℂ) * I ≠ 0 by simp]; ring

/-- Uniform total-variation bound for `signedFourierStieltjes μ`. -/
theorem norm_signedFourierStieltjes_le (μ : SignedMeasure ℝ) (t : ℝ) :
    ‖signedFourierStieltjes μ t‖ ≤ μ.totalVariation.real Set.univ := by
  rw [signedFourierStieltjes_def, SignedMeasure.totalVariation_eq_variation,
    ← VectorMeasure.variation_scalarMeasureOfReal (𝕜 := ℂ) μ]
  exact norm_fourierStieltjesReal_le _ t

/-- Continuity of `signedFourierStieltjes μ` on `ℝ`. -/
theorem continuous_signedFourierStieltjes (μ : SignedMeasure ℝ) :
    Continuous (signedFourierStieltjes μ) :=
  continuous_fourierStieltjesReal (VectorMeasure.scalarMeasureOfReal μ)

/-- **Uniqueness of finite signed Borel measures on `ℝ` via `signedFourierStieltjes`.** -/
theorem eq_of_signedFourierStieltjes_eq {μ ν : SignedMeasure ℝ}
    (h : signedFourierStieltjes μ = signedFourierStieltjes ν) : μ = ν := by
  have hsc := eq_of_fourierStieltjesReal_eq (μ := VectorMeasure.scalarMeasureOfReal μ)
    (ν := VectorMeasure.scalarMeasureOfReal ν) h
  simpa only [VectorMeasure.scalarMeasureRealPart_scalarMeasureOfReal] using
    congrArg (VectorMeasure.scalarMeasureRealPart (X := ℝ) (𝕜 := ℂ)) hsc

end FourierStieltjesAPI

/-! ### 2. Gaussian mollification and $L^1$ Fourier inversion -/

section GaussianMollification

/-- Gaussian-mollified inverse Fourier transform of `w : ℝ → ℂ` at scale `δ : ℝ`:
`x ↦ (2π)⁻¹ ∫ t, exp (-i t x) * w(t) * exp (-δ t² / 2) dt`.

For `δ > 0` and bounded measurable `w`, the Gaussian factor `exp (-δ t² / 2)` ensures
integrability on `ℝ`. For `δ ≤ 0`, the definition is totalized without a positivity guard via
Mathlib's Bochner integral: it evaluates the literal integral whenever
`t ↦ w(t) * exp (-δ t² / 2)` is integrable (for example, the unmollified inverse Fourier integral
when `δ = 0` and `w ∈ L¹(ℝ)`), and takes the Bochner integral default value `0` whenever the
integrand fails to be integrable (such as for non-integrable `w` when `δ = 0`, or when
`exp (-δ t² / 2)` grows faster than `w` decays for `δ < 0`). All convolution and $L^1$ inversion
results explicitly assume `0 < δ`. -/
def fourierGaussianMollify (w : ℝ → ℂ) (δ x : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t : ℝ, cexp (-(t * x * I)) * (w t * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ))

theorem fourierGaussianMollify_def (w : ℝ → ℂ) (δ x : ℝ) :
    fourierGaussianMollify w δ x = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, cexp (-(t * x * I)) * (w t * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ)) := by
  rw [fourierGaussianMollify]

@[simp, grind =]
theorem fourierGaussianMollify_apply (w : ℝ → ℂ) (δ x : ℝ) :
    fourierGaussianMollify w δ x = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, cexp (-(t * x * I)) * (w t * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ)) :=
  fourierGaussianMollify_def w δ x

private lemma integrable_exp_neg_half_mul_sq {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : ℝ ↦ Real.exp (-(δ * t ^ 2 / 2))) := by
  rw [show (fun t : ℝ ↦ Real.exp (-(δ * t ^ 2 / 2))) =
    fun t : ℝ ↦ Real.exp (-(δ / 2) * t ^ 2) from funext fun t ↦ by ring_nf]
  exact integrable_exp_neg_mul_sq (half_pos hδ)

private lemma norm_mollify_integrand (δ x t : ℝ) (z : ℂ) :
    ‖cexp (-((t : ℂ) * x * I)) * (z * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ))‖ =
      ‖z‖ * Real.exp (-(δ * t ^ 2 / 2)) := by
  rw [norm_mul, norm_mul, show -((t : ℂ) * x * I) = ((-(t * x) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_ofReal]

private lemma continuous_mollify_integrand (f : ℝ → ℂ) (hf : Continuous f) (δ x : ℝ) :
    Continuous (fun t : ℝ ↦ cexp (-(t * x * I)) * (f t * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ))) := by
  fun_prop

private lemma integrable_mollify_integrand {f : ℝ → ℂ} (hf : Continuous f) {B : ℝ}
    (hbd : ∀ t, ‖f t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    Integrable (fun t : ℝ ↦
      cexp (-(t * x * I)) * (f t * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ))) volume :=
  ((integrable_exp_neg_half_mul_sq hδ).const_mul B).mono'
    (continuous_mollify_integrand f hf δ x).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by
      rw [norm_mollify_integrand]
      exact mul_le_mul_of_nonneg_right (hbd t) (Real.exp_pos _).le)

private lemma fourierGaussianMollify_charFun_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {vδ : ℝ≥0} (hv : 0 < vδ) (x : ℝ) :
    fourierGaussianMollify (fun t ↦ charFun ρ t) (vδ : ℝ) x =
      ∫ y : ℝ, (ProbabilityTheory.gaussianPDFReal x vδ y : ℂ) ∂ρ := by
  have hδ : (0 : ℝ) < (vδ : ℝ) := hv; rw [fourierGaussianMollify_def]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      (cexp (-(p.1 * x * I)) * cexp ((-((vδ : ℝ) * p.1 ^ 2 / 2) : ℝ) : ℂ)) *
        cexp ((p.1 * p.2 : ℝ) * I)) (volume.prod ρ) := by
    refine ((integrable_exp_neg_half_mul_sq hδ).comp_fst ρ).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, norm_mul,
      show -((p.1 : ℂ) * x * I) = ((-(p.1 * x) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one,
      Complex.norm_exp_ofReal]
  have h1 : (∫ t : ℝ, cexp (-(t * x * I)) *
        (charFun ρ t * cexp ((-((vδ : ℝ) * t ^ 2 / 2) : ℝ) : ℂ))) =
      ∫ t : ℝ, ∫ y : ℝ, (cexp (-(t * x * I)) * cexp ((-((vδ : ℝ) * t ^ 2 / 2) : ℝ) : ℂ)) *
        cexp ((t * y : ℝ) * I) ∂ρ := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    rw [mul_comm (charFun ρ t), ← mul_assoc, charFun_apply_real, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by push_cast; ring)
  rw [h1, integral_integral_swap hint_prod, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  have hin : (fun t : ℝ ↦ (cexp (-(t * x * I)) * cexp ((-((vδ : ℝ) * t ^ 2 / 2) : ℝ) : ℂ)) *
      cexp ((t * y : ℝ) * I)) = fun t : ℝ ↦
        cexp (I * ((y - x : ℝ) : ℂ) * t) * cexp (-(((vδ : ℝ) / 2 : ℝ) : ℂ) * t ^ 2) :=
    funext fun t ↦ by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hin, fourierIntegral_gaussian (by simpa using half_pos hδ)]
  have hsqrt : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (((Real.pi : ℂ) / (((vδ : ℝ) / 2 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2)) =
      ((Real.sqrt (2 * Real.pi * (vδ : ℝ)) : ℝ)⁻¹ : ℂ) := by
    rw [show (Real.pi : ℂ) / (((vδ : ℝ) / 2 : ℝ) : ℂ) = ((2 * Real.pi / vδ : ℝ) : ℂ) by
      push_cast; ring, show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    norm_cast; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity) (vδ : ℝ)]
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hd : 0 < Real.sqrt (vδ : ℝ) := Real.sqrt_pos.mpr hδ
    calc (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi) / Real.sqrt (vδ : ℝ))
        = (Real.sqrt (2 * Real.pi) ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi) / Real.sqrt (vδ : ℝ)) := by
          rw [Real.sq_sqrt (by positivity)]
      _ = (Real.sqrt (2 * Real.pi) * Real.sqrt (vδ : ℝ))⁻¹ := by field_simp [hpi.ne', hd.ne']
  have hexp : cexp (-((y - x : ℝ) : ℂ) ^ 2 / (4 * (((vδ : ℝ) / 2 : ℝ) : ℂ))) =
      ((Real.exp (-(y - x) ^ 2 / (2 * (vδ : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [← mul_assoc, hsqrt, hexp, ProbabilityTheory.gaussianPDFReal_def]; push_cast; rfl

private lemma integrable_gaussianPDFReal_ofReal (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {vδ : ℝ≥0} (hv : 0 < vδ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (ProbabilityTheory.gaussianPDFReal x vδ y : ℂ)) ρ :=
  Integrable.of_bound (by fun_prop) (Real.sqrt (2 * Real.pi * (vδ : ℝ)))⁻¹
    (ae_of_all _ fun y ↦ by
      have hδ : (0 : ℝ) < (vδ : ℝ) := hv
      rw [Complex.norm_real, Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
        ProbabilityTheory.gaussianPDFReal_def]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))

private lemma signed_gaussianPDFReal_eq (σ : SignedMeasure ℝ) {vδ : ℝ≥0} (hv : 0 < vδ) (x : ℝ) :
    fourierGaussianMollify (signedFourierStieltjes σ) vδ x =
      ∫ᵛ y : ℝ, (ProbabilityTheory.gaussianPDFReal x vδ y : ℂ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal σ] := by
  set j := σ.toJordanDecomposition
  have hp := integrable_mollify_integrand continuous_charFun
    (norm_charFun_le (μ := j.posPart)) hv x
  have hn := integrable_mollify_integrand continuous_charFun
    (norm_charFun_le (μ := j.negPart)) hv x
  have hlhs : fourierGaussianMollify (signedFourierStieltjes σ) vδ x =
      fourierGaussianMollify (fun t ↦ charFun j.posPart t) vδ x -
        fourierGaussianMollify (fun t ↦ charFun j.negPart t) vδ x := by
    rw [fourierGaussianMollify_def, fourierGaussianMollify_def, fourierGaussianMollify_def,
      ← mul_sub]; congr 1
    exact (integral_congr_ae (ae_of_all _ fun t ↦ by
      rw [signedFourierStieltjes_eq_charFun_posPart_sub_negPart]; ring)).trans
      (integral_sub hp hn)
  rw [hlhs, fourierGaussianMollify_charFun_eq j.posPart hv x,
    fourierGaussianMollify_charFun_eq j.negPart hv x]
  conv_rhs => rw [← σ.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, map_sub, VectorMeasure.integral_sub_vectorMeasure
    (integrable_gaussianPDFReal_ofReal _ hv x) (integrable_gaussianPDFReal_ofReal _ hv x),
    scalarMeasureOfReal_toSignedMeasure, scalarMeasureOfReal_toSignedMeasure,
    VectorMeasure.integral_mul_withDensityᵥ_one, VectorMeasure.integral_mul_withDensityᵥ_one]

/-- Exact convolution identity for `fourierGaussianMollify (fourierStieltjesReal μ) δ`:
it equals the integral of the Gaussian kernel `gaussianPDFReal x δ` against `μ`. -/
theorem fourierGaussianMollify_fourierStieltjesReal_eq (μ : ComplexMeasure ℝ)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    fourierGaussianMollify (fourierStieltjesReal μ) δ x =
      ∫ᵛ y : ℝ, (ProbabilityTheory.gaussianPDFReal x (⟨δ, hδ.le⟩ : ℝ≥0) y : ℂ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let vδ : ℝ≥0 := NNReal.mk δ hδ.le; have hv : 0 < vδ := hδ
  change _ = ∫ᵛ y : ℝ, (ProbabilityTheory.gaussianPDFReal x vδ y : ℂ)
    ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  have hre := integrable_mollify_integrand (continuous_signedFourierStieltjes μ.re)
    (norm_signedFourierStieltjes_le μ.re) hδ x
  have him := integrable_mollify_integrand (continuous_signedFourierStieltjes μ.im)
    (norm_signedFourierStieltjes_le μ.im) hδ x
  have hadd : (fun t : ℝ ↦ cexp (-(t * x * I)) *
        (fourierStieltjesReal μ t * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ))) = fun t : ℝ ↦
      cexp (-(t * x * I)) * (signedFourierStieltjes μ.re t * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ)) +
        I * (cexp (-(t * x * I)) *
          (signedFourierStieltjes μ.im t * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ))) :=
    funext fun t ↦ by rw [fourierStieltjesReal_eq_re_add_I_mul_im]; ring
  have hlhs : fourierGaussianMollify (fourierStieltjesReal μ) δ x =
      fourierGaussianMollify (signedFourierStieltjes μ.re) δ x +
        I * fourierGaussianMollify (signedFourierStieltjes μ.im) δ x := by
    rw [fourierGaussianMollify_def, fourierGaussianMollify_def, fourierGaussianMollify_def,
      hadd, integral_add hre (him.const_mul I), integral_const_mul, mul_add, mul_left_comm _ I]
  have hdv : δ = (vδ : ℝ) := rfl
  rw [hlhs, hdv, signed_gaussianPDFReal_eq μ.re hv x, signed_gaussianPDFReal_eq μ.im hv x]
  conv_rhs => rw [← complexMeasure_re_add_I_im μ]
  rw [VectorMeasure.integral_add_vectorMeasure (integrable_gaussianPDFReal_ofReal _ hv x)
    (integrable_gaussianPDFReal_ofReal _ hv x),
    VectorMeasure.integral_smul_vectorMeasure_mul]

/-- Uniform $L^1$ bound for the Gaussian mollification of `fourierStieltjesReal μ`. -/
theorem lintegral_enorm_fourierGaussianMollify_fourierStieltjesReal_le
    (μ : ComplexMeasure ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ x : ℝ, ‖fourierGaussianMollify (fourierStieltjesReal μ) δ x‖ₑ ≤
      μ.variation Set.univ := by
  let vδ : ℝ≥0 := NNReal.mk δ hδ.le
  have hpt (x : ℝ) : ‖fourierGaussianMollify (fourierStieltjesReal μ) δ x‖ₑ ≤
      ∫⁻ y : ℝ, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal x vδ y) ∂μ.variation := by
    rw [fourierGaussianMollify_fourierStieltjesReal_eq μ hδ x]
    refine VectorMeasure.eNorm_integral_le_lintegral_eNorm.trans ?_
    rw [show ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ = 1 from by
      rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnNorm,
        NNReal.coe_one, ContinuousLinearMap.opNorm_mul], one_mul]
    refine lintegral_mono fun y ↦ ?_
    change ‖(ProbabilityTheory.gaussianPDFReal x vδ y : ℂ)‖ₑ ≤ _
    rw [← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  calc ∫⁻ x : ℝ, ‖fourierGaussianMollify (fourierStieltjesReal μ) δ x‖ₑ
      ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ,
          ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal x vδ y) ∂μ.variation :=
        lintegral_mono hpt
    _ = ∫⁻ y : ℝ, ∫⁻ x : ℝ,
          ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal x vδ y) ∂volume ∂μ.variation :=
        lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ _ : ℝ, 1 ∂μ.variation := lintegral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only
        rw [show (fun x : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal x vδ y)) =
            fun x : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal y vδ x) from
          funext fun x ↦ by simp only [ProbabilityTheory.gaussianPDFReal_def, sub_sq]; ring_nf,
          ProbabilityTheory.lintegral_gaussianPDFReal_eq_one (v := vδ) y
            (Subtype.ext_iff.not.mpr hδ.ne')])
    _ = μ.variation Set.univ := by simp

private lemma tendsto_of_tendstoUniformlyOn_Icc {F : ℕ → ℝ → ℂ} {w : ℝ → ℂ}
    (hconv : ∀ R : ℝ, TendstoUniformlyOn F w atTop (Set.Icc (-R) R)) (t : ℝ) :
    Tendsto (fun n ↦ F n t) atTop (𝓝 (w t)) :=
  (hconv |t|).tendsto_at ⟨neg_abs_le t, le_abs_self t⟩

private lemma continuous_and_norm_le_of_tendstoUniformlyOn_Icc
    (μs : ℕ → ComplexMeasure ℝ) {B : ℝ} (hvar : ∀ n, (μs n).variation.real Set.univ ≤ B)
    {w : ℝ → ℂ} (hconv : ∀ R : ℝ, TendstoUniformlyOn
      (fun n t ↦ fourierStieltjesReal (μs n) t) w atTop (Set.Icc (-R) R)) :
    Continuous w ∧ ∀ t, ‖w t‖ ≤ B := by
  refine ⟨continuous_iff_continuousAt.mpr fun t₀ ↦ ((hconv (|t₀| + 1)).continuousOn
      (Eventually.frequently (Eventually.of_forall fun n ↦
        (continuous_fourierStieltjesReal (μs n)).continuousOn))).continuousAt
      (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀])),
    fun t ↦ le_of_tendsto
      (continuous_norm.continuousAt.tendsto.comp (tendsto_of_tendstoUniformlyOn_Icc hconv t))
      (Eventually.of_forall fun n ↦ (norm_fourierStieltjesReal_le (μs n) t).trans (hvar n))⟩

private lemma continuous_fourierGaussianMollify_of_bd {f : ℝ → ℂ} (hf_cont : Continuous f)
    {B : ℝ} (hf_bd : ∀ t, ‖f t‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fourierGaussianMollify f δ) := by
  simp_rw [funext (fourierGaussianMollify_def f δ)]
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun t ↦ B * Real.exp (-(δ * t ^ 2 / 2)))
    (fun x ↦ (continuous_mollify_integrand f hf_cont δ x).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun t ↦ by
      rw [norm_mollify_integrand]; exact mul_le_mul_of_nonneg_right (hf_bd t) (Real.exp_pos _).le)
    ((integrable_exp_neg_half_mul_sq hδ).const_mul B)
    (ae_of_all _ fun t ↦ by fun_prop))

/-- If `fourierStieltjesReal (μs n) → w` uniformly on compact intervals and
`(μs n).variation.real Set.univ ≤ B`, then `fourierGaussianMollify w δ` is continuous,
integrable on `ℝ`, and has $L^1$ norm at most `B`. -/
theorem integrable_fourierGaussianMollify_of_tendstoUniformlyOn_Icc
    (μs : ℕ → ComplexMeasure ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hvar : ∀ n, (μs n).variation.real Set.univ ≤ B) {w : ℝ → ℂ}
    (hconv : ∀ R : ℝ, TendstoUniformlyOn (fun n t ↦ fourierStieltjesReal (μs n) t) w atTop
      (Set.Icc (-R) R))
    {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fourierGaussianMollify w δ) ∧
      Integrable (fourierGaussianMollify w δ) volume ∧
      ∫ x : ℝ, ‖fourierGaussianMollify w δ x‖ ≤ B := by
  obtain ⟨hw_cont, hw_bd⟩ := continuous_and_norm_le_of_tendstoUniformlyOn_Icc μs hvar hconv
  have hw_pt := tendsto_of_tendstoUniformlyOn_Icc hconv
  have hcont := continuous_fourierGaussianMollify_of_bd hw_cont hw_bd hδ
  have hpt (x : ℝ) :
      Tendsto (fun n ↦ fourierGaussianMollify (fourierStieltjesReal (μs n)) δ x) atTop
        (𝓝 (fourierGaussianMollify w δ x)) := by
    simp only [fourierGaussianMollify_def]
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
      (fun t ↦ B * Real.exp (-(δ * t ^ 2 / 2)))
      (fun n ↦ (continuous_mollify_integrand _
        (continuous_fourierStieltjesReal (μs n)) δ x).aestronglyMeasurable)
      ((integrable_exp_neg_half_mul_sq hδ).const_mul B)
      (fun n ↦ ae_of_all _ fun t ↦ by
        rw [norm_mollify_integrand]
        exact mul_le_mul_of_nonneg_right
          ((norm_fourierStieltjesReal_le (μs n) t).trans (hvar n)) (Real.exp_pos _).le)
      (ae_of_all _ fun t ↦ tendsto_const_nhds.mul ((hw_pt t).mul tendsto_const_nhds)))
  have hlin : ∫⁻ x : ℝ, ‖fourierGaussianMollify w δ x‖ₑ ≤ ENNReal.ofReal B := by
    simp_rw [show ∀ x, ‖fourierGaussianMollify w δ x‖ₑ =
        liminf (fun n ↦ ‖fourierGaussianMollify (fourierStieltjesReal (μs n)) δ x‖ₑ) atTop
      from fun x ↦ ((continuous_eNorm.continuousAt.tendsto).comp (hpt x)).liminf_eq.symm]
    refine (lintegral_liminf_le fun n ↦ (continuous_fourierGaussianMollify_of_bd
      (continuous_fourierStieltjesReal (μs n))
      (fun t ↦ (norm_fourierStieltjesReal_le (μs n) t).trans (hvar n)) hδ).eNorm.measurable
      ).trans (liminf_le_of_frequently_le (Eventually.of_forall fun n ↦ ?_).frequently)
    refine (lintegral_enorm_fourierGaussianMollify_fourierStieltjesReal_le (μs n) hδ).trans ?_
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hvar n)
  have hint : Integrable (fourierGaussianMollify w δ) volume :=
    ⟨hcont.aestronglyMeasurable, hlin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hcont, hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
    hint.norm.aestronglyMeasurable]
  simp_rw [ofReal_norm]; exact ENNReal.toReal_le_of_le_ofReal hB hlin

/-- $L^1$ Fourier inversion for `fourierGaussianMollify w δ`:
`∫ x, exp (i t x) * fourierGaussianMollify w δ x dx = w(t) * exp (-δ t² / 2)`. -/
theorem fourier_fourierGaussianMollify_eq
    (μs : ℕ → ComplexMeasure ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hvar : ∀ n, (μs n).variation.real Set.univ ≤ B) {w : ℝ → ℂ}
    (hconv : ∀ R : ℝ, TendstoUniformlyOn (fun n t ↦ fourierStieltjesReal (μs n) t) w atTop
      (Set.Icc (-R) R))
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ∫ x : ℝ, cexp ((t * x : ℝ) * I) * fourierGaussianMollify w δ x =
      w t * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ) := by
  obtain ⟨hw_cont, hw_bd⟩ := continuous_and_norm_le_of_tendstoUniformlyOn_Icc μs hvar hconv
  obtain ⟨_, h_int, _⟩ :=
    integrable_fourierGaussianMollify_of_tendstoUniformlyOn_Icc μs hB hvar hconv hδ
  let G : ℝ → ℂ := fun s ↦ w s * cexp ((-(δ * s ^ 2 / 2) : ℝ) : ℂ)
  let F : ℝ → ℂ := fun v ↦ G ((-2 * Real.pi) • v)
  have hG_cont : Continuous G := by fun_prop
  have hG_int : Integrable G volume :=
    ((integrable_exp_neg_half_mul_sq hδ).const_mul B).mono' hG_cont.aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal]
        exact mul_le_mul_of_nonneg_right (hw_bd s) (Real.exp_pos _).le)
  have hF_cont : Continuous F := by fun_prop
  have hF_int : Integrable F volume :=
    hG_int.comp_smul (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Real.pi_ne_zero)
  have hmoll_eq : fourierGaussianMollify w δ = 𝓕⁻ F := by
    ext x
    have hcomp :
        ∫ v : ℝ, cexp (-(↑(-2 * Real.pi * v) * ↑x * I)) * G (-2 * Real.pi * v) =
          (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, cexp (-(↑y * ↑x * I)) * G y := by
      have hc :=
        Measure.integral_comp_mul_left (fun s : ℝ ↦ cexp (-(s * x * I)) * G s) (-2 * Real.pi)
      rw [abs_inv, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos, Complex.real_smul] at hc
      simpa using hc
    rw [fourierGaussianMollify_def, Real.fourierInv_eq', ← Complex.ofReal_inv, ← hcomp]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      simp only [F, G, smul_eq_mul, RCLike.inner_apply, conj_trivial]; push_cast; ring_nf)
  have hF_fourier_int : Integrable (𝓕 F) volume := by
    rw [show 𝓕 F = fun v ↦ fourierGaussianMollify w δ (-v) from
      funext fun v ↦ by rw [hmoll_eq, Real.fourierInv_eq_fourier_neg, neg_neg]]
    exact h_int.comp_neg
  have hinv :=
    congrFun (hF_cont.fourier_fourierInv_eq hF_int hF_fourier_int) (-(2 * Real.pi)⁻¹ * t)
  rw [← hmoll_eq, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hleft : (∫ x : ℝ, cexp ((-2 * Real.pi * x * (-(2 * Real.pi)⁻¹ * t) : ℝ) * I) •
      fourierGaussianMollify w δ x) =
      ∫ x : ℝ, cexp ((t * x : ℝ) * I) * fourierGaussianMollify w δ x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      change cexp _ * _ = _; congr 2; push_cast; field_simp [hpi])
  have hright : F (-(2 * Real.pi)⁻¹ * t) = w t * cexp ((-(δ * t ^ 2 / 2) : ℝ) : ℂ) := by
    simp only [F, G, smul_eq_mul]
    rw [show (-2 * Real.pi) * (-(2 * Real.pi)⁻¹ * t) = t by field_simp [hpi]]
  rw [← hleft, hinv, hright]

end GaussianMollification

/-! ### 3. Compactification, weak subsequential limits, and Bochner's BV limit theorem -/

section BochnerVariationLimit

private abbrev WeakLim {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (e : OnePoint ℝ ≃ₜ S) (ψ : ℕ → ℕ) (p : ℕ → Measure ℝ) (ν : Measure S) : Prop :=
  ∀ g : BoundedContinuousFunction S ℝ,
    Tendsto (fun m ↦ ∫ s, g s ∂(p (ψ m)).map (fun x : ℝ ↦ e ↑x)) atTop (𝓝 (∫ s, g s ∂ν))

private lemma exists_subseq_five_tendsto
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [PseudoMetrizableSpace S] [SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    (e : OnePoint ℝ ≃ₜ S) (p₁ p₂ p₃ p₄ p₅ : ℕ → Measure ℝ) (C : ℝ≥0)
    (hm₁ : ∀ n, (p₁ n).map (fun x : ℝ ↦ e ↑x) Set.univ ≤ C)
    (hm₂ : ∀ n, (p₂ n).map (fun x : ℝ ↦ e ↑x) Set.univ ≤ C)
    (hm₃ : ∀ n, (p₃ n).map (fun x : ℝ ↦ e ↑x) Set.univ ≤ C)
    (hm₄ : ∀ n, (p₄ n).map (fun x : ℝ ↦ e ↑x) Set.univ ≤ C)
    (hm₅ : ∀ n, (p₅ n).map (fun x : ℝ ↦ e ↑x) Set.univ ≤ C) :
    ∃ (ν₁ ν₂ ν₃ ν₄ ν₅ : Measure S) (ψ : ℕ → ℕ),
      IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ ∧ IsFiniteMeasure ν₃ ∧
      IsFiniteMeasure ν₄ ∧ IsFiniteMeasure ν₅ ∧ StrictMono ψ ∧ ν₅ Set.univ ≤ C ∧
      WeakLim e ψ p₁ ν₁ ∧ WeakLim e ψ p₂ ν₂ ∧ WeakLim e ψ p₃ ν₃ ∧
      WeakLim e ψ p₄ ν₄ ∧ WeakLim e ψ p₅ ν₅ := by
  let ι : ℝ → S := fun x ↦ e ↑x
  obtain ⟨ν₁, φ₁, hν₁, hφ₁, -, ht₁⟩ := TauCeti.finite_measure_subseq_limit
    (fun k ↦ (p₁ k).map ι) C hm₁ IsTightMeasureSet.of_compactSpace
  obtain ⟨ν₂, φ₂, hν₂, hφ₂, -, ht₂⟩ := TauCeti.finite_measure_subseq_limit
    (fun k ↦ (p₂ (φ₁ k)).map ι) C (fun k ↦ hm₂ _) IsTightMeasureSet.of_compactSpace
  obtain ⟨ν₃, φ₃, hν₃, hφ₃, -, ht₃⟩ := TauCeti.finite_measure_subseq_limit
    (fun k ↦ (p₃ (φ₁ (φ₂ k))).map ι) C (fun k ↦ hm₃ _) IsTightMeasureSet.of_compactSpace
  obtain ⟨ν₄, φ₄, hν₄, hφ₄, -, ht₄⟩ := TauCeti.finite_measure_subseq_limit
    (fun k ↦ (p₄ (φ₁ (φ₂ (φ₃ k)))).map ι) C (fun k ↦ hm₄ _) IsTightMeasureSet.of_compactSpace
  obtain ⟨ν₅, φ₅, hν₅, hφ₅, hm₅', ht₅⟩ := TauCeti.finite_measure_subseq_limit
    (fun k ↦ (p₅ (φ₁ (φ₂ (φ₃ (φ₄ k))))).map ι) C (fun k ↦ hm₅ _) IsTightMeasureSet.of_compactSpace
  refine ⟨ν₁, ν₂, ν₃, ν₄, ν₅, φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄ ∘ φ₅, hν₁, hν₂, hν₃, hν₄, hν₅,
    hφ₁.comp (hφ₂.comp (hφ₃.comp (hφ₄.comp hφ₅))), hm₅',
    fun g ↦ (ht₁ g).comp (hφ₂.comp (hφ₃.comp (hφ₄.comp hφ₅))).tendsto_atTop,
    fun g ↦ (ht₂ g).comp (hφ₃.comp (hφ₄.comp hφ₅)).tendsto_atTop,
    fun g ↦ (ht₃ g).comp (hφ₄.comp hφ₅).tendsto_atTop,
    fun g ↦ (ht₄ g).comp hφ₅.tendsto_atTop, ht₅⟩

private lemma abs_integral_sub_measureReal_le
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {m ρ : Measure S} [IsFiniteMeasure m] [IsFiniteMeasure ρ] (hρm : ρ ≤ m)
    {E K U : Set S} (hE : MeasurableSet E) (hKcl : IsClosed K) (hUo : IsOpen U)
    (hKE : K ⊆ E) (hEU : E ⊆ U) (f : C(S, ℝ))
    (hf0 : Set.EqOn f 0 Uᶜ) (hf1 : Set.EqOn f 1 K) (hf01 : ∀ s, f s ∈ Set.Icc 0 1)
    {ε' : ℝ} (hEK : m (E \ K) < ENNReal.ofReal ε') (hUE : m (U \ E) < ENNReal.ofReal ε')
    (hε' : 0 < ε') :
    |∫ s, f s ∂ρ - ρ.real E| ≤ 2 * ε' := by
  classical
  have hint_f : Integrable f ρ := Integrable.of_bound f.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hf01 s).1], (hf01 s).2⟩)
  have hint_E : Integrable (E.indicator fun _ ↦ (1 : ℝ)) ρ :=
    IntegrableOn.integrable_indicator integrableOn_const hE
  have hS_meas : MeasurableSet ((U \ E) ∪ (E \ K)) :=
    (hUo.measurableSet.diff hE).union (hE.diff hKcl.measurableSet)
  have hpt (s : S) : |f s - E.indicator (fun _ ↦ (1 : ℝ)) s| ≤
      ((U \ E) ∪ (E \ K)).indicator (fun _ ↦ (1 : ℝ)) s := by
    by_cases hsK : s ∈ K
    · rw [hf1 hsK, Pi.one_apply, indicator_of_mem (hKE hsK), sub_self, abs_zero]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · by_cases hsU : s ∈ U
      · by_cases hsE : s ∈ E
        · rw [indicator_of_mem hsE,
            indicator_of_mem (show s ∈ (U \ E) ∪ (E \ K) from Or.inr ⟨hsE, hsK⟩), abs_le]
          exact ⟨by linarith [(hf01 s).1], by linarith [(hf01 s).2]⟩
        · rw [indicator_of_notMem hsE,
            indicator_of_mem (show s ∈ (U \ E) ∪ (E \ K) from Or.inl ⟨hsU, hsE⟩),
            sub_zero, abs_le]
          exact ⟨by linarith [(hf01 s).1], by linarith [(hf01 s).2]⟩
      · rw [hf0 hsU, Pi.zero_apply, indicator_of_notMem fun h ↦ hsU (hEU h), sub_zero, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  calc |∫ s, f s ∂ρ - ρ.real E|
      = |∫ s, (f s - E.indicator (fun _ ↦ (1 : ℝ)) s) ∂ρ| := by
        rw [← show ∫ s, E.indicator (fun _ ↦ (1 : ℝ)) s ∂ρ = ρ.real E from by
          rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one],
          integral_sub hint_f hint_E]
    _ ≤ ∫ s, |f s - E.indicator (fun _ ↦ (1 : ℝ)) s| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ s, ((U \ E) ∪ (E \ K)).indicator (fun _ ↦ (1 : ℝ)) s ∂ρ := integral_mono
        (hint_f.sub hint_E).abs (IntegrableOn.integrable_indicator integrableOn_const hS_meas) hpt
    _ = ρ.real ((U \ E) ∪ (E \ K)) := by
        rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ m.real ((U \ E) ∪ (E \ K)) := ENNReal.toReal_mono (measure_ne_top m _) (hρm _)
    _ ≤ 2 * ε' := by
        rw [measureReal_def]
        refine ENNReal.toReal_le_of_le_ofReal (by linarith) ((measure_union_le _ _).trans ?_)
        rw [two_mul, ENNReal.ofReal_add hε'.le hε'.le]; exact add_le_add hUE.le hEK.le

private lemma complexMeasure_variation_le_of_tendsto_compact
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [NormalSpace S]
    [PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    (ν₁ ν₂ ν₃ ν₄ νR : Measure S)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃]
    [IsFiniteMeasure ν₄] [IsFiniteMeasure νR]
    (hdom : ∀ (f : C(S, ℝ)), (∀ s, 0 ≤ f s) → ∀ (a b : ℝ), a ^ 2 + b ^ 2 ≤ 1 →
      a * (∫ s, f s ∂ν₁ - ∫ s, f s ∂ν₂) + b * (∫ s, f s ∂ν₃ - ∫ s, f s ∂ν₄) ≤
        ∫ s, f s ∂νR) :
    ((VectorMeasure.scalarMeasureOfReal (ν₁.toSignedMeasure - ν₂.toSignedMeasure) +
      Complex.I • VectorMeasure.scalarMeasureOfReal
        (ν₃.toSignedMeasure - ν₄.toSignedMeasure) : ComplexMeasure S).variation) ≤ νR := by
  set μS : ComplexMeasure S :=
    VectorMeasure.scalarMeasureOfReal (ν₁.toSignedMeasure - ν₂.toSignedMeasure) +
      Complex.I • VectorMeasure.scalarMeasureOfReal (ν₃.toSignedMeasure - ν₄.toSignedMeasure)
  set m : Measure S := ν₁ + ν₂ + ν₃ + ν₄ + νR
  have h1m : ν₁ ≤ m := Measure.le_add_right <| Measure.le_add_right <|
    Measure.le_add_right <| Measure.le_add_right le_rfl
  have h2m : ν₂ ≤ m := Measure.le_add_right <| Measure.le_add_right <|
    Measure.le_add_right <| Measure.le_add_left le_rfl
  have h3m : ν₃ ≤ m := Measure.le_add_right <| Measure.le_add_right <| Measure.le_add_left le_rfl
  have h4m : ν₄ ≤ m := Measure.le_add_right <| Measure.le_add_left le_rfl
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
  rw [← ofReal_measureReal (s := E) (μ := νR), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  by_cases h0 : μS E = 0
  · rw [h0, norm_zero]; linarith [measureReal_nonneg (μ := νR) (s := E)]
  set ε' : ℝ := ε / 10; have hε' : 0 < ε' := by positivity
  obtain ⟨K, hKE, _, hKcl, hEK⟩ := hE.exists_isCompact_isClosed_sdiff_lt (μ := m)
    (measure_ne_top m E) (ENNReal.ofReal_pos.mpr hε').ne'
  obtain ⟨U, hEU, hUo, _, hUE⟩ :=
    hE.exists_isOpen_sdiff_lt (μ := m) (measure_ne_top m E) (ENNReal.ofReal_pos.mpr hε').ne'
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl hKcl
    (Set.disjoint_left.mpr fun s hsU hsK ↦ hsU (hEU (hKE hsK)))
  have habs_int (ρ : Measure S) [IsFiniteMeasure ρ] (hρm : ρ ≤ m) :=
    abs_integral_sub_measureReal_le hρm hE hKcl hUo hKE hEU f hf0 hf1 hf01 hEK hUE hε'
  set r : ℝ := ‖μS E‖; have hr : 0 < r := norm_pos_iff.mpr h0
  set a : ℝ := (μS E).re / r; set b : ℝ := (μS E).im / r
  have hns : (μS E).re ^ 2 + (μS E).im ^ 2 = r ^ 2 := by
    simpa [r, Complex.normSq_apply, ← sq] using (Complex.normSq_eq_norm_sq (μS E))
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by dsimp [a, b]; field_simp [hr.ne']; exact hns
  have hnorm_eq : r = a * (ν₁.real E - ν₂.real E) + b * (ν₃.real E - ν₄.real E) := by
    rw [show ν₁.real E - ν₂.real E = (μS E).re by
        simp [μS, add_apply, smul_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hE],
      show ν₃.real E - ν₄.real E = (μS E).im by
        simp [μS, add_apply, smul_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hE]]
    dsimp [a, b]; field_simp [hr.ne']; exact hns.symm
  have hmul_sub (c : ℝ) (hc : c ^ 2 ≤ 1) (x₁ x₂ y₁ y₂ : ℝ) (hx : |y₁ - x₁| ≤ 2 * ε')
      (hy : |y₂ - x₂| ≤ 2 * ε') : c * (x₁ - x₂) ≤ c * (y₁ - y₂) + 4 * ε' := by
    have hbd : |c * ((x₁ - x₂) - (y₁ - y₂))| ≤ 4 * ε' := by
      rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)).trans ?_
      rw [show (x₁ - x₂) - (y₁ - y₂) = -(y₁ - x₁) + (y₂ - x₂) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    linarith [(abs_le.mp hbd).2]
  have ha_diff := hmul_sub a (by linarith [hab_sq, sq_nonneg b])
    (ν₁.real E) (ν₂.real E) (∫ s, f s ∂ν₁) (∫ s, f s ∂ν₂) (habs_int ν₁ h1m) (habs_int ν₂ h2m)
  have hb_diff := hmul_sub b (by linarith [hab_sq, sq_nonneg a])
    (ν₃.real E) (ν₄.real E) (∫ s, f s ∂ν₃) (∫ s, f s ∂ν₄) (habs_int ν₃ h3m) (habs_int ν₄ h4m)
  have hR := abs_le.mp (habs_int νR (Measure.le_add_left le_rfl))
  have hdom_f := hdom f (fun s ↦ (hf01 s).1) a b hab_sq.le
  linarith [hR.2, hnorm_eq, show (10 : ℝ) * ε' = ε by dsimp [ε']; ring]

private lemma eq_of_integral_schwartz_eq_zero {d : ℝ → ℂ} (hd : Continuous d)
    (hint : ∀ g : 𝓢(ℝ, ℂ), ∫ t : ℝ, g t * d t = 0) : ∀ t : ℝ, d t = 0 := by
  intro t₀; by_contra hne; set c : ℂ := star (d t₀)
  have hpos₀ : 0 < (c * d t₀).re := by
    have hm : c * d t₀ = ((‖d t₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [show c = starRingEnd ℂ (d t₀) from rfl, Complex.conj_mul']; norm_cast
    rw [hm, Complex.ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hcont_re : Continuous fun t : ℝ ↦ (c * d t).re :=
    Complex.continuous_re.comp (continuous_const.mul hd)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_re) t₀ hpos₀
  let b : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let g : 𝓢(ℝ, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hzero : ∫ t : ℝ, b t * (c * d t).re = 0 := by
    have hcomm := Complex.reCLM.integral_comp_comm <|
      (continuous_const.mul (g.continuous.mul hd)).integrable_of_hasCompactSupport (μ := volume)
        (((b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right).comp_left (mul_zero c))
    change ∫ t : ℝ, (c * (g t * d t)).re = (∫ t : ℝ, c * (g t * d t)).re at hcomm
    rw [integral_const_mul, hint g, mul_zero, Complex.zero_re] at hcomm
    rwa [show (fun t : ℝ ↦ (c * (g t * d t)).re) = fun t : ℝ ↦ b t * (c * d t).re from
      funext fun t ↦ by rw [show g t = (b t : ℂ) from rfl,
        show c * ((b t : ℂ) * d t) = (b t : ℂ) * (c * d t) by ring, Complex.re_ofReal_mul]]
      at hcomm
  have hpos_int : 0 < ∫ t : ℝ, b t * (c * d t).re := by
    rw [integral_pos_iff_support_of_nonneg_ae (f := fun t : ℝ ↦ b t * (c * d t).re)
      (ae_of_all _ fun t ↦ by
        dsimp only [Pi.zero_apply]
        by_cases ht : t ∈ Metric.ball t₀ r
        · exact mul_nonneg b.nonneg (le_of_lt (hball ht))
        · rw [b.zero_of_le_dist (not_lt.mp (Metric.mem_ball.not.mp ht)), zero_mul])
      ((b.continuous.mul hcont_re).integrable_of_hasCompactSupport (μ := volume)
        b.hasCompactSupport.mul_right)]
    refine (Metric.measure_ball_pos volume t₀ (half_pos hr)).trans_le (measure_mono fun t ht ↦ ?_)
    rw [Function.mem_support, b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht), one_mul]
    exact ne_of_gt (hball (Metric.ball_subset_ball (by linarith) ht))
  linarith

private def posDens (q : ℝ → ℝ) : Measure ℝ := volume.withDensity (ENNReal.ofReal ∘ q)

private lemma isFiniteMeasure_posDens {q : ℝ → ℝ} (hq : Integrable q volume) :
    IsFiniteMeasure (posDens q) :=
  ⟨by rw [posDens, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact (lintegral_mono fun x ↦ by
        change ENNReal.ofReal (q x) ≤ ‖q x‖ₑ
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hq.2⟩

private lemma isFiniteMeasure_comap {S : Type*} [MeasurableSpace S] (ι : ℝ → S)
    (ν : Measure S) [IsFiniteMeasure ν] : IsFiniteMeasure (ν.comap ι) :=
  ⟨(Measure.comap_apply_le _ _ nullMeasurableSet_univ).trans_lt (measure_lt_top ν _)⟩

private lemma integrable_re_of {f : ℝ → ℂ} (hf : Integrable f volume) :
    Integrable (fun x ↦ (f x).re) volume := by
  simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hf

private lemma integrable_im_of {f : ℝ → ℂ} (hf : Integrable f volume) :
    Integrable (fun x ↦ (f x).im) volume := by
  simpa [Complex.imCLM_apply] using Complex.imCLM.integrable_comp hf

private lemma integrable_schwartz_mul (g : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ} (hf_c : Continuous f)
    {M : ℝ} (hf_b : ∀ t, ‖f t‖ ≤ M) : Integrable (fun t : ℝ ↦ g t * f t) volume :=
  (g.integrable.norm.mul_const M).mono'
    (g.continuous.aestronglyMeasurable.mul hf_c.aestronglyMeasurable)
    (ae_of_all _ fun t ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf_b t) (norm_nonneg _))

private lemma integral_ofReal_mul_eq (ρ : Measure ℝ) {f : ℝ → ℝ} (hf : Integrable f ρ) :
    Integrable (fun x : ℝ ↦ (f x : ℂ)) ρ ∧
      ∫ x : ℝ, (f x : ℂ) ∂ρ = ((∫ x, f x ∂ρ : ℝ) : ℂ) :=
  ⟨Complex.ofRealCLM.integrable_comp hf,
    by simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hf⟩

private lemma wd_signed_integral_sub (f : ℝ → ℝ) {C : ℝ} (hf_bd : ∀ x, |f x| ≤ C)
    (hf_meas : Measurable f) (q : ℝ → ℝ) (hq : Integrable q volume) :
    ∫ x, f x ∂posDens q - ∫ x, f x ∂posDens (fun x ↦ -q x) = ∫ x, f x * q x ∂volume := by
  have hC0 : 0 ≤ C := (abs_nonneg (f 0)).trans (hf_bd 0)
  have h_pos {r : ℝ → ℝ} (hr : Integrable r volume) :
      Integrable (fun x ↦ f x * max (r x) 0) volume :=
    (hr.norm.const_mul C).mono' (hf_meas.aestronglyMeasurable.mul
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hr.aestronglyMeasurable))
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
        exact mul_le_mul (hf_bd x) (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) hC0)
  have hw (r : ℝ → ℝ) (hr : Integrable r volume) :
      ∫ x, f x ∂posDens r = ∫ x, f x * max (r x) 0 ∂volume := by
    rw [posDens, integral_withDensity_eq_integral_toReal_smul₀
      (ENNReal.measurable_ofReal.comp_aemeasurable hr.aemeasurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [Function.comp_def]; rw [ENNReal.toReal_ofReal', smul_eq_mul, mul_comm])
  have hqneg : Integrable (fun x ↦ -q x) volume := hq.neg
  rw [hw q hq, hw (fun x ↦ -q x) hqneg, ← integral_sub (h_pos hq) (h_pos hqneg)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [← mul_sub, show max (q x) 0 - max (-q x) 0 = q x by
      rcases le_total (q x) 0 with hq0 | hq0 <;> simp [hq0]])

private lemma tendsto_c0_comap_of_sphere
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (e : OnePoint ℝ ≃ₜ S) (j : ℕ → Measure ℝ) (ν : Measure S)
    (hj : ∀ k, IsFiniteMeasure (j k)) [IsFiniteMeasure ν] (ψ : ℕ → ℕ) (ht : WeakLim e ψ j ν)
    (f : C₀(ℝ, ℝ)) :
    Tendsto (fun m ↦ ∫ x, f x ∂j (ψ m)) atTop (𝓝 (∫ x, f x ∂ν.comap (fun x : ℝ ↦ e ↑x))) := by
  let ι : ℝ → S := fun x ↦ e (x : OnePoint ℝ)
  have hι : IsOpenEmbedding ι := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  let g : BoundedContinuousFunction S ℝ :=
    BoundedContinuousFunction.mkOfCompact (f.toOnePoint.comp ⟨e.symm, e.symm.continuous⟩)
  have hmap (p : Measure ℝ) [IsFiniteMeasure p] : ∫ s, g s ∂(p.map ι) = ∫ x, f x ∂p := by
    rw [integral_map hι.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp [g, ι, ZeroAtInftyContinuousMap.toOnePoint_coe])
  have hright : ∫ s, g s ∂ν = ∫ x, f x ∂(ν.comap ι) := by
    have h_ind : (fun s : S ↦ g s) = (Set.range ι).indicator (fun s ↦ g s) := by
      ext s; by_cases hs : s ∈ Set.range ι
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]
        cases hzs : e.symm s with
        | infty => simp [g, hzs]
        | coe x => exact False.elim (hs ⟨x, by simp [ι, ← hzs]⟩)
    rw [h_ind, integral_indicator hι.isOpen_range.measurableSet]
    change ∫ s, g s ∂(ν.restrict (Set.range ι)) = ∫ x, f x ∂(ν.comap ι)
    rw [← hι.measurableEmbedding.map_comap ν]; exact hmap (ν.comap ι)
  rw [← hright]; exact (ht g).congr fun m ↦ have _ := hj (ψ m); hmap (j (ψ m))

private lemma tendsto_integral_c0_mul_signedPart
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (e : OnePoint ℝ ≃ₜ S) (u : ℕ → ℝ → ℝ) (hu : ∀ k, Integrable (u k) volume)
    (νp νm : Measure S) [IsFiniteMeasure νp] [IsFiniteMeasure νm] (ψ : ℕ → ℕ)
    (htp : WeakLim e ψ (fun k ↦ posDens (u k)) νp)
    (htm : WeakLim e ψ (fun k ↦ posDens fun x ↦ -u k x) νm)
    (f : C₀(ℝ, ℝ)) {C : ℝ} (hf_bd : ∀ x, |f x| ≤ C) :
    Tendsto (fun m ↦ ((∫ x, f x * u (ψ m) x : ℝ) : ℂ)) atTop
      (𝓝 (((∫ x, f x ∂νp.comap (fun x : ℝ ↦ e ↑x) : ℝ) : ℂ) -
        ((∫ x, f x ∂νm.comap (fun x : ℝ ↦ e ↑x) : ℝ) : ℂ))) := by
  have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_c0_comap_of_sphere e (fun k ↦ posDens (u k)) νp
      (fun k ↦ isFiniteMeasure_posDens (hu k)) ψ htp f)
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_c0_comap_of_sphere e (fun k ↦ posDens fun x ↦ -u k x) νm
      (fun k ↦ isFiniteMeasure_posDens (hu k).neg) ψ htm f)
  refine (h1.sub h2).congr fun m ↦ ?_; dsimp only [Function.comp_def]
  rw [← Complex.ofReal_sub,
    wd_signed_integral_sub f hf_bd f.continuous.measurable (u (ψ m)) (hu (ψ m))]

private lemma schwartz_fourier_c0_parts (g : 𝓢(ℝ, ℂ)) :
    ∃ (φRe φIm : C₀(ℝ, ℝ)) (Cφ : ℝ),
      (∀ x : ℝ, (φRe x : ℂ) + I * (φIm x : ℂ) = ∫ t : ℝ, cexp ((t * x : ℝ) * I) * g t) ∧
      (∀ x : ℝ, |φRe x| ≤ Cφ) ∧ (∀ x : ℝ, |φIm x| ≤ Cφ) := by
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  let T : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ c * x, map_add' := mul_add c,
      map_smul' := fun r x ↦ by simp [smul_eq_mul]; ring,
      invFun := fun y ↦ c⁻¹ * y, left_inv := fun x ↦ by simp [hc],
      right_inv := fun y ↦ by simp [hc], continuous_toFun := by fun_prop,
      continuous_invFun := by fun_prop }
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ T (𝓕 g)
  have hφ_eq (x : ℝ) : φ x = ∫ t : ℝ, cexp ((t * x : ℝ) * I) * g t := by
    change (𝓕 (g : ℝ → ℂ)) (c * x) = _; rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); change cexp _ * _ = _
    congr 2; have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    simp only [c]; push_cast; field_simp [hpi]
  have hφ0 : Tendsto (fun x : ℝ ↦ φ x) (cocompact ℝ) (𝓝 0) :=
    φ.toZeroAtInfty.zero_at_infty'.congr (SchwartzMap.toZeroAtInfty_apply φ)
  refine ⟨⟨⟨fun x ↦ (φ x).re, Complex.continuous_re.comp φ.continuous⟩, by
      simpa only [Function.comp_def, Complex.zero_re] using
        Complex.continuous_re.continuousAt.tendsto.comp hφ0⟩,
    ⟨⟨fun x ↦ (φ x).im, Complex.continuous_im.comp φ.continuous⟩, by
      simpa only [Function.comp_def, Complex.zero_im] using
        Complex.continuous_im.continuousAt.tendsto.comp hφ0⟩,
    ‖φ.toBoundedContinuousFunction‖, fun x ↦ ?_,
    fun x ↦ (Complex.abs_re_le_norm (φ x)).trans
      (φ.toBoundedContinuousFunction.norm_coe_le_norm x),
    fun x ↦ (Complex.abs_im_le_norm (φ x)).trans
      (φ.toBoundedContinuousFunction.norm_coe_le_norm x)⟩
  change ((φ x).re : ℂ) + I * ((φ x).im : ℂ) = _
  rw [← hφ_eq x, mul_comm I, Complex.re_add_im]

private lemma sphere_dom_of_mollify
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (e : OnePoint ℝ ≃ₜ S) {B : ℝ}
    (h : ℕ → ℝ → ℂ) (hh : ∀ k, Continuous (h k) ∧ Integrable (h k) volume ∧ ∫ x, ‖h k x‖ ≤ B)
    (ν₁ ν₂ ν₃ ν₄ νR : Measure S) (ψ : ℕ → ℕ)
    (h1 : WeakLim e ψ (fun k ↦ posDens fun x ↦ (h k x).re) ν₁)
    (h2 : WeakLim e ψ (fun k ↦ posDens fun x ↦ -(h k x).re) ν₂)
    (h3 : WeakLim e ψ (fun k ↦ posDens fun x ↦ (h k x).im) ν₃)
    (h4 : WeakLim e ψ (fun k ↦ posDens fun x ↦ -(h k x).im) ν₄)
    (h5 : WeakLim e ψ (fun k ↦ volume.withDensity fun x ↦ ‖h k x‖ₑ) νR)
    (f : C(S, ℝ)) (hf_nn : ∀ s, 0 ≤ f s) (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    a * (∫ s, f s ∂ν₁ - ∫ s, f s ∂ν₂) + b * (∫ s, f s ∂ν₃ - ∫ s, f s ∂ν₄) ≤
      ∫ s, f s ∂νR := by
  let ι : ℝ → S := fun x ↦ e (x : OnePoint ℝ)
  have hι : IsOpenEmbedding ι := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  let g : BoundedContinuousFunction S ℝ := BoundedContinuousFunction.mkOfCompact f
  have hstep (k : ℕ) :
      a * (∫ s, g s ∂(posDens fun x ↦ (h k x).re).map ι -
           ∫ s, g s ∂(posDens fun x ↦ -(h k x).re).map ι) +
        b * (∫ s, g s ∂(posDens fun x ↦ (h k x).im).map ι -
             ∫ s, g s ∂(posDens fun x ↦ -(h k x).im).map ι) ≤
        ∫ s, g s ∂(volume.withDensity fun x ↦ ‖h k x‖ₑ).map ι := by
    have hk_re := integrable_re_of (hh k).2.1; have hk_im := integrable_im_of (hh k).2.1
    have _ := isFiniteMeasure_posDens hk_re; have _ := isFiniteMeasure_posDens hk_re.neg
    have _ := isFiniteMeasure_posDens hk_im; have _ := isFiniteMeasure_posDens hk_im.neg
    have _ : IsFiniteMeasure (volume.withDensity fun x ↦ ‖h k x‖ₑ) :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact (hh k).2.1.2⟩
    have hmap_int (p : Measure ℝ) [IsFiniteMeasure p] : ∫ s, g s ∂(p.map ι) = ∫ x, f (ι x) ∂p :=
      integral_map hι.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable
    rw [hmap_int, hmap_int, hmap_int, hmap_int, hmap_int]
    have h_fb (x : ℝ) : |f (ι x)| ≤ ‖g‖ := by
      change |g (ι x)| ≤ ‖g‖; simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (ι x)
    have hm_f : Measurable (fun x : ℝ ↦ f (ι x)) := (f.continuous.comp hι.continuous).measurable
    have hr_wd : ∫ x, f (ι x) ∂(volume.withDensity fun x ↦ ‖h k x‖ₑ) =
        ∫ x, f (ι x) * ‖h k x‖ ∂volume := by
      rw [show (fun x ↦ ‖h k x‖ₑ) = ENNReal.ofReal ∘ fun x ↦ ‖h k x‖ from
          funext fun x ↦ (ofReal_norm _).symm,
        integral_withDensity_eq_integral_toReal_smul₀
          (ENNReal.measurable_ofReal.comp_aemeasurable (hh k).1.norm.aemeasurable)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [Function.comp_def]
        rw [ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul, mul_comm])
    rw [wd_signed_integral_sub _ h_fb hm_f _ hk_re,
      wd_signed_integral_sub _ h_fb hm_f _ hk_im, hr_wd]
    have h_mul {q : ℝ → ℝ} (hq : Integrable q volume) :
        Integrable (fun x ↦ f (ι x) * q x) volume :=
      (hq.norm.const_mul ‖g‖).mono' (hm_f.aestronglyMeasurable.mul hq.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h_fb x) (norm_nonneg _))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((h_mul hk_re).const_mul a) ((h_mul hk_im).const_mul b)]
    refine integral_mono (((h_mul hk_re).const_mul a).add ((h_mul hk_im).const_mul b))
      (h_mul (hh k).2.1.norm) fun x ↦ ?_
    have hns : (h k x).re ^ 2 + (h k x).im ^ 2 = ‖h k x‖ ^ 2 := by
      simpa [Complex.normSq_apply, ← sq] using (Complex.normSq_eq_norm_sq (h k x))
    have hcs : a * (h k x).re + b * (h k x).im ≤ ‖h k x‖ := (le_abs_self _).trans <| by
      rw [← abs_of_nonneg (norm_nonneg (h k x))]
      exact sq_le_sq.mp (by nlinarith [sq_nonneg (a * (h k x).im - b * (h k x).re)])
    calc a * (f (ι x) * (h k x).re) + b * (f (ι x) * (h k x).im)
        = f (ι x) * (a * (h k x).re + b * (h k x).im) := by ring
      _ ≤ f (ι x) * ‖h k x‖ := mul_le_mul_of_nonneg_left hcs (hf_nn (ι x))
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := a).mul ((h1 g).sub (h2 g))).add
    (tendsto_const_nhds (x := b).mul ((h3 g).sub (h4 g)))) (h5 g)
    (Eventually.of_forall fun m ↦ hstep (ψ m))

private lemma integral_schwartz_fourierStieltjes_eq_of_mollify
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (e : OnePoint ℝ ≃ₜ S) {B : ℝ} {w : ℝ → ℂ} (hw_cont : Continuous w) (hw_bd : ∀ t, ‖w t‖ ≤ B)
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (h : ℕ → ℝ → ℂ)
    (hh : ∀ k, Continuous (h k) ∧ Integrable (h k) volume ∧ ∫ x, ‖h k x‖ ≤ B)
    (hfourier : ∀ k t, ∫ x : ℝ, cexp ((t * x : ℝ) * I) * h k x =
      w t * cexp ((-(δ k * t ^ 2 / 2) : ℝ) : ℂ))
    (ν₁ ν₂ ν₃ ν₄ : Measure S)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄]
    (ψ : ℕ → ℕ) (hδ_lim : Tendsto (fun m ↦ δ (ψ m)) atTop (𝓝 0))
    (h1 : WeakLim e ψ (fun k ↦ posDens fun x ↦ (h k x).re) ν₁)
    (h2 : WeakLim e ψ (fun k ↦ posDens fun x ↦ -(h k x).re) ν₂)
    (h3 : WeakLim e ψ (fun k ↦ posDens fun x ↦ (h k x).im) ν₃)
    (h4 : WeakLim e ψ (fun k ↦ posDens fun x ↦ -(h k x).im) ν₄)
    (g : 𝓢(ℝ, ℂ)) :
    let ι : ℝ → S := fun x ↦ e (x : OnePoint ℝ)
    let μ : ComplexMeasure ℝ :=
      VectorMeasure.scalarMeasureOfReal ((ν₁.comap ι).toSignedMeasure -
        (ν₂.comap ι).toSignedMeasure) + Complex.I • VectorMeasure.scalarMeasureOfReal
        ((ν₃.comap ι).toSignedMeasure - (ν₄.comap ι).toSignedMeasure)
    ∫ t : ℝ, g t * fourierStieltjesReal μ t = ∫ t : ℝ, g t * w t := by
  intro ι μ
  let μ₁ := ν₁.comap ι; let μ₂ := ν₂.comap ι; let μ₃ := ν₃.comap ι; let μ₄ := ν₄.comap ι
  have _ := isFiniteMeasure_comap ι ν₁; have _ := isFiniteMeasure_comap ι ν₂
  have _ := isFiniteMeasure_comap ι ν₃; have _ := isFiniteMeasure_comap ι ν₄
  obtain ⟨φRe, φIm, Cφ, hφ_eq, hφRe_bd, hφIm_bd⟩ := schwartz_fourier_c0_parts g
  have hCφ : 0 ≤ Cφ := (abs_nonneg _).trans (hφRe_bd 0)
  let φ : ℝ → ℂ := fun x ↦ (φRe x : ℂ) + I * (φIm x : ℂ)
  have hFub_meas (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      ∫ t : ℝ, g t * charFun ρ t = ∫ x : ℝ, φ x ∂ρ := by
    have hp : Integrable (fun p : ℝ × ℝ ↦ g p.1 * cexp ((p.1 * p.2 : ℝ) * I)) (volume.prod ρ) :=
      (g.integrable.norm.comp_fst ρ).mono' (by fun_prop) (ae_of_all _ fun p ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [show (∫ t : ℝ, g t * charFun ρ t) =
        ∫ t : ℝ, ∫ x : ℝ, g t * cexp ((t * x : ℝ) * I) ∂ρ from
      integral_congr_ae (ae_of_all _ fun t ↦ by
        simp only [charFun_apply_real, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by push_cast; ring)),
      integral_integral_swap hp]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _), ← hφ_eq x])
  have hFub_μ : ∫ t : ℝ, g t * fourierStieltjesReal μ t =
      (∫ x, φ x ∂μ₁ - ∫ x, φ x ∂μ₂) + I * (∫ x, φ x ∂μ₃ - ∫ x, φ x ∂μ₄) := by
    have hμ_re : μ.re = μ₁.toSignedMeasure - μ₂.toSignedMeasure := by
      ext A hA; change (μ A).re = _; dsimp only [μ₁, μ₂]
      simp [μ, add_apply, smul_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hA]
    have hμ_im : μ.im = μ₃.toSignedMeasure - μ₄.toSignedMeasure := by
      ext A hA; change (μ A).im = _; dsimp only [μ₃, μ₄]
      simp [μ, add_apply, smul_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hA]
    have hgi (ρ : Measure ℝ) [IsFiniteMeasure ρ] :=
      integrable_schwartz_mul g continuous_charFun (norm_charFun_le (μ := ρ))
    have htot := integral_add ((hgi μ₁).sub (hgi μ₂)) (((hgi μ₃).sub (hgi μ₄)).const_mul I)
    simp only [Pi.sub_apply] at htot
    rw [← hFub_meas μ₁, ← hFub_meas μ₂, ← hFub_meas μ₃, ← hFub_meas μ₄,
      ← integral_sub (hgi μ₁) (hgi μ₂), ← integral_sub (hgi μ₃) (hgi μ₄),
      ← integral_const_mul, ← htot]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    rw [fourierStieltjesReal_eq_re_add_I_mul_im, hμ_re, hμ_im,
      signedFourierStieltjes_sub, signedFourierStieltjes_sub,
      signedFourierStieltjes_toSignedMeasure, signedFourierStieltjes_toSignedMeasure,
      signedFourierStieltjes_toSignedMeasure, signedFourierStieltjes_toSignedMeasure]; ring
  have hφ_split (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      ∫ x : ℝ, φ x ∂ρ = ((∫ x, φRe x ∂ρ : ℝ) : ℂ) + I * ((∫ x, φIm x ∂ρ : ℝ) : ℂ) := by
    have hc0 (q : C₀(ℝ, ℝ)) (hq : ∀ x, |q x| ≤ Cφ) := integral_ofReal_mul_eq ρ (f := fun x ↦ q x)
      (Integrable.of_bound q.continuous.aestronglyMeasurable Cφ
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hq x))
    have hre := hc0 φRe hφRe_bd; have him := hc0 φIm hφIm_bd
    rw [show φ = fun x ↦ (φRe x : ℂ) + I * (φIm x : ℂ) from rfl,
      integral_add hre.1 (him.1.const_mul I), integral_const_mul, hre.2, him.2]
  have hk_re (k : ℕ) := integrable_re_of (hh k).2.1
  have hk_im (k : ℕ) := integrable_im_of (hh k).2.1
  have hm_lhs (m : ℕ) : ∫ x : ℝ, φ x * h (ψ m) x =
      (((∫ x, φRe x * (h (ψ m) x).re : ℝ) : ℂ) - ((∫ x, φIm x * (h (ψ m) x).im : ℝ) : ℂ)) +
      I * (((∫ x, φRe x * (h (ψ m) x).im : ℝ) : ℂ) +
        ((∫ x, φIm x * (h (ψ m) x).re : ℝ) : ℂ)) := by
    set k := ψ m
    have hcr {f : ℝ → ℝ} (hf_bd : ∀ x, |f x| ≤ Cφ) (hf_m : Measurable f)
        {q : ℝ → ℝ} (hq : Integrable q volume) := integral_ofReal_mul_eq volume
      (f := fun x ↦ f x * q x)
      ((hq.norm.const_mul Cφ).mono' (hf_m.aestronglyMeasurable.mul hq.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul (hf_bd x) le_rfl (norm_nonneg _) hCφ))
    have ha := hcr hφRe_bd φRe.continuous.measurable (hk_re k)
    have hb := hcr hφIm_bd φIm.continuous.measurable (hk_im k)
    have hc := hcr hφRe_bd φRe.continuous.measurable (hk_im k)
    have hd := hcr hφIm_bd φIm.continuous.measurable (hk_re k)
    have htot := integral_add (ha.1.sub hb.1) ((hc.1.add hd.1).const_mul I)
    simp only [Pi.sub_apply, Pi.add_apply] at htot
    rw [← ha.2, ← hb.2, ← hc.2, ← hd.2, ← integral_sub ha.1 hb.1, ← integral_add hc.1 hd.1,
      ← integral_const_mul, ← htot]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [φ]
    rw [← Complex.re_add_im (h k x)]; push_cast; ring_nf; simp [I_sq]; ring
  have hm_rhs (m : ℕ) :
      ∫ x : ℝ, φ x * h (ψ m) x =
        ∫ t : ℝ, g t * (w t * cexp ((-(δ (ψ m) * t ^ 2 / 2) : ℝ) : ℂ)) := by
    have hp : Integrable (fun p : ℝ × ℝ ↦ g p.2 * cexp ((p.2 * p.1 : ℝ) * I) * h (ψ m) p.1)
        (volume.prod volume) :=
      ((hh (ψ m)).2.1.mul_prod g.integrable).norm.mono'
        (((g.continuous.comp continuous_snd).mul (by fun_prop)).mul
          ((hh (ψ m)).1.comp continuous_fst)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm, ← norm_mul])
    rw [show (∫ x : ℝ, φ x * h (ψ m) x) =
        ∫ x : ℝ, ∫ t : ℝ, g t * cexp ((t * x : ℝ) * I) * h (ψ m) x from
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [φ]; rw [hφ_eq x, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)),
      integral_integral_swap hp]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only; rw [← hfourier (ψ m) t, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring))
  have ht_lhs : Tendsto (fun m ↦ ∫ x : ℝ, φ x * h (ψ m) x) atTop
      (𝓝 (∫ t : ℝ, g t * fourierStieltjesReal μ t)) := by
    simp_rw [hm_lhs]
    have hre_re :=
      tendsto_integral_c0_mul_signedPart e (fun k x ↦ (h k x).re) hk_re ν₁ ν₂ ψ h1 h2 φRe hφRe_bd
    have him_im :=
      tendsto_integral_c0_mul_signedPart e (fun k x ↦ (h k x).im) hk_im ν₃ ν₄ ψ h3 h4 φIm hφIm_bd
    have hre_im :=
      tendsto_integral_c0_mul_signedPart e (fun k x ↦ (h k x).im) hk_im ν₃ ν₄ ψ h3 h4 φRe hφRe_bd
    have him_re :=
      tendsto_integral_c0_mul_signedPart e (fun k x ↦ (h k x).re) hk_re ν₁ ν₂ ψ h1 h2 φIm hφIm_bd
    convert (hre_re.sub him_im).add (tendsto_const_nhds.mul (hre_im.add him_re)) using 2
    rw [hFub_μ, hφ_split μ₁, hφ_split μ₂, hφ_split μ₃, hφ_split μ₄]
    ring_nf; simp only [I_sq]; ring
  have ht_rhs : Tendsto (fun m ↦ ∫ x : ℝ, φ x * h (ψ m) x) atTop (𝓝 (∫ t : ℝ, g t * w t)) := by
    simp_rw [hm_rhs]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖g t‖ * B)
      (fun m ↦ (g.continuous.mul (hw_cont.mul (by fun_prop))).aestronglyMeasurable)
      (g.integrable.norm.mul_const B) (fun m ↦ ae_of_all _ fun t ↦ by
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg (hδ _).le
            (sq_nonneg _)) zero_le_two)))).trans (hw_bd t)) (norm_nonneg _))
      (ae_of_all _ fun t ↦ by
        have hr : Tendsto (fun m ↦ -(δ (ψ m) * t ^ 2 / 2)) atTop (𝓝 0) := by
          simpa [mul_div_assoc] using (hδ_lim.mul_const (t ^ 2 / 2)).neg
        have hexp := Complex.continuous_exp.continuousAt.tendsto.comp
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
        simpa only [Function.comp_def, Complex.ofReal_zero, Complex.exp_zero, mul_one] using
          tendsto_const_nhds.mul (tendsto_const_nhds.mul hexp))
  exact tendsto_nhds_unique ht_lhs ht_rhs

/-- **Bochner's (1934) Fourier–Stieltjes Bounded-Variation Limit Theorem (`ComplexMeasure ℝ`).**
If `(μs : ℕ → ComplexMeasure ℝ)` has uniformly bounded total variation
`(μs n).variation.real univ ≤ B` and `fourierStieltjesReal (μs n)` converges uniformly on every
compact interval `[-R, R]` to `w : ℝ → ℂ`, then `w = fourierStieltjesReal μ` for a finite
complex Borel measure `μ` with `μ.variation.real univ ≤ B`. -/
theorem exists_complexMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc
    (μs : ℕ → ComplexMeasure ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hvar : ∀ n, (μs n).variation.real Set.univ ≤ B) {w : ℝ → ℂ}
    (hconv : ∀ R : ℝ, TendstoUniformlyOn (fun n t ↦ fourierStieltjesReal (μs n) t) w atTop
      (Set.Icc (-R) R)) :
    ∃ μ : ComplexMeasure ℝ,
      μ.variation.real Set.univ ≤ B ∧ ∀ t : ℝ, fourierStieltjesReal μ t = w t := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let e : OnePoint ℝ ≃ₜ S := onePointEquivSphereOfFinrankEq (V := ℝ) (by norm_num)
  let ι : ℝ → S := fun x ↦ e (x : OnePoint ℝ)
  have hι : IsOpenEmbedding ι := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹; have hδ (k : ℕ) : 0 < δ k := by positivity
  let h : ℕ → ℝ → ℂ := fun k ↦ fourierGaussianMollify w (δ k)
  have hh (k : ℕ) :=
    integrable_fourierGaussianMollify_of_tendstoUniformlyOn_Icc μs hB hvar hconv (hδ k)
  let rR : ℕ → Measure ℝ := fun k ↦ volume.withDensity fun x ↦ ‖h k x‖ₑ
  have hrR_mass (k : ℕ) : rR k Set.univ ≤ B.toNNReal := by
    dsimp only [rR]; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [show ∫⁻ x : ℝ, ‖h k x‖ₑ = ENNReal.ofReal (∫ x : ℝ, ‖h k x‖) from by
        simp_rw [← ofReal_norm]
        exact (ofReal_integral_eq_lintegral_ofReal (hh k).2.1.norm
          (ae_of_all _ fun _ ↦ norm_nonneg _)).symm,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal B hB]
    exact ENNReal.ofReal_le_ofReal (hh k).2.2
  have hp_le (k : ℕ) :
      (posDens fun x ↦ (h k x).re) ≤ rR k ∧ (posDens fun x ↦ -(h k x).re) ≤ rR k ∧
      (posDens fun x ↦ (h k x).im) ≤ rR k ∧ (posDens fun x ↦ -(h k x).im) ≤ rR k :=
    let hle (f : ℝ → ℝ) (hf : ∀ x, f x ≤ ‖h k x‖) : posDens f ≤ rR k :=
      withDensity_mono (ae_of_all _ fun x ↦ by
        dsimp only [rR]; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf x))
    ⟨hle _ fun _ ↦ Complex.re_le_norm _,
      hle _ fun _ ↦ (neg_le_abs _).trans (Complex.abs_re_le_norm _),
      hle _ fun _ ↦ Complex.im_le_norm _,
      hle _ fun _ ↦ (neg_le_abs _).trans (Complex.abs_im_le_norm _)⟩
  have hm_map (p : ℕ → Measure ℝ) (hp : ∀ k, p k Set.univ ≤ B.toNNReal) (k : ℕ) :
      (p k).map ι Set.univ ≤ B.toNNReal := by
    rw [Measure.map_apply hι.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    exact hp k
  obtain ⟨ν₁, ν₂, ν₃, ν₄, νR, ψ, _, _, _, _, _, hψ, hνR_mass, h1, h2, h3, h4, h5⟩ :=
    exists_subseq_five_tendsto e
      (fun k ↦ posDens fun x ↦ (h k x).re) (fun k ↦ posDens fun x ↦ -(h k x).re)
      (fun k ↦ posDens fun x ↦ (h k x).im) (fun k ↦ posDens fun x ↦ -(h k x).im) rR B.toNNReal
      (hm_map _ fun k ↦ ((hp_le k).1 Set.univ).trans (hrR_mass k))
      (hm_map _ fun k ↦ ((hp_le k).2.1 Set.univ).trans (hrR_mass k))
      (hm_map _ fun k ↦ ((hp_le k).2.2.1 Set.univ).trans (hrR_mass k))
      (hm_map _ fun k ↦ ((hp_le k).2.2.2 Set.univ).trans (hrR_mass k)) (hm_map rR hrR_mass)
  let μ₁ := ν₁.comap ι; let μ₂ := ν₂.comap ι; let μ₃ := ν₃.comap ι; let μ₄ := ν₄.comap ι
  have _ := isFiniteMeasure_comap ι ν₁; have _ := isFiniteMeasure_comap ι ν₂
  have _ := isFiniteMeasure_comap ι ν₃; have _ := isFiniteMeasure_comap ι ν₄
  let μ : ComplexMeasure ℝ :=
    VectorMeasure.scalarMeasureOfReal (μ₁.toSignedMeasure - μ₂.toSignedMeasure) +
      Complex.I • VectorMeasure.scalarMeasureOfReal (μ₃.toSignedMeasure - μ₄.toSignedMeasure)
  let μS : ComplexMeasure S :=
    VectorMeasure.scalarMeasureOfReal (ν₁.toSignedMeasure - ν₂.toSignedMeasure) +
      Complex.I • VectorMeasure.scalarMeasureOfReal (ν₃.toSignedMeasure - ν₄.toSignedMeasure)
  have hvarS : μS.variation ≤ νR := complexMeasure_variation_le_of_tendsto_compact
    ν₁ ν₂ ν₃ ν₄ νR (sphere_dom_of_mollify e h hh ν₁ ν₂ ν₃ ν₄ νR ψ h1 h2 h3 h4 h5)
  have hvar_univ : μ.variation.real Set.univ ≤ B := by
    have hvar_μ : μ.variation ≤ νR.comap ι := by
      refine VectorMeasure.variation_le_of_forall_eNorm_le fun A hA ↦ ?_
      have hA_im : MeasurableSet (ι '' A) := hι.measurableEmbedding.measurableSet_image.mpr hA
      have hc (ν : Measure S) [IsFiniteMeasure ν] : (ν.comap ι).real A = ν.real (ι '' A) := by
        rw [measureReal_def, measureReal_def, hι.measurableEmbedding.comap_apply ν A]
      have hμ_eq : μ A = μS (ι '' A) := by
        simp only [μ, μS, add_apply, smul_apply, smul_eq_mul,
          VectorMeasure.scalarMeasureOfReal_apply, sub_apply,
          Measure.toSignedMeasure_apply_measurable hA,
          Measure.toSignedMeasure_apply_measurable hA_im]
        rw [hc ν₁, hc ν₂, hc ν₃, hc ν₄]
      rw [hμ_eq, hι.measurableEmbedding.comap_apply νR A]
      exact (VectorMeasure.eNorm_measure_le_variation μS (ι '' A)).trans (hvarS (ι '' A))
    rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal hB ((hvar_μ Set.univ).trans ?_)
    rw [hι.measurableEmbedding.comap_apply νR Set.univ]
    exact (measure_mono (Set.subset_univ _)).trans
      (hνR_mass.trans (by rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal B hB]))
  obtain ⟨hw_cont, hw_bd⟩ := continuous_and_norm_le_of_tendstoUniformlyOn_Icc μs hvar hconv
  have hδ_lim : Tendsto (fun m : ℕ ↦ δ (ψ m)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop))
  refine ⟨μ, hvar_univ, fun t ↦ sub_eq_zero.mp (eq_of_integral_schwartz_eq_zero
    ((continuous_fourierStieltjesReal μ).sub hw_cont) (fun g ↦ ?_) t)⟩
  have hsch := integral_schwartz_fourierStieltjes_eq_of_mollify e hw_cont hw_bd δ hδ h hh
    (fun k t ↦ fourier_fourierGaussianMollify_eq μs hB hvar hconv (hδ k) t) ν₁ ν₂ ν₃ ν₄ ψ hδ_lim
    h1 h2 h3 h4 g
  rw [show (fun t : ℝ ↦ g t * (fourierStieltjesReal μ - w) t) =
      fun t ↦ g t * fourierStieltjesReal μ t - g t * w t from funext fun t ↦ mul_sub _ _ _,
    integral_sub (integrable_schwartz_mul g (continuous_fourierStieltjesReal μ)
      (norm_fourierStieltjesReal_le μ)) (integrable_schwartz_mul g hw_cont hw_bd), hsch,
    sub_self]

/-- Unique existence version of Bochner's bounded-variation limit theorem for
`ComplexMeasure ℝ`. -/
theorem existsUnique_complexMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc
    (μs : ℕ → ComplexMeasure ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hvar : ∀ n, (μs n).variation.real Set.univ ≤ B) {w : ℝ → ℂ}
    (hconv : ∀ R : ℝ, TendstoUniformlyOn (fun n t ↦ fourierStieltjesReal (μs n) t) w atTop
      (Set.Icc (-R) R)) :
    ∃! μ : ComplexMeasure ℝ,
      μ.variation.real Set.univ ≤ B ∧ ∀ t : ℝ, fourierStieltjesReal μ t = w t :=
  let ⟨μ, hμB, hμw⟩ :=
    exists_complexMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc μs hB hvar hconv
  ⟨μ, ⟨hμB, hμw⟩, fun _ ⟨_, hνw⟩ ↦
    eq_of_fourierStieltjesReal_eq (funext fun t ↦ (hνw t).trans (hμw t).symm)⟩

/-- **Bochner's (1934) Fourier–Stieltjes Bounded-Variation Limit Theorem (`SignedMeasure ℝ`).**
If `(μs : ℕ → SignedMeasure ℝ)` has uniformly bounded total variation
`(μs n).totalVariation.real univ ≤ B` and `signedFourierStieltjes (μs n)` converges uniformly on
every compact interval `[-R, R]` to `w : ℝ → ℂ`, then `w = signedFourierStieltjes μ` for a finite
signed Borel measure `μ` with `μ.totalVariation.real univ ≤ B`. -/
theorem exists_signedMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc
    (μs : ℕ → SignedMeasure ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hvar : ∀ n, (μs n).totalVariation.real Set.univ ≤ B) {w : ℝ → ℂ}
    (hconv : ∀ R : ℝ, TendstoUniformlyOn (fun n t ↦ signedFourierStieltjes (μs n) t) w atTop
      (Set.Icc (-R) R)) :
    ∃ μ : SignedMeasure ℝ,
      μ.totalVariation.real Set.univ ≤ B ∧ ∀ t : ℝ, signedFourierStieltjes μ t = w t := by
  let ηs : ℕ → ComplexMeasure ℝ := fun n ↦ VectorMeasure.scalarMeasureOfReal (μs n)
  have hηvar (n : ℕ) : (ηs n).variation.real Set.univ ≤ B := by
    rw [VectorMeasure.variation_scalarMeasureOfReal, ← SignedMeasure.totalVariation_eq_variation]
    exact hvar n
  obtain ⟨η, hηB, hηw⟩ :=
    exists_complexMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc ηs hB hηvar hconv
  have hw_symm (t : ℝ) : star (w (-t)) = w t := by
    have hpt := tendsto_of_tendstoUniformlyOn_Icc hconv
    have ht2 : Tendsto (fun n ↦ star (signedFourierStieltjes (μs n) (-t))) atTop (𝓝 (w t)) := by
      simpa only [signedFourierStieltjes_neg_arg, star_star] using hpt t
    exact tendsto_nhds_unique ((continuous_star.continuousAt.tendsto).comp (hpt (-t))) ht2
  refine ⟨η.re, ?_, fun t ↦ ?_⟩
  · have hle := VectorMeasure.variation_scalarMeasureRealPart_le (𝕜 := ℂ) η
    rw [VectorMeasure.scalarMeasureRealPart_eq_re] at hle
    rw [SignedMeasure.totalVariation_eq_variation]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (hle _)).trans hηB
  · have h2 : (2 : ℂ) * signedFourierStieltjes η.re t = (2 : ℂ) * w t := by
      rw [signedFourierStieltjes_re_of_fourierStieltjesReal, hηw t, hηw (-t), hw_symm t]; ring
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h2

/-- Unique existence version of Bochner's bounded-variation limit theorem for
`SignedMeasure ℝ`. -/
theorem existsUnique_signedMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc
    (μs : ℕ → SignedMeasure ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hvar : ∀ n, (μs n).totalVariation.real Set.univ ≤ B) {w : ℝ → ℂ}
    (hconv : ∀ R : ℝ, TendstoUniformlyOn (fun n t ↦ signedFourierStieltjes (μs n) t) w atTop
      (Set.Icc (-R) R)) :
    ∃! μ : SignedMeasure ℝ,
      μ.totalVariation.real Set.univ ≤ B ∧ ∀ t : ℝ, signedFourierStieltjes μ t = w t :=
  let ⟨μ, hμB, hμw⟩ :=
    exists_signedMeasure_fourierStieltjes_eq_of_tendstoUniformlyOn_Icc μs hB hvar hconv
  ⟨μ, ⟨hμB, hμw⟩, fun _ ⟨_, hνw⟩ ↦
    eq_of_signedFourierStieltjes_eq (funext fun t ↦ (hνw t).trans (hμw t).symm)⟩

end BochnerVariationLimit

/-! ### 4. Convergence witnesses and sharpness counterexamples -/

section Witnesses

private lemma norm_cexp_ofReal_mul_I_sub_one_le (θ : ℝ) : ‖cexp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  have hsin := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at hsin; linarith

private lemma totalVariation_dirac (a : ℝ) :
    ((Measure.dirac a).toSignedMeasure).totalVariation.real Set.univ = 1 := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure,
    measureReal_def, Measure.dirac_apply_of_mem (Set.mem_univ _)]; simp

private lemma tendsto_inv_add_one_mul (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * c) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).mul_const c

/-- Nontrivial convergence witness: the shifted Dirac measures `δ_{1/(n+1)}` have total variation
`1`, their Fourier–Stieltjes transforms converge uniformly on every `[-R, R]` to `1`, and the
limiting measure is `δ_0 ≠ 0`. -/
theorem signedFourierStieltjes_dirac_inv_succ_witness :
    let μs : ℕ → SignedMeasure ℝ := fun n ↦ (Measure.dirac ((n : ℝ) + 1)⁻¹).toSignedMeasure
    let μ : SignedMeasure ℝ := (Measure.dirac (0 : ℝ)).toSignedMeasure
    (∀ n, (μs n).totalVariation.real Set.univ = 1) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun n t ↦ signedFourierStieltjes (μs n) t)
        (fun _ ↦ (1 : ℂ)) atTop (Set.Icc (-R) R)) ∧
      μ ≠ 0 ∧ μ.totalVariation.real Set.univ ≤ 1 ∧
      ∀ t : ℝ, signedFourierStieltjes μ t = 1 := by
  intro μs μ
  refine ⟨fun n ↦ totalVariation_dirac _, fun R ↦ ?_, ?_, (totalVariation_dirac 0).le, fun t ↦ ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(tendsto_inv_add_one_mul (max |R| 1)) (Iio_mem_nhds hε)] with n hn t ht
    rw [dist_comm, Complex.dist_eq, signedFourierStieltjes_toSignedMeasure, charFun_dirac]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm t]
    refine (norm_cexp_ofReal_mul_I_sub_one_le _).trans_lt ?_
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact (mul_le_mul_of_nonneg_left ((abs_le.mpr ht).trans
      ((le_abs_self R).trans (le_max_left |R| 1))) (by positivity)).trans_lt hn
  · intro h0; have h1 := congrArg (fun σ : SignedMeasure ℝ ↦ σ Set.univ) h0
    simp [μ, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def] at h1
  · rw [signedFourierStieltjes_toSignedMeasure, charFun_dirac]; simp

/-- Unbounded variation counterexample: `(n + 1) • δ_0` has total variation `n + 1`, violating
uniform bounded variation. -/
theorem totalVariation_smul_dirac_zero (n : ℕ) :
    (((n : ℝ) + 1) • (Measure.dirac (0 : ℝ)).toSignedMeasure).totalVariation.real Set.univ =
      (n : ℝ) + 1 := by
  rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
    measureReal_nnreal_smul_apply, coe_nnNorm, Real.norm_of_nonneg (by positivity),
    ← SignedMeasure.totalVariation_eq_variation, totalVariation_dirac, mul_one]

/-- Sharpness of the uniform bounded-variation hypothesis: there exists a sequence of signed
measures `(μs n)` with unbounded total variation whose Fourier–Stieltjes transforms converge
uniformly on every `[-R, R]` to `w(t) = i t`, which is not the Fourier–Stieltjes transform of
any finite signed measure on `ℝ`. -/
theorem exists_tendstoUniformlyOn_Icc_unbounded_variation_not_fourierStieltjes :
    ∃ (μs : ℕ → SignedMeasure ℝ) (w : ℝ → ℂ),
      (∀ B : ℝ, ∃ n : ℕ, B < (μs n).totalVariation.real Set.univ) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun n t ↦ signedFourierStieltjes (μs n) t) w atTop
        (Set.Icc (-R) R)) ∧
      ¬ ∃ μ : SignedMeasure ℝ, ∀ t : ℝ, signedFourierStieltjes μ t = w t := by
  let μs : ℕ → SignedMeasure ℝ := fun n ↦
    ((n : ℝ) + 1) •
      ((Measure.dirac ((n : ℝ) + 1)⁻¹).toSignedMeasure - (Measure.dirac (0 : ℝ)).toSignedMeasure)
  let w : ℝ → ℂ := fun t ↦ (t : ℂ) * I
  refine ⟨μs, w, fun B ↦ ?_, fun R ↦ ?_, fun ⟨μ, hμ⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt B; refine ⟨n, ?_⟩
    have hne : ((n : ℝ) + 1)⁻¹ ≠ (0 : ℝ) := by positivity
    have heval : μs n {((n : ℝ) + 1)⁻¹} = (n : ℝ) + 1 := by
      simp [μs, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
        measureReal_def, hne]
    have hbd := (μs n).norm_le_totalVariation {((n : ℝ) + 1)⁻¹}
    rw [heval, Real.norm_of_nonneg (by positivity)] at hbd
    linarith [hbd.trans (measureReal_mono (Set.subset_univ _))]
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; set M : ℝ := max |R| 1
    filter_upwards [(tendsto_inv_add_one_mul M) (Iio_mem_nhds zero_lt_one),
      (tendsto_inv_add_one_mul (M ^ 2)) (Iio_mem_nhds hε)] with n hn1 hn2 t ht
    have ht_abs : |t| ≤ M := (abs_le.mpr ht).trans ((le_abs_self R).trans (le_max_left |R| 1))
    set z : ℂ := (((n : ℝ) + 1)⁻¹ * t : ℝ) * I
    have hz_norm : ‖z‖ ≤ ((n : ℝ) + 1)⁻¹ * M := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (by positivity))]
      exact mul_le_mul_of_nonneg_left ht_abs (by positivity)
    have hsf : signedFourierStieltjes (μs n) t = ((n : ℝ) + 1 : ℂ) * (cexp z - 1) := by
      simp only [μs, signedFourierStieltjes_smul, signedFourierStieltjes_sub,
        signedFourierStieltjes_toSignedMeasure, charFun_dirac]
      simp [RCLike.inner_apply, z, mul_comm]
    have hn0 : ((n : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < n + 1).ne'
    have hdiff :
        w t - signedFourierStieltjes (μs n) t = -((n : ℝ) + 1 : ℂ) * (cexp z - 1 - z) := by
      rw [hsf]; simp only [w, z]; push_cast; field_simp [hn0]; ring
    rw [Complex.dist_eq, hdiff, norm_mul, norm_neg, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hn0r : (n : ℝ) + 1 ≠ 0 := by positivity
    calc ((n : ℝ) + 1) * ‖cexp z - 1 - z‖
        ≤ ((n : ℝ) + 1) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left
          (Complex.norm_exp_sub_one_sub_id_le (hz_norm.trans hn1.le)) (by positivity)
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * M) ^ 2 := by gcongr
      _ = ((n : ℝ) + 1)⁻¹ * M ^ 2 := by field_simp [hn0r]
      _ < ε := hn2
  · have hle := norm_signedFourierStieltjes_le μ (μ.totalVariation.real Set.univ + 1)
    rw [hμ, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hle; linarith

/-- Sharpness of uniform convergence on compact intervals: Gaussian measures
`gaussianReal 0 (n + 1)` have total variation `1` and characteristic functions converging
pointwise everywhere to `1_{0}`, which is discontinuous and hence not `signedFourierStieltjes μ`
for any `μ : SignedMeasure ℝ`. -/
theorem not_exists_signedMeasure_fourierStieltjes_eq_of_tendsto_gaussianReal :
    let μs : ℕ → SignedMeasure ℝ :=
      fun n ↦ (ProbabilityTheory.gaussianReal 0 ((n : ℝ≥0) + 1)).toSignedMeasure
    let w : ℝ → ℂ := fun t ↦ if t = 0 then 1 else 0
    (∀ n, (μs n).totalVariation.real Set.univ = 1) ∧
      (∀ t : ℝ, Tendsto (fun n ↦ signedFourierStieltjes (μs n) t) atTop (𝓝 (w t))) ∧
      ¬ ∃ μ : SignedMeasure ℝ, ∀ t : ℝ, signedFourierStieltjes μ t = w t := by
  intro μs w; refine ⟨fun n ↦ ?_, fun t ↦ ?_, fun ⟨μ, hμ⟩ ↦ ?_⟩
  · simp [μs, SignedMeasure.totalVariation_eq_variation, measureReal_def]
  · simp_rw [μs, signedFourierStieltjes_toSignedMeasure, ProbabilityTheory.charFun_gaussianReal]
    by_cases ht : t = 0
    · simp [ht, w]
    · simp only [w, ht, ↓reduceIte]
      have harg : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1) * t ^ 2 / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp <| by
          simpa [mul_div_assoc] using
            (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const
              (div_pos (sq_pos_of_ne_zero ht) zero_lt_two)
      have hexp := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp harg)
      rw [Complex.ofReal_zero] at hexp
      exact hexp.congr fun n ↦ by
        dsimp only [Function.comp_def]; rw [Complex.ofReal_exp]; congr 1; simp [NNReal.coe_add]
  · have hw_cont : Continuous w := (funext hμ) ▸ continuous_signedFourierStieltjes μ
    have h0' : Tendsto w (𝓝[≠] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [w, show t ≠ 0 from ht])
    have heq := tendsto_nhds_unique
      (hw_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h0'
    simp [w] at heq

end Witnesses

end MeasureTheory
