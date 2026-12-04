module

public import PaperLib.Probability.Distributions.HermiteCovariance
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.CDF

import PaperLib.Probability.Moments.ChiMomentAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Smooth Bounded-Derivative Gaussian Activations, Hermite Bounds, and Normalized GELU

This module develops Gaussian Hermite analysis for smooth activation functions with bounded
derivatives up to order three, asymptotic expansions of expectations against normalized Gaussian
inner products in high dimension, and exact moments and Hermite coefficients of the centered and
normalized GELU activation.

## Main declarations

- **Activation predicates and Hermite coefficients**:
  `ProbabilityTheory.HasBoundedThirdDerivActivation`,
  `ProbabilityTheory.IsNormalizedGaussianActivation`,
  `ProbabilityTheory.bSigma`, `ProbabilityTheory.cSigma`,
  `ProbabilityTheory.cSigma_eq_gaussianHermiteCoeff_two`.
- **Stein integration by parts and Parseval bound**:
  `ProbabilityTheory.integrable_mul_pow_of_hasBoundedThirdDeriv`,
  `ProbabilityTheory.gaussianHermiteCoeff_one_eq_integral_deriv`,
  `ProbabilityTheory.gaussianHermiteCoeff_two_eq_integral_deriv_mul`,
  `ProbabilityTheory.gaussianHermiteCoeff_two_eq_integral_deriv2`,
  `ProbabilityTheory.gaussianHermiteCoeff_one_sq_add_half_two_sq_le_variance`,
  `ProbabilityTheory.bSigma_eq_integral_deriv`,
  `ProbabilityTheory.cSigma_eq_integral_deriv_mul`,
  `ProbabilityTheory.cSigma_eq_integral_deriv2`,
  `ProbabilityTheory.bSigma_sq_add_half_cSigma_sq_le_one`.
- **High-dimensional Gaussian inner-product expectations**:
  `ProbabilityTheory.integral_inner_stdGaussian_prod_eq`,
  `ProbabilityTheory.isBigO_integral_activation_inner_stdGaussian`,
  `ProbabilityTheory.isBigO_integral_deriv_activation_inner_stdGaussian_sub`,
  `ProbabilityTheory.isBigO_integral_deriv2_activation_inner_stdGaussian_sub`.
- **Centered and normalized GELU**:
  `ProbabilityTheory.geluRaw`, `ProbabilityTheory.geluMean`, `ProbabilityTheory.geluVar`,
  `ProbabilityTheory.geluNormalized`, `ProbabilityTheory.geluVar_pos`,
  `ProbabilityTheory.contDiff_three_geluRaw`, `ProbabilityTheory.integral_geluRaw_eq`,
  `ProbabilityTheory.integral_geluRaw_sq_eq`, `ProbabilityTheory.variance_geluRaw_eq`,
  `ProbabilityTheory.isNormalizedGaussianActivation_geluNormalized`,
  `ProbabilityTheory.bSigma_geluNormalized`, `ProbabilityTheory.cSigma_geluNormalized`,
  `ProbabilityTheory.geluNormalized_half_cSigma_sq_lt_bSigma_sq`,
  `ProbabilityTheory.geluNormalized_half_cSigma_sq_mul_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Asymptotics ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Activation Predicates and Gaussian Hermite Coefficients -/

section Predicates

/-- Smoothness and uniform derivative bounds up to order `3` for an activation `σ : ℝ → ℝ`. -/
@[expose] def HasBoundedThirdDerivActivation (σ : ℝ → ℝ) (B : ℝ) : Prop :=
  0 < B ∧ ContDiff ℝ 3 σ ∧
    ∀ x : ℝ, |deriv σ x| ≤ B ∧ |deriv (deriv σ) x| ≤ B ∧ |deriv (deriv (deriv σ)) x| ≤ B

/-- Definitional unfolding of `HasBoundedThirdDerivActivation`. -/
theorem hasBoundedThirdDerivActivation_def (σ : ℝ → ℝ) (B : ℝ) :
    HasBoundedThirdDerivActivation σ B =
      (0 < B ∧ ContDiff ℝ 3 σ ∧
        ∀ x : ℝ, |deriv σ x| ≤ B ∧ |deriv (deriv σ) x| ≤ B ∧
          |deriv (deriv (deriv σ)) x| ≤ B) := rfl

/-- Characterization of `HasBoundedThirdDerivActivation`. -/
theorem hasBoundedThirdDerivActivation_iff (σ : ℝ → ℝ) (B : ℝ) :
    HasBoundedThirdDerivActivation σ B ↔
      0 < B ∧ ContDiff ℝ 3 σ ∧
        ∀ x : ℝ, |deriv σ x| ≤ B ∧ |deriv (deriv σ) x| ≤ B ∧
          |deriv (deriv (deriv σ)) x| ≤ B := Iff.rfl

/-- An activation `σ : ℝ → ℝ` has mean `0` and second moment `1` under `gaussianReal 0 1`.
Note that square-integrability (`MemLp σ 2 (gaussianReal 0 1)`) is not bundled into this
predicate and is supplied separately where needed (e.g., in `variance_eq_one`). -/
@[expose] def IsNormalizedGaussianActivation (σ : ℝ → ℝ) : Prop :=
  ∫ x : ℝ, σ x ∂(gaussianReal 0 1) = 0 ∧ ∫ x : ℝ, σ x ^ 2 ∂(gaussianReal 0 1) = 1

/-- Definitional unfolding of `IsNormalizedGaussianActivation`. -/
theorem isNormalizedGaussianActivation_def (σ : ℝ → ℝ) :
    IsNormalizedGaussianActivation σ =
      (∫ x : ℝ, σ x ∂(gaussianReal 0 1) = 0 ∧
        ∫ x : ℝ, σ x ^ 2 ∂(gaussianReal 0 1) = 1) := rfl

/-- Characterization of `IsNormalizedGaussianActivation`. -/
theorem isNormalizedGaussianActivation_iff (σ : ℝ → ℝ) :
    IsNormalizedGaussianActivation σ ↔
      ∫ x : ℝ, σ x ∂(gaussianReal 0 1) = 0 ∧
        ∫ x : ℝ, σ x ^ 2 ∂(gaussianReal 0 1) = 1 := Iff.rfl

/-- The first Gaussian Hermite coefficient `b_σ = E[σ(Z) Z]` for `Z ~ N(0, 1)`. -/
@[expose] def bSigma (σ : ℝ → ℝ) : ℝ :=
  gaussianHermiteCoeff σ 1

/-- Definitional unfolding of `bSigma`. -/
theorem bSigma_def : bSigma = fun σ ↦ gaussianHermiteCoeff σ 1 := rfl

/-- Identification of `bSigma σ` with `gaussianHermiteCoeff σ 1`. -/
theorem bSigma_eq_gaussianHermiteCoeff_one (σ : ℝ → ℝ) :
    bSigma σ = gaussianHermiteCoeff σ 1 := rfl

/-- Pointwise evaluation formula for `bSigma`. -/
@[simp]
theorem bSigma_apply (σ : ℝ → ℝ) :
    bSigma σ = ∫ x : ℝ, σ x * x ∂(gaussianReal 0 1) :=
  gaussianHermiteCoeff_one σ

/-- The unnormalized second Gaussian Hermite coefficient `c_σ = E[σ(Z) (Z² - 1)]`. -/
@[expose] def cSigma (σ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, σ x * (x ^ 2 - 1) ∂(gaussianReal 0 1)

/-- Definitional unfolding of `cSigma`. -/
theorem cSigma_def : cSigma = fun σ ↦ ∫ x : ℝ, σ x * (x ^ 2 - 1) ∂(gaussianReal 0 1) := rfl

/-- Pointwise evaluation formula for `cSigma`. -/
@[simp]
theorem cSigma_apply (σ : ℝ → ℝ) :
    cSigma σ = ∫ x : ℝ, σ x * (x ^ 2 - 1) ∂(gaussianReal 0 1) := rfl

/-- `cSigma σ` equals `gaussianHermiteCoeff σ 2`. -/
theorem cSigma_eq_gaussianHermiteCoeff_two (σ : ℝ → ℝ) :
    cSigma σ = gaussianHermiteCoeff σ 2 := by
  rw [cSigma_apply, gaussianHermiteCoeff_apply]
  congr with x
  rw [Polynomial.hermite_succ, Polynomial.hermite_one, derivative_X]
  simp only [map_sub, map_mul, aeval_X, map_one]; ring

namespace HasBoundedThirdDerivActivation

variable {σ : ℝ → ℝ} {B : ℝ}

/-- Positivity of the derivative bound `B`. -/
theorem pos (h : HasBoundedThirdDerivActivation σ B) : 0 < B := h.1

/-- Nonnegativity of the derivative bound `B`. -/
theorem nonneg (h : HasBoundedThirdDerivActivation σ B) : 0 ≤ B := h.1.le

/-- Order-3 smoothness of `σ`. -/
theorem contDiff (h : HasBoundedThirdDerivActivation σ B) : ContDiff ℝ 3 σ := h.2.1

/-- Uniform bound on `|σ'|`. -/
theorem abs_deriv_le (h : HasBoundedThirdDerivActivation σ B) (x : ℝ) :
    |deriv σ x| ≤ B := (h.2.2 x).1

/-- Uniform bound on `|σ''|`. -/
theorem abs_deriv2_le (h : HasBoundedThirdDerivActivation σ B) (x : ℝ) :
    |deriv (deriv σ) x| ≤ B := (h.2.2 x).2.1

/-- Uniform bound on `|σ'''|`. -/
theorem abs_deriv3_le (h : HasBoundedThirdDerivActivation σ B) (x : ℝ) :
    |deriv (deriv (deriv σ)) x| ≤ B := (h.2.2 x).2.2

/-- Differentiability of `σ`. -/
theorem differentiable (h : HasBoundedThirdDerivActivation σ B) : Differentiable ℝ σ :=
  h.contDiff.differentiable (by decide)

/-- Order-2 smoothness of `deriv σ`. -/
theorem contDiff_deriv (h : HasBoundedThirdDerivActivation σ B) : ContDiff ℝ 2 (deriv σ) := by
  have h' : ContDiff ℝ ((2 : ℕ∞ω) + 1) σ := by convert h.contDiff; norm_num
  exact (contDiff_succ_iff_deriv.mp h').2.2

/-- Differentiability of `deriv σ`. -/
theorem differentiable_deriv (h : HasBoundedThirdDerivActivation σ B) :
    Differentiable ℝ (deriv σ) := h.contDiff_deriv.differentiable (by decide)

/-- Order-1 smoothness of `deriv (deriv σ)`. -/
theorem contDiff_deriv2 (h : HasBoundedThirdDerivActivation σ B) :
    ContDiff ℝ 1 (deriv (deriv σ)) := by
  have h' : ContDiff ℝ ((1 : ℕ∞ω) + 1) (deriv σ) := by convert h.contDiff_deriv; norm_num
  exact (contDiff_succ_iff_deriv.mp h').2.2

/-- Differentiability of `deriv (deriv σ)`. -/
theorem differentiable_deriv2 (h : HasBoundedThirdDerivActivation σ B) :
    Differentiable ℝ (deriv (deriv σ)) := h.contDiff_deriv2.differentiable (by decide)

/-- Continuity of `σ`. -/
theorem continuous (h : HasBoundedThirdDerivActivation σ B) : Continuous σ :=
  h.differentiable.continuous

/-- Continuity of `deriv σ`. -/
theorem continuous_deriv (h : HasBoundedThirdDerivActivation σ B) : Continuous (deriv σ) :=
  h.differentiable_deriv.continuous

/-- Continuity of `deriv (deriv σ)`. -/
theorem continuous_deriv2 (h : HasBoundedThirdDerivActivation σ B) :
    Continuous (deriv (deriv σ)) := h.differentiable_deriv2.continuous

/-- Continuity of `deriv (deriv (deriv σ))`. -/
theorem continuous_deriv3 (h : HasBoundedThirdDerivActivation σ B) :
    Continuous (deriv (deriv (deriv σ))) := by
  have h' : ContDiff ℝ ((0 : ℕ∞ω) + 1) (deriv (deriv σ)) := by
    convert h.contDiff_deriv2; norm_num
  simpa [contDiff_zero] using (contDiff_succ_iff_deriv.mp h').2.2

end HasBoundedThirdDerivActivation

namespace IsNormalizedGaussianActivation

/-- Zero mean under `gaussianReal 0 1`. -/
theorem integral_eq_zero {σ : ℝ → ℝ} (h : IsNormalizedGaussianActivation σ) :
    ∫ x : ℝ, σ x ∂(gaussianReal 0 1) = 0 := h.1

/-- Unit second moment under `gaussianReal 0 1`. -/
theorem integral_sq_eq_one {σ : ℝ → ℝ} (h : IsNormalizedGaussianActivation σ) :
    ∫ x : ℝ, σ x ^ 2 ∂(gaussianReal 0 1) = 1 := h.2

/-- Unit variance under `gaussianReal 0 1`. -/
theorem variance_eq_one {σ : ℝ → ℝ} (h : IsNormalizedGaussianActivation σ)
    (hmem : MemLp σ 2 (gaussianReal 0 1)) : Var[σ; gaussianReal 0 1] = 1 := by
  simp only [variance_eq_sub hmem, Pi.pow_apply, h.integral_sq_eq_one, h.integral_eq_zero]
  norm_num

end IsNormalizedGaussianActivation

end Predicates

/-! ### 2. Growth, Stein Integration by Parts, and Parseval Inequality -/

section SteinAndParseval

private lemma abs_sub_le_mul_of_abs_deriv_le {f : ℝ → ℝ} {B : ℝ}
    (hf : Differentiable ℝ f) (hBd : ∀ x, |deriv f x| ≤ B) (x y : ℝ) :
    |f x - f y| ≤ B * |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · have h1 := this y x (le_of_not_ge hxy)
    rwa [abs_sub_comm, abs_sub_comm y] at h1
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := deriv f)
    (a := y) (b := x) (C := B) (fun t _ ↦ (hf t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ by simpa [Real.norm_eq_abs] using hBd t) x (right_mem_Icc.mpr hxy)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hmv

private lemma memLp_of_linear_bound {f : ℝ → ℝ} {A B : ℝ} (hc : Continuous f)
    (hbound : ∀ x : ℝ, |f x| ≤ A + B * |x|) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp f p (gaussianReal 0 1) := by
  have hid : MemLp (fun x : ℝ ↦ A + B * |x|) p (gaussianReal 0 1) := by
    refine (memLp_const A).add ?_
    have h1 := (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).norm
    simpa only [id_eq, Real.norm_eq_abs, smul_eq_mul] using h1.const_mul B
  refine hid.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact hbound x

private lemma integrable_bounded_mul_pow {g : ℝ → ℝ} {B : ℝ} (hc : Continuous g)
    (hBd : ∀ x : ℝ, |g x| ≤ B) (k : ℕ) :
    Integrable (fun x : ℝ ↦ g x * x ^ k) (gaussianReal 0 1) := by
  have hpow : Integrable (fun x : ℝ ↦ |x ^ k|) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 k).abs
  refine (hpow.const_mul B).mono' (hc.mul (continuous_pow k)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hBd x) (abs_nonneg _)

/-- Every activation with bounded first derivative has at most linear growth. -/
theorem HasBoundedThirdDerivActivation.abs_le_linear {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) (x : ℝ) :
    |σ x| ≤ |σ 0| + B * |x| := by
  have hdiff := abs_sub_le_mul_of_abs_deriv_le h.differentiable h.abs_deriv_le x 0
  rw [sub_zero] at hdiff
  calc |σ x| = |(σ x - σ 0) + σ 0| := by ring_nf
    _ ≤ |σ x - σ 0| + |σ 0| := abs_add_le _ _
    _ ≤ |σ 0| + B * |x| := by linarith

/-- Every smooth activation with bounded derivatives up to order `3` lies in `L^p(N(0, 1))` for
every `p ≠ ∞`. -/
theorem HasBoundedThirdDerivActivation.memLp {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp σ p (gaussianReal 0 1) :=
  memLp_of_linear_bound h.continuous h.abs_le_linear hp

/-- Polynomial-weighted integrability of `σ` under `N(0, 1)`. -/
theorem integrable_mul_pow_of_hasBoundedThirdDeriv {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) (k : ℕ) :
    Integrable (fun x : ℝ ↦ σ x * x ^ k) (gaussianReal 0 1) := by
  have hpoly : MemLp (fun x : ℝ ↦ x ^ k) 2 (gaussianReal 0 1) := by
    simpa using TauCeti.memLp_two_eval_gaussianReal 0 1 (Polynomial.X ^ k)
  exact (h.memLp (p := 2) (by norm_num)).integrable_mul hpoly

/-- Polynomial-weighted integrability of `deriv σ` under `N(0, 1)`. -/
theorem HasBoundedThirdDerivActivation.integrable_deriv_mul_pow {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) (k : ℕ) :
    Integrable (fun x : ℝ ↦ deriv σ x * x ^ k) (gaussianReal 0 1) :=
  integrable_bounded_mul_pow h.continuous_deriv h.abs_deriv_le k

/-- Polynomial-weighted integrability of `deriv (deriv σ)` under `N(0, 1)`. -/
theorem HasBoundedThirdDerivActivation.integrable_deriv2_mul_pow {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) (k : ℕ) :
    Integrable (fun x : ℝ ↦ deriv (deriv σ) x * x ^ k) (gaussianReal 0 1) :=
  integrable_bounded_mul_pow h.continuous_deriv2 h.abs_deriv2_le k

/-- Stein integration by parts for the first Hermite coefficient: `b_σ = E[σ'(Z)]`. -/
theorem bSigma_eq_integral_deriv {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) :
    bSigma σ = ∫ x : ℝ, deriv σ x ∂(gaussianReal 0 1) := by
  rw [bSigma_apply]
  have hxf : Integrable (fun x : ℝ ↦ x * σ x) (gaussianReal 0 1) := by
    simpa [mul_comm] using integrable_mul_pow_of_hasBoundedThirdDeriv h 1
  have hdf : Integrable (deriv σ) (gaussianReal 0 1) := by
    simpa using h.integrable_deriv_mul_pow 0
  rw [show (fun x : ℝ ↦ σ x * x) = fun x : ℝ ↦ x * σ x from funext fun x ↦ mul_comm _ _]
  exact TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal σ h.differentiable hxf hdf

/-- First-step Stein identity for `c_σ`: `c_σ = E[σ'(Z) Z]`. -/
theorem cSigma_eq_integral_deriv_mul {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) :
    cSigma σ = ∫ x : ℝ, deriv σ x * x ∂(gaussianReal 0 1) := by
  rw [cSigma_apply]
  let g : ℝ → ℝ := fun x ↦ x * σ x
  have hg_diff : Differentiable ℝ g := differentiable_id.mul h.differentiable
  have hg_deriv : deriv g = fun x ↦ σ x + deriv σ x * x := funext fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * σ t) (1 * σ x + x * deriv σ x) x :=
      (hasDerivAt_id x).mul (h.differentiable x).hasDerivAt
    simpa [g, mul_comm] using h1.deriv
  have hxg : Integrable (fun x : ℝ ↦ x * g x) (gaussianReal 0 1) := by
    rw [show (fun x : ℝ ↦ x * g x) = fun x : ℝ ↦ σ x * x ^ 2 from funext fun x ↦ by
      dsimp only [g]; ring]
    exact integrable_mul_pow_of_hasBoundedThirdDeriv h 2
  have hσ_int : Integrable σ (gaussianReal 0 1) := by
    simpa using integrable_mul_pow_of_hasBoundedThirdDeriv h 0
  have hdσx_int : Integrable (fun x : ℝ ↦ deriv σ x * x) (gaussianReal 0 1) := by
    simpa using h.integrable_deriv_mul_pow 1
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g hg_diff hxg
    (by rw [hg_deriv]; exact hσ_int.add hdσx_int)
  rw [hg_deriv, integral_add hσ_int hdσx_int] at hibp
  rw [show (fun x : ℝ ↦ σ x * (x ^ 2 - 1)) = fun x : ℝ ↦ x * g x - σ x from funext fun x ↦ by
    dsimp only [g]; ring, integral_sub hxg hσ_int, hibp]
  ring

/-- Second-order Stein identity for `c_σ`: `c_σ = E[σ''(Z)]`. -/
theorem cSigma_eq_integral_deriv2 {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) :
    cSigma σ = ∫ x : ℝ, deriv (deriv σ) x ∂(gaussianReal 0 1) := by
  rw [cSigma_eq_integral_deriv_mul h]
  have hxf : Integrable (fun x : ℝ ↦ x * deriv σ x) (gaussianReal 0 1) := by
    simpa [mul_comm] using h.integrable_deriv_mul_pow 1
  have hdf : Integrable (deriv (deriv σ)) (gaussianReal 0 1) := by
    simpa using h.integrable_deriv2_mul_pow 0
  rw [show (fun x : ℝ ↦ deriv σ x * x) = fun x : ℝ ↦ x * deriv σ x from funext fun x ↦ mul_comm _ _]
  exact TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal (deriv σ)
    h.differentiable_deriv hxf hdf

/-- **Parseval Hermite coefficient inequality**: for any `L²(N(0, 1))`-normalized activation `σ`,
`b_σ² + c_σ² / 2 ≤ 1`. -/
theorem bSigma_sq_add_half_cSigma_sq_le_one {σ : ℝ → ℝ}
    (hnorm : IsNormalizedGaussianActivation σ) (hmem : MemLp σ 2 (gaussianReal 0 1)) :
    bSigma σ ^ 2 + cSigma σ ^ 2 / 2 ≤ 1 := by
  have hsum := summable_succ_gaussianHermiteCoeff_sq_div_factorial hmem
  have htsum := tsum_succ_gaussianHermiteCoeff_sq_div_factorial hmem
  rw [hnorm.variance_eq_one hmem] at htsum
  have hle := hsum.sum_le_tsum (Finset.range 2) fun k _ ↦ by positivity
  rw [Finset.sum_range_succ, Finset.sum_range_one, htsum] at hle
  simp only [Nat.factorial] at hle; norm_num at hle
  rw [bSigma_eq_gaussianHermiteCoeff_one, cSigma_eq_gaussianHermiteCoeff_two]; simpa using hle

/-- Parseval Hermite coefficient inequality for `HasBoundedThirdDerivActivation`. -/
theorem HasBoundedThirdDerivActivation.bSigma_sq_add_half_cSigma_sq_le_one {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) (hnorm : IsNormalizedGaussianActivation σ) :
    bSigma σ ^ 2 + cSigma σ ^ 2 / 2 ≤ 1 :=
  ProbabilityTheory.bSigma_sq_add_half_cSigma_sq_le_one hnorm (h.memLp (p := 2) (by norm_num))

end SteinAndParseval

/-! ### 3. High-Dimensional Gaussian Inner-Product Expectations -/

section InnerProductAsymptotics

private lemma map_inner_div_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (w : E) (c : ℝ) :
    (stdGaussian E).map (fun z ↦ ⟪w, z⟫ / c) =
      (gaussianReal 0 1).map (fun y ↦ (‖w‖ / c) * y) := by
  let v : ℝ≥0 := ⟨‖w‖ ^ 2, sq_nonneg ‖w‖⟩
  have h1 : (stdGaussian E).map (innerSL ℝ w) = gaussianReal 0 v := by
    have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ w)
    have hmean : (stdGaussian E)[innerSL ℝ w] = 0 := by
      simpa [integral_id_stdGaussian] using
        (innerSL ℝ w).integral_comp_id_comm (IsGaussian.integrable_id (μ := stdGaussian E))
    have hvar : Var[innerSL ℝ w; stdGaussian E] = ‖w‖ ^ 2 := by
      rw [variance_dual_stdGaussian, innerSL_apply_norm]
    rw [hmean, hvar] at hmap
    refine hmap.trans ?_; congr 1; apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (sq_nonneg ‖w‖)]; rfl
  have h2 : (stdGaussian E).map (fun z ↦ ⟪w, z⟫ / c) =
      ((stdGaussian E).map (innerSL ℝ w)).map (fun t : ℝ ↦ c⁻¹ * t) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; funext z; simp [div_eq_inv_mul]
  rw [h2, h1, gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  simp only [mul_zero]; congr 1; apply NNReal.coe_injective
  have hv : (v : ℝ) = ‖w‖ ^ 2 := rfl
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_mk, NNReal.coe_one, hv,
    mul_one, div_eq_mul_inv]; ring

private lemma integrable_comp_inner_div_stdGaussian_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : ℝ → ℝ} {A B : ℝ} (hc : Continuous f) (hbound : ∀ t, |f t| ≤ A + B * |t|)
    (hB : 0 ≤ B) (c : ℝ) :
    Integrable (fun p : E × E ↦ f (⟪p.1, p.2⟫ / c))
      ((stdGaussian E).prod (stdGaussian E)) := by
  have hn : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  refine ((integrable_const |A|).add ((hn.mul_prod hn).const_mul (B * |c⁻¹|))).mono'
    (hc.comp ((continuous_fst.inner continuous_snd).div_const c)).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |f (⟪p.1, p.2⟫ / c)|
      ≤ A + B * |⟪p.1, p.2⟫ / c| := hbound _
    _ ≤ |A| + B * (|c⁻¹| * (‖p.1‖ * ‖p.2‖)) := by
        gcongr
        · exact le_abs_self A
        · rw [div_eq_inv_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p.1 p.2) (abs_nonneg _)
    _ = |A| + (B * |c⁻¹|) * (‖p.1‖ * ‖p.2‖) := by ring

private lemma integral_inner_div_stdGaussian_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : ℝ → ℝ} (hc : Continuous f) (w : E) (c : ℝ) :
    ∫ z : E, f (⟪w, z⟫ / c) ∂(stdGaussian E) =
      ∫ y : ℝ, f ((‖w‖ / c) * y) ∂(gaussianReal 0 1) := by
  rw [← integral_map (by fun_prop) hc.aestronglyMeasurable, map_inner_div_stdGaussian,
    integral_map (by fun_prop) hc.aestronglyMeasurable]

/-- Conditioning identity for expectations of scalar functions of normalized Gaussian inner products
in dimension `d`. -/
theorem integral_inner_stdGaussian_prod_eq {d : ℕ} {f : ℝ → ℝ} {A B : ℝ}
    (hc : Continuous f) (hB : 0 ≤ B) (hbound : ∀ t : ℝ, |f t| ≤ A + B * |t|) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        f (⟪p.1, p.2⟫ / Real.sqrt (d : ℝ))
        ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d))))) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ y : ℝ, f ((‖x‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hint := integrable_comp_inner_div_stdGaussian_prod
    (E := EuclideanSpace ℝ (Fin d)) hc hbound hB (Real.sqrt (d : ℝ))
  rw [integral_prod _ hint]
  exact integral_congr_ae (Eventually.of_forall fun w ↦
    integral_inner_div_stdGaussian_eq hc w (Real.sqrt (d : ℝ)))

private lemma integrable_cond_inner_stdGaussian {d : ℕ} {f : ℝ → ℝ} {A B : ℝ}
    (hc : Continuous f) (hB : 0 ≤ B) (hbound : ∀ t : ℝ, |f t| ≤ A + B * |t|) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∫ y : ℝ, f ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (integrable_comp_inner_div_stdGaussian_prod (E := EuclideanSpace ℝ (Fin d))
    hc hbound hB (Real.sqrt (d : ℝ))).integral_prod_left.congr
    (Eventually.of_forall fun w ↦ integral_inner_div_stdGaussian_eq hc w (Real.sqrt (d : ℝ)))

private lemma abs_taylor_first_order_remainder_le {f : ℝ → ℝ} {B : ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f))
    (hBd2 : ∀ x, |deriv (deriv f) x| ≤ B) (y h : ℝ) :
    |f (y + h) - f y - h * deriv f y| ≤ (B / 2) * h ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (y + t * h) - f y - t * h * deriv f y
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (h * (deriv f (y + t * h) - deriv f y)) t := fun t ↦ by
    have haff : HasDerivAt (fun s : ℝ ↦ y + s * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add y
    exact (((hf1 (y + t * h)).hasDerivAt.comp t haff).sub_const (f y) |>.sub
      (((hasDerivAt_id t).mul_const h).mul_const (deriv f y))).congr_deriv (by ring)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖h * (deriv f (y + t * h) - deriv f y)‖ ≤ B * h ^ 2 * t := fun t ht ↦ by
    have hmv := abs_sub_le_mul_of_abs_deriv_le hf2 hBd2 (y + t * h) y
    simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] at hmv
    rw [Real.norm_eq_abs, abs_mul]
    calc |h| * |deriv f (y + t * h) - deriv f y|
        ≤ |h| * (B * (t * |h|)) := mul_le_mul_of_nonneg_left hmv (abs_nonneg h)
      _ = B * h ^ 2 * t := by rw [← sq_abs h]; ring
  have hcont : Continuous (fun t : ℝ ↦ h * (deriv f (y + t * h) - deriv f y)) :=
    continuous_const.mul ((hf2.continuous.comp
      (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const)
  have hI : ∫ t in (0 : ℝ)..1, h * (deriv f (y + t * h) - deriv f y) = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
      (hcont.intervalIntegrable 0 1)
  have hnorm : ‖∫ t in (0 : ℝ)..1, h * (deriv f (y + t * h) - deriv f y)‖ ≤
      ∫ t in (0 : ℝ)..1, B * h ^ 2 * t :=
    intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall fun t ht ↦ hbound t ⟨ht.1.le, ht.2⟩)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  rw [hI, show φ 1 - φ 0 = f (y + h) - f y - h * deriv f y by simp [φ], Real.norm_eq_abs] at hnorm
  exact hnorm.trans_eq (by rw [intervalIntegral.integral_const_mul, integral_id]; ring)

private lemma isBigO_integral_inner_stdGaussian_of_second_order {f : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ContDiff ℝ 2 f)
    (hBd1 : ∀ x, |deriv f x| ≤ B) (hBd2 : ∀ x, |deriv (deriv f) x| ≤ B) :
    (fun d : ℕ ↦
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          f (⟪p.1, p.2⟫ / Real.sqrt (d : ℝ))
          ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d))))) -
        ∫ y : ℝ, f y ∂(gaussianReal 0 1))
      =O[atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hf' : ContDiff ℝ 1 (deriv f) := by
    have h' : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := by convert hf; norm_num
    exact (contDiff_succ_iff_deriv.mp h').2.2
  have hf2 : Differentiable ℝ (deriv f) := hf'.differentiable (by decide)
  have hlin : ∀ t : ℝ, |f t| ≤ |f 0| + B * |t| := fun t ↦ by
    have hs := abs_sub_le_mul_of_abs_deriv_le hf1 hBd1 t 0
    rw [sub_zero] at hs
    calc |f t| = |(f t - f 0) + f 0| := by ring_nf
      _ ≤ |f t - f 0| + |f 0| := abs_add_le _ _
      _ ≤ |f 0| + B * |t| := by linarith
  have hf_int : Integrable f (gaussianReal 0 1) :=
    (memLp_of_linear_bound hf1.continuous hlin (p := 1) ENNReal.one_ne_top).integrable le_rfl
  have hyd_int : Integrable (fun y : ℝ ↦ y * deriv f y) (gaussianReal 0 1) := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul B).mono'
      (continuous_id.mul hf2.continuous).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hBd1 y) (abs_nonneg y)
  have hy2_int : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 2
  set c0 : ℝ := ∫ y : ℝ, f y ∂(gaussianReal 0 1)
  set c1 : ℝ := ∫ y : ℝ, y * deriv f y ∂(gaussianReal 0 1)
  have hpt : ∀ (d : ℕ) (w : EuclideanSpace ℝ (Fin d)),
      |(∫ y : ℝ, f ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) - c0 -
        (‖w‖ / Real.sqrt (d : ℝ) - 1) * c1| ≤
        (B / 2) * (‖w‖ / Real.sqrt (d : ℝ) - 1) ^ 2 := fun d w ↦ by
    set s : ℝ := ‖w‖ / Real.sqrt (d : ℝ)
    have hfs_int : Integrable (fun y : ℝ ↦ f (s * y)) (gaussianReal 0 1) := by
      refine (memLp_of_linear_bound (A := |f 0|) (B := B * |s|)
        (hf1.continuous.comp (continuous_const.mul continuous_id))
        (fun y ↦ ?_) (p := 1) ENNReal.one_ne_top).integrable le_rfl
      calc |f (s * y)| ≤ |f 0| + B * |s * y| := hlin (s * y)
        _ = |f 0| + (B * |s|) * |y| := by rw [abs_mul]; ring
    have hdiff_sub : Integrable (fun y : ℝ ↦ f (s * y) - f y) (gaussianReal 0 1) :=
      hfs_int.sub hf_int
    have hlin_int : Integrable (fun y : ℝ ↦ (s - 1) * (y * deriv f y)) (gaussianReal 0 1) :=
      hyd_int.const_mul (s - 1)
    have heq : (∫ y : ℝ, f (s * y) ∂(gaussianReal 0 1)) - c0 - (s - 1) * c1 =
        ∫ y : ℝ, (f (s * y) - f y - (s - 1) * y * deriv f y) ∂(gaussianReal 0 1) := by
      have h2 := integral_sub hdiff_sub hlin_int
      rw [integral_sub hfs_int hf_int, integral_const_mul] at h2
      simpa only [mul_assoc, c0, c1] using h2.symm
    have hrem_int0 : Integrable (fun y : ℝ ↦ (f (s * y) - f y) - (s - 1) * (y * deriv f y))
        (gaussianReal 0 1) := hdiff_sub.sub hlin_int
    have hrem_int : Integrable (fun y : ℝ ↦ f (s * y) - f y - (s - 1) * y * deriv f y)
        (gaussianReal 0 1) := by simpa only [mul_assoc] using hrem_int0
    rw [heq]
    calc |∫ y : ℝ, (f (s * y) - f y - (s - 1) * y * deriv f y) ∂(gaussianReal 0 1)|
        ≤ ∫ y : ℝ, |f (s * y) - f y - (s - 1) * y * deriv f y| ∂(gaussianReal 0 1) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, (B / 2) * (s - 1) ^ 2 * y ^ 2 ∂(gaussianReal 0 1) := by
          refine integral_mono hrem_int.abs (hy2_int.const_mul _) fun y ↦ ?_
          have htay := abs_taylor_first_order_remainder_le hf1 hf2 hBd2 y ((s - 1) * y)
          rwa [show y + (s - 1) * y = s * y by ring,
            show (B / 2) * ((s - 1) * y) ^ 2 = (B / 2) * (s - 1) ^ 2 * y ^ 2 by ring] at htay
      _ = (B / 2) * (s - 1) ^ 2 := by
          rw [integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal 0 1]; simp
  have hbound_d : ∀ d : ℕ,
      |(∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          f (⟪p.1, p.2⟫ / Real.sqrt (d : ℝ))
          ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d))))) - c0| ≤
        (B / 2) * (∫ w : EuclideanSpace ℝ (Fin d),
          (‖w‖ / Real.sqrt (d : ℝ) - 1) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) +
        |c1| * |∫ w : EuclideanSpace ℝ (Fin d),
          (‖w‖ / Real.sqrt (d : ℝ) - 1) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| := by
    intro d
    let μd := stdGaussian (EuclideanSpace ℝ (Fin d))
    rw [integral_inner_stdGaussian_prod_eq hf1.continuous hB hlin]
    have hI_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∫ y : ℝ, f ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) μd :=
      integrable_cond_inner_stdGaussian (d := d) hf1.continuous hB hlin
    have hn1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) μd :=
      (IsGaussian.integrable_id (μ := μd)).norm
    have hδ_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        ‖w‖ / Real.sqrt (d : ℝ) - 1) μd := (hn1.div_const _).sub (integrable_const 1)
    have hδ2_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (‖w‖ / Real.sqrt (d : ℝ) - 1) ^ 2) μd := by
      have hnorm2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2) μd := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (IsGaussian.memLp_two_id (μ := μd)).integrable_norm_pow (by norm_num)
      rw [show (fun w : EuclideanSpace ℝ (Fin d) ↦ (‖w‖ / Real.sqrt (d : ℝ) - 1) ^ 2) =
          fun w ↦ ‖w‖ ^ 2 / (Real.sqrt (d : ℝ)) ^ 2 - 2 * ‖w‖ / Real.sqrt (d : ℝ) + 1 from
          funext fun w ↦ by ring]
      exact ((hnorm2.div_const _).sub ((hn1.const_mul 2).div_const _)).add (integrable_const 1)
    have hI_sub_c0 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (∫ y : ℝ, f ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) - c0) μd :=
      hI_int.sub (integrable_const c0)
    have hδ_c1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (‖w‖ / Real.sqrt (d : ℝ) - 1) * c1) μd := hδ_int.mul_const c1
    have hdiff_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (∫ y : ℝ, f ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) - c0 -
          (‖w‖ / Real.sqrt (d : ℝ) - 1) * c1) μd := hI_sub_c0.sub hδ_c1
    have hsplit : (∫ w, ∫ y, f ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1) ∂μd) - c0 =
        (∫ w, ((∫ y, f ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) - c0 -
          (‖w‖ / Real.sqrt (d : ℝ) - 1) * c1) ∂μd) +
          c1 * ∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ∂μd := by
      have hsub1 := integral_sub hI_sub_c0 hδ_c1
      rw [integral_sub hI_int (integrable_const c0), integral_const, integral_mul_const] at hsub1
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hsub1
      rw [hsub1]; ring
    rw [hsplit]
    calc |∫ w, ((∫ y, f ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) - c0 -
            (‖w‖ / Real.sqrt (d : ℝ) - 1) * c1) ∂μd +
          c1 * ∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ∂μd|
        ≤ |∫ w, ((∫ y, f ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) - c0 -
            (‖w‖ / Real.sqrt (d : ℝ) - 1) * c1) ∂μd| +
          |c1 * ∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ∂μd| := abs_add_le _ _
      _ ≤ ∫ w, |(∫ y, f ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) - c0 -
            (‖w‖ / Real.sqrt (d : ℝ) - 1) * c1| ∂μd +
          |c1| * |∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ∂μd| := by
          rw [abs_mul]; exact add_le_add abs_integral_le_integral_abs le_rfl
      _ ≤ ∫ w, (B / 2) * (‖w‖ / Real.sqrt (d : ℝ) - 1) ^ 2 ∂μd +
          |c1| * |∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ∂μd| :=
          add_le_add (integral_mono hdiff_int.abs (hδ2_int.const_mul _) fun w ↦ hpt d w) le_rfl
      _ = (B / 2) * ∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ^ 2 ∂μd +
          |c1| * |∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ∂μd| := by rw [integral_const_mul]
  have hO := (isBigO_integral_sq_norm_div_sqrt_sub_one.const_mul_left (B / 2)).add
    (isBigO_integral_norm_div_sqrt_sub_one_stdGaussian.norm_left.const_mul_left |c1|)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hO
  refine Asymptotics.isBigO_iff.2 ⟨C, hC.mono fun d hd ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)))] at hd
  rw [Real.norm_eq_abs]
  exact (hbound_d d).trans hd

/-- High-dimensional activation expectation asymptotics: for normalized `σ` with bounded
derivatives up to order `3`, `E[σ(⟨w, z⟩ / √d)] = O(d⁻¹)`. -/
theorem isBigO_integral_activation_inner_stdGaussian {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) (hnorm : IsNormalizedGaussianActivation σ) :
    (fun d : ℕ ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        σ (⟪p.1, p.2⟫ / Real.sqrt (d : ℝ))
        ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d)))))
      =O[atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹) := by
  have h0 := isBigO_integral_inner_stdGaussian_of_second_order h.nonneg
    (h.contDiff.of_le (by decide)) h.abs_deriv_le h.abs_deriv2_le
  simpa only [hnorm.integral_eq_zero, sub_zero] using h0

/-- High-dimensional first-derivative expectation asymptotics:
`E[σ'(⟨w, z⟩ / √d)] - b_σ = O(d⁻¹)`. -/
theorem isBigO_integral_deriv_activation_inner_stdGaussian_sub {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) :
    (fun d : ℕ ↦
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        deriv σ (⟪p.1, p.2⟫ / Real.sqrt (d : ℝ))
        ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d))))) - bSigma σ)
      =O[atTop] (fun d : ℕ ↦ (d : ℝ)⁻¹) := by
  have h0 := isBigO_integral_inner_stdGaussian_of_second_order h.nonneg h.contDiff_deriv
    h.abs_deriv2_le h.abs_deriv3_le
  simpa only [← bSigma_eq_integral_deriv h] using h0

/-- High-dimensional second-derivative expectation asymptotics:
`E[σ''(⟨w, z⟩ / √d)] - c_σ = O(d⁻¹/²)`. -/
theorem isBigO_integral_deriv2_activation_inner_stdGaussian_sub {σ : ℝ → ℝ} {B : ℝ}
    (h : HasBoundedThirdDerivActivation σ B) :
    (fun d : ℕ ↦
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        deriv (deriv σ) (⟪p.1, p.2⟫ / Real.sqrt (d : ℝ))
        ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d))))) - cSigma σ)
      =O[atTop] (fun d : ℕ ↦ (Real.sqrt (d : ℝ))⁻¹) := by
  have hf2 : Differentiable ℝ (deriv (deriv σ)) := h.differentiable_deriv2
  have hlin : ∀ t : ℝ, |deriv (deriv σ) t| ≤ B + 0 * |t| := fun t ↦ by
    simpa only [zero_mul, add_zero] using h.abs_deriv2_le t
  have hf_int : Integrable (deriv (deriv σ)) (gaussianReal 0 1) := by
    simpa using h.integrable_deriv2_mul_pow 0
  have hy_int : Integrable (fun y : ℝ ↦ |y|) (gaussianReal 0 1) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 1
  set M1 : ℝ := ∫ y : ℝ, |y| ∂(gaussianReal 0 1)
  have hpt : ∀ (d : ℕ) (w : EuclideanSpace ℝ (Fin d)),
      |(∫ y : ℝ, deriv (deriv σ) ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) -
          cSigma σ| ≤
        B * M1 * |‖w‖ / Real.sqrt (d : ℝ) - 1| := fun d w ↦ by
    set s : ℝ := ‖w‖ / Real.sqrt (d : ℝ)
    have hfs_int : Integrable (fun y : ℝ ↦ deriv (deriv σ) (s * y)) (gaussianReal 0 1) := by
      refine (integrable_const B).mono'
        (h.continuous_deriv2.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]; exact h.abs_deriv2_le _
    rw [cSigma_eq_integral_deriv2 h, ← integral_sub hfs_int hf_int]
    calc |∫ y : ℝ, (deriv (deriv σ) (s * y) - deriv (deriv σ) y) ∂(gaussianReal 0 1)|
        ≤ ∫ y : ℝ, |deriv (deriv σ) (s * y) - deriv (deriv σ) y| ∂(gaussianReal 0 1) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, (B * |s - 1|) * |y| ∂(gaussianReal 0 1) := by
          refine integral_mono (hfs_int.sub hf_int).abs (hy_int.const_mul _) fun y ↦ ?_
          have hmv := abs_sub_le_mul_of_abs_deriv_le hf2 h.abs_deriv3_le (s * y) y
          rw [show s * y - y = (s - 1) * y by ring, abs_mul] at hmv
          exact hmv.trans_eq (by ring)
      _ = B * M1 * |s - 1| := by rw [integral_const_mul]; ring
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 isBigO_integral_sq_norm_div_sqrt_sub_one
  refine Asymptotics.isBigO_iff.2 ⟨B * M1 * Real.sqrt (max C 0), ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with d hd hd1
  let μd := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hI_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ∫ y : ℝ, deriv (deriv σ) ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) μd :=
    integrable_cond_inner_stdGaussian (d := d) h.continuous_deriv2 le_rfl hlin
  have hn1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) μd :=
    (IsGaussian.integrable_id (μ := μd)).norm
  have hδ_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ / Real.sqrt (d : ℝ) - 1) μd := (hn1.div_const _).sub (integrable_const 1)
  have hδ2_mem : MemLp (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ / Real.sqrt (d : ℝ) - 1) 2 μd := by
    have h1 : MemLp (fun w : EuclideanSpace ℝ (Fin d) ↦ (Real.sqrt (d : ℝ))⁻¹ * ‖w‖) 2 μd := by
      simpa only [id_eq, smul_eq_mul] using
        (IsGaussian.memLp_two_id (μ := μd)).norm.const_mul (Real.sqrt (d : ℝ))⁻¹
    have h2 : MemLp (fun w : EuclideanSpace ℝ (Fin d) ↦ (Real.sqrt (d : ℝ))⁻¹ * ‖w‖ - 1) 2 μd :=
      h1.sub (memLp_const 1)
    simpa only [div_eq_inv_mul] using h2
  have hcs : ∫ w, |‖w‖ / Real.sqrt (d : ℝ) - 1| ∂μd ≤
      Real.sqrt (∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ^ 2 ∂μd) := by
    have hv := variance_nonneg (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖‖w‖ / Real.sqrt (d : ℝ) - 1‖) μd
    rw [variance_eq_sub hδ2_mem.norm] at hv
    simp only [Pi.pow_apply, Real.norm_eq_abs, sq_abs] at hv
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hsq_le : ∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ^ 2 ∂μd ≤ max C 0 * (d : ℝ)⁻¹ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      abs_of_nonneg (inv_nonneg.mpr hd_pos.le)] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_nonneg.mpr hd_pos.le))
  have hsqrt_le : Real.sqrt (∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ^ 2 ∂μd) ≤
      Real.sqrt (max C 0) * (Real.sqrt (d : ℝ))⁻¹ := by
    calc Real.sqrt (∫ w, (‖w‖ / Real.sqrt (d : ℝ) - 1) ^ 2 ∂μd)
        ≤ Real.sqrt (max C 0 * (d : ℝ)⁻¹) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (max C 0) * (Real.sqrt (d : ℝ))⁻¹ := by
          rw [Real.sqrt_mul (le_max_right C 0), Real.sqrt_inv]
  have hsub_eq : (∫ w, ∫ y, deriv (deriv σ) ((‖w‖ / Real.sqrt (d : ℝ)) * y)
        ∂(gaussianReal 0 1) ∂μd) - cSigma σ =
      ∫ w, ((∫ y, deriv (deriv σ) ((‖w‖ / Real.sqrt (d : ℝ)) * y)
        ∂(gaussianReal 0 1)) - cSigma σ) ∂μd := by
    rw [integral_sub hI_int (integrable_const (cSigma σ)), integral_const]
    simp [Measure.real]
  rw [integral_inner_stdGaussian_prod_eq h.continuous_deriv2 le_rfl hlin, hsub_eq,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc |∫ w, ((∫ y, deriv (deriv σ) ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) -
          cSigma σ) ∂μd|
      ≤ ∫ w, |(∫ y, deriv (deriv σ) ((‖w‖ / Real.sqrt (d : ℝ)) * y) ∂(gaussianReal 0 1)) -
          cSigma σ| ∂μd := abs_integral_le_integral_abs
    _ ≤ ∫ w, B * M1 * |‖w‖ / Real.sqrt (d : ℝ) - 1| ∂μd :=
        integral_mono (hI_int.sub (integrable_const _)).abs (hδ_int.abs.const_mul _) (hpt d)
    _ = B * M1 * ∫ w, |‖w‖ / Real.sqrt (d : ℝ) - 1| ∂μd := integral_const_mul _ _
    _ ≤ B * M1 * (Real.sqrt (max C 0) * (Real.sqrt (d : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left (hcs.trans hsqrt_le)
          (mul_nonneg h.nonneg (integral_nonneg fun _ ↦ abs_nonneg _))
    _ = B * M1 * Real.sqrt (max C 0) * (Real.sqrt (d : ℝ))⁻¹ := by ring

end InnerProductAsymptotics

/-! ### 4. Centered and Normalized GELU Activation -/

section GELU

/-- The raw Gaussian Error Linear Unit (GELU) activation `x ↦ x * Φ(x)`. -/
@[expose] def geluRaw (x : ℝ) : ℝ :=
  x * cdf (gaussianReal 0 1) x

/-- Definitional unfolding of `geluRaw`. -/
theorem geluRaw_def : geluRaw = fun x : ℝ ↦ x * cdf (gaussianReal 0 1) x := rfl

/-- Pointwise evaluation formula for `geluRaw`. -/
@[simp]
theorem geluRaw_apply (x : ℝ) : geluRaw x = x * cdf (gaussianReal 0 1) x := rfl

/-- The standard Gaussian mean of `geluRaw`: `1 / (2 √π)`. -/
@[expose] def geluMean : ℝ :=
  1 / (2 * Real.sqrt Real.pi)

/-- Definitional unfolding of `geluMean`. -/
theorem geluMean_def : geluMean = 1 / (2 * Real.sqrt Real.pi) := rfl

/-- The standard Gaussian variance of `geluRaw`: `1/3 + 1/(2π√3) - 1/(4π)`. -/
@[expose] def geluVar : ℝ :=
  1 / 3 + 1 / (2 * Real.pi * Real.sqrt 3) - 1 / (4 * Real.pi)

/-- Definitional unfolding of `geluVar`. -/
theorem geluVar_def :
    geluVar = 1 / 3 + 1 / (2 * Real.pi * Real.sqrt 3) - 1 / (4 * Real.pi) := rfl

/-- The centered and unit-variance normalized GELU activation
`(geluRaw x - geluMean) / √geluVar`. -/
@[expose] def geluNormalized (x : ℝ) : ℝ :=
  (geluRaw x - geluMean) / Real.sqrt geluVar

/-- Definitional unfolding of `geluNormalized`. -/
theorem geluNormalized_def :
    geluNormalized = fun x : ℝ ↦ (geluRaw x - geluMean) / Real.sqrt geluVar := rfl

/-- Pointwise unfolding of `geluNormalized` in terms of `geluRaw`. -/
theorem geluNormalized_eq (x : ℝ) :
    geluNormalized x = (geluRaw x - geluMean) / Real.sqrt geluVar := rfl

/-- Pointwise evaluation formula for `geluNormalized`. -/
@[simp]
theorem geluNormalized_apply (x : ℝ) :
    geluNormalized x = (x * cdf (gaussianReal 0 1) x - geluMean) / Real.sqrt geluVar := rfl

/-- Positivity of `geluVar`. -/
theorem geluVar_pos : 0 < geluVar := by
  rw [geluVar_def]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : 1 / (4 * Real.pi) < 1 / 3 := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
  linarith [show 0 < 1 / (2 * Real.pi * Real.sqrt 3) by positivity]

/-- Smoothness of `geluRaw` to every order `n : ℕ∞`. -/
theorem contDiff_geluRaw {n : ℕ∞} : ContDiff ℝ n geluRaw :=
  contDiff_id.mul (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero)

/-- Three-times continuous differentiability of `geluRaw`. -/
theorem contDiff_three_geluRaw : ContDiff ℝ 3 geluRaw :=
  contDiff_geluRaw (n := 3)

/-- Explicit first derivative of `geluRaw`: `Φ(x) + x φ(x)`. -/
theorem hasDerivAt_geluRaw (x : ℝ) :
    HasDerivAt geluRaw (cdf (gaussianReal 0 1) x + x * gaussianPDFReal 0 1 x) x := by
  have hc := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  have h1 : HasDerivAt (fun t : ℝ ↦ t * cdf (gaussianReal 0 1) t)
      (1 * cdf (gaussianReal 0 1) x + x * gaussianPDFReal 0 1 x) x := (hasDerivAt_id x).mul hc
  exact h1.congr_deriv (by ring)

/-- Explicit `deriv` formula for `geluRaw`. -/
theorem deriv_geluRaw :
    deriv geluRaw = fun x : ℝ ↦ cdf (gaussianReal 0 1) x + x * gaussianPDFReal 0 1 x :=
  funext fun x ↦ (hasDerivAt_geluRaw x).deriv

/-- Explicit second derivative of `geluRaw`: `(2 - x²) φ(x)`. -/
theorem hasDerivAt_deriv_geluRaw (x : ℝ) :
    HasDerivAt (deriv geluRaw) ((2 - x ^ 2) * gaussianPDFReal 0 1 x) x := by
  rw [deriv_geluRaw]
  have hc := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  have hp := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  have h1 : HasDerivAt (fun t : ℝ ↦ t * gaussianPDFReal 0 1 t)
      (1 * gaussianPDFReal 0 1 x +
        x * (-(x - 0) / ((1 : ℝ≥0) : ℝ) * gaussianPDFReal 0 1 x)) x := (hasDerivAt_id x).mul hp
  refine (hc.add h1).congr_deriv ?_
  simp only [NNReal.coe_one, sub_zero, div_one]; ring

/-- Explicit `deriv (deriv geluRaw)` formula. -/
theorem deriv_deriv_geluRaw :
    deriv (deriv geluRaw) = fun x : ℝ ↦ (2 - x ^ 2) * gaussianPDFReal 0 1 x :=
  funext fun x ↦ (hasDerivAt_deriv_geluRaw x).deriv

/-- Explicit third derivative of `geluRaw`: `(x³ - 4x) φ(x)`. -/
theorem hasDerivAt_deriv2_geluRaw (x : ℝ) :
    HasDerivAt (deriv (deriv geluRaw)) ((x ^ 3 - 4 * x) * gaussianPDFReal 0 1 x) x := by
  rw [deriv_deriv_geluRaw]
  have hp := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  have hpoly : HasDerivAt (fun t : ℝ ↦ 2 - t ^ 2) (-2 * x) x := by
    convert (hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
  convert hpoly.mul hp using 1
  simp only [NNReal.coe_one, sub_zero, div_one]; ring

/-- Explicit `deriv (deriv (deriv geluRaw))` formula. -/
theorem deriv_deriv_deriv_geluRaw :
    deriv (deriv (deriv geluRaw)) = fun x : ℝ ↦ (x ^ 3 - 4 * x) * gaussianPDFReal 0 1 x :=
  funext fun x ↦ (hasDerivAt_deriv2_geluRaw x).deriv

private lemma cdf_std_nonneg (x : ℝ) : 0 ≤ cdf (gaussianReal 0 1) x :=
  (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).le

private lemma cdf_std_le_one (x : ℝ) : cdf (gaussianReal 0 1) x ≤ 1 :=
  (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x).le

private lemma continuous_cdf_std : Continuous (cdf (gaussianReal 0 1)) :=
  (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 0)).continuous

private lemma continuous_pdf_std : Continuous (gaussianPDFReal 0 1) :=
  (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 0)).continuous

private lemma inv_sqrt_two_pi_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
  have hpi := Real.pi_gt_three; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))

private lemma gaussianPDFReal_std_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  exact (mul_le_mul inv_sqrt_two_pi_le_one hexp (Real.exp_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

private lemma abs_mul_exp_neg_sq_div_two_le (x : ℝ) : |x| * Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
  have hexp : x ^ 2 / 2 + 1 ≤ Real.exp (x ^ 2 / 2) := Real.add_one_le_exp _
  have hx : |x| ≤ x ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact hx.trans hexp

private lemma abs_deriv_geluRaw_le (x : ℝ) : |deriv geluRaw x| ≤ 8 := by
  rw [deriv_geluRaw]
  have hpdf : |x * gaussianPDFReal 0 1 x| ≤ 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
    calc |x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2 / 2))) := by ring
      _ ≤ 1 * 1 := mul_le_mul inv_sqrt_two_pi_le_one (abs_mul_exp_neg_sq_div_two_le x)
          (by positivity) zero_le_one
      _ = 1 := one_mul 1
  calc |cdf (gaussianReal 0 1) x + x * gaussianPDFReal 0 1 x|
      ≤ |cdf (gaussianReal 0 1) x| + |x * gaussianPDFReal 0 1 x| := abs_add_le _ _
    _ ≤ 1 + 1 := by rw [abs_of_nonneg (cdf_std_nonneg x)]; linarith [cdf_std_le_one x]
    _ ≤ 8 := by norm_num

private lemma abs_deriv2_geluRaw_le (x : ℝ) : |deriv (deriv geluRaw) x| ≤ 8 := by
  rw [deriv_deriv_geluRaw]; dsimp only
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
  have hexp : x ^ 2 / 2 + 1 ≤ Real.exp (x ^ 2 / 2) := Real.add_one_le_exp _
  have htri : |2 - x ^ 2| ≤ 2 + x ^ 2 := (abs_sub (2 : ℝ) (x ^ 2)).trans_eq
    (by rw [abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg x)])
  have hmul : |2 - x ^ 2| * Real.exp (-(x ^ 2 / 2)) ≤ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  calc |2 - x ^ 2| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|2 - x ^ 2| * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ 1 * 2 := mul_le_mul inv_sqrt_two_pi_le_one hmul (by positivity) zero_le_one
    _ ≤ 8 := by norm_num

private lemma abs_deriv3_geluRaw_le (x : ℝ) : |deriv (deriv (deriv geluRaw)) x| ≤ 8 := by
  rw [deriv_deriv_deriv_geluRaw]; dsimp only
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
  have hexp : 1 + (x ^ 2 / 2) + (x ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2) 3
  have hpoly : |x ^ 3 - 4 * x| ≤ 8 * (1 + (x ^ 2 / 2) + (x ^ 2 / 2) ^ 2 / 2) := by
    have htri : |x ^ 3 - 4 * x| ≤ |x| ^ 3 + 4 * |x| := (abs_sub (x ^ 3) (4 * x)).trans_eq
      (by rw [abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)])
    have h1 : 4 * |x| ≤ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have h2 : |x| ^ 3 ≤ (x ^ 2 + x ^ 4) / 2 := by
      have hsq : 0 ≤ (|x| - x ^ 2) ^ 2 := sq_nonneg _; have hpow : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith
    have h4 : 8 * (1 + (x ^ 2 / 2) + (x ^ 2 / 2) ^ 2 / 2) = 8 + 4 * x ^ 2 + x ^ 4 := by ring
    linarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have hmul : |x ^ 3 - 4 * x| * Real.exp (-(x ^ 2 / 2)) ≤ 8 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hpoly.trans (by linarith)
  calc |x ^ 3 - 4 * x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|x ^ 3 - 4 * x| * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ 1 * 8 := mul_le_mul inv_sqrt_two_pi_le_one hmul (by positivity) zero_le_one
    _ = 8 := one_mul 8

private lemma deriv_geluNormalized_eq (x : ℝ) :
    deriv geluNormalized x = deriv geluRaw x / Real.sqrt geluVar := by
  have h1 : HasDerivAt geluNormalized (deriv geluRaw x / Real.sqrt geluVar) x := by
    have hraw := (contDiff_three_geluRaw.differentiable (by decide) x).hasDerivAt
    simpa [geluNormalized_def] using (hraw.sub_const geluMean).div_const (Real.sqrt geluVar)
  exact h1.deriv

private lemma deriv2_geluNormalized_eq (x : ℝ) :
    deriv (deriv geluNormalized) x = deriv (deriv geluRaw) x / Real.sqrt geluVar := by
  rw [show deriv geluNormalized = fun t ↦ deriv geluRaw t / Real.sqrt geluVar from
    funext deriv_geluNormalized_eq]
  exact ((hasDerivAt_deriv_geluRaw x).differentiableAt.hasDerivAt.div_const
    (Real.sqrt geluVar)).deriv

private lemma deriv3_geluNormalized_eq (x : ℝ) :
    deriv (deriv (deriv geluNormalized)) x =
      deriv (deriv (deriv geluRaw)) x / Real.sqrt geluVar := by
  rw [show deriv (deriv geluNormalized) =
    fun t ↦ deriv (deriv geluRaw) t / Real.sqrt geluVar from funext deriv2_geluNormalized_eq]
  exact ((hasDerivAt_deriv2_geluRaw x).differentiableAt.hasDerivAt.div_const
    (Real.sqrt geluVar)).deriv

/-- Explicit `HasBoundedThirdDerivActivation` witness for `geluNormalized`. -/
theorem hasBoundedThirdDerivActivation_geluNormalized :
    HasBoundedThirdDerivActivation geluNormalized (8 / Real.sqrt geluVar) := by
  refine ⟨div_pos (by norm_num) (Real.sqrt_pos.mpr geluVar_pos), ?_, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [geluNormalized_def]
    exact (contDiff_three_geluRaw.sub contDiff_const).div_const _
  · rw [deriv_geluNormalized_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr geluVar_pos)]
    exact div_le_div_of_nonneg_right (abs_deriv_geluRaw_le x) (Real.sqrt_nonneg _)
  · rw [deriv2_geluNormalized_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr geluVar_pos)]
    exact div_le_div_of_nonneg_right (abs_deriv2_geluRaw_le x) (Real.sqrt_nonneg _)
  · rw [deriv3_geluNormalized_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr geluVar_pos)]
    exact div_le_div_of_nonneg_right (abs_deriv3_geluRaw_le x) (Real.sqrt_nonneg _)

/-- Existence of a derivative bound witness for `geluNormalized`. -/
theorem exists_hasBoundedThirdDerivActivation_geluNormalized :
    ∃ B : ℝ, HasBoundedThirdDerivActivation geluNormalized B :=
  ⟨8 / Real.sqrt geluVar, hasBoundedThirdDerivActivation_geluNormalized⟩

private lemma gaussianPDFReal_zero_one_mul_self (x : ℝ) :
    gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 x =
      (2 * Real.sqrt Real.pi)⁻¹ * gaussianPDFReal 0 (1 / 2) x := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal_def]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
  rw [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one, mul_mul_mul_comm,
    ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add,
    show -(x ^ 2 / 2) + -(x ^ 2 / 2) = -x ^ 2 by ring]
  have hpi : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ = Real.pi⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
  linear_combination -Real.exp (-x ^ 2) / 2 * hpi

private lemma integrable_cdf_std (v : ℝ≥0) :
    Integrable (cdf (gaussianReal 0 1)) (gaussianReal 0 v) := by
  refine (integrable_const (1 : ℝ)).mono' continuous_cdf_std.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cdf_std_nonneg x)]; exact cdf_std_le_one x

private lemma integrable_pdf_std (v : ℝ≥0) :
    Integrable (gaussianPDFReal 0 1) (gaussianReal 0 v) := by
  refine (integrable_const (1 : ℝ)).mono' continuous_pdf_std.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact gaussianPDFReal_std_le_one x

private lemma integrable_x_mul_cdf_std (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x * cdf (gaussianReal 0 1) x) (gaussianReal 0 v) := by
  refine (TauCeti.Probability.integrable_abs_gaussianReal 0 v).mono'
    (continuous_id.mul continuous_cdf_std).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_std_nonneg x)]
  exact mul_le_of_le_one_right (abs_nonneg x) (cdf_std_le_one x)

private lemma integral_gaussianPDFReal_gaussianReal_eq :
    ∫ x : ℝ, gaussianPDFReal 0 1 x ∂(gaussianReal 0 1) = 1 / (2 * Real.sqrt Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, show
    (fun x : ℝ ↦ gaussianPDFReal 0 1 x • gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ (2 * Real.sqrt Real.pi)⁻¹ * gaussianPDFReal 0 (1 / 2) x from
    funext fun x ↦ by simpa [smul_eq_mul] using gaussianPDFReal_zero_one_mul_self x,
    integral_const_mul]
  have hint1 : ∫ x : ℝ, gaussianPDFReal 0 (1 / 2) x = 1 := by
    have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1 / 2)
      (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) (f := fun _ : ℝ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one] at h
    exact h.symm
  rw [hint1, mul_one, one_div]

/-- Exact standard Gaussian mean of `geluRaw`: `E[Z Φ(Z)] = 1 / (2 √π)`. -/
theorem integral_geluRaw_eq :
    ∫ x : ℝ, geluRaw x ∂(gaussianReal 0 1) = geluMean := by
  have hdiff : Differentiable ℝ (cdf (gaussianReal 0 1)) := fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt
  have hderiv : deriv (cdf (gaussianReal 0 1)) = gaussianPDFReal 0 1 :=
    funext fun x ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).deriv
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (cdf (gaussianReal 0 1)) hdiff (integrable_x_mul_cdf_std 1)
    (by rw [hderiv]; exact integrable_pdf_std 1)
  have heq : ∫ x : ℝ, deriv (cdf (gaussianReal 0 1)) x ∂(gaussianReal 0 1) =
      1 / (2 * Real.sqrt Real.pi) := by
    rw [hderiv]; exact integral_gaussianPDFReal_gaussianReal_eq
  simpa only [geluRaw_def, geluMean_def] using hibp.trans heq

private lemma integral_cdf_sq_gaussianReal_eq :
    ∫ x : ℝ, cdf (gaussianReal 0 1) x ^ 2 ∂(gaussianReal 0 1) = 1 / 3 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let F : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) x ^ 3 / 3
  have hF_deriv : ∀ x : ℝ, HasDerivAt F
      (gaussianPDFReal 0 1 x * cdf (gaussianReal 0 1) x ^ 2) x := fun x ↦ by
    convert ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).pow 3).div_const 3
      using 1
    ring
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    simpa [F] using (tendsto_cdf_atBot (gaussianReal 0 1)).pow 3 |>.div_const 3
  have hF_top : Tendsto F atTop (𝓝 (1 / 3)) := by
    simpa [F] using (tendsto_cdf_atTop (gaussianReal 0 1)).pow 3 |>.div_const 3
  have hint : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * cdf (gaussianReal 0 1) x ^ 2)
      volume := by
    refine (integrable_gaussianPDFReal 0 1).mono'
      (continuous_pdf_std.mul (continuous_cdf_std.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (sq_nonneg _))]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 x)
      (pow_le_one₀ (cdf_std_nonneg x) (cdf_std_le_one x))
  simpa only [smul_eq_mul, sub_zero] using
    integral_of_hasDerivAt_of_tendsto hF_deriv hint hF_bot hF_top

private lemma integral_two_mul_x_cdf_pdf_gaussianReal_eq :
    ∫ x : ℝ, 2 * x * cdf (gaussianReal 0 1) x * gaussianPDFReal 0 1 x ∂(gaussianReal 0 1) =
      1 / (2 * Real.pi * Real.sqrt 3) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hhalf_ne : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hrew : (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
        (2 * x * cdf (gaussianReal 0 1) x * gaussianPDFReal 0 1 x)) =
      fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ *
        (gaussianPDFReal 0 (1 / 2) x * (x * cdf (gaussianReal 0 1) x)) := funext fun x ↦ by
    rw [smul_eq_mul]
    calc gaussianPDFReal 0 1 x * (2 * x * cdf (gaussianReal 0 1) x * gaussianPDFReal 0 1 x)
        = 2 * (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 x) *
            (x * cdf (gaussianReal 0 1) x) := by ring
      _ = (Real.sqrt Real.pi)⁻¹ *
            (gaussianPDFReal 0 (1 / 2) x * (x * cdf (gaussianReal 0 1) x)) := by
          rw [gaussianPDFReal_zero_one_mul_self]; ring
  rw [hrew, integral_const_mul, show
    ∫ x : ℝ, gaussianPDFReal 0 (1 / 2) x * (x * cdf (gaussianReal 0 1) x) =
      ∫ x : ℝ, x * cdf (gaussianReal 0 1) x ∂(gaussianReal 0 (1 / 2)) from
    (integral_gaussianReal_eq_integral_smul hhalf_ne).symm]
  have hdiff : Differentiable ℝ (cdf (gaussianReal 0 1)) := fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt
  have hderiv : deriv (cdf (gaussianReal 0 1)) = gaussianPDFReal 0 1 :=
    funext fun x ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).deriv
  have hxf : Integrable (fun x : ℝ ↦ (x - 0) * cdf (gaussianReal 0 1) x)
      (gaussianReal 0 (1 / 2)) := by
    simpa only [sub_zero] using integrable_x_mul_cdf_std (1 / 2)
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    0 (1 / 2) (cdf (gaussianReal 0 1)) hdiff hxf (by rw [hderiv]; exact integrable_pdf_std (1 / 2))
  simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hibp
  rw [hibp, hderiv, integral_gaussianReal_eq_integral_smul hhalf_ne]
  have hrew2 : (fun x : ℝ ↦ gaussianPDFReal 0 (1 / 2) x • gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
        Real.exp (-(3 / 2 : ℝ) * x ^ 2) := funext fun x ↦ by
    rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal_def]
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
    rw [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one, mul_mul_mul_comm, ← Real.exp_add,
      show -x ^ 2 + -(x ^ 2 / 2) = -(3 / 2 : ℝ) * x ^ 2 by ring]
  rw [hrew2, integral_const_mul, integral_gaussian (3 / 2 : ℝ), show
    Real.sqrt (Real.pi / (3 / 2)) = Real.sqrt (2 * Real.pi) / Real.sqrt 3 by
      rw [show Real.pi / (3 / 2 : ℝ) = (2 * Real.pi) / 3 by ring, Real.sqrt_div (by positivity)]]
  have hne_pi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hne_2pi : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hne_3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne_pi, hne_2pi, hne_3]; rw [Real.sq_sqrt Real.pi_pos.le]

/-- Exact standard Gaussian second moment of `geluRaw`:
`E[geluRaw(Z)²] = 1/3 + 1/(2π√3)`. -/
theorem integral_geluRaw_sq_eq :
    ∫ x : ℝ, geluRaw x ^ 2 ∂(gaussianReal 0 1) =
      1 / 3 + 1 / (2 * Real.pi * Real.sqrt 3) := by
  let g : ℝ → ℝ := fun x ↦ x * cdf (gaussianReal 0 1) x ^ 2
  have hc_diff : Differentiable ℝ (cdf (gaussianReal 0 1)) := fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt
  have hg_diff : Differentiable ℝ g := differentiable_id.mul (hc_diff.pow 2)
  have hg_deriv : deriv g = fun x : ℝ ↦
      cdf (gaussianReal 0 1) x ^ 2 +
        2 * x * cdf (gaussianReal 0 1) x * gaussianPDFReal 0 1 x := funext fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * cdf (gaussianReal 0 1) t ^ 2)
        (1 * cdf (gaussianReal 0 1) x ^ 2 + x * (↑(2 : ℕ) * cdf (gaussianReal 0 1) x ^ (2 - 1) *
          gaussianPDFReal 0 1 x)) x :=
      (hasDerivAt_id x).mul
        ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).pow 2)
    refine h1.deriv.trans ?_; norm_num; ring
  have hxg : Integrable (fun x : ℝ ↦ x * g x) (gaussianReal 0 1) := by
    refine (TauCeti.integrable_pow_gaussianReal 0 1 2).mono'
      (continuous_id.mul hg_diff.continuous).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [show x * g x = x ^ 2 * cdf (gaussianReal 0 1) x ^ 2 by dsimp only [g]; ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (cdf_std_nonneg x) (cdf_std_le_one x))
  have h1_int : Integrable (fun x : ℝ ↦ cdf (gaussianReal 0 1) x ^ 2) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_cdf_std.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (cdf_std_nonneg x) (cdf_std_le_one x)
  have h2_int : Integrable (fun x : ℝ ↦
      2 * x * cdf (gaussianReal 0 1) x * gaussianPDFReal 0 1 x) (gaussianReal 0 1) := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul 2).mono'
      (((continuous_const.mul continuous_id).mul continuous_cdf_std).mul
        continuous_pdf_std).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (cdf_std_nonneg x), abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    calc 2 * |x| * cdf (gaussianReal 0 1) x * gaussianPDFReal 0 1 x
        ≤ 2 * |x| * 1 * gaussianPDFReal 0 1 x := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (cdf_std_le_one x) (by positivity))
          (gaussianPDFReal_nonneg 0 1 x)
      _ ≤ 2 * |x| * 1 * 1 :=
          mul_le_mul_of_nonneg_left (gaussianPDFReal_std_le_one x) (by positivity)
      _ = 2 * |x| := by ring
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g hg_diff hxg
    (by rw [hg_deriv]; exact h1_int.add h2_int)
  rw [show (fun x : ℝ ↦ geluRaw x ^ 2) = fun x : ℝ ↦ x * g x from funext fun x ↦ by
      dsimp only [g, geluRaw]; ring,
    hibp, hg_deriv, integral_add h1_int h2_int,
    integral_cdf_sq_gaussianReal_eq, integral_two_mul_x_cdf_pdf_gaussianReal_eq]

private lemma memLp_geluRaw : MemLp geluRaw 2 (gaussianReal 0 1) := by
  refine (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm.mono'
    contDiff_three_geluRaw.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, geluRaw_apply, abs_mul,
    abs_of_nonneg (cdf_std_nonneg x)]
  exact mul_le_of_le_one_right (abs_nonneg x) (cdf_std_le_one x)

/-- Exact standard Gaussian variance of `geluRaw`: `Var[geluRaw; N(0, 1)] = geluVar`. -/
theorem variance_geluRaw_eq : Var[geluRaw; gaussianReal 0 1] = geluVar := by
  simp only [variance_eq_sub memLp_geluRaw, Pi.pow_apply, integral_geluRaw_sq_eq,
    integral_geluRaw_eq, geluMean_def, geluVar_def]
  have hsq : (1 / (2 * Real.sqrt Real.pi)) ^ 2 = 1 / (4 * Real.pi) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  rw [hsq]

/-- `geluNormalized` is normalized to mean `0` and second moment `1` under `N(0, 1)`. -/
theorem isNormalizedGaussianActivation_geluNormalized :
    IsNormalizedGaussianActivation geluNormalized := by
  have hint1 : Integrable geluRaw (gaussianReal 0 1) := memLp_geluRaw.integrable (by norm_num)
  have hint2 : Integrable (fun x : ℝ ↦ geluRaw x ^ 2) (gaussianReal 0 1) :=
    memLp_geluRaw.integrable_sq
  rw [isNormalizedGaussianActivation_iff]
  constructor
  · rw [show geluNormalized = fun x : ℝ ↦ (Real.sqrt geluVar)⁻¹ * (geluRaw x - geluMean) from
        funext fun x ↦ by rw [geluNormalized_eq, div_eq_inv_mul],
      integral_const_mul, integral_sub hint1 (integrable_const _), integral_const,
      integral_geluRaw_eq]
    simp [Measure.real]
  · have hfn : (fun x : ℝ ↦ geluNormalized x ^ 2) = fun x : ℝ ↦
        (geluVar)⁻¹ * (geluRaw x ^ 2 - 2 * geluMean * geluRaw x + geluMean ^ 2) := funext fun x ↦ by
      rw [geluNormalized_eq, div_pow, Real.sq_sqrt geluVar_pos.le, div_eq_inv_mul]; ring
    have hint_lin : Integrable (fun x : ℝ ↦ 2 * geluMean * geluRaw x) (gaussianReal 0 1) :=
      hint1.const_mul _
    have hint_sub : Integrable (fun x : ℝ ↦ geluRaw x ^ 2 - 2 * geluMean * geluRaw x)
        (gaussianReal 0 1) := hint2.sub hint_lin
    rw [hfn, integral_const_mul, integral_add hint_sub (integrable_const _),
      integral_sub hint2 hint_lin, integral_const_mul, integral_const, integral_geluRaw_sq_eq,
      integral_geluRaw_eq]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hmean_sq : geluMean ^ 2 = 1 / (4 * Real.pi) := by
      rw [geluMean_def, div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    rw [show 1 / 3 + 1 / (2 * Real.pi * Real.sqrt 3) - 2 * geluMean * geluMean + geluMean ^ 2 =
        geluVar by rw [geluVar_def, ← hmean_sq]; ring, inv_mul_cancel₀ geluVar_pos.ne']

private lemma integral_cdf_gaussianReal_eq_half :
    ∫ x : ℝ, cdf (gaussianReal 0 1) x ∂(gaussianReal 0 1) = 1 / 2 := by
  have hneg : ∫ x : ℝ, cdf (gaussianReal 0 1) x ∂(gaussianReal 0 1) =
      ∫ x : ℝ, cdf (gaussianReal 0 1) (-x) ∂(gaussianReal 0 1) := by
    have hsym : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by simp
    nth_rw 1 [← hsym]; rw [integral_map (by fun_prop) continuous_cdf_std.aestronglyMeasurable]
  have hsub : ∫ x : ℝ, cdf (gaussianReal 0 1) (-x) ∂(gaussianReal 0 1) =
      1 - ∫ x : ℝ, cdf (gaussianReal 0 1) x ∂(gaussianReal 0 1) := by
    simp_rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    rw [integral_sub (integrable_const 1) (integrable_cdf_std 1), integral_const]
    simp [Measure.real]
  linarith

private lemma integral_mul_gaussianPDFReal_eq_zero :
    ∫ x : ℝ, x * gaussianPDFReal 0 1 x ∂(gaussianReal 0 1) = 0 := by
  have hodd : Function.Odd (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) := fun x ↦ by
    dsimp only; rw [TauCeti.Probability.gaussianPDFReal_zero_neg]; ring
  simpa [integral_id_gaussianReal] using
    IsGaussian.integral_comp_sub_eq_zero_of_odd (gaussianReal 0 1) hodd

/-- First Gaussian Hermite coefficient of `geluNormalized`: `b = 1 / (2 √geluVar)`. -/
theorem bSigma_geluNormalized : bSigma geluNormalized = 1 / (2 * Real.sqrt geluVar) := by
  rw [bSigma_eq_integral_deriv hasBoundedThirdDerivActivation_geluNormalized]
  simp_rw [deriv_geluNormalized_eq, deriv_geluRaw]
  rw [integral_div]
  have h2 : Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) (gaussianReal 0 1) := by
    refine (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
      (continuous_id.mul continuous_pdf_std).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    exact mul_le_of_le_one_right (abs_nonneg x) (gaussianPDFReal_std_le_one x)
  rw [integral_add (integrable_cdf_std 1) h2, integral_cdf_gaussianReal_eq_half,
    integral_mul_gaussianPDFReal_eq_zero, add_zero]
  ring

private lemma integral_sq_mul_gaussianPDFReal_eq :
    ∫ x : ℝ, x ^ 2 * gaussianPDFReal 0 1 x ∂(gaussianReal 0 1) = 1 / (4 * Real.sqrt Real.pi) := by
  have hhalf_ne : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hrew : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (x ^ 2 * gaussianPDFReal 0 1 x)) =
      fun x : ℝ ↦ (2 * Real.sqrt Real.pi)⁻¹ * (gaussianPDFReal 0 (1 / 2) x * x ^ 2) :=
    funext fun x ↦ by
      rw [smul_eq_mul, mul_left_comm, gaussianPDFReal_zero_one_mul_self]; ring
  rw [hrew, integral_const_mul]
  have hgauss_half : ∫ x : ℝ, gaussianPDFReal 0 (1 / 2) x * x ^ 2 =
      ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (1 / 2)) := by
    rw [integral_gaussianReal_eq_integral_smul hhalf_ne]; rfl
  rw [hgauss_half, TauCeti.Probability.integral_sq_gaussianReal 0 (1 / 2)]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, zero_pow two_ne_zero, add_zero]
  ring

/-- Second Gaussian Hermite coefficient of `geluNormalized`: `c = 3 / (4 √π √geluVar)`. -/
theorem cSigma_geluNormalized :
    cSigma geluNormalized = 3 / (4 * Real.sqrt Real.pi * Real.sqrt geluVar) := by
  rw [cSigma_eq_integral_deriv2 hasBoundedThirdDerivActivation_geluNormalized]
  simp_rw [deriv2_geluNormalized_eq, deriv_deriv_geluRaw]
  rw [integral_div]
  have hx2_int : Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) (gaussianReal 0 1) := by
    refine (TauCeti.integrable_pow_gaussianReal 0 1 2).mono'
      ((continuous_pow 2).mul continuous_pdf_std).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x),
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    exact mul_le_of_le_one_right (sq_nonneg x) (gaussianPDFReal_std_le_one x)
  rw [show (fun x : ℝ ↦ (2 - x ^ 2) * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ 2 * gaussianPDFReal 0 1 x - x ^ 2 * gaussianPDFReal 0 1 x from
      funext fun x ↦ by ring,
    integral_sub ((integrable_pdf_std 1).const_mul 2) hx2_int, integral_const_mul,
    integral_gaussianPDFReal_gaussianReal_eq, integral_sq_mul_gaussianPDFReal_eq]
  ring

/-- Strict Hermite dominance for normalized GELU: `c_σ² / 2 < b_σ²`. -/
theorem geluNormalized_half_cSigma_sq_lt_bSigma_sq :
    cSigma geluNormalized ^ 2 / 2 < bSigma geluNormalized ^ 2 := by
  rw [cSigma_geluNormalized, bSigma_geluNormalized]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hgv : 0 < geluVar := geluVar_pos
  have hlhs : (3 / (4 * Real.sqrt Real.pi * Real.sqrt geluVar)) ^ 2 / 2 =
      9 / (32 * Real.pi * geluVar) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hgv.le]; ring
  have hrhs : (1 / (2 * Real.sqrt geluVar)) ^ 2 = (8 * Real.pi) / (32 * Real.pi * geluVar) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hgv.le]; field_simp [Real.pi_pos.ne', hgv.ne']; ring
  rw [hlhs, hrhs]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Quadratic-vs-linear activation ratio bound for normalized GELU. -/
theorem geluNormalized_half_cSigma_sq_mul_le (ψ : ℝ) (hψ : 0 < ψ) :
    (cSigma geluNormalized ^ 2 / 2) * ψ ≤
      bSigma geluNormalized ^ 2 * Real.sqrt ψ * (1 + Real.sqrt ψ) := by
  have hsq : ψ ≤ Real.sqrt ψ * (1 + Real.sqrt ψ) := by
    have h1 : Real.sqrt ψ * (1 + Real.sqrt ψ) = Real.sqrt ψ + ψ := by
      rw [mul_add, mul_one, Real.mul_self_sqrt hψ.le]
    linarith [Real.sqrt_nonneg ψ]
  calc (cSigma geluNormalized ^ 2 / 2) * ψ
      ≤ bSigma geluNormalized ^ 2 * ψ :=
        mul_le_mul_of_nonneg_right geluNormalized_half_cSigma_sq_lt_bSigma_sq.le hψ.le
    _ ≤ bSigma geluNormalized ^ 2 * (Real.sqrt ψ * (1 + Real.sqrt ψ)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = bSigma geluNormalized ^ 2 * Real.sqrt ψ * (1 + Real.sqrt ψ) := by ring

end GELU

end ProbabilityTheory
