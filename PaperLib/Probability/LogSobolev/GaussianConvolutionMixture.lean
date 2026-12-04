/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LogSobolev.GaussianConvolutionLatent

import PaperLib.Probability.LogSobolev.HubbardStratonovich
import PaperLib.Probability.LogSobolev.OttoReznikoffCore
import PaperLib.Probability.LogSobolev.UnivariateTilt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bauerschmidt–Bodineau Gaussian-Convolution Mixture Log-Sobolev Inequalities

This module formalizes the Bauerschmidt–Bodineau Gaussian-convolution / mixture-of-products
decomposition for logarithmic Sobolev inequalities on finite-dimensional Euclidean spaces under
standard Lean axioms (via `GaussianConvolutionLatent` and `GaussianConvolutionDisintegration`):

1. **Bauerschmidt–Bodineau mixture-of-products `C¹` LSI**: combining the law of total entropy,
   conditional product `C¹` LSI tensorization (`C_u`), Bakry–Émery LSI (`2 * τSq / η`) on the
   latent Gaussian convolution potential, and Ledoux's covariance–entropy bound yields the `C¹` LSI
   constant `C_u + C_u ^ 2 / (2 * η * τSq)` for both `tilted` and `withDensity` presentations.
2. **Concrete coupled non-log-concave mixture and necessity theorems**: a 2-dimensional coupled
   (`A 0 1 ≠ 0`) non-log-concave bimodal Gaussian mixture satisfying `IsProbabilityMeasure`,
   the `C¹` LSI (`16 * exp (196 / π)`), and `LogSobolevInequality (8 * exp (196 / π))`, together
   with necessity theorems showing failure of LSI under heavy tails and failure of integrability
   when the spectral/curvature threshold is violated.

## Main declarations

* `PaperLib.ProbabilityTheory.entropy_sq_le_of_quadForm_add_tailTilt_contDiff1`,
  `PaperLib.ProbabilityTheory.entropy_sq_le_of_withDensity_quadForm_add_tailTilt_contDiff1`,
  `PaperLib.ProbabilityTheory.entropy_sq_le_of_withDensity_prod_quadForm_add_tailTilt_contDiff1`,
  `PaperLib.ProbabilityTheory.logSobolevInequality_of_quadForm_add_tailTilt`: Bauerschmidt–Bodineau
  mixture-of-products logarithmic Sobolev inequalities.
* `PaperLib.ProbabilityTheory.coupledBimodalMixtureLogDensity`,
  `PaperLib.ProbabilityTheory.coupledBimodalMixtureLogDensity_def`,
  `PaperLib.ProbabilityTheory.coupledBimodalMixtureLogDensity_apply`,
  `PaperLib.ProbabilityTheory.coupledBimodalMixtureMatrix`,
  `PaperLib.ProbabilityTheory.coupledBimodalMixtureMatrix_apply`,
  `PaperLib.ProbabilityTheory.coupledBimodalMixtureMatrix_entry_ne_zero`,
  `PaperLib.ProbabilityTheory.coupledBimodalMixtureLogDensity_eq_quadForm`,
  `PaperLib.ProbabilityTheory.not_convexOn_neg_coupledBimodalMixtureLogDensity`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_coupledBimodalMixture`,
  `PaperLib.ProbabilityTheory.entropy_sq_le_coupledBimodalMixture_contDiff1`,
  `PaperLib.ProbabilityTheory.logSobolevInequality_coupledBimodalMixture`,
  `PaperLib.ProbabilityTheory.not_logSobolevInequality_cauchyQuadraticTilt`,
  `PaperLib.ProbabilityTheory.not_integrable_exp_quadForm_add_tailTilt_of_spectral_violation`,
  `PaperLib.ProbabilityTheory.coupledBimodalMixture_nonLogConcave_lsi_and_necessity`: positive and
  necessity results.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace PaperLib.ProbabilityTheory

section MixtureLSI

private abbrev gcmQEucl {d : ℕ} (u : Fin d → ℝ → ℝ) (a_eff : ℝ) (b : Fin d → ℝ)
    (τSq : ℝ) (φ : Fin d → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussianConvolutionCondProduct u a_eff b τSq φ

private abbrev gcmCu (c₀ r₀ C : ℝ) : ℝ :=
  gaussianConvolutionTailConst c₀ r₀ C

private abbrev gcmJoint {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ → ℝ)
    (γ : ℝ) (b : Fin d → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).tilted
    (fun θ : EuclideanSpace ℝ (Fin d) ↦
      -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
        ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))

private lemma posSemidef_of_smul_one_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (hA : α₀ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A) :
    A.PosSemidef := by
  have hdiff : (A - α₀ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.le_iff.mp hA
  have hsmul : (α₀ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hα₀
  simpa using hdiff.add hsmul

private lemma sq_le_of_abs_le {a M : ℝ} (h : |a| ≤ M) : a ^ 2 ≤ M ^ 2 := by
  rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) h 2

private lemma tilted_eq_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (f : α → ℝ) :
    μ.tilted f =
      μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x) / ∫ y, Real.exp (f y) ∂μ)) :=
  Measure.ext fun s hs ↦ by rw [tilted_apply, withDensity_apply _ hs]

private lemma integrable_of_bounded_continuous {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν] {g : E → ℝ} (hg : Continuous g)
    (M : ℝ) (hbd : ∀ x, |g x| ≤ M) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable M
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbd x)

private lemma exists_bounds_of_compactSupport_contDiff1 {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    ∃ (M_f M_df : ℝ), 0 ≤ M_f ∧ 0 ≤ M_df ∧
      (∀ θ, |f θ| ≤ M_f) ∧ (∀ θ, ‖fderiv ℝ f θ‖ ≤ M_df) := by
  obtain ⟨M_f, hM_f⟩ := hf_cs.exists_bound_of_continuous hf.continuous
  obtain ⟨M_df, hM_df⟩ := (hf_cs.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv one_ne_zero)
  exact ⟨max M_f 0, max M_df 0, le_max_right _ _, le_max_right _ _,
    fun θ ↦ (hM_f θ).trans (le_max_left _ _), fun θ ↦ (hM_df θ).trans (le_max_left _ _)⟩

private lemma isProbabilityMeasure_gcmQEucl {d : ℕ} {u : Fin d → ℝ → ℝ}
    (hu : ∀ j, ContDiff ℝ 2 (u j)) {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀)
    (hC : 0 ≤ C) (ha : 0 ≤ a_eff) (b : Fin d → ℝ) (hτ : 0 < τSq)
    (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x) (φ : Fin d → ℝ) :
    IsProbabilityMeasure (gcmQEucl u a_eff b τSq φ) :=
  isProbabilityMeasure_gaussianConvolutionCondProduct hu hc₀ hr₀ hC ha b hτ hbound htail φ

private lemma product_tilt_entropy_le {d : ℕ} {u : Fin d → ℝ → ℝ} (hu : ∀ j, ContDiff ℝ 2 (u j))
    {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a_eff)
    (b : Fin d → ℝ) (hτ : 0 < τSq) (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x) (φ : Fin d → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    (gcmQEucl u a_eff b τSq φ).entropy (fun θ ↦ f θ ^ 2) ≤
      gcmCu c₀ r₀ C * ∫ θ, ‖fderiv ℝ f θ‖ ^ 2 ∂(gcmQEucl u a_eff b τSq φ) :=
  entropy_sq_gaussianConvolutionCondProduct_le hu hc₀ hr₀ hC ha b hτ hbound htail φ hf hf_cs


end MixtureLSI

/-! ### Part 3: Positive coupled mixture and necessity theorems -/

section ConcreteExamples

/-- Coupled 2-dimensional non-log-concave bimodal Gaussian mixture log-density
`θ ↦ -(1 / (48 * exp (196 / π))) * (θ₀² + θ₀ θ₁ + θ₁²) + ∑ j, (-θⱼ² / 2 + log (cosh (2 θⱼ)))`. -/
def coupledBimodalMixtureLogDensity (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / (48 * Real.exp (196 / Real.pi))) *
      ((θ.ofLp 0) ^ 2 + θ.ofLp 0 * θ.ofLp 1 + (θ.ofLp 1) ^ 2) +
    ∑ j : Fin 2, (-(1 / 2) * (θ.ofLp j) ^ 2 + Real.log (Real.cosh (2 * θ.ofLp j)))

/-- Unapplied definitional equation for
`PaperLib.ProbabilityTheory.coupledBimodalMixtureLogDensity`. -/
theorem coupledBimodalMixtureLogDensity_def :
    coupledBimodalMixtureLogDensity = fun θ : EuclideanSpace ℝ (Fin 2) ↦
      -(1 / (48 * Real.exp (196 / Real.pi))) *
          ((θ.ofLp 0) ^ 2 + θ.ofLp 0 * θ.ofLp 1 + (θ.ofLp 1) ^ 2) +
        ∑ j : Fin 2, (-(1 / 2) * (θ.ofLp j) ^ 2 + Real.log (Real.cosh (2 * θ.ofLp j))) := by
  ext θ; rw [coupledBimodalMixtureLogDensity]

/-- Applied definitional equation for
`PaperLib.ProbabilityTheory.coupledBimodalMixtureLogDensity`. -/
@[simp, grind =]
theorem coupledBimodalMixtureLogDensity_apply (θ : EuclideanSpace ℝ (Fin 2)) :
    coupledBimodalMixtureLogDensity θ =
      -(1 / (48 * Real.exp (196 / Real.pi))) *
          ((θ.ofLp 0) ^ 2 + θ.ofLp 0 * θ.ofLp 1 + (θ.ofLp 1) ^ 2) +
        ∑ j : Fin 2, (-(1 / 2) * (θ.ofLp j) ^ 2 + Real.log (Real.cosh (2 * θ.ofLp j))) := by
  rw [coupledBimodalMixtureLogDensity]

/-- Coupling precision matrix `A := (16 * exp (196 / π))⁻¹ • [[2/3, 1/3], [1/3, 2/3]]` associated
with `coupledBimodalMixtureLogDensity`. -/
def coupledBimodalMixtureMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (16 * Real.exp (196 / Real.pi))⁻¹ • Matrix.of ![![2 / 3, 1 / 3], ![1 / 3, 2 / 3]]

/-- Applied definitional equation for `PaperLib.ProbabilityTheory.coupledBimodalMixtureMatrix`. -/
@[simp, grind =]
theorem coupledBimodalMixtureMatrix_apply :
    coupledBimodalMixtureMatrix =
      (16 * Real.exp (196 / Real.pi))⁻¹ • Matrix.of ![![2 / 3, 1 / 3], ![1 / 3, 2 / 3]] := by
  rw [coupledBimodalMixtureMatrix]

/-- Strictly nonzero off-diagonal coupling of `coupledBimodalMixtureMatrix`. -/
theorem coupledBimodalMixtureMatrix_entry_ne_zero :
    coupledBimodalMixtureMatrix.IsHermitian ∧ coupledBimodalMixtureMatrix 0 1 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [coupledBimodalMixtureMatrix_apply]
  · simp only [coupledBimodalMixtureMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ne_of_gt (by positivity)

private lemma exp_two_gt : (25 / 4 : ℝ) < Real.exp 2 := by
  have he1 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith

private lemma contDiff_bimodalPot :
    ContDiff ℝ 2 (fun x : ℝ ↦ -(1 / 2) * x ^ 2 + Real.log (Real.cosh (2 * x))) :=
  (contDiff_const.mul (contDiff_id.pow 2)).add
    ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).log fun x ↦
      (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh (2 * x))).ne')

private lemma iteratedDeriv_two_bimodalPot (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ -(1 / 2) * t ^ 2 + Real.log (Real.cosh (2 * t))) x =
      -1 + 4 / Real.cosh (2 * x) ^ 2 := by
  rw [show iteratedDeriv 2 (fun t : ℝ ↦ -(1 / 2) * t ^ 2 + Real.log (Real.cosh (2 * t))) x =
      deriv (deriv (fun t : ℝ ↦ -(1 / 2) * t ^ 2 + Real.log (Real.cosh (2 * t)))) x by
    rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have hcosh_d (t : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.cosh (2 * u)) (2 * Real.sinh (2 * t)) t :=
    ((Real.hasDerivAt_cosh (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv
      (by simp [mul_comm])
  have hlog_d (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ -(1 / 2) * u ^ 2 + Real.log (Real.cosh (2 * u)))
        (-t + 2 * (Real.sinh (2 * t) / Real.cosh (2 * t))) t := by
    have hsq : HasDerivAt (fun u : ℝ ↦ -(1 / 2) * u ^ 2) (-t) t :=
      ((hasDerivAt_id t).fun_pow 2 |>.const_mul (-(1 / 2))).congr_deriv (by simp)
    exact (hsq.fun_add ((hcosh_d t).log (lt_of_lt_of_le zero_lt_one
      (Real.one_le_cosh _)).ne')).congr_deriv (by ring)
  rw [show deriv (fun u : ℝ ↦ -(1 / 2) * u ^ 2 + Real.log (Real.cosh (2 * u))) =
      fun t ↦ -t + 2 * (Real.sinh (2 * t) / Real.cosh (2 * t)) from funext fun t ↦ (hlog_d t).deriv]
  have hcosh_ne : Real.cosh (2 * x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)).ne'
  have hsinh_d : HasDerivAt (fun u : ℝ ↦ Real.sinh (2 * u)) (2 * Real.cosh (2 * x)) x :=
    ((Real.hasDerivAt_sinh (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv
      (by simp [mul_comm])
  have htot :=
    (hasDerivAt_id x).fun_neg.fun_add ((hsinh_d.fun_div (hcosh_d x) hcosh_ne).const_mul 2)
  rw [show (fun t : ℝ ↦ -t + 2 * (Real.sinh (2 * t) / Real.cosh (2 * t))) =
      fun i ↦ -id i + 2 * (Real.sinh (2 * i) / Real.cosh (2 * i)) from rfl, htot.deriv]
  have hid : Real.cosh (2 * x) ^ 2 - Real.sinh (2 * x) ^ 2 = 1 := by
    simpa [sq] using Real.cosh_sq_sub_sinh_sq (2 * x)
  field_simp [hcosh_ne]; linear_combination 4 * hid

private lemma bimodalPot_deriv2_bounds :
    (∀ x : ℝ, |iteratedDeriv 2 (fun t : ℝ ↦ -(1 / 2) * t ^ 2 + Real.log (Real.cosh (2 * t))) x| ≤
        3) ∧
      (∀ x : ℝ, (1 : ℝ) ≤ |x| →
        (1 / 2 : ℝ) ≤
          -iteratedDeriv 2 (fun t : ℝ ↦ -(1 / 2) * t ^ 2 + Real.log (Real.cosh (2 * t))) x) := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [iteratedDeriv_two_bimodalPot x, abs_le]
    have hle4 : 4 / Real.cosh (2 * x) ^ 2 ≤ 4 :=
      div_le_self (by norm_num) (one_le_pow₀ (Real.one_le_cosh (2 * x)))
    exact ⟨by linarith [show (0 : ℝ) ≤ 4 / Real.cosh (2 * x) ^ 2 by positivity], by linarith⟩
  · rw [iteratedDeriv_two_bimodalPot x]
    have hcosh_x : (3 : ℝ) < Real.cosh (2 * x) :=
      (by rw [Real.cosh_eq]; linarith [exp_two_gt, Real.exp_pos (-2 : ℝ)] :
        (3 : ℝ) < Real.cosh 2).trans_le (Real.cosh_le_cosh.mpr (by
          rw [abs_of_pos zero_lt_two, abs_mul, abs_of_pos zero_lt_two]; linarith))
    have hsq : (8 : ℝ) < Real.cosh (2 * x) ^ 2 := by nlinarith
    linarith [(div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith : (4 : ℝ) * 2 <
      1 * Real.cosh (2 * x) ^ 2)]

/-- **Non-log-concavity of the coupled bimodal Gaussian mixture**:
`-coupledBimodalMixtureLogDensity` is not convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_convexOn_neg_coupledBimodalMixtureLogDensity :
    ¬ ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      -coupledBimodalMixtureLogDensity θ) := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hhalf : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = 0 := by
    ext i; fin_cases i <;> simp [x, y]
  rw [hhalf] at hmid
  have h0 : coupledBimodalMixtureLogDensity 0 = 0 := by simp [coupledBimodalMixtureLogDensity_apply]
  have hxy : coupledBimodalMixtureLogDensity x = coupledBimodalMixtureLogDensity y := by
    simp only [coupledBimodalMixtureLogDensity_apply, x, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two]
    have hcosh4 : Real.cosh (2 * (-2)) = Real.cosh (2 * 2) := by
      rw [show (2 : ℝ) * (-2) = -(2 * 2) by ring, Real.cosh_neg]
    rw [hcosh4]; ring
  have hy_pos : 0 < coupledBimodalMixtureLogDensity y := by
    simp only [coupledBimodalMixtureLogDensity_apply, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two]
    have hcosh4_gt : Real.exp 4 / 2 < Real.cosh 4 := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-4 : ℝ)]
    have hlog_cosh4 : 4 - Real.log 2 < Real.log (Real.cosh 4) := by
      calc 4 - Real.log 2 = Real.log (Real.exp 4 / 2) := by
            rw [Real.log_div (Real.exp_pos 4).ne' two_ne_zero, Real.log_exp]
        _ < Real.log (Real.cosh 4) := Real.log_lt_log (by positivity) hcosh4_gt
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hexp_ge : 1 ≤ Real.exp (196 / Real.pi) := Real.one_le_exp (by positivity)
    have hquad_le :
        (1 : ℝ) / (48 * Real.exp (196 / Real.pi)) * (2 ^ 2 + 2 * 0 + 0 ^ 2) ≤ 1 / 12 := by
      calc (1 : ℝ) / (48 * Real.exp (196 / Real.pi)) * (2 ^ 2 + 2 * 0 + 0 ^ 2)
          = 1 / (12 * Real.exp (196 / Real.pi)) := by ring
        _ ≤ 1 / (12 * 1) := by gcongr
        _ = 1 / 12 := by ring
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.cosh_zero, Real.log_one]
    linarith
  simp only [smul_eq_mul] at hmid; linarith

private lemma coupledBimodalMatrix_loewner :
    let τSq : ℝ := 8 * Real.exp (196 / Real.pi)
    (6 * τSq)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ coupledBimodalMixtureMatrix ∧
      coupledBimodalMixtureMatrix ≤ (τSq + τSq)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let τSq : ℝ := 8 * Real.exp (196 / Real.pi)
  have hτ_pos : 0 < τSq := by positivity
  have hHerm := coupledBimodalMixtureMatrix_entry_ne_zero.1
  have hdiff1 :
      (coupledBimodalMixtureMatrix - (6 * τSq)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm.sub (Matrix.isHermitian_one.smul (star_trivial _)), fun v ↦ ?_⟩
    rw [star_trivial]
    have hqf :
        v ⬝ᵥ (coupledBimodalMixtureMatrix - (6 * τSq)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v =
          (6 * τSq)⁻¹ * (v 0 + v 1) ^ 2 := by
      simp [coupledBimodalMixtureMatrix_apply, τSq, Fin.sum_univ_two, dotProduct, Matrix.mulVec]
      ring
    rw [hqf]; exact mul_nonneg (by positivity) (sq_nonneg _)
  have hdiff2 :
      ((τSq + τSq)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        coupledBimodalMixtureMatrix).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one.smul (star_trivial _)).sub hHerm, fun v ↦ ?_⟩
    rw [star_trivial]
    have hqf :
        v ⬝ᵥ ((τSq + τSq)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - coupledBimodalMixtureMatrix) *ᵥ v =
          (6 * τSq)⁻¹ * (v 0 - v 1) ^ 2 := by
      simp [coupledBimodalMixtureMatrix_apply, τSq, Fin.sum_univ_two, dotProduct, Matrix.mulVec]
      ring
    rw [hqf]; exact mul_nonneg (by positivity) (sq_nonneg _)
  exact ⟨Matrix.le_iff.mpr hdiff1, Matrix.le_iff.mpr hdiff2⟩

/-- Quadratic-plus-tail-tilt decomposition of `coupledBimodalMixtureLogDensity` using
`coupledBimodalMixtureMatrix` (`A 0 1 ≠ 0`). -/
theorem coupledBimodalMixtureLogDensity_eq_quadForm
    (θ : EuclideanSpace ℝ (Fin 2)) :
    coupledBimodalMixtureLogDensity θ =
      -(1 / 2) * (θ.ofLp ⬝ᵥ coupledBimodalMixtureMatrix *ᵥ θ.ofLp) +
        ∑ j : Fin 2, (-(1 / 2) * (θ.ofLp j) ^ 2 + Real.log (Real.cosh (2 * θ.ofLp j))) := by
  have hqf :
      θ.ofLp ⬝ᵥ coupledBimodalMixtureMatrix *ᵥ θ.ofLp =
        (24 * Real.exp (196 / Real.pi))⁻¹ *
          ((θ.ofLp 0) ^ 2 + θ.ofLp 0 * θ.ofLp 1 + (θ.ofLp 1) ^ 2) := by
    simp [coupledBimodalMixtureMatrix_apply, Fin.sum_univ_two, dotProduct, Matrix.mulVec]; ring
  rw [coupledBimodalMixtureLogDensity_apply, hqf]; ring

private lemma coupledBimodalMixtureLogDensity_eq_quadForm_add_tailTilt
    (θ : EuclideanSpace ℝ (Fin 2)) :
    coupledBimodalMixtureLogDensity θ =
      -(1 / 2) * (θ.ofLp ⬝ᵥ coupledBimodalMixtureMatrix *ᵥ θ.ofLp) +
        ∑ j : Fin 2,
          ((-(1 / 2) * (θ.ofLp j) ^ 2 + Real.log (Real.cosh (2 * θ.ofLp j))) +
            (0 / 2) * (θ.ofLp j) ^ 2 + 0 * θ.ofLp j) := by
  rw [coupledBimodalMixtureLogDensity_eq_quadForm θ]
  simp only [zero_div, zero_mul, add_zero]

private lemma coupledBimodal_spec_gap :
    (2 / (1 / 2 : ℝ)) * Real.exp (8 * (1 : ℝ) ^ 2 * (1 / 2 + 3) ^ 2 / (Real.pi * (1 / 2))) ≤
      (1 - 1 / 2) * (8 * Real.exp (196 / Real.pi)) := by
  rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num,
    show 8 * (1 : ℝ) ^ 2 * ((1 : ℝ) / 2 + 3) ^ 2 / (Real.pi * (1 / 2)) = 196 / Real.pi by ring]
  linarith [Real.exp_pos (196 / Real.pi)]

/-- Probability normalization for the coupled bimodal Gaussian mixture measure
`volume.tilted coupledBimodalMixtureLogDensity`. -/
theorem isProbabilityMeasure_coupledBimodalMixture :
    IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).tilted coupledBimodalMixtureLogDensity) := by
  let τSq : ℝ := 8 * Real.exp (196 / Real.pi)
  have hτ_pos : 0 < τSq := by positivity
  have hloew := coupledBimodalMatrix_loewner
  have hb := bimodalPot_deriv2_bounds
  have hp := isProbabilityMeasure_tilted_quadForm_add_tailTilt
    (posSemidef_of_smul_one_le (by positivity) hloew.1) (fun _ ↦ contDiff_bimodalPot)
    (c₀ := 1 / 2) (r₀ := 1) (C := 3) (by norm_num) zero_le_one (by norm_num)
    (fun _ ↦ hb.1) (fun _ ↦ hb.2) (γ := 0) (by norm_num) (fun _ ↦ 0)
  simpa only [← funext coupledBimodalMixtureLogDensity_eq_quadForm_add_tailTilt] using hp


private def euclFin1Equiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun θ := θ.ofLp 0
  invFun x := WithLp.toLp 2 (fun _ ↦ x)
  left_inv θ := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' θ := by
    dsimp
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl

private lemma euclFin1Equiv_apply (θ : EuclideanSpace ℝ (Fin 1)) : euclFin1Equiv θ = θ.ofLp 0 := rfl

/-- **Tail-curvature necessity**: when the univariate potential `u _ x = -log (1 + x ^ 2)`
is heavy-tailed (so the second-derivative tail bound fails) and the quadratic shift `γ = α₀`
cancels the positive-definite matrix `A = α₀ • 1`, the resulting Gibbs measure on
`EuclideanSpace ℝ (Fin 1)` is a probability measure yet fails `LogSobolevInequality C_LSI` for
every `C_LSI : ℝ`. -/
theorem not_logSobolevInequality_cauchyQuadraticTilt {α₀ : ℝ} (_hα₀ : 0 < α₀) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := α₀ • 1
    let u : Fin 1 → ℝ → ℝ := fun _ x ↦ -Real.log (1 + x ^ 2)
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).tilted
        (fun θ : EuclideanSpace ℝ (Fin 1) ↦
          -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
            ∑ j : Fin 1, (u j (θ.ofLp j) + (α₀ / 2) * (θ.ofLp j) ^ 2 + 0 * θ.ofLp j))
    IsProbabilityMeasure P ∧ ∀ C_LSI : ℝ, ¬ P.LogSobolevInequality C_LSI := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := α₀ • 1
  let u : Fin 1 → ℝ → ℝ := fun _ x ↦ -Real.log (1 + x ^ 2)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).tilted
      (fun θ : EuclideanSpace ℝ (Fin 1) ↦
        -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
          ∑ j : Fin 1, (u j (θ.ofLp j) + (α₀ / 2) * (θ.ofLp j) ^ 2 + 0 * θ.ofLp j))
  have hP_eq : P = (volume : Measure (EuclideanSpace ℝ (Fin 1))).tilted
      (fun θ ↦ -Real.log (1 + (θ.ofLp 0) ^ 2)) := by
    dsimp only [P]; congr 1; ext θ
    simp [A, u, dotProduct, Matrix.mulVec]; ring
  have h_mp : MeasurePreserving euclFin1Equiv
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      ((PiLp.volume_preserving_toLp (Fin 1)).symm (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)))
  have hint_1d : Integrable (fun x : ℝ ↦ Real.exp (-Real.log (1 + x ^ 2))) volume :=
    integrable_inv_one_add_sq.congr (.of_forall fun x ↦ by
      dsimp only; rw [Real.exp_neg, Real.exp_log (by positivity)])
  have hint_eucl :
      Integrable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-Real.log (1 + (θ.ofLp 0) ^ 2)))
        volume := by
    simpa only [Function.comp_def, euclFin1Equiv_apply] using
      h_mp.integrable_comp_of_integrable hint_1d
  have hmap_tilted :
      P.map euclFin1Equiv = (volume : Measure ℝ).tilted (fun x : ℝ ↦ -Real.log (1 + x ^ 2)) := by
    rw [hP_eq]
    have hZ_eq :
        ∫ θ : EuclideanSpace ℝ (Fin 1), Real.exp (-Real.log (1 + (θ.ofLp 0) ^ 2)) ∂volume =
          ∫ x : ℝ, Real.exp (-Real.log (1 + x ^ 2)) ∂volume := by
      have hc := h_mp.integral_comp' (f := euclFin1Equiv.toMeasurableEquiv)
        (fun x : ℝ ↦ Real.exp (-Real.log (1 + x ^ 2)))
      simpa only [show ∀ x : EuclideanSpace ℝ (Fin 1),
          euclFin1Equiv.toMeasurableEquiv x = x.ofLp 0 from fun _ ↦ rfl] using hc
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply euclFin1Equiv.continuous.measurable hs, tilted_apply, tilted_apply, hZ_eq]
    have hpre : (euclFin1Equiv ⁻¹' s).indicator
        (fun θ : EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (Real.exp (-Real.log (1 + (θ.ofLp 0) ^ 2)) /
            ∫ x : ℝ, Real.exp (-Real.log (1 + x ^ 2)) ∂volume)) =
        fun θ ↦ s.indicator (fun x : ℝ ↦
          ENNReal.ofReal (Real.exp (-Real.log (1 + x ^ 2)) /
            ∫ y : ℝ, Real.exp (-Real.log (1 + y ^ 2)) ∂volume)) (euclFin1Equiv θ) := by
      ext θ
      by_cases hθ : euclFin1Equiv θ ∈ s
      · rw [Set.indicator_of_mem (show θ ∈ euclFin1Equiv ⁻¹' s from hθ),
          Set.indicator_of_mem hθ, euclFin1Equiv_apply]
      · rw [Set.indicator_of_notMem (show θ ∉ euclFin1Equiv ⁻¹' s from hθ),
          Set.indicator_of_notMem hθ]
    rw [← lintegral_indicator (euclFin1Equiv.continuous.measurable hs), hpre,
      ← lintegral_indicator hs, ← h_mp.map_eq, lintegral_map _ euclFin1Equiv.continuous.measurable]
    exact (by rw [h_mp.map_eq]; fun_prop : Measurable fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (-Real.log (1 + x ^ 2)) /
        ∫ y : ℝ, Real.exp (-Real.log (1 + y ^ 2)) ∂(Measure.map euclFin1Equiv volume))).indicator
      hs
  have hP_prob : IsProbabilityMeasure P := by
    rw [hP_eq]; exact isProbabilityMeasure_tilted hint_eucl
  refine ⟨hP_prob, fun C_LSI hLSI ↦ ?_⟩
  have hLSI_1d : ((volume : Measure ℝ).tilted (fun x : ℝ ↦ -Real.log (1 +
    x ^ 2))).LogSobolevInequality
      C_LSI := by
    rw [← hmap_tilted]; exact hLSI.map_linearIsometryEquiv euclFin1Equiv
  exact MeasureTheory.Measure.not_logSobolevInequality_cauchyTilt C_LSI hLSI_1d

/-- **Spectral / curvature threshold necessity**: when `A = α₀ • 1` (`α₀ > 0`),
`u _ x = -(c₀ / 2) * x ^ 2` (`c₀ > 0`), and the quadratic shift `γ = α₀ + c₀` violates the
integrability threshold `γ < c₀`, the Gibbs weight is identically `1` and fails integrability on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem not_integrable_exp_quadForm_add_tailTilt_of_spectral_violation
    {α₀ c₀ : ℝ} (_hα₀ : 0 < α₀) (_hc₀ : 0 < c₀) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := α₀ • 1
    let u : Fin 1 → ℝ → ℝ := fun _ x ↦ -(c₀ / 2) * x ^ 2
    ¬ Integrable (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
        ∑ j : Fin 1, (u j (θ.ofLp j) + ((α₀ + c₀) / 2) * (θ.ofLp j) ^ 2 + 0 * θ.ofLp j)))
      volume := by
  dsimp only
  intro h_int
  have heq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ (α₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ θ.ofLp) +
        ∑ j : Fin 1, ((-(c₀ / 2) * (θ.ofLp j) ^ 2) + ((α₀ + c₀) / 2) * (θ.ofLp j) ^ 2 +
          0 * θ.ofLp j))) = fun _ ↦ (1 : ℝ) := by
    ext θ
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Fin.sum_univ_one, dotProduct,
      Fin.isValue, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul]
    rw [show -(1 / 2) * (θ.ofLp 0 * (α₀ * θ.ofLp 0)) +
        (-(c₀ / 2) * θ.ofLp 0 ^ 2 + (α₀ + c₀) / 2 * θ.ofLp 0 ^ 2) = 0 by ring, Real.exp_zero]
  rw [heq] at h_int
  have hfin : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    (integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero).mp h_int
  exact hfin.measure_univ_lt_top.ne (by simp)


end ConcreteExamples

end PaperLib.ProbabilityTheory
