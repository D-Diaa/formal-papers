/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.GaussianSmoothing.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Moments.CovarianceBilinDual
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Nesterov--Spokoiny Gaussian Finite-Difference Gradient Estimator

The forward two-point Gaussian finite-difference gradient estimator
`((f (x + μ • u) - f x) / μ) • u` (Nesterov and Spokoiny, 2017) on a finite-dimensional real
inner product space `E` equipped with the standard Gaussian probability measure
`ProbabilityTheory.stdGaussian E`.

## Main declarations

* `PaperLib.Optimization.gaussianZOEstimator`: the forward Gaussian finite-difference estimator
  `((f (x + μ • u) - f x) / μ) • u`, with zero-scale, constant, add-constant, negation, and
  polynomial-growth norm bounds (`PaperLib.Optimization.norm_gaussianZOEstimator_le`).
* `PaperLib.Optimization.integrable_norm_pow_stdGaussian`,
  `PaperLib.Optimization.integral_inner_smul_stdGaussian_eq_zero`,
  `PaperLib.Optimization.integral_norm_pow_four_stdGaussian_eq_finrank_mul`,
  `PaperLib.Optimization.integral_norm_pow_six_stdGaussian`,
  `PaperLib.Optimization.integral_norm_pow_three_stdGaussian_sq_le`,
  `PaperLib.Optimization.integral_inner_sq_mul_norm_sq_stdGaussian`: integrability of arbitrary
  Euclidean norm powers, exact fourth and sixth norm moments `d * (d + 2)` and
  `d * (d + 2) * (d + 4)`, third-moment bound `(d + 3) ^ 3`, and directional second-moment
  identity `(d + 2) * ‖v‖ ^ 2`.
* `PaperLib.Optimization.integrable_gaussianZOEstimator`,
  `PaperLib.Optimization.memLp_two_gaussianZOEstimator`,
  `PaperLib.Optimization.integrable_norm_gaussianZOEstimator_sq`: integrability and `L²` membership
  under `HasLipschitzGrad`.
* `PaperLib.Optimization.integral_gaussianZOEstimator_eq_gaussianSmoothGrad`: Stein unbiasedness
  `𝔼[gaussianZOEstimator μ f x u] = gaussianSmoothGrad μ g x` for `μ ≠ 0` and any `L`-smooth pair
  `(f, g)`.
* `PaperLib.Optimization.norm_gaussianSmoothGrad_sub_sq_le_of_hasLipschitzGrad`,
  `PaperLib.Optimization.norm_grad_sq_le_two_mul_gaussianSmoothGrad_sq`,
  `PaperLib.Optimization.integral_norm_gaussianZOEstimator_sq_le`: Nesterov--Spokoiny gradient
  bias and second-moment bounds `‖∇ f_μ(x) - ∇ f(x)‖² ≤ μ² L² (d + 3)³ / 4` and
  `𝔼‖G_μ(x, u)‖² ≤ 2 (d + 4) ‖∇ f(x)‖² + μ² L² (d + 6)³ / 2`.
* `PaperLib.Optimization.strongConcaveOn_gaussianSmooth`: preservation of global `τ`-strong
  concavity under `gaussianSmooth`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Forward Gaussian finite-difference gradient estimator -/

section EstimatorRaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nesterov--Spokoiny (2017) forward Gaussian finite-difference gradient estimator
`((f (x + μ • u) - f x) / μ) • u` (totalized to `0` at `μ = 0`). -/
def gaussianZOEstimator (μ : ℝ) (f : E → ℝ) (x u : E) : E :=
  ((f (x + μ • u) - f x) / μ) • u

/-- Defining formula for `PaperLib.Optimization.gaussianZOEstimator`. -/
theorem gaussianZOEstimator_def (μ : ℝ) (f : E → ℝ) (x u : E) :
    gaussianZOEstimator μ f x u = ((f (x + μ • u) - f x) / μ) • u := by rfl

/-- At smoothing scale `0`, `gaussianZOEstimator` vanishes pointwise. -/
@[simp, grind =]
theorem gaussianZOEstimator_zero_scale (f : E → ℝ) (x u : E) :
    gaussianZOEstimator 0 f x u = 0 := by
  simp [gaussianZOEstimator_def]

/-- `gaussianZOEstimator` of a constant function vanishes. -/
@[simp]
theorem gaussianZOEstimator_const (μ c : ℝ) (x u : E) :
    gaussianZOEstimator μ (fun _ ↦ c) x u = 0 := by
  simp [gaussianZOEstimator_def]

/-- `gaussianZOEstimator` of the zero function vanishes. -/
@[simp, grind =]
theorem gaussianZOEstimator_zero_fun (μ : ℝ) (x u : E) :
    gaussianZOEstimator μ 0 x u = 0 := by
  simp [gaussianZOEstimator_def]

/-- Adding a constant to the objective leaves `gaussianZOEstimator` unchanged. -/
@[simp]
theorem gaussianZOEstimator_add_const (μ : ℝ) (f : E → ℝ) (c : ℝ) (x u : E) :
    gaussianZOEstimator μ (fun w ↦ f w + c) x u = gaussianZOEstimator μ f x u := by
  simp [gaussianZOEstimator_def]

/-- `gaussianZOEstimator` commutes with negation of the objective. -/
@[simp, grind =]
theorem gaussianZOEstimator_neg (μ : ℝ) (f : E → ℝ) (x u : E) :
    gaussianZOEstimator μ (-f) x u = -gaussianZOEstimator μ f x u := by
  simp only [gaussianZOEstimator_def, Pi.neg_apply, ← neg_smul]
  congr 1
  ring

/-- Polynomial-growth norm bound for `gaussianZOEstimator` on an `L`-smooth objective `(f, g)`:
`‖gaussianZOEstimator μ f x u‖ ≤ ‖g x‖ * ‖u‖ ^ 2 + (L / 2) * |μ| * ‖u‖ ^ 3`. -/
theorem norm_gaussianZOEstimator_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L f g) (μ : ℝ) (x u : E) :
    ‖gaussianZOEstimator μ f x u‖ ≤ ‖g x‖ * ‖u‖ ^ 2 + L / 2 * |μ| * ‖u‖ ^ 3 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp only [gaussianZOEstimator_zero_scale, norm_zero, abs_zero, mul_zero, zero_mul, add_zero]
    positivity
  · have hsand := hs.abs_sub_sub_inner_le x (x + μ • u)
    rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hsand
    have hdiff : |f (x + μ • u) - f x| ≤ |μ| * (‖g x‖ * ‖u‖ + L / 2 * |μ| * ‖u‖ ^ 2) := by
      have htri : |f (x + μ • u) - f x| ≤
          |μ * ⟪g x, u⟫| + |f (x + μ • u) - f x - μ * ⟪g x, u⟫| := by
        simpa [add_sub_cancel] using abs_add_le (μ * ⟪g x, u⟫)
          (f (x + μ • u) - f x - μ * ⟪g x, u⟫)
      have hin : |μ * ⟪g x, u⟫| ≤ |μ| * ‖g x‖ * ‖u‖ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (g x) u) (abs_nonneg μ)
      have hsq : L / 2 * (μ ^ 2 * ‖u‖ ^ 2) = |μ| * (L / 2 * |μ| * ‖u‖ ^ 2) := by
        rw [← sq_abs μ]; ring
      linarith
    have hq : |f (x + μ • u) - f x| / |μ| ≤ ‖g x‖ * ‖u‖ + L / 2 * |μ| * ‖u‖ ^ 2 :=
      (div_le_iff₀ (abs_pos.2 hμ)).2
        (by linarith [mul_comm |μ| (‖g x‖ * ‖u‖ + L / 2 * |μ| * ‖u‖ ^ 2)])
    rw [gaussianZOEstimator_def, norm_smul, Real.norm_eq_abs, abs_div]
    calc |f (x + μ • u) - f x| / |μ| * ‖u‖
        ≤ (‖g x‖ * ‖u‖ + L / 2 * |μ| * ‖u‖ ^ 2) * ‖u‖ :=
          mul_le_mul_of_nonneg_right hq (norm_nonneg u)
      _ = ‖g x‖ * ‖u‖ ^ 2 + L / 2 * |μ| * ‖u‖ ^ 3 := by ring

end EstimatorRaw

/-! ### Higher norm and mixed inner-product moments of `stdGaussian E` -/

section GaussianMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_norm_sq_stdGaussian_eq_chiSquared :
    (stdGaussian E).map (fun u : E ↦ ‖u‖ ^ 2) = chiSquaredMeasure (finrank ℝ E) := by
  let d := finrank ℝ E
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let μG : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.toLp 2 _).measurable
  have hmap : stdGaussian E = μG.map (e ∘ WithLp.toLp 2) := by
    rw [← stdGaussian_map e, ← map_pi_eq_stdGaussian,
      Measure.map_map e.continuous.measurable htoLp_meas]
  have hcomp : (fun u : E ↦ ‖u‖ ^ 2) ∘ (e ∘ WithLp.toLp 2) =
      fun x : Fin d → ℝ ↦ ∑ i, (x i) ^ 2 := by
    ext x; simp [Function.comp_apply, EuclideanSpace.real_norm_sq_eq]
  rw [hmap, Measure.map_map (by fun_prop) (e.continuous.measurable.comp htoLp_meas), hcomp]
  have hchi := map_sum_sq_pi_gaussianReal (ι := Fin d) (1 : ℝ≥0)
  simp only [NNReal.coe_one, one_mul] at hchi
  simpa [μG, d] using hchi

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_pow_eq_rpow_norm_sq (u : E) (n : ℕ) :
    ‖u‖ ^ n = (‖u‖ ^ 2) ^ ((n : ℝ) / 2) := by
  rw [← Real.rpow_two ‖u‖, ← Real.rpow_mul (norm_nonneg u),
    show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]

/-- Every Euclidean norm power `u ↦ ‖u‖ ^ n` is integrable under
`ProbabilityTheory.stdGaussian E`. -/
theorem integrable_norm_pow_stdGaussian (n : ℕ) :
    Integrable (fun u : E ↦ ‖u‖ ^ n) (stdGaussian E) := by
  rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
  · have : Subsingleton E := finrank_zero_iff.1 hd
    have hconst : (fun u : E ↦ ‖u‖ ^ n) = fun _ ↦ (0 : ℝ) ^ n := by
      ext u; simp [Subsingleton.elim u 0]
    rw [hconst]
    exact integrable_const _
  · have hdpos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    have hrpow_int : Integrable (fun t : ℝ ↦ t ^ ((n : ℝ) / 2))
        (chiSquaredMeasure (finrank ℝ E)) :=
      (integrable_rpow_chiSquaredMeasure_iff hdpos ((n : ℝ) / 2)).2
        (by linarith [show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity])
    rw [← map_norm_sq_stdGaussian_eq_chiSquared,
      integrable_map_measure (by fun_prop) (by fun_prop)] at hrpow_int
    refine hrpow_int.congr (ae_of_all _ fun u ↦ ?_)
    exact (norm_pow_eq_rpow_norm_sq u n).symm

/-- Centered Gaussian linear form expectation at scale `σ`: `∫ ε, ⟪v, σ • ε⟫ ∂stdGaussian E = 0`. -/
theorem integral_inner_smul_stdGaussian_eq_zero (v : E) (σ : ℝ) :
    ∫ ε : E, ⟪v, σ • ε⟫ ∂(stdGaussian E) = 0 := by
  have heq : (fun ε : E ↦ ⟪v, σ • ε⟫) = fun ε : E ↦ σ * innerSL ℝ v ε :=
    funext fun ε ↦ real_inner_smul_right _ _ _
  rw [heq, integral_const_mul, integral_strongDual_stdGaussian (innerSL ℝ v), mul_zero]

private lemma integral_norm_pow_even_chiSquared (n : ℕ) (hd : 0 < finrank ℝ E) :
    ∫ u : E, ‖u‖ ^ n ∂(stdGaussian E) =
      2 ^ ((n : ℝ) / 2) * Real.Gamma ((finrank ℝ E : ℝ) / 2 + (n : ℝ) / 2) /
        Real.Gamma ((finrank ℝ E : ℝ) / 2) := by
  have hdpos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 hd
  have hcomp : (fun u : E ↦ ‖u‖ ^ n) = fun u : E ↦ (‖u‖ ^ 2) ^ ((n : ℝ) / 2) :=
    funext fun u ↦ norm_pow_eq_rpow_norm_sq u n
  have hmap : ∫ t : ℝ, t ^ ((n : ℝ) / 2) ∂(chiSquaredMeasure (finrank ℝ E)) =
      ∫ u : E, (‖u‖ ^ 2) ^ ((n : ℝ) / 2) ∂(stdGaussian E) := by
    rw [← map_norm_sq_stdGaussian_eq_chiSquared]
    exact integral_map (by fun_prop) (by fun_prop)
  rw [hcomp, ← hmap]
  exact integral_rpow_chiSquaredMeasure hdpos
    (by linarith [show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity])

/-- Fourth Euclidean norm moment under `stdGaussian E`:
`∫ u, ‖u‖ ^ 4 ∂stdGaussian E = d * (d + 2)` where `d = finrank ℝ E`. -/
theorem integral_norm_pow_four_stdGaussian_eq_finrank_mul :
    ∫ u : E, ‖u‖ ^ 4 ∂(stdGaussian E) =
      (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) := by
  rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
  · have : Subsingleton E := finrank_zero_iff.1 hd
    simp [hd, Subsingleton.elim _ (0 : E)]
  · have hdpos : 0 < finrank ℝ E := Nat.pos_of_ne_zero hd
    have hhalf : (0 : ℝ) < (finrank ℝ E : ℝ) / 2 := by positivity
    have hgam1 : Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) =
        ((finrank ℝ E : ℝ) / 2) * Real.Gamma ((finrank ℝ E : ℝ) / 2) :=
      Real.Gamma_add_one hhalf.ne'
    have hgam2 : Real.Gamma ((finrank ℝ E : ℝ) / 2 + 2) =
        ((finrank ℝ E : ℝ) / 2 + 1) * Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) := by
      simpa only [add_assoc, one_add_one_eq_two] using
        Real.Gamma_add_one (by positivity : (finrank ℝ E : ℝ) / 2 + 1 ≠ 0)
    have hgam_ne : Real.Gamma ((finrank ℝ E : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos hhalf).ne'
    rw [integral_norm_pow_even_chiSquared 4 hdpos]
    norm_num only
    rw [hgam2, hgam1]
    field_simp
    ring

/-- Sixth Euclidean norm moment under `stdGaussian E`:
`∫ u, ‖u‖ ^ 6 ∂stdGaussian E = d * (d + 2) * (d + 4)` where `d = finrank ℝ E`. -/
theorem integral_norm_pow_six_stdGaussian :
    ∫ u : E, ‖u‖ ^ 6 ∂(stdGaussian E) =
      (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) * ((finrank ℝ E : ℝ) + 4) := by
  rcases eq_or_ne (finrank ℝ E) 0 with hd | hd
  · have : Subsingleton E := finrank_zero_iff.1 hd
    simp [hd, Subsingleton.elim _ (0 : E)]
  · have hdpos : 0 < finrank ℝ E := Nat.pos_of_ne_zero hd
    have hhalf : (0 : ℝ) < (finrank ℝ E : ℝ) / 2 := by positivity
    have hgam1 : Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) =
        ((finrank ℝ E : ℝ) / 2) * Real.Gamma ((finrank ℝ E : ℝ) / 2) :=
      Real.Gamma_add_one hhalf.ne'
    have hgam2 : Real.Gamma ((finrank ℝ E : ℝ) / 2 + 2) =
        ((finrank ℝ E : ℝ) / 2 + 1) * Real.Gamma ((finrank ℝ E : ℝ) / 2 + 1) := by
      simpa only [add_assoc, one_add_one_eq_two] using
        Real.Gamma_add_one (by positivity : (finrank ℝ E : ℝ) / 2 + 1 ≠ 0)
    have hgam3 : Real.Gamma ((finrank ℝ E : ℝ) / 2 + 3) =
        ((finrank ℝ E : ℝ) / 2 + 2) * Real.Gamma ((finrank ℝ E : ℝ) / 2 + 2) := by
      rw [show (finrank ℝ E : ℝ) / 2 + 3 = ((finrank ℝ E : ℝ) / 2 + 2) + 1 by ring]
      exact Real.Gamma_add_one (by positivity)
    have hgam_ne : Real.Gamma ((finrank ℝ E : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos hhalf).ne'
    rw [integral_norm_pow_even_chiSquared 6 hdpos]
    norm_num only
    rw [hgam3, hgam2, hgam1]
    field_simp
    ring

/-- Nesterov--Spokoiny squared third norm moment bound under `stdGaussian E`:
`(∫ u, ‖u‖ ^ 3 ∂stdGaussian E) ^ 2 ≤ (finrank ℝ E + 3) ^ 3`. -/
theorem integral_norm_pow_three_stdGaussian_sq_le :
    (∫ u : E, ‖u‖ ^ 3 ∂(stdGaussian E)) ^ 2 ≤ ((finrank ℝ E : ℝ) + 3) ^ 3 := by
  set m := ∫ u : E, ‖u‖ ^ 3 ∂(stdGaussian E)
  have hi3 := integrable_norm_pow_stdGaussian (E := E) 3
  have hi6 := integrable_norm_pow_stdGaussian (E := E) 6
  have hvar_nn : 0 ≤ ∫ u : E, (‖u‖ ^ 3 - m) ^ 2 ∂(stdGaussian E) :=
    integral_nonneg fun u ↦ sq_nonneg _
  have hexp : (fun u : E ↦ (‖u‖ ^ 3 - m) ^ 2) =
      fun u : E ↦ (‖u‖ ^ 6 - 2 * m * ‖u‖ ^ 3) + m ^ 2 := by
    ext u; ring
  have hsub_int : Integrable (fun u : E ↦ ‖u‖ ^ 6 - 2 * m * ‖u‖ ^ 3) (stdGaussian E) :=
    hi6.sub (hi3.const_mul (2 * m))
  rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hi6 (hi3.const_mul (2 * m)), integral_const_mul, integral_const, probReal_univ,
    one_smul, integral_norm_pow_six_stdGaussian] at hvar_nn
  set d : ℝ := (finrank ℝ E : ℝ)
  have hmsq : m ^ 2 ≤ d * (d + 2) * (d + 4) := by linarith
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hpoly : d * (d + 2) * (d + 4) ≤ (d + 3) ^ 3 := by nlinarith
  exact hmsq.trans hpoly

/-- Fourth mixed inner-product norm moment under `stdGaussian E`:
`∫ u, ⟪v, u⟫ ^ 2 * ‖u‖ ^ 2 ∂stdGaussian E = (finrank ℝ E + 2) * ‖v‖ ^ 2`. -/
theorem integral_inner_sq_mul_norm_sq_stdGaussian (v : E) :
    ∫ u : E, ⟪v, u⟫ ^ 2 * ‖u‖ ^ 2 ∂(stdGaussian E) =
      ((finrank ℝ E : ℝ) + 2) * ‖v‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  let L_v : StrongDual ℝ E := innerSL ℝ v
  have hcov : ∀ a c : E,
      covarianceBilinDual (stdGaussian E) (innerSL ℝ a) (innerSL ℝ c) = ⟪a, c⟫ := fun a c ↦ by
    have h1 : covarianceBilin (stdGaussian E) a c =
        covarianceBilinDual (stdGaussian E)
          (InnerProductSpace.toDualMap ℝ E a) (InnerProductSpace.toDualMap ℝ E c) :=
      covarianceBilin_eq_covarianceBilinDual a c
    have h2 : InnerProductSpace.toDualMap ℝ E a = innerSL ℝ a := by
      ext w; rw [InnerProductSpace.toDualMap_apply_apply, innerSL_apply_apply]
    have h3 : InnerProductSpace.toDualMap ℝ E c = innerSL ℝ c := by
      ext w; rw [InnerProductSpace.toDualMap_apply_apply, innerSL_apply_apply]
    rw [h2, h3] at h1
    rw [← h1, covarianceBilin_stdGaussian, innerSL_apply_apply]
  have hint_prod : ∀ k : Fin (finrank ℝ E),
      Integrable (fun u : E ↦
        L_v u * L_v u * innerSL ℝ (b k) u * innerSL ℝ (b k) u) (stdGaussian E) := fun k ↦ by
    have hp := IsGaussian.integrable_prod_clm (stdGaussian E) Finset.univ
      ![L_v, L_v, innerSL ℝ (b k), innerSL ℝ (b k)] 0
    refine hp.congr (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.zero_apply, add_zero, Fin.prod_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  have hbasis_norm : ∀ u : E, ‖u‖ ^ 2 = ∑ k : Fin (finrank ℝ E), ⟪b k, u⟫ ^ 2 := fun u ↦
    (b.sum_sq_inner_right u).symm
  have hdecomp : (fun u : E ↦ ⟪v, u⟫ ^ 2 * ‖u‖ ^ 2) =
      fun u : E ↦ ∑ k : Fin (finrank ℝ E),
        (L_v u * L_v u * innerSL ℝ (b k) u * innerSL ℝ (b k) u) := by
    ext u
    rw [hbasis_norm u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [L_v, innerSL_apply_apply]
    ring
  rw [hdecomp, integral_finsetSum _ fun k _ ↦ hint_prod k]
  have hterm : ∀ k : Fin (finrank ℝ E),
      ∫ u : E, L_v u * L_v u * innerSL ℝ (b k) u * innerSL ℝ (b k) u ∂(stdGaussian E) =
        ‖v‖ ^ 2 + 2 * ⟪b k, v⟫ ^ 2 := fun k ↦ by
    have h4 := IsGaussian.integral_mul_mul_mul_sub_dual (stdGaussian E)
      L_v L_v (innerSL ℝ (b k)) (innerSL ℝ (b k))
    simp only [id_eq, integral_id_stdGaussian, sub_zero] at h4
    rw [h4, hcov v v, hcov (b k) (b k), hcov v (b k)]
    rw [real_inner_self_eq_norm_sq, b.inner_eq_ite k k, real_inner_comm v (b k)]
    simp only [↓reduceIte]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← hbasis_norm v]
  ring

end GaussianMoments

/-! ### Integrability, unbiasedness, bias, variance, and strong-concavity preservation -/

section EstimatorCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Under `HasLipschitzGrad L f g`, the forward Gaussian estimator `gaussianZOEstimator μ f x` is
Bochner integrable with respect to `stdGaussian E`. -/
theorem integrable_gaussianZOEstimator {L : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L f g) (μ : ℝ) (x : E) :
    Integrable (gaussianZOEstimator μ f x) (stdGaussian E) := by
  have hdom : Integrable (fun u : E ↦ ‖g x‖ * ‖u‖ ^ 2 + L / 2 * |μ| * ‖u‖ ^ 3)
      (stdGaussian E) :=
    ((integrable_norm_pow_stdGaussian 2).const_mul _).add
      ((integrable_norm_pow_stdGaussian 3).const_mul _)
  have hmeas : AEStronglyMeasurable (gaussianZOEstimator μ f x) (stdGaussian E) :=
    ((((hs.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))).sub
      continuous_const).div_const μ).smul continuous_id).aestronglyMeasurable
  exact hdom.mono' hmeas (ae_of_all _ fun u ↦ norm_gaussianZOEstimator_le hs μ x u)

/-- Under `HasLipschitzGrad L f g`, `gaussianZOEstimator μ f x` lies in `L²(stdGaussian E)`. -/
theorem memLp_two_gaussianZOEstimator {L : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L f g) (μ : ℝ) (x : E) :
    MemLp (gaussianZOEstimator μ f x) 2 (stdGaussian E) := by
  have hmeas : AEStronglyMeasurable (gaussianZOEstimator μ f x) (stdGaussian E) :=
    (integrable_gaussianZOEstimator hs μ x).aestronglyMeasurable
  refine memLp_two_iff_integrable_sq_norm hmeas |>.2 ?_
  have hdom : Integrable
      (fun u : E ↦ 2 * ‖g x‖ ^ 2 * ‖u‖ ^ 4 + L ^ 2 * μ ^ 2 / 2 * ‖u‖ ^ 6)
      (stdGaussian E) :=
    ((integrable_norm_pow_stdGaussian 4).const_mul _).add
      ((integrable_norm_pow_stdGaussian 6).const_mul _)
  refine hdom.mono' (hmeas.norm.pow 2) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hn := norm_gaussianZOEstimator_le hs μ x u
  have hsq : ‖gaussianZOEstimator μ f x u‖ ^ 2 ≤
      (‖g x‖ * ‖u‖ ^ 2 + L / 2 * |μ| * ‖u‖ ^ 3) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  have h2 : (‖g x‖ * ‖u‖ ^ 2 + L / 2 * |μ| * ‖u‖ ^ 3) ^ 2 ≤
      2 * (‖g x‖ * ‖u‖ ^ 2) ^ 2 + 2 * (L / 2 * |μ| * ‖u‖ ^ 3) ^ 2 := by
    nlinarith [sq_nonneg (‖g x‖ * ‖u‖ ^ 2 - L / 2 * |μ| * ‖u‖ ^ 3)]
  have hid : 2 * (‖g x‖ * ‖u‖ ^ 2) ^ 2 + 2 * (L / 2 * |μ| * ‖u‖ ^ 3) ^ 2 =
      2 * ‖g x‖ ^ 2 * ‖u‖ ^ 4 + L ^ 2 * μ ^ 2 / 2 * ‖u‖ ^ 6 := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs]
    ring
  exact hsq.trans (h2.trans_eq hid)

/-- Under `HasLipschitzGrad L f g`, `u ↦ ‖gaussianZOEstimator μ f x u‖ ^ 2` is integrable with
respect to `stdGaussian E`. -/
theorem integrable_norm_gaussianZOEstimator_sq {L : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L f g) (μ : ℝ) (x : E) :
    Integrable (fun u : E ↦ ‖gaussianZOEstimator μ f x u‖ ^ 2) (stdGaussian E) :=
  memLp_two_iff_integrable_sq_norm
    (integrable_gaussianZOEstimator hs μ x).aestronglyMeasurable |>.1
    (memLp_two_gaussianZOEstimator hs μ x)

private lemma stein_coord_eq_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L f g) {μ : ℝ} (hμ : μ ≠ 0) (x : E)
    {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (i : Fin (n + 1)) :
    ∫ u : E, ((f (x + μ • u) - f x) / μ) * ⟪b i, u⟫ ∂(stdGaussian E) =
      ∫ u : E, ⟪b i, g (x + μ • u)⟫ ∂(stdGaussian E) := by
  let U : (Fin (n + 1) → ℝ) → E := fun z ↦ ∑ j, z j • b j
  have hU_meas : Measurable U :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).smul_const (b j)
  have hstd_eq : stdGaussian E = (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).map U :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hbi_inner : ∀ z : Fin (n + 1) → ℝ, ⟪b i, U z⟫ = z i := fun z ↦ by
    simp only [U, inner_sum, real_inner_smul_right]
    have hsum : ∑ j : Fin (n + 1), z j * ⟪b i, b j⟫ =
        ∑ j : Fin (n + 1), z j * (if i = j then 1 else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [b.inner_eq_ite]
    simp [hsum]
  have hsplit : ∀ (t : ℝ) (w : Fin n → ℝ),
      U (i.insertNth t w) = (∑ k : Fin n, w k • b (i.succAbove k)) + t • b i := fun t w ↦ by
    simp only [U, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    rw [add_comm]
  let φ : (Fin n → ℝ) → ℝ → ℝ := fun w t ↦
    (f (x + μ • U (i.insertNth t w)) - f x) / μ
  let ψ : (Fin n → ℝ) → ℝ → ℝ := fun w t ↦
    ⟪b i, g (x + μ • U (i.insertNth t w))⟫
  have hφ_deriv : ∀ (w : Fin n → ℝ) (t : ℝ), HasDerivAt (φ w) (ψ w t) t := fun w t ↦ by
    let y₀ : E := ∑ k : Fin n, w k • b (i.succAbove k)
    have hpath : HasDerivAt (fun s : ℝ ↦ x + μ • (y₀ + s • b i)) (μ • b i) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ y₀ + s • b i) (b i) t := by
        simpa using ((hasDerivAt_id t).smul_const (b i)).const_add y₀
      have h2 := h1.const_smul μ
      simpa [add_assoc] using h2.const_add x
    have hf_d : HasDerivAt (fun s : ℝ ↦ f (x + μ • (y₀ + s • b i)))
        (innerSL ℝ (g (x + μ • (y₀ + t • b i))) (μ • b i)) t :=
      (hs.hasFDerivAt _).comp_hasDerivAt t hpath
    have hf_d' : HasDerivAt (fun s : ℝ ↦ f (x + μ • U (i.insertNth s w)))
        (μ * ⟪b i, g (x + μ • U (i.insertNth t w))⟫) t := by
      refine hf_d.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by rw [hsplit s w])
        |>.congr_deriv ?_
      rw [hsplit t w, innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
    have hsub := (hf_d'.sub_const (f x)).div_const μ
    simpa [φ, ψ, mul_div_cancel_left₀ _ hμ] using hsub
  have hlhs_int : Integrable (fun u : E ↦ ((f (x + μ • u) - f x) / μ) * ⟪b i, u⟫)
      (stdGaussian E) := by
    have hdom : Integrable (fun u : E ↦ (‖g x‖ * ‖u‖ ^ 2 + L / 2 * |μ| * ‖u‖ ^ 3) * ‖b i‖)
        (stdGaussian E) :=
      (((integrable_norm_pow_stdGaussian 2).const_mul _).add
        ((integrable_norm_pow_stdGaussian 3).const_mul _)).mul_const _
    have hmeas : AEStronglyMeasurable
        (fun u : E ↦ ((f (x + μ • u) - f x) / μ) * ⟪b i, u⟫) (stdGaussian E) := by
      have h1 : Continuous (fun u : E ↦ (f (x + μ • u) - f x) / μ) :=
        ((hs.continuous.comp (continuous_const.add
          (continuous_id.const_smul μ))).sub continuous_const).div_const μ
      exact (h1.mul (continuous_const.inner continuous_id)).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun u ↦ ?_)
    have hgu := norm_gaussianZOEstimator_le hs μ x u
    rw [gaussianZOEstimator_def, norm_smul] at hgu
    calc ‖((f (x + μ • u) - f x) / μ) * ⟪b i, u⟫‖
        = ‖(f (x + μ • u) - f x) / μ‖ * |⟪b i, u⟫| := by
          rw [norm_mul, Real.norm_eq_abs ⟪b i, u⟫]
      _ ≤ ‖(f (x + μ • u) - f x) / μ‖ * (‖b i‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (b i) u) (norm_nonneg _)
      _ = (‖(f (x + μ • u) - f x) / μ‖ * ‖u‖) * ‖b i‖ := by ring
      _ ≤ (‖g x‖ * ‖u‖ ^ 2 + L / 2 * |μ| * ‖u‖ ^ 3) * ‖b i‖ :=
          mul_le_mul_of_nonneg_right hgu (norm_nonneg _)
  have hrhs_int : Integrable (fun u : E ↦ ⟪b i, g (x + μ • u)⟫) (stdGaussian E) := by
    have hg_int := integrable_comp_add_smul_stdGaussian_of_lipschitz hs.lipschitz μ x
    exact (innerSL ℝ (b i)).integrable_comp hg_int
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  let πn : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1)
      ((gaussianReal 0 1).prod πn) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i
  have he_symm : ∀ (t : ℝ) (w : Fin n → ℝ), e.symm (t, w) = i.insertNth t w := fun t w ↦ by
    simp [e]
  have hφ_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ p.1 * φ p.2 p.1)
      ((gaussianReal 0 1).prod πn) := by
    rw [hstd_eq, integrable_map_measure hlhs_int.aestronglyMeasurable
      hU_meas.aemeasurable] at hlhs_int
    have hlhs' := hmp.symm.integrable_comp_of_integrable hlhs_int
    refine hlhs'.congr (ae_of_all _ fun ⟨t, w⟩ ↦ ?_)
    simp only [Function.comp_apply, he_symm, hbi_inner, Fin.insertNth_apply_same, φ]
    ring
  have hψ_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ ψ p.2 p.1)
      ((gaussianReal 0 1).prod πn) := by
    rw [hstd_eq, integrable_map_measure hrhs_int.aestronglyMeasurable
      hU_meas.aemeasurable] at hrhs_int
    have hrhs' := hmp.symm.integrable_comp_of_integrable hrhs_int
    refine hrhs'.congr (ae_of_all _ fun ⟨t, w⟩ ↦ ?_)
    simp only [Function.comp_apply, he_symm, ψ]
  have hφ_fib : ∀ w : Fin n → ℝ, Integrable (fun t : ℝ ↦ t * φ w t) (gaussianReal 0 1) := fun w ↦ by
    let y₀ : E := ∑ k : Fin n, w k • b (i.succAbove k)
    have hnorm_le : ∀ t : ℝ, ‖U (i.insertNth t w)‖ ≤ ‖y₀‖ + |t| := fun t ↦ by
      rw [hsplit t w]
      calc ‖y₀ + t • b i‖ ≤ ‖y₀‖ + ‖t • b i‖ := norm_add_le _ _
        _ = ‖y₀‖ + |t| * ‖b i‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖y₀‖ + |t| := by
            have hbi1 : ‖b i‖ = 1 := b.orthonormal.1 i
            rw [hbi1, mul_one]
    have hf_le : ∀ t : ℝ, |φ w t| ≤ ‖g x‖ * (‖y₀‖ + |t|) + L / 2 * |μ| * (‖y₀‖ + |t|) ^ 2 :=
      fun t ↦ by
        have hsand := hs.abs_sub_sub_inner_le x (x + μ • U (i.insertNth t w))
        rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs] at hsand
        have htri : |f (x + μ • U (i.insertNth t w)) - f x| ≤
            |μ * ⟪g x, U (i.insertNth t w)⟫| + L / 2 * (μ ^ 2 * ‖U (i.insertNth t w)‖ ^ 2) := by
          have h1 := abs_add_le (μ * ⟪g x, U (i.insertNth t w)⟫)
            (f (x + μ • U (i.insertNth t w)) - f x - μ * ⟪g x, U (i.insertNth t w)⟫)
          have h2 : μ * ⟪g x, U (i.insertNth t w)⟫ +
              (f (x + μ • U (i.insertNth t w)) - f x - μ * ⟪g x, U (i.insertNth t w)⟫) =
              f (x + μ • U (i.insertNth t w)) - f x := by ring
          rw [h2] at h1
          linarith
        have hin : |μ * ⟪g x, U (i.insertNth t w)⟫| ≤ |μ| * (‖g x‖ * (‖y₀‖ + |t|)) := by
          rw [abs_mul]
          have hcs := abs_real_inner_le_norm (g x) (U (i.insertNth t w))
          have hmul := mul_le_mul_of_nonneg_left (hnorm_le t) (norm_nonneg (g x))
          exact mul_le_mul_of_nonneg_left (hcs.trans hmul) (abs_nonneg μ)
        have hsq : μ ^ 2 * ‖U (i.insertNth t w)‖ ^ 2 ≤ μ ^ 2 * (‖y₀‖ + |t|) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le t) 2) (sq_nonneg μ)
        have htot : |f (x + μ • U (i.insertNth t w)) - f x| ≤
            |μ| * (‖g x‖ * (‖y₀‖ + |t|) + L / 2 * |μ| * (‖y₀‖ + |t|) ^ 2) := by
          have hL : 0 ≤ L := hs.nonneg
          have heq : L / 2 * (μ ^ 2 * (‖y₀‖ + |t|) ^ 2) =
              |μ| * (L / 2 * |μ| * (‖y₀‖ + |t|) ^ 2) := by
            rw [← sq_abs μ]; ring
          linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ L / 2)]
        rw [show φ w t = (f (x + μ • U (i.insertNth t w)) - f x) / μ from rfl, abs_div]
        exact (div_le_iff₀ (abs_pos.2 hμ)).2
          (by linarith [mul_comm |μ| (‖g x‖ * (‖y₀‖ + |t|) + L / 2 * |μ| * (‖y₀‖ + |t|) ^ 2)])
    let C₀ := ‖g x‖ * ‖y₀‖ + L / 2 * |μ| * ‖y₀‖ ^ 2
    let C₁ := ‖g x‖ + L * |μ| * ‖y₀‖
    let C₂ := L / 2 * |μ|
    have hdom_int : Integrable (fun t : ℝ ↦ C₀ * |t| + C₁ * t ^ 2 + C₂ * |t| ^ 3)
        (gaussianReal 0 1) := by
      have hi1 := integrable_abs_gaussianReal 0 1
      have hi2 := integrable_pow_gaussianReal 0 1 2
      have hi3 : Integrable (fun t : ℝ ↦ |t| ^ 3) (gaussianReal 0 1) := by
        simpa [Real.norm_eq_abs] using
          ((memLp_id_gaussianReal' (μ := 0) (v := 1) 3 (by simp)).integrable_norm_pow
            (by norm_num : (3 : ℕ) ≠ 0))
      exact ((hi1.const_mul C₀).add (hi2.const_mul C₁)).add (hi3.const_mul C₂)
    have hcont_φ : Continuous (fun t : ℝ ↦ t * φ w t) :=
      continuous_id.mul (continuous_iff_continuousAt.2 fun t ↦ (hφ_deriv w t).continuousAt)
    refine hdom_int.mono' hcont_φ.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |t| * |φ w t|
        ≤ |t| * (‖g x‖ * (‖y₀‖ + |t|) + L / 2 * |μ| * (‖y₀‖ + |t|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hf_le t) (abs_nonneg t)
      _ = C₀ * |t| + C₁ * t ^ 2 + C₂ * |t| ^ 3 := by
          rw [← sq_abs t]; dsimp only [C₀, C₁, C₂]; ring
  have hψ_fib : ∀ w : Fin n → ℝ, Integrable (fun t : ℝ ↦ deriv (φ w) t) (gaussianReal 0 1) :=
    fun w ↦ by
      have hderiv_eq : deriv (φ w) = ψ w := funext fun t ↦ (hφ_deriv w t).deriv
      rw [hderiv_eq]
      let y₀ : E := ∑ k : Fin n, w k • b (i.succAbove k)
      have hdom_int : Integrable (fun t : ℝ ↦ (‖g x‖ + L * |μ| * ‖y₀‖) + L * |μ| * |t|)
          (gaussianReal 0 1) :=
        (integrable_const _).add ((integrable_abs_gaussianReal 0 1).const_mul (L * |μ|))
      have hcont_ψ : Continuous (ψ w) := by
        dsimp only [ψ]
        refine continuous_const.inner (hs.continuous_grad.comp (continuous_const.add
          (continuous_const.smul ?_)))
        have hsp : (fun t : ℝ ↦ U (i.insertNth t w)) = fun t : ℝ ↦ y₀ + t • b i :=
          funext fun t ↦ hsplit t w
        rw [hsp]
        exact continuous_const.add (continuous_id.smul continuous_const)
      refine hdom_int.mono' hcont_ψ.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs]
      have hbi1 : ‖b i‖ = 1 := b.orthonormal.1 i
      have htri : ‖g (x + μ • U (i.insertNth t w))‖ ≤ ‖g x‖ + L * |μ| * (‖y₀‖ + |t|) := by
        have hlip := hs.lipschitz (x + μ • U (i.insertNth t w)) x
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
        have hnorm_le : ‖U (i.insertNth t w)‖ ≤ ‖y₀‖ + |t| := by
          rw [hsplit t w]
          calc ‖y₀ + t • b i‖ ≤ ‖y₀‖ + ‖t • b i‖ := norm_add_le _ _
            _ = ‖y₀‖ + |t| * ‖b i‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ = ‖y₀‖ + |t| := by rw [hbi1, mul_one]
        have hmul := mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg hs.nonneg (abs_nonneg μ))
        linarith [norm_le_insert' (g (x + μ • U (i.insertNth t w))) (g x)]
      calc |⟪b i, g (x + μ • U (i.insertNth t w))⟫|
          ≤ ‖b i‖ * ‖g (x + μ • U (i.insertNth t w))‖ := abs_real_inner_le_norm _ _
        _ = ‖g (x + μ • U (i.insertNth t w))‖ := by rw [hbi1, one_mul]
        _ ≤ ‖g x‖ + L * |μ| * (‖y₀‖ + |t|) := htri
        _ = (‖g x‖ + L * |μ| * ‖y₀‖) + L * |μ| * |t| := by ring
  have hfib_eq : ∀ w : Fin n → ℝ,
      ∫ t : ℝ, t * φ w t ∂(gaussianReal 0 1) = ∫ t : ℝ, ψ w t ∂(gaussianReal 0 1) := fun w ↦ by
    have hderiv_eq : deriv (φ w) = ψ w := funext fun t ↦ (hφ_deriv w t).deriv
    rw [← hderiv_eq]
    exact integral_mul_eq_integral_deriv_gaussianReal (φ w)
      (fun t ↦ (hφ_deriv w t).differentiableAt) (hφ_fib w) (hψ_fib w)
  have hlhs_fub : ∫ u : E, ((f (x + μ • u) - f x) / μ) * ⟪b i, u⟫ ∂(stdGaussian E) =
      ∫ w : Fin n → ℝ, (∫ t : ℝ, t * φ w t ∂(gaussianReal 0 1)) ∂πn := by
    rw [hstd_eq, integral_map hU_meas.aemeasurable (by
      rw [← hstd_eq]; exact hlhs_int.aestronglyMeasurable)]
    rw [← hmp.symm.integral_comp']
    have heq_int : ∫ p : ℝ × (Fin n → ℝ),
        ((f (x + μ • U (e.symm p)) - f x) / μ) * ⟪b i, U (e.symm p)⟫
          ∂((gaussianReal 0 1).prod πn) =
        ∫ p : ℝ × (Fin n → ℝ), p.1 * φ p.2 p.1 ∂((gaussianReal 0 1).prod πn) := by
      refine integral_congr_ae (ae_of_all _ fun ⟨t, w⟩ ↦ ?_)
      simp only [he_symm, hbi_inner, Fin.insertNth_apply_same, φ]
      ring
    rw [heq_int]
    exact integral_prod_symm _ hφ_prod
  have hrhs_fub : ∫ u : E, ⟪b i, g (x + μ • u)⟫ ∂(stdGaussian E) =
      ∫ w : Fin n → ℝ, (∫ t : ℝ, ψ w t ∂(gaussianReal 0 1)) ∂πn := by
    rw [hstd_eq, integral_map hU_meas.aemeasurable (by
      rw [← hstd_eq]; exact hrhs_int.aestronglyMeasurable)]
    rw [← hmp.symm.integral_comp']
    have heq_int : ∫ p : ℝ × (Fin n → ℝ),
        ⟪b i, g (x + μ • U (e.symm p))⟫ ∂((gaussianReal 0 1).prod πn) =
        ∫ p : ℝ × (Fin n → ℝ), ψ p.2 p.1 ∂((gaussianReal 0 1).prod πn) := by
      refine integral_congr_ae (ae_of_all _ fun ⟨t, w⟩ ↦ ?_)
      simp only [he_symm, ψ]
    rw [heq_int]
    exact integral_prod_symm _ hψ_prod
  rw [hlhs_fub, hrhs_fub]
  exact integral_congr_ae (ae_of_all _ hfib_eq)

/-- **Stein unbiasedness** of the Nesterov--Spokoiny forward Gaussian gradient estimator: for any
`μ ≠ 0` and any `L`-smooth objective `(f, g)` (`HasLipschitzGrad L f g`),
`∫ u, gaussianZOEstimator μ f x u ∂(stdGaussian E) = gaussianSmoothGrad μ g x`. -/
theorem integral_gaussianZOEstimator_eq_gaussianSmoothGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L f g) {μ : ℝ} (hμ : μ ≠ 0) (x : E) :
    ∫ u : E, gaussianZOEstimator μ f x u ∂(stdGaussian E) = gaussianSmoothGrad μ g x := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hd | hd
  · have : Subsingleton E := finrank_zero_iff.1 hd
    exact Subsingleton.elim _ _
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    let b : OrthonormalBasis (Fin (n + 1)) ℝ E :=
      (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
    refine b.repr.injective (PiLp.ext fun i ↦ ?_)
    rw [b.repr_apply_apply, b.repr_apply_apply]
    have hint_est := integrable_gaussianZOEstimator hs μ x
    have hint_g := integrable_comp_add_smul_stdGaussian_of_lipschitz hs.lipschitz μ x
    have hlhs := (innerSL ℝ (b i)).integral_comp_comm hint_est
    have hrhs := (innerSL ℝ (b i)).integral_comp_comm hint_g
    calc ⟪b i, ∫ u : E, gaussianZOEstimator μ f x u ∂(stdGaussian E)⟫
        = ∫ u : E, ⟪b i, gaussianZOEstimator μ f x u⟫ ∂(stdGaussian E) := by
          simpa only [innerSL_apply_apply] using hlhs.symm
      _ = ∫ u : E, ((f (x + μ • u) - f x) / μ) * ⟪b i, u⟫ ∂(stdGaussian E) := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only
          rw [gaussianZOEstimator_def, real_inner_smul_right, mul_comm]
      _ = ∫ u : E, ⟪b i, g (x + μ • u)⟫ ∂(stdGaussian E) :=
          stein_coord_eq_of_hasLipschitzGrad hs hμ x b i
      _ = ⟪b i, gaussianSmoothGrad μ g x⟫ := by
          rw [gaussianSmoothGrad_def]
          simpa only [innerSL_apply_apply] using hrhs

/-- Squared gradient approximation error between `gaussianSmoothGrad μ g x` and `g x`
(Nesterov--Spokoiny, 2017, Lemma 3):
`‖gaussianSmoothGrad μ g x - g x‖ ^ 2 ≤ μ ^ 2 * L ^ 2 * (finrank ℝ E + 3) ^ 3 / 4`. -/
theorem norm_gaussianSmoothGrad_sub_sq_le_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L f g) (μ : ℝ) (x : E) :
    ‖gaussianSmoothGrad μ g x - g x‖ ^ 2 ≤
      μ ^ 2 * L ^ 2 * ((finrank ℝ E : ℝ) + 3) ^ 3 / 4 := by
  have hint_g := integrable_comp_add_smul_stdGaussian_of_lipschitz hs.lipschitz μ x
  have hsub_eq : gaussianSmoothGrad μ g x - g x =
      ∫ u : E, (g (x + μ • u) - g x) ∂(stdGaussian E) := by
    rw [integral_sub hint_g (integrable_const (g x)), gaussianSmoothGrad_def,
      integral_const, probReal_univ, one_smul]
  have hnorm : ‖gaussianSmoothGrad μ g x - g x‖ ≤ L * |μ| * Real.sqrt (finrank ℝ E) := by
    rw [hsub_eq]
    calc ‖∫ u : E, (g (x + μ • u) - g x) ∂(stdGaussian E)‖
        ≤ ∫ u : E, ‖g (x + μ • u) - g x‖ ∂(stdGaussian E) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : E, (L * |μ|) * ‖u‖ ∂(stdGaussian E) := by
          refine integral_mono (hint_g.sub (integrable_const (g x))).norm
            (integrable_norm_stdGaussian.const_mul _) fun u ↦ ?_
          simpa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_assoc] using
            hs.lipschitz (x + μ • u) x
      _ = L * |μ| * ∫ u : E, ‖u‖ ∂(stdGaussian E) := integral_const_mul _ _
      _ ≤ L * |μ| * Real.sqrt (finrank ℝ E) :=
          mul_le_mul_of_nonneg_left integral_norm_stdGaussian_le_sqrt_finrank
            (mul_nonneg hs.nonneg (abs_nonneg μ))
  have hsq : ‖gaussianSmoothGrad μ g x - g x‖ ^ 2 ≤
      (L * |μ| * Real.sqrt (finrank ℝ E)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hpow : (L * |μ| * Real.sqrt (finrank ℝ E)) ^ 2 = μ ^ 2 * L ^ 2 * (finrank ℝ E : ℝ) := by
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [hpow] at hsq
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hdim : d ≤ (d + 3) ^ 3 / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg d, mul_nonneg hd_nn (sq_nonneg d)]
  linarith [mul_le_mul_of_nonneg_left hdim (mul_nonneg (sq_nonneg μ) (sq_nonneg L))]

/-- True gradient norm squared bounded by smoothed gradient norm squared
(Nesterov--Spokoiny, 2017, Lemma 4):
`‖g x‖ ^ 2 ≤ 2 * ‖gaussianSmoothGrad μ g x‖ ^ 2 + μ ^ 2 * L ^ 2 * (finrank ℝ E + 3) ^ 3 / 2`. -/
theorem norm_grad_sq_le_two_mul_gaussianSmoothGrad_sq {L : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L f g) (μ : ℝ) (x : E) :
    ‖g x‖ ^ 2 ≤
      2 * ‖gaussianSmoothGrad μ g x‖ ^ 2 +
        μ ^ 2 * L ^ 2 * ((finrank ℝ E : ℝ) + 3) ^ 3 / 2 := by
  have htri : ‖g x‖ ≤ ‖gaussianSmoothGrad μ g x‖ + ‖gaussianSmoothGrad μ g x - g x‖ := by
    simpa [sub_sub_cancel] using
      norm_sub_le (gaussianSmoothGrad μ g x) (gaussianSmoothGrad μ g x - g x)
  have hsq : ‖g x‖ ^ 2 ≤
      2 * ‖gaussianSmoothGrad μ g x‖ ^ 2 + 2 * ‖gaussianSmoothGrad μ g x - g x‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖gaussianSmoothGrad μ g x‖ - ‖gaussianSmoothGrad μ g x - g x‖)]
  linarith [norm_gaussianSmoothGrad_sub_sq_le_of_hasLipschitzGrad hs μ x]

/-- Nesterov--Spokoiny (2017, Theorem 4) second-moment bound for the forward Gaussian gradient
estimator on any `L`-smooth objective `(f, g)`:
`∫ u, ‖gaussianZOEstimator μ f x u‖ ^ 2 ∂stdGaussian E ≤`
`2 * (finrank ℝ E + 4) * ‖g x‖ ^ 2 + μ ^ 2 * L ^ 2 * (finrank ℝ E + 6) ^ 3 / 2`. -/
theorem integral_norm_gaussianZOEstimator_sq_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L f g) (μ : ℝ) (x : E) :
    ∫ u : E, ‖gaussianZOEstimator μ f x u‖ ^ 2 ∂(stdGaussian E) ≤
      2 * ((finrank ℝ E : ℝ) + 4) * ‖g x‖ ^ 2 +
        μ ^ 2 * L ^ 2 * ((finrank ℝ E : ℝ) + 6) ^ 3 / 2 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp only [gaussianZOEstimator_zero_scale, norm_zero, zero_pow two_ne_zero, integral_zero,
      zero_mul, zero_div, add_zero]
    positivity
  · let A : E → E := fun u ↦ ⟪g x, u⟫ • u
    let B : E → E := fun u ↦ ((f (x + μ • u) - f x) / μ - ⟪g x, u⟫) • u
    have hsplit : ∀ u : E, gaussianZOEstimator μ f x u = A u + B u := fun u ↦ by
      simp only [gaussianZOEstimator_def, A, B, ← add_smul, add_sub_cancel]
    have hpt : ∀ u : E, ‖gaussianZOEstimator μ f x u‖ ^ 2 ≤
        2 * (⟪g x, u⟫ ^ 2 * ‖u‖ ^ 2) + (L ^ 2 * μ ^ 2 / 2) * ‖u‖ ^ 6 := fun u ↦ by
      rw [hsplit u]
      have htri : ‖A u + B u‖ ^ 2 ≤ 2 * ‖A u‖ ^ 2 + 2 * ‖B u‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A u) (B u)) 2
        nlinarith [sq_nonneg (‖A u‖ - ‖B u‖)]
      have hA : ‖A u‖ ^ 2 = ⟪g x, u⟫ ^ 2 * ‖u‖ ^ 2 := by
        simp only [A, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hrem : |(f (x + μ • u) - f x) / μ - ⟪g x, u⟫| ≤ L / 2 * |μ| * ‖u‖ ^ 2 := by
        have hsand := hs.abs_sub_sub_inner_le x (x + μ • u)
        rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs] at hsand
        have hid : (f (x + μ • u) - f x) / μ - ⟪g x, u⟫ =
            (f (x + μ • u) - f x - μ * ⟪g x, u⟫) / μ := by
          field_simp [hμ]
        rw [hid, abs_div]
        refine (div_le_iff₀ (abs_pos.2 hμ)).2 ?_
        have hrhs : L / 2 * |μ| * ‖u‖ ^ 2 * |μ| = L / 2 * (μ ^ 2 * ‖u‖ ^ 2) := by
          rw [← sq_abs μ]; ring
        linarith
      have hB : 2 * ‖B u‖ ^ 2 ≤ (L ^ 2 * μ ^ 2 / 2) * ‖u‖ ^ 6 := by
        rw [show ‖B u‖ ^ 2 = |(f (x + μ • u) - f x) / μ - ⟪g x, u⟫| ^ 2 * ‖u‖ ^ 2 by
          simp only [B, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
        have hrem_sq := pow_le_pow_left₀ (abs_nonneg _) hrem 2
        have hrhs : (L / 2 * |μ| * ‖u‖ ^ 2) ^ 2 = L ^ 2 * μ ^ 2 / 4 * ‖u‖ ^ 4 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
        rw [hrhs] at hrem_sq
        nlinarith [mul_le_mul_of_nonneg_right hrem_sq (sq_nonneg ‖u‖)]
      linarith
    have hint_A : Integrable (fun u : E ↦ ⟪g x, u⟫ ^ 2 * ‖u‖ ^ 2) (stdGaussian E) := by
      have hdom : Integrable (fun u : E ↦ ‖g x‖ ^ 2 * ‖u‖ ^ 4) (stdGaussian E) :=
        (integrable_norm_pow_stdGaussian 4).const_mul _
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hcs : ⟪g x, u⟫ ^ 2 ≤ (‖g x‖ * ‖u‖) ^ 2 := by
        simpa only [← sq_abs ⟪g x, u⟫] using
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (g x) u) 2
      have h4 : ‖u‖ ^ 2 * ‖u‖ ^ 2 = ‖u‖ ^ 4 := by ring
      nlinarith [mul_le_mul_of_nonneg_right hcs (sq_nonneg ‖u‖), h4]
    have hint_rhs : Integrable
        (fun u : E ↦ 2 * (⟪g x, u⟫ ^ 2 * ‖u‖ ^ 2) + (L ^ 2 * μ ^ 2 / 2) * ‖u‖ ^ 6)
        (stdGaussian E) :=
      (hint_A.const_mul 2).add ((integrable_norm_pow_stdGaussian 6).const_mul _)
    calc ∫ u : E, ‖gaussianZOEstimator μ f x u‖ ^ 2 ∂(stdGaussian E)
        ≤ ∫ u : E, (2 * (⟪g x, u⟫ ^ 2 * ‖u‖ ^ 2) + (L ^ 2 * μ ^ 2 / 2) * ‖u‖ ^ 6)
            ∂(stdGaussian E) :=
          integral_mono (integrable_norm_gaussianZOEstimator_sq hs μ x) hint_rhs hpt
      _ = 2 * ((finrank ℝ E : ℝ) + 2) * ‖g x‖ ^ 2 +
            (L ^ 2 * μ ^ 2 / 2) *
              ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) + 2) * ((finrank ℝ E : ℝ) + 4)) := by
          rw [integral_add (hint_A.const_mul 2) ((integrable_norm_pow_stdGaussian 6).const_mul _),
            integral_const_mul, integral_const_mul, integral_inner_sq_mul_norm_sq_stdGaussian,
            integral_norm_pow_six_stdGaussian]
          ring
      _ ≤ 2 * ((finrank ℝ E : ℝ) + 4) * ‖g x‖ ^ 2 +
            μ ^ 2 * L ^ 2 * ((finrank ℝ E : ℝ) + 6) ^ 3 / 2 := by
          set d : ℝ := (finrank ℝ E : ℝ)
          have hd_nn : 0 ≤ d := Nat.cast_nonneg _
          have hdim6 : d * (d + 2) * (d + 4) ≤ (d + 6) ^ 3 := by nlinarith
          have h1 : 2 * (d + 2) * ‖g x‖ ^ 2 ≤ 2 * (d + 4) * ‖g x‖ ^ 2 := by
            nlinarith [sq_nonneg ‖g x‖]
          have h2 : L ^ 2 * μ ^ 2 / 2 * (d * (d + 2) * (d + 4)) ≤
              μ ^ 2 * L ^ 2 * (d + 6) ^ 3 / 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hdim6 (by positivity : 0 ≤ L ^ 2 * μ ^ 2 / 2)]
          linarith

omit [BorelSpace E] in
/-- Gaussian smoothing preserves global `τ`-strong concavity on `Set.univ` whenever all shifted
integrands are integrable with respect to `stdGaussian E`. -/
theorem strongConcaveOn_gaussianSmooth (μ : ℝ) {τ : ℝ} {h : E → ℝ}
    (hconc : StrongConcaveOn univ τ h)
    (hint : ∀ x : E, Integrable (fun u : E ↦ h (x + μ • u)) (stdGaussian E)) :
    StrongConcaveOn univ τ (gaussianSmooth μ h) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hpt : ∀ u : E,
      a * h (x + μ • u) + b * h (y + μ • u) + a * b * (τ / 2) * ‖x - y‖ ^ 2 ≤
        h ((a • x + b • y) + μ • u) := fun u ↦ by
    have hcomb : (a • x + b • y) + μ • u = a • (x + μ • u) + b • (y + μ • u) := by
      have hsmul : a • (μ • u) + b • (μ • u) = μ • u := by rw [← add_smul, hab, one_smul]
      calc (a • x + b • y) + μ • u
          = (a • x + b • y) + (a • (μ • u) + b • (μ • u)) := by rw [hsmul]
        _ = a • (x + μ • u) + b • (y + μ • u) := by rw [smul_add, smul_add]; abel
    have hsub : (x + μ • u) - (y + μ • u) = x - y := add_sub_add_right_eq_sub x y (μ • u)
    have hhc := hconc.2 (mem_univ (x + μ • u)) (mem_univ (y + μ • u)) ha hb hab
    rw [← hcomb, hsub] at hhc
    dsimp only at hhc
    simp only [smul_eq_mul] at hhc
    linarith
  have hint12 : Integrable (fun u : E ↦ a * h (x + μ • u) + b * h (y + μ • u))
      (stdGaussian E) :=
    ((hint x).const_mul a).add ((hint y).const_mul b)
  have hcomb_int : Integrable
      (fun u : E ↦ a * h (x + μ • u) + b * h (y + μ • u) + a * b * (τ / 2) * ‖x - y‖ ^ 2)
      (stdGaussian E) :=
    hint12.add (integrable_const _)
  have hint_eval := integral_mono hcomb_int (hint (a • x + b • y)) hpt
  rw [integral_add hint12 (integrable_const _),
    integral_add ((hint x).const_mul a) ((hint y).const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    at hint_eval
  dsimp only
  simp only [gaussianSmooth_def, smul_eq_mul]
  linarith

/-! ### Nontrivial quadratic non-vacuity and sharpness witness -/

/-- Concrete nontrivial quadratic witness for `gaussianZOEstimator`, Stein unbiasedness, second
moment, and strong concavity preservation: for `q x = -(‖x‖ ^ 2 / 2)` on any `[Nontrivial E]`,
`HasLipschitzGrad 1 q (-id)`, `StrongConcaveOn univ 1 (gaussianSmooth μ q)`, Stein unbiasedness
holds for any `μ ≠ 0`, and `q` attains `‖(-id : E → E) 0‖ = 0` while strictly decreasing away
from `0`. -/
private theorem hasLipschitzGrad_gaussianZOEstimator_witness [Nontrivial E] {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ x : E, x ≠ 0 ∧
      HasLipschitzGrad 1 (fun w : E ↦ -(‖w‖ ^ 2 / 2)) (-id) ∧
      StrongConcaveOn univ 1 (gaussianSmooth μ (fun w : E ↦ -(‖w‖ ^ 2 / 2))) ∧
      (∫ u : E, gaussianZOEstimator μ (fun w : E ↦ -(‖w‖ ^ 2 / 2)) x u ∂(stdGaussian E) =
        gaussianSmoothGrad μ (-id) x) ∧
      ∫ u : E, ‖gaussianZOEstimator μ (fun w : E ↦ -(‖w‖ ^ 2 / 2)) x u‖ ^ 2
        ∂(stdGaussian E) ≤
        2 * ((finrank ℝ E : ℝ) + 4) * ‖(-id : E → E) x‖ ^ 2 +
          μ ^ 2 * 1 ^ 2 * ((finrank ℝ E : ℝ) + 6) ^ 3 / 2 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hs : HasLipschitzGrad 1 (fun w : E ↦ -(‖w‖ ^ 2 / 2)) (-id) := by
    convert (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).neg using 1
  have hconc : StrongConcaveOn univ 1 (fun w : E ↦ -(‖w‖ ^ 2 / 2)) := by
    have hfun : (fun w : E ↦ -(‖w‖ ^ 2 / 2)) = fun v : E ↦ -(1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      ext w; ring
    rw [hfun]
    exact Optimization.strongConcaveOn_neg_half_norm_sq
  have hint : ∀ y : E, Integrable (fun u : E ↦ -(‖y + μ • u‖ ^ 2 / 2)) (stdGaussian E) := by
    intro y
    have hsub : (fun u : E ↦ -(‖y + μ • u‖ ^ 2 / 2)) =
        fun u : E ↦ -(‖y‖ ^ 2 / 2 + μ * ⟪y, u⟫ + μ ^ 2 / 2 * ‖u‖ ^ 2) := by
      ext u
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hsub]
    refine (((integrable_const _).add ?_).add
      ((integrable_norm_pow_stdGaussian 2).const_mul _)).neg
    refine (integrable_norm_stdGaussian.const_mul (|μ| * ‖y‖)).mono'
      (continuous_const.mul (continuous_const.inner continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y u) (abs_nonneg μ)
  exact ⟨x, hx, hs, strongConcaveOn_gaussianSmooth μ hconc hint,
    integral_gaussianZOEstimator_eq_gaussianSmoothGrad hs hμ x,
    integral_norm_gaussianZOEstimator_sq_le hs μ x⟩

end EstimatorCalculus

end PaperLib.Optimization

end
