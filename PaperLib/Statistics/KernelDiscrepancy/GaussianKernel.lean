/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import PaperLib.Probability.Copula.Multivariate.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Distributions.EnergyDistance.Fourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Radial Basis Kernel MMD on Euclidean Space

This module develops the Gaussian radial basis kernel maximum mean discrepancy (MMD) on
`EuclideanSpace ℝ (Fin d)` and establishes its fundamental analytic, Fourier, and copula
properties:

1. **Canonical Euclidean bridge and Gaussian kernel MMD** (`ProbabilityTheory.toEuclidean`,
   `ProbabilityTheory.gaussianMmdSq`, `ProbabilityTheory.gaussianMmd`): continuous linear
   equivalence `(Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)`, lift of `RKHS.gaussianKernel` to
   `RKHS.OfKernel`, feature-map integrability for finite measures, and the double-integral
   energy representation.
2. **Convolution and Fourier representations, characteristicness, and stability**: convolution
   identity, squared mean-function integral, Fourier representation via the Gaussian
   characteristic function, strict characteristicness on Borel probability measures, continuity
   under weak convergence, and Lipschitz stability in inverse-squared bandwidth on bounded-support
   measures.
3. **Exact `[0, 1]` 1D kernel integrals and copula discrepancy**: closed-form normal-CDF
   evaluation of `[0, 1]` kernel integrals and the discrepancy between the Fréchet upper copula
   and independence copula.
4. **Non-vacuity and sharpness witnesses**: explicit closed-form MMD for Dirac measures, strict
   positivity for distinct points at nonzero bandwidth, and collapse of characteristicness at
   `σ = 0`.

## Main declarations

- `ProbabilityTheory.toEuclidean`, `ProbabilityTheory.toEuclidean_def`,
  `ProbabilityTheory.toEuclidean_apply`, `ProbabilityTheory.toEuclidean_symm_apply`,
  `ProbabilityTheory.continuous_toEuclidean`, `ProbabilityTheory.measurable_toEuclidean`,
  `ProbabilityTheory.measurable_toEuclidean_symm`,
  `ProbabilityTheory.volume_preserving_toEuclidean`,
  `ProbabilityTheory.volume_preserving_toEuclidean_symm`
- `ProbabilityTheory.gaussianMmdSq`, `ProbabilityTheory.gaussianMmd`,
  `ProbabilityTheory.gaussianMmdSq_def`, `ProbabilityTheory.gaussianMmd_def`,
  `ProbabilityTheory.gaussianMmdSq_eq_rkhs_mmd_sq`,
  `ProbabilityTheory.gaussianMmdSq_nonneg`, `ProbabilityTheory.gaussianMmdSq_self`,
  `ProbabilityTheory.gaussianMmdSq_comm`, `ProbabilityTheory.gaussianMmd_nonneg`,
  `ProbabilityTheory.gaussianMmd_self`, `ProbabilityTheory.gaussianMmd_comm`,
  `ProbabilityTheory.gaussianMmd_eq_rkhs_mmd`, `ProbabilityTheory.gaussianMmd_triangle`,
  `ProbabilityTheory.integrable_featureMap_gaussianKernel`,
  `ProbabilityTheory.gaussianMmdSq_eq_double_integral`
- `ProbabilityTheory.gaussianKernel_double_conv`,
  `ProbabilityTheory.gaussianMmdSq_eq_integral_sq_mean`
- `ProbabilityTheory.gaussianKernel_eq_fourier`,
  `ProbabilityTheory.gaussianKernel_eq_fourier_real`,
  `ProbabilityTheory.gaussianMmdSq_eq_fourier`, `ProbabilityTheory.gaussianMmdSq_eq_zero_iff`
- `ProbabilityTheory.tendsto_gaussianMmdSq_of_tendsto`,
  `ProbabilityTheory.abs_gaussianMmdSq_sub_le_of_closedBall`,
  `ProbabilityTheory.tendsto_gaussianMmdSq_bandwidth`
- `ProbabilityTheory.gaussianKappa`, `ProbabilityTheory.gaussianKappa_def`,
  `ProbabilityTheory.gaussianLambda`, `ProbabilityTheory.gaussianLambda_def`,
  `ProbabilityTheory.intervalIntegral_gaussianKernel_unitInterval`,
  `ProbabilityTheory.intervalIntegral_intervalIntegral_gaussianKernel_unitInterval`,
  `ProbabilityTheory.gaussianMmdSq_frechetUpper_indep`,
  `ProbabilityTheory.gaussianMmdSq_frechetUpper_indep_pos`
- `ProbabilityTheory.gaussianMmdSq_dirac_dirac`, `ProbabilityTheory.gaussianMmdSq_dirac_ne_pos`,
  `ProbabilityTheory.gaussianMmdSq_zero`, `ProbabilityTheory.exists_prob_ne_gaussianMmdSq_zero`
-/

public section

open Filter Finset MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Canonical Euclidean bridge and Gaussian kernel MMD -/

section EuclideanBridge

/-- Canonical continuous linear equivalence `(Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
noncomputable def toEuclidean (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm

/-- Definitional equation for `ProbabilityTheory.toEuclidean`. -/
theorem toEuclidean_def (d : ℕ) :
    toEuclidean d = (EuclideanSpace.equiv (Fin d) ℝ).symm := by
  rfl

@[simp, grind =]
theorem toEuclidean_apply (d : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    toEuclidean d x i = x i := by
  rfl

@[simp, grind =]
theorem toEuclidean_symm_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (toEuclidean d).symm x i = x i := by
  rfl

/-- Continuity of `toEuclidean d`. -/
theorem continuous_toEuclidean (d : ℕ) : Continuous (toEuclidean d) :=
  (toEuclidean d).continuous

/-- Measurability of `toEuclidean d`. -/
theorem measurable_toEuclidean (d : ℕ) : Measurable (toEuclidean d) :=
  (toEuclidean d).continuous.measurable

/-- Measurability of `(toEuclidean d).symm`. -/
theorem measurable_toEuclidean_symm (d : ℕ) : Measurable (toEuclidean d).symm :=
  (toEuclidean d).symm.continuous.measurable

/-- `(toEuclidean d).symm` preserves Lebesgue measure `volume`. -/
theorem volume_preserving_toEuclidean_symm (d : ℕ) :
    MeasurePreserving (toEuclidean d).symm volume volume := by
  have heq : ⇑(toEuclidean d).symm = @WithLp.ofLp 2 (Fin d → ℝ) := rfl
  rw [heq]
  exact PiLp.volume_preserving_ofLp (Fin d)

/-- `toEuclidean d` preserves Lebesgue measure `volume`. -/
theorem volume_preserving_toEuclidean (d : ℕ) :
    MeasurePreserving (toEuclidean d) volume volume := by
  have heq : ⇑(toEuclidean d) = @WithLp.toLp 2 (Fin d → ℝ) := rfl
  rw [heq]
  exact PiLp.volume_preserving_toLp (Fin d)

private theorem measurableEmbedding_toEuclidean (d : ℕ) :
    MeasurableEmbedding (toEuclidean d) :=
  (toEuclidean d).toHomeomorph.isClosedEmbedding.measurableEmbedding

end EuclideanBridge

section GaussianMmdCore

private theorem gaussianKernel_continuous_left (σ : ℝ) {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      RKHS.gaussianKernel σ p.1 p.2) := by
  simp_rw [RKHS.gaussianKernel_def]
  fun_prop

private theorem fact_posSemidef_gaussianOpKernel (σ : ℝ) (d : ℕ) :
    Fact (RKHS.toOpKernel
      (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ)).PosSemidef :=
  ⟨(RKHS.isPsdKernel_gaussianKernel σ).posSemidef_toOpKernel⟩

/-- Integrability of the canonical Gaussian RKHS feature map for any finite Borel measure on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_featureMap_gaussianKernel (σ : ℝ) {d : ℕ}
    [Fact (RKHS.toOpKernel
      (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ)).PosSemidef]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Integrable (RKHS.featureMap
      (RKHS.OfKernel (RKHS.toOpKernel
        (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ)))) μ := by
  let H := RKHS.OfKernel
    (RKHS.toOpKernel (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ))
  have hcont_feat : Continuous (RKHS.featureMap H) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have htend : Tendsto
        (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * (1 - RKHS.gaussianKernel σ x₀ x))
        (𝓝 x₀) (𝓝 0) := by
      have h0 : (2 : ℝ) * (1 - RKHS.gaussianKernel σ x₀ x₀) = 0 := by
        simp [RKHS.gaussianKernel_self]
      rw [← h0]
      have hc : Continuous (fun x ↦ RKHS.gaussianKernel σ x₀ x) := by
        simp_rw [RKHS.gaussianKernel_def]; fun_prop
      exact (hc.continuousAt.const_sub 1).const_mul 2
    rw [Metric.tendsto_nhds] at htend
    filter_upwards [htend (ε ^ 2) (sq_pos_of_pos hε)] with x hx
    rw [Real.dist_eq, sub_zero] at hx
    have hsq : ‖RKHS.featureMap H x - RKHS.featureMap H x₀‖ ^ 2 =
        2 * (1 - RKHS.gaussianKernel σ x₀ x) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        RKHS.featureMap_inner_featureMap, RKHS.featureMap_inner_featureMap,
        RKHS.featureMap_inner_featureMap, RKHS.featureMap_inner_featureMap]
      simp only [H, RKHS.OfKernel.kernel_ofKernel, RKHS.toOpKernel_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
        RKHS.gaussianKernel_self, RKHS.gaussianKernel_symm σ x x₀]
      ring
    have hnn : 0 ≤ 2 * (1 - RKHS.gaussianKernel σ x₀ x) := by
      linarith [RKHS.gaussianKernel_le_one σ x₀ x]
    rw [abs_of_nonneg hnn] at hx
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq]
    exact (Real.sqrt_lt_sqrt hnn hx).trans_eq (Real.sqrt_sq hε.le)
  refine Integrable.of_bound hcont_feat.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
  intro x
  have h1 : ‖RKHS.featureMap H x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.featureMap_inner_featureMap]
    simp only [H, RKHS.OfKernel.kernel_ofKernel, RKHS.toOpKernel_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
      RKHS.gaussianKernel_self]
  rw [← Real.sqrt_sq (norm_nonneg _), h1, Real.sqrt_one]

/-- Squared maximum mean discrepancy associated with the Gaussian kernel `RKHS.gaussianKernel σ`
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianMmdSq (σ : ℝ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  have : Fact (RKHS.toOpKernel
      (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ)).PosSemidef :=
    ⟨(RKHS.isPsdKernel_gaussianKernel σ).posSemidef_toOpKernel⟩
  RKHS.mmd (RKHS.OfKernel (RKHS.toOpKernel
    (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ))) μ ν ^ 2

/-- Maximum mean discrepancy associated with the Gaussian kernel `RKHS.gaussianKernel σ` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianMmd (σ : ℝ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Real.sqrt (gaussianMmdSq σ μ ν)

/-- Definitional equation for `ProbabilityTheory.gaussianMmdSq`. -/
theorem gaussianMmdSq_def (σ : ℝ) {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianMmdSq σ μ ν =
      have : Fact (RKHS.toOpKernel
          (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ)).PosSemidef :=
        ⟨(RKHS.isPsdKernel_gaussianKernel σ).posSemidef_toOpKernel⟩
      RKHS.mmd (RKHS.OfKernel (RKHS.toOpKernel
        (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ))) μ ν ^ 2 := by
  rfl

/-- Bridge expressing `gaussianMmdSq σ μ ν` as `RKHS.mmd ... μ ν ^ 2` for any `Fact` witness. -/
theorem gaussianMmdSq_eq_rkhs_mmd_sq (σ : ℝ) {d : ℕ}
    [Fact (RKHS.toOpKernel
      (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ)).PosSemidef]
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianMmdSq σ μ ν =
      RKHS.mmd (RKHS.OfKernel (RKHS.toOpKernel
        (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ))) μ ν ^ 2 := by
  rfl

/-- Definitional equation for `ProbabilityTheory.gaussianMmd`. -/
theorem gaussianMmd_def (σ : ℝ) {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianMmd σ μ ν = Real.sqrt (gaussianMmdSq σ μ ν) := by
  rfl

/-- Nonnegativity of `gaussianMmdSq`. -/
theorem gaussianMmdSq_nonneg (σ : ℝ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : 0 ≤ gaussianMmdSq σ μ ν := by
  rw [gaussianMmdSq_def]
  exact sq_nonneg _

/-- Self-discrepancy vanishes: `gaussianMmdSq σ μ μ = 0`. -/
@[simp]
theorem gaussianMmdSq_self (σ : ℝ) {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : gaussianMmdSq σ μ μ = 0 := by
  have := fact_posSemidef_gaussianOpKernel σ d
  simp [gaussianMmdSq_eq_rkhs_mmd_sq]

/-- Symmetry of `gaussianMmdSq`. -/
theorem gaussianMmdSq_comm (σ : ℝ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianMmdSq σ μ ν = gaussianMmdSq σ ν μ := by
  have := fact_posSemidef_gaussianOpKernel σ d
  simp only [gaussianMmdSq_eq_rkhs_mmd_sq, RKHS.mmd_comm]

/-- Nonnegativity of `gaussianMmd`. -/
theorem gaussianMmd_nonneg (σ : ℝ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : 0 ≤ gaussianMmd σ μ ν :=
  Real.sqrt_nonneg _

/-- Self-discrepancy vanishes: `gaussianMmd σ μ μ = 0`. -/
@[simp]
theorem gaussianMmd_self (σ : ℝ) {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : gaussianMmd σ μ μ = 0 := by
  simp [gaussianMmd]

/-- Symmetry of `gaussianMmd`. -/
theorem gaussianMmd_comm (σ : ℝ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianMmd σ μ ν = gaussianMmd σ ν μ := by
  simp [gaussianMmd, gaussianMmdSq_comm]

/-- Bridge identifying `gaussianMmd σ μ ν` with `RKHS.mmd` on the Gaussian `RKHS.OfKernel`. -/
theorem gaussianMmd_eq_rkhs_mmd (σ : ℝ) {d : ℕ}
    [Fact (RKHS.toOpKernel
      (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ)).PosSemidef]
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianMmd σ μ ν =
      RKHS.mmd (RKHS.OfKernel (RKHS.toOpKernel
        (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ))) μ ν := by
  rw [gaussianMmd_def, gaussianMmdSq_eq_rkhs_mmd_sq, Real.sqrt_sq (RKHS.mmd_nonneg _ _)]

/-- Triangle inequality for `gaussianMmd`. -/
theorem gaussianMmd_triangle (σ : ℝ) {d : ℕ}
    (μ ν ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianMmd σ μ ρ ≤ gaussianMmd σ μ ν + gaussianMmd σ ν ρ := by
  have := fact_posSemidef_gaussianOpKernel σ d
  simpa [gaussianMmd_eq_rkhs_mmd] using RKHS.mmd_triangle
    (H := RKHS.OfKernel (RKHS.toOpKernel
      (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ))) μ ν ρ

/-- Double-integral energy identity for `gaussianMmdSq` on finite Borel measures. -/
theorem gaussianMmdSq_eq_double_integral (σ : ℝ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    gaussianMmdSq σ μ ν =
      (∫ y, ∫ x, RKHS.gaussianKernel σ x y ∂μ ∂μ) -
        2 * (∫ y, ∫ x, RKHS.gaussianKernel σ x y ∂μ ∂ν) +
        (∫ y, ∫ x, RKHS.gaussianKernel σ x y ∂ν ∂ν) := by
  have := fact_posSemidef_gaussianOpKernel σ d
  have hμ := integrable_featureMap_gaussianKernel σ μ
  have hν := integrable_featureMap_gaussianKernel σ ν
  rw [gaussianMmdSq_eq_rkhs_mmd_sq, RKHS.mmd_sq_eq_double_integral hμ hν]
  have hkern (x y : EuclideanSpace ℝ (Fin d)) :
      RKHS.kernel (RKHS.OfKernel (RKHS.toOpKernel
        (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ))) x y 1 =
        RKHS.gaussianKernel σ x y := by
    let H := RKHS.OfKernel
      (RKHS.toOpKernel (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin d)) σ))
    change RKHS.kernel H x y 1 = RKHS.gaussianKernel σ x y
    rw [← RKHS.featureMap_inner_featureMap, RKHS.featureMap_def, RKHS.featureMap_def,
      RKHS.inner_kerFun_one_kerFun_one, RKHS.gaussianKernel_symm]
  simp_rw [hkern]

end GaussianMmdCore

/-! ### 2. Convolution, Fourier, characteristicness, and stability -/

section ConvolutionAndFourier

private theorem integrable_gaussianKernel_prod (σ : ℝ) {d : ℕ}
    (α β : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      RKHS.gaussianKernel σ p.1 p.2) (α.prod β) := by
  refine Integrable.of_bound (gaussianKernel_continuous_left σ).aestronglyMeasurable 1 ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (RKHS.gaussianKernel_pos σ p.1 p.2).le]
  exact RKHS.gaussianKernel_le_one σ p.1 p.2

private theorem integrable_gaussianKernel_prod_swap (σ : ℝ) {d : ℕ}
    (α β : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      RKHS.gaussianKernel σ p.2 p.1) (β.prod α) := by
  simpa [RKHS.gaussianKernel_symm] using integrable_gaussianKernel_prod σ β α

private theorem integrable_cexp_neg_mul_sq_norm_complex {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(b : ℂ) * ‖z‖ ^ 2)) volume := by
  have hb' : (0 : ℝ) < (b : ℂ).re := by simpa using hb
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) hb' 0 0

private theorem integrable_exp_neg_mul_sq_norm {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖z‖ ^ 2)) volume := by
  have hre : (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖z‖ ^ 2)) =
      fun z ↦ (Complex.exp (-(b : ℂ) * ‖z‖ ^ 2)).re := by
    ext z
    have h : (-(b : ℂ) * (‖z‖ : ℂ) ^ 2) = ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact hre ▸ Complex.reCLM.integrable_comp (integrable_cexp_neg_mul_sq_norm_complex hb)

private theorem integral_exp_neg_mul_sq_norm {d : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖z‖ ^ 2) = (Real.pi / b) ^ ((d : ℝ) / 2) := by
  have hb' : (0 : ℝ) < (b : ℂ).re := by simpa using hb
  have hcexp := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hb'
  have hint_c := integrable_cexp_neg_mul_sq_norm_complex (d := d) hb
  have hre_int : ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖z‖ ^ 2) =
      (∫ z : EuclideanSpace ℝ (Fin d), Complex.exp (-(b : ℂ) * ‖z‖ ^ 2)).re := by
    change _ = Complex.reCLM (∫ z : EuclideanSpace ℝ (Fin d), Complex.exp (-(b : ℂ) * ‖z‖ ^ 2))
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have h : (-(b : ℂ) * (‖z‖ : ℂ) ^ 2) = ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    change Real.exp (-b * ‖z‖ ^ 2) = (Complex.exp (-(b : ℂ) * ‖z‖ ^ 2)).re
    rw [h, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hre_int, hcexp, finrank_euclideanSpace_fin]
  have harg : ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hcast : ((Real.pi : ℂ) / (b : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.pi / b) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, harg, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le)]
  rw [hcast, Complex.ofReal_re]

/-- Gaussian kernel convolution identity on `EuclideanSpace ℝ (Fin d)`: for `τ > 0`,
`(τ * √(π / 2))⁻¹ ^ d * ∫ w, k_τ(u, w) * k_τ(v, w) dw = k_{√2 * τ}(u, v)`. -/
theorem gaussianKernel_double_conv {τ : ℝ} (hτ : 0 < τ) {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) :
    (τ * √(Real.pi / 2))⁻¹ ^ d *
        ∫ w : EuclideanSpace ℝ (Fin d),
          RKHS.gaussianKernel τ u w * RKHS.gaussianKernel τ v w =
      RKHS.gaussianKernel (√2 * τ) u v := by
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (u + v)
  have hdecomp (w : EuclideanSpace ℝ (Fin d)) :
      ‖u - w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * ‖w - m‖ ^ 2 + (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hker (w : EuclideanSpace ℝ (Fin d)) :
      RKHS.gaussianKernel τ u w * RKHS.gaussianKernel τ v w =
        RKHS.gaussianKernel (√2 * τ) u v * Real.exp (-(2 / τ ^ 2) * ‖w - m‖ ^ 2) := by
    rw [RKHS.gaussianKernel_def, RKHS.gaussianKernel_def, RKHS.gaussianKernel_def,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [show (√2 * τ) ^ 2 = 2 * τ ^ 2 by rw [mul_pow, Real.sq_sqrt (by positivity)]]
    have hsum : -(1 / τ ^ 2) * ‖u - w‖ ^ 2 + -(1 / τ ^ 2) * ‖v - w‖ ^ 2 =
        -(1 / τ ^ 2) * (‖u - w‖ ^ 2 + ‖v - w‖ ^ 2) := by ring
    rw [hsum, hdecomp w]; ring
  simp_rw [hker, integral_const_mul]
  have hshift : ∫ w : EuclideanSpace ℝ (Fin d), Real.exp (-(2 / τ ^ 2) * ‖w - m‖ ^ 2) =
      ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(2 / τ ^ 2) * ‖z‖ ^ 2) := by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(2 / τ ^ 2) * ‖w - m‖ ^ 2)) =
        fun w ↦ (fun z ↦ Real.exp (-(2 / τ ^ 2) * ‖z‖ ^ 2)) (w + (-m)) := by
      ext w; simp [sub_eq_add_neg]
    rw [heq]
    exact integral_add_right_eq_self (fun z : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(2 / τ ^ 2) * ‖z‖ ^ 2)) (-m)
  rw [hshift, integral_exp_neg_mul_sq_norm (by positivity)]
  have hpow : (Real.pi / (2 / τ ^ 2)) ^ ((d : ℝ) / 2) = (τ * √(Real.pi / 2)) ^ d := by
    have hbase : Real.pi / (2 / τ ^ 2) = (τ * √(Real.pi / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    have hbase' : ((τ * √(Real.pi / 2)) ^ 2) ^ ((d : ℝ) / 2) =
        (τ * √(Real.pi / 2)) ^ (d : ℝ) := by
      rw [← Real.rpow_natCast (τ * √(Real.pi / 2)) 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hbase, hbase', Real.rpow_natCast]
  rw [hpow]
  calc (τ * √(Real.pi / 2))⁻¹ ^ d *
        (RKHS.gaussianKernel (√2 * τ) u v * (τ * √(Real.pi / 2)) ^ d)
      = ((τ * √(Real.pi / 2))⁻¹ * (τ * √(Real.pi / 2))) ^ d *
          RKHS.gaussianKernel (√2 * τ) u v := by rw [mul_pow]; ring
    _ = RKHS.gaussianKernel (√2 * τ) u v := by
        rw [inv_mul_cancel₀ (by positivity), one_pow, one_mul]

private theorem integral_gaussianKernel_mul {τ : ℝ} (hτ : 0 < τ) {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ w : EuclideanSpace ℝ (Fin d),
        RKHS.gaussianKernel τ u w * RKHS.gaussianKernel τ v w =
      (τ * √(Real.pi / 2)) ^ d * RKHS.gaussianKernel (√2 * τ) u v := by
  have hc := gaussianKernel_double_conv hτ u v
  calc ∫ w, RKHS.gaussianKernel τ u w * RKHS.gaussianKernel τ v w
      = (τ * √(Real.pi / 2)) ^ d * ((τ * √(Real.pi / 2))⁻¹ ^ d *
          ∫ w, RKHS.gaussianKernel τ u w * RKHS.gaussianKernel τ v w) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]
    _ = (τ * √(Real.pi / 2)) ^ d * RKHS.gaussianKernel (√2 * τ) u v := by rw [hc]

/-- Integral of squared difference of kernel mean functions on `EuclideanSpace ℝ (Fin d)`:
`gaussianMmdSq (√2 * τ) μ ν` equals
`(τ * √(π / 2))⁻¹ ^ d * ∫ w, (∫ u, k_τ(u, w) ∂μ - ∫ v, k_τ(v, w) ∂ν) ^ 2`. -/
theorem gaussianMmdSq_eq_integral_sq_mean {τ : ℝ} (hτ : 0 < τ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    gaussianMmdSq (√2 * τ) μ ν =
      (τ * √(Real.pi / 2))⁻¹ ^ d *
        ∫ w : EuclideanSpace ℝ (Fin d),
          (∫ u, RKHS.gaussianKernel τ u w ∂μ - ∫ v, RKHS.gaussianKernel τ v w ∂ν) ^ 2 := by
  let c := (τ * √(Real.pi / 2))⁻¹ ^ d
  have hint_pair (α β : Measure (EuclideanSpace ℝ (Fin d)))
      [IsFiniteMeasure α] [IsFiniteMeasure β] :
      Integrable (fun p : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        RKHS.gaussianKernel τ p.2.1 p.1 * RKHS.gaussianKernel τ p.2.2 p.1)
        (volume.prod (α.prod β)) := by
    have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        RKHS.gaussianKernel τ p.2.1 p.1 * RKHS.gaussianKernel τ p.2.2 p.1) :=
      ((gaussianKernel_continuous_left τ).measurable.comp
        (measurable_snd.fst.prodMk measurable_fst)).mul
        ((gaussianKernel_continuous_left τ).measurable.comp
          (measurable_snd.snd.prodMk measurable_fst))
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun p ↦ ?_, ?_⟩
    · have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-(1 / τ ^ 2) * ‖p.1 - w‖ ^ 2)) volume := by
        have hit : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
            Real.exp (-(1 / τ ^ 2) * ‖w + (-p.1)‖ ^ 2)) volume :=
          (measurePreserving_add_right volume (-p.1)).integrable_comp_emb
            (measurableEmbedding_addRight (-p.1)) |>.mpr
            (integrable_exp_neg_mul_sq_norm (by positivity))
        have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦
            Real.exp (-(1 / τ ^ 2) * ‖p.1 - w‖ ^ 2)) =
            fun w ↦ Real.exp (-(1 / τ ^ 2) * ‖w + (-p.1)‖ ^ 2) := by
          ext w; rw [norm_sub_rev p.1 w, sub_eq_add_neg]
        exact heq ▸ hit
      refine hdom.mono' (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (RKHS.gaussianKernel_pos τ _ _).le
        (RKHS.gaussianKernel_pos τ _ _).le)]
      calc RKHS.gaussianKernel τ p.1 w * RKHS.gaussianKernel τ p.2 w
          ≤ RKHS.gaussianKernel τ p.1 w * 1 := mul_le_mul_of_nonneg_left
            (RKHS.gaussianKernel_le_one τ _ _) (RKHS.gaussianKernel_pos τ _ _).le
        _ = Real.exp (-(1 / τ ^ 2) * ‖p.1 - w‖ ^ 2) := by rw [mul_one, RKHS.gaussianKernel_def]
    · have hinner (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
          ∫ w : EuclideanSpace ℝ (Fin d),
              ‖RKHS.gaussianKernel τ p.1 w * RKHS.gaussianKernel τ p.2 w‖ ∂volume =
            (τ * √(Real.pi / 2)) ^ d * RKHS.gaussianKernel (√2 * τ) p.1 p.2 := by
        have hnn : ∀ w, ‖RKHS.gaussianKernel τ p.1 w * RKHS.gaussianKernel τ p.2 w‖ =
            RKHS.gaussianKernel τ p.1 w * RKHS.gaussianKernel τ p.2 w := fun w ↦
          Real.norm_of_nonneg (mul_nonneg (RKHS.gaussianKernel_pos τ _ _).le
            (RKHS.gaussianKernel_pos τ _ _).le)
        simp_rw [hnn, integral_gaussianKernel_mul hτ]
      simp_rw [hinner]
      exact (integrable_gaussianKernel_prod (√2 * τ) α β).const_mul _
  have hF_swap (α β : Measure (EuclideanSpace ℝ (Fin d)))
      [IsFiniteMeasure α] [IsFiniteMeasure β] :
      (∫ w : EuclideanSpace ℝ (Fin d),
          (∫ u, RKHS.gaussianKernel τ u w ∂α) * (∫ v, RKHS.gaussianKernel τ v w ∂β)) =
        (τ * √(Real.pi / 2)) ^ d * (∫ v, ∫ u, RKHS.gaussianKernel (√2 * τ) u v ∂α ∂β) := by
    have hprod (w : EuclideanSpace ℝ (Fin d)) :
        (∫ u, RKHS.gaussianKernel τ u w ∂α) * (∫ v, RKHS.gaussianKernel τ v w ∂β) =
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            RKHS.gaussianKernel τ p.1 w * RKHS.gaussianKernel τ p.2 w ∂(α.prod β) :=
      (integral_prod_mul (μ := α) (ν := β)
        (fun u ↦ RKHS.gaussianKernel τ u w) (fun v ↦ RKHS.gaussianKernel τ v w)).symm
    simp_rw [hprod]
    rw [integral_integral_swap (hint_pair α β)]
    simp_rw [integral_gaussianKernel_mul hτ, integral_const_mul]
    congr 1
    exact integral_prod_symm _ (integrable_gaussianKernel_prod (√2 * τ) α β)
  have hint_prod (α β : Measure (EuclideanSpace ℝ (Fin d)))
      [IsFiniteMeasure α] [IsFiniteMeasure β] :
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (∫ u, RKHS.gaussianKernel τ u w ∂α) * (∫ v, RKHS.gaussianKernel τ v w ∂β)) volume := by
    have h := (hint_pair α β).integral_prod_left
    have heq : (fun w ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          RKHS.gaussianKernel τ p.1 w * RKHS.gaussianKernel τ p.2 w ∂(α.prod β)) =
        fun w ↦ (∫ u, RKHS.gaussianKernel τ u w ∂α) * (∫ v, RKHS.gaussianKernel τ v w ∂β) := by
      ext w
      exact integral_prod_mul (μ := α) (ν := β)
        (fun u ↦ RKHS.gaussianKernel τ u w) (fun v ↦ RKHS.gaussianKernel τ v w)
    exact heq ▸ h
  let P₁ := fun w ↦ (∫ u, RKHS.gaussianKernel τ u w ∂μ) * (∫ u, RKHS.gaussianKernel τ u w ∂μ)
  let P₂ := fun w ↦ 2 * ((∫ u, RKHS.gaussianKernel τ u w ∂μ) *
    (∫ v, RKHS.gaussianKernel τ v w ∂ν))
  let P₃ := fun w ↦ (∫ v, RKHS.gaussianKernel τ v w ∂ν) * (∫ v, RKHS.gaussianKernel τ v w ∂ν)
  have hsq_eq : (fun w : EuclideanSpace ℝ (Fin d) ↦
        (∫ u, RKHS.gaussianKernel τ u w ∂μ - ∫ v, RKHS.gaussianKernel τ v w ∂ν) ^ 2) =
      fun w ↦ (P₁ w - P₂ w) + P₃ w := by ext w; dsimp [P₁, P₂, P₃]; ring
  have hP12 : Integrable (fun w ↦ P₁ w - P₂ w) volume :=
    (hint_prod μ μ).sub ((hint_prod μ ν).const_mul 2)
  have hint_sub : ∫ w : EuclideanSpace ℝ (Fin d), ((P₁ w - P₂ w) + P₃ w) =
      (∫ w, P₁ w) - (∫ w, P₂ w) + (∫ w, P₃ w) := by
    rw [integral_add hP12 (hint_prod ν ν),
      integral_sub (hint_prod μ μ) ((hint_prod μ ν).const_mul 2)]
  rw [hsq_eq, hint_sub]
  simp only [P₁, P₂, P₃, integral_const_mul, hF_swap μ μ, hF_swap μ ν, hF_swap ν ν]
  have hinv : c * (τ * √(Real.pi / 2)) ^ d = 1 := by
    dsimp [c]; rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  rw [gaussianMmdSq_eq_double_integral (√2 * τ) μ ν]
  symm
  calc c * ((τ * √(Real.pi / 2)) ^ d * (∫ y, ∫ x, RKHS.gaussianKernel (√2 * τ) x y ∂μ ∂μ) -
          2 * ((τ * √(Real.pi / 2)) ^ d * (∫ y, ∫ x, RKHS.gaussianKernel (√2 * τ) x y ∂μ ∂ν)) +
          (τ * √(Real.pi / 2)) ^ d * (∫ y, ∫ x, RKHS.gaussianKernel (√2 * τ) x y ∂ν ∂ν))
      = (c * (τ * √(Real.pi / 2)) ^ d) *
          ((∫ y, ∫ x, RKHS.gaussianKernel (√2 * τ) x y ∂μ ∂μ) -
            2 * (∫ y, ∫ x, RKHS.gaussianKernel (√2 * τ) x y ∂μ ∂ν) +
            (∫ y, ∫ x, RKHS.gaussianKernel (√2 * τ) x y ∂ν ∂ν)) := by ring
    _ = _ := by rw [hinv, one_mul]

/-- Fourier integral representation of the Gaussian kernel on `EuclideanSpace ℝ (Fin d)`. -/
theorem gaussianKernel_eq_fourier {τ : ℝ} (hτ : 0 < τ) {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    (RKHS.gaussianKernel τ x y : ℂ) =
      ((τ / (2 * √Real.pi)) ^ d : ℂ) *
        ∫ w : EuclideanSpace ℝ (Fin d),
          Complex.exp (⟪x - y, w⟫_ℝ * Complex.I) *
            (Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) : ℝ) := by
  have hb : (0 : ℝ) < (τ ^ 2 / 4 : ℂ).re := by
    rw [show (τ ^ 2 / 4 : ℂ) = ((τ ^ 2 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    positivity
  have hgf := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin d) (b := (τ ^ 2 / 4 : ℂ)) hb Complex.I (x - y)
  have hint_eq : (∫ w : EuclideanSpace ℝ (Fin d),
        Complex.exp (⟪x - y, w⟫_ℝ * Complex.I) * (Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) : ℝ)) =
      ∫ w : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(τ ^ 2 / 4 : ℂ) * ‖w‖ ^ 2 + Complex.I * ⟪x - y, w⟫) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hint_eq, hgf, Fintype.card_fin]
  have hbase : (Real.pi : ℂ) / (τ ^ 2 / 4 : ℂ) = ((2 * √Real.pi / τ : ℝ) : ℂ) ^ 2 := by
    have hre : Real.pi / (τ ^ 2 / 4) = (2 * √Real.pi / τ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp; ring
    exact_mod_cast hre
  have hcpow : (((2 * √Real.pi / τ : ℝ) : ℂ) ^ 2) ^ ((d : ℂ) / 2) =
      (((2 * √Real.pi / τ) ^ d : ℝ) : ℂ) := by
    have harg : ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [← Complex.ofReal_pow, harg, ← Complex.ofReal_cpow (by positivity)]
    have hbase' : ((2 * √Real.pi / τ) ^ 2 : ℝ) = (2 * √Real.pi / τ) ^ (2 : ℝ) := by norm_cast
    rw [hbase', ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  have hpref : ((τ / (2 * √Real.pi)) ^ d : ℂ) * (((2 * √Real.pi / τ) ^ d : ℝ) : ℂ) = 1 := by
    have hr : (τ / (2 * √Real.pi)) ^ d * (2 * √Real.pi / τ) ^ d = 1 := by
      rw [← mul_pow]
      have hm : τ / (2 * √Real.pi) * (2 * √Real.pi / τ) = 1 := by field_simp
      rw [hm, one_pow]
    exact_mod_cast hr
  rw [hbase, hcpow, ← mul_assoc, hpref, one_mul, RKHS.gaussianKernel_def, Complex.ofReal_exp]
  congr 1; simp only [Complex.I_sq]; push_cast; field_simp

/-- Real cosine Fourier integral representation of `RKHS.gaussianKernel τ x y` for `τ > 0`. -/
theorem gaussianKernel_eq_fourier_real {τ : ℝ} (hτ : 0 < τ) {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    RKHS.gaussianKernel τ x y =
      (τ / (2 * √Real.pi)) ^ d *
        ∫ w : EuclideanSpace ℝ (Fin d),
          Real.cos ⟪x - y, w⟫_ℝ * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) := by
  have hc := gaussianKernel_eq_fourier hτ x y
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (⟪x - y, w⟫_ℝ * Complex.I) * (Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) : ℝ))
      volume := by
    refine (integrable_exp_neg_mul_sq_norm (d := d) (b := τ ^ 2 / 4) (by positivity)).mono'
      (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (⟪x - y, w⟫_ℝ * Complex.I) *
          (Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) : ℝ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le])
  have hre := congrArg Complex.re hc
  simp only [Complex.ofReal_re] at hre
  have hcast : ((τ / (2 * √Real.pi)) ^ d : ℂ) = (((τ / (2 * √Real.pi)) ^ d : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul] at hre
  have hint_re : (∫ w : EuclideanSpace ℝ (Fin d),
        Complex.exp (⟪x - y, w⟫_ℝ * Complex.I) * (Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) : ℝ)).re =
      ∫ w : EuclideanSpace ℝ (Fin d),
        Real.cos ⟪x - y, w⟫_ℝ * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) := by
    change Complex.reCLM _ = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    change (Complex.exp (⟪x - y, w⟫_ℝ * Complex.I) *
        ((Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) : ℝ) : ℂ)).re =
      Real.cos ⟪x - y, w⟫_ℝ * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  exact hint_re ▸ hre

/-- Fourier representation of `gaussianMmdSq τ μ ν` for Borel probability measures on
`EuclideanSpace ℝ (Fin d)`. -/
theorem gaussianMmdSq_eq_fourier {τ : ℝ} (hτ : 0 < τ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    gaussianMmdSq τ μ ν =
      (τ / (2 * √Real.pi)) ^ d *
        ∫ w : EuclideanSpace ℝ (Fin d),
          ‖charFun μ w - charFun ν w‖ ^ 2 * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) := by
  have hint_w : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) volume :=
    integrable_exp_neg_mul_sq_norm (by positivity)
  let F : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun z ↦ (1 - Real.cos ⟪z.1, z.2.1 - z.2.2⟫_ℝ) * Real.exp (-(τ ^ 2 / 4) * ‖z.1‖ ^ 2)
  have hF_int (α β : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
      Integrable F (volume.prod (α.prod β)) := by
    refine ((hint_w.const_mul 2).comp_fst (μ := volume) (ν := α.prod β)).mono'
      (by fun_prop : Continuous F).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc ‖1 - Real.cos ⟪z.1, z.2.1 - z.2.2⟫_ℝ‖
        ≤ ‖(1 : ℝ)‖ + ‖Real.cos ⟪z.1, z.2.1 - z.2.2⟫_ℝ‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (by norm_num) (by simpa using Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hcos_pair (α β : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
      (∫ w : EuclideanSpace ℝ (Fin d),
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 - Real.cos ⟪w, p.1 - p.2⟫_ℝ) ∂(α.prod β)) *
          Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) =
        (∫ w : EuclideanSpace ℝ (Fin d), Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) -
          (2 * √Real.pi / τ) ^ d *
            ∫ y, ∫ x, RKHS.gaussianKernel τ x y ∂α ∂β := by
    have hleft : (∫ w, (∫ p, (1 - Real.cos ⟪w, p.1 - p.2⟫_ℝ) ∂(α.prod β)) *
          Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) = ∫ z, F z ∂(volume.prod (α.prod β)) := by
      rw [integral_prod _ (hF_int α β)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      simp [F, integral_mul_const]
    rw [hleft, integral_prod_symm _ (hF_int α β)]
    have hinner (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
        ∫ w : EuclideanSpace ℝ (Fin d), F (w, p) =
          (∫ w : EuclideanSpace ℝ (Fin d), Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) -
            (2 * √Real.pi / τ) ^ d * RKHS.gaussianKernel τ p.1 p.2 := by
      have hsub : (fun w ↦ F (w, p)) = fun w ↦ Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) -
          Real.cos ⟪p.1 - p.2, w⟫_ℝ * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) := by
        ext w; simp [F, real_inner_comm w (p.1 - p.2), sub_mul]
      have hcos_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          Real.cos ⟪p.1 - p.2, w⟫_ℝ * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) volume :=
        hint_w.mono' (by fun_prop) (Filter.Eventually.of_forall fun w ↦ by
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (by simpa using Real.abs_cos_le_one _))
      rw [hsub, integral_sub hint_w hcos_int]
      congr 1
      calc ∫ w, Real.cos ⟪p.1 - p.2, w⟫_ℝ * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)
          = (2 * √Real.pi / τ) ^ d * ((τ / (2 * √Real.pi)) ^ d *
              ∫ w, Real.cos ⟪p.1 - p.2, w⟫_ℝ * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) := by
            rw [← mul_assoc, ← mul_pow, show (2 * √Real.pi / τ) * (τ / (2 * √Real.pi)) = 1
              by field_simp, one_pow, one_mul]
        _ = (2 * √Real.pi / τ) ^ d * RKHS.gaussianKernel τ p.1 p.2 := by
            rw [← gaussianKernel_eq_fourier_real hτ p.1 p.2]
    simp_rw [hinner]
    rw [integral_sub (integrable_const _)
        ((integrable_gaussianKernel_prod τ α β).const_mul ((2 * √Real.pi / τ) ^ d)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    congr 2; exact integral_prod_symm _ (integrable_gaussianKernel_prod τ α β)
  have hint_fn (α β : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 - Real.cos ⟪w, p.1 - p.2⟫_ℝ) ∂(α.prod β)) *
        Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) volume := by
    have heq : (fun w ↦ ∫ p, F (w, p) ∂(α.prod β)) = fun w ↦
        (∫ p, (1 - Real.cos ⟪w, p.1 - p.2⟫_ℝ) ∂(α.prod β)) *
          Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) := by
      ext w; simp [F, integral_mul_const]
    exact heq ▸ (hF_int α β).integral_prod_left
  let G₁ := fun w ↦ 2 * ((∫ p, (1 - Real.cos ⟪w, p.1 - p.2⟫_ℝ) ∂(μ.prod ν)) *
    Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2))
  let G₂ := fun w ↦ (∫ p, (1 - Real.cos ⟪w, p.1 - p.2⟫_ℝ) ∂(μ.prod μ)) *
    Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)
  let G₃ := fun w ↦ (∫ p, (1 - Real.cos ⟪w, p.1 - p.2⟫_ℝ) ∂(ν.prod ν)) *
    Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)
  have hchar_eq : (fun w : EuclideanSpace ℝ (Fin d) ↦
        ‖charFun μ w - charFun ν w‖ ^ 2 * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) =
      fun w ↦ (G₁ w - G₂ w) - G₃ w := by
    ext w; rw [norm_charFun_sub_sq_eq_integral μ ν w]; dsimp [G₁, G₂, G₃]; ring
  have hG12 : Integrable (fun w ↦ G₁ w - G₂ w) volume :=
    ((hint_fn μ ν).const_mul 2).sub (hint_fn μ μ)
  rw [hchar_eq, integral_sub hG12 (hint_fn ν ν),
    integral_sub ((hint_fn μ ν).const_mul 2) (hint_fn μ μ)]
  simp only [integral_const_mul, hcos_pair μ ν, hcos_pair μ μ, hcos_pair ν ν]
  have hinv : (τ / (2 * √Real.pi)) ^ d * (2 * √Real.pi / τ) ^ d = 1 := by
    rw [← mul_pow, show τ / (2 * √Real.pi) * (2 * √Real.pi / τ) = 1 by field_simp, one_pow]
  rw [gaussianMmdSq_eq_double_integral τ μ ν]
  symm
  calc (τ / (2 * √Real.pi)) ^ d *
        (2 * ((∫ w, Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) -
          (2 * √Real.pi / τ) ^ d * ∫ y, ∫ x, RKHS.gaussianKernel τ x y ∂μ ∂ν) -
          ((∫ w, Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) -
            (2 * √Real.pi / τ) ^ d * ∫ y, ∫ x, RKHS.gaussianKernel τ x y ∂μ ∂μ) -
          ((∫ w, Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) -
            (2 * √Real.pi / τ) ^ d * ∫ y, ∫ x, RKHS.gaussianKernel τ x y ∂ν ∂ν))
      = ((τ / (2 * √Real.pi)) ^ d * (2 * √Real.pi / τ) ^ d) *
          ((∫ y, ∫ x, RKHS.gaussianKernel τ x y ∂μ ∂μ) -
            2 * (∫ y, ∫ x, RKHS.gaussianKernel τ x y ∂μ ∂ν) +
            (∫ y, ∫ x, RKHS.gaussianKernel τ x y ∂ν ∂ν)) := by ring
    _ = _ := by rw [hinv, one_mul]

private theorem norm_charFun_sub_sq_mul_exp_le {d : ℕ} {τ : ℝ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖‖charFun μ w - charFun ν w‖ ^ 2 * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)‖ ≤
      4 * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) := by
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hbd : ‖charFun μ w - charFun ν w‖ ≤ 2 := by
    calc ‖charFun μ w - charFun ν w‖
        ≤ ‖charFun μ w‖ + ‖charFun ν w‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one w) (norm_charFun_le_one w)
      _ = 2 := by norm_num
  nlinarith [norm_nonneg (charFun μ w - charFun ν w)]

private theorem integrable_norm_charFun_sub_sq_mul_exp {τ : ℝ} (hτ : 0 < τ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖charFun μ w - charFun ν w‖ ^ 2 * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) volume := by
  have h1 : Continuous (charFun μ) := continuous_charFun
  have h2 : Continuous (charFun ν) := continuous_charFun
  refine ((integrable_exp_neg_mul_sq_norm (d := d) (b := τ ^ 2 / 4) (by positivity)).const_mul
    4).mono' (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖charFun μ w - charFun ν w‖ ^ 2 * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_charFun_sub_sq_mul_exp_le μ ν))

/-- Characteristicness of the Gaussian kernel on `EuclideanSpace ℝ (Fin d)`: for `τ > 0` and
Borel probability measures `μ, ν`, `gaussianMmdSq τ μ ν = 0 ↔ μ = ν`. -/
theorem gaussianMmdSq_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    gaussianMmdSq τ μ ν = 0 ↔ μ = ν := by
  constructor
  · intro hzero
    rw [gaussianMmdSq_eq_fourier hτ μ ν] at hzero
    have hint_zero : ∫ w : EuclideanSpace ℝ (Fin d),
        ‖charFun μ w - charFun ν w‖ ^ 2 * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by positivity : (τ / (2 * √Real.pi)) ^ d ≠ 0)
    have hae : (fun w : EuclideanSpace ℝ (Fin d) ↦
        ‖charFun μ w - charFun ν w‖ ^ 2 * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun w ↦ mul_nonneg (sq_nonneg _)
        (Real.exp_pos _).le) (integrable_norm_charFun_sub_sq_mul_exp hτ μ ν)).mp hint_zero
    have h1 : Continuous (charFun μ) := continuous_charFun
    have h2 : Continuous (charFun ν) := continuous_charFun
    have hall : (fun w : EuclideanSpace ℝ (Fin d) ↦
        ‖charFun μ w - charFun ν w‖ ^ 2 * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2)) = 0 :=
      Measure.eq_of_ae_eq hae (by fun_prop) continuous_zero
    have hcf : charFun μ = charFun ν := by
      ext w
      have hw := congrFun hall w
      simp only [Pi.zero_apply, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hw
      exact hw.resolve_right (Real.exp_pos _).ne'
    exact Measure.ext_of_charFun hcf
  · rintro rfl; exact gaussianMmdSq_self τ μ

/-- Continuity of `gaussianMmdSq τ` under weak convergence of Borel probability measures on
`EuclideanSpace ℝ (Fin d)`. -/
theorem tendsto_gaussianMmdSq_of_tendsto {τ : ℝ} (hτ : 0 < τ) {d : ℕ}
    {μs νs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν)) :
    Tendsto (fun n ↦ gaussianMmdSq τ (μs n : Measure (EuclideanSpace ℝ (Fin d)))
      (νs n : Measure (EuclideanSpace ℝ (Fin d)))) atTop
      (𝓝 (gaussianMmdSq τ (μ : Measure (EuclideanSpace ℝ (Fin d)))
        (ν : Measure (EuclideanSpace ℝ (Fin d))))) := by
  have hμ_cf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun).mp hμ
  have hν_cf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun).mp hν
  simp_rw [gaussianMmdSq_eq_fourier hτ]
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
    (fun w : EuclideanSpace ℝ (Fin d) ↦ 4 * Real.exp (-(τ ^ 2 / 4) * ‖w‖ ^ 2))
    (fun n ↦ (integrable_norm_charFun_sub_sq_mul_exp hτ _ _).aestronglyMeasurable)
    ((integrable_exp_neg_mul_sq_norm (d := d) (b := τ ^ 2 / 4) (by positivity)).const_mul 4)
    (fun n ↦ Filter.Eventually.of_forall (norm_charFun_sub_sq_mul_exp_le _ _))
    (Filter.Eventually.of_forall fun w ↦ (((hμ_cf w).sub (hν_cf w)).norm.pow 2).mul_const _))

private theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hdiff : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := fun x ↦ by
    simpa using ((hasDerivAt_id x).neg).exp
  have hlip := (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_deriv_le (C := 1)
    (fun x _ ↦ (hdiff x).differentiableAt)
    (fun x hx ↦ by
      rw [(hdiff x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, norm_neg,
        Real.norm_of_nonneg (Real.exp_pos _).le, NNReal.coe_one, Real.exp_le_one_iff]
      exact neg_nonpos.mpr hx)
  simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hlip.dist_le_mul a ha b hb

/-- Quantitative bandwidth-perturbation bound on bounded-support probability measures:
if `μ, ν` are probability measures supported almost everywhere in `Metric.closedBall 0 R`, then
`|gaussianMmdSq τ₁ μ ν - gaussianMmdSq τ₂ μ ν| ≤ 16 * R ^ 2 * |(τ₁ ^ 2)⁻¹ - (τ₂ ^ 2)⁻¹|`. -/
theorem abs_gaussianMmdSq_sub_le_of_closedBall {τ₁ τ₂ R : ℝ} {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hν : ∀ᵐ y ∂ν, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    |gaussianMmdSq τ₁ μ ν - gaussianMmdSq τ₂ μ ν| ≤
      16 * R ^ 2 * |(τ₁ ^ 2)⁻¹ - (τ₂ ^ 2)⁻¹| := by
  have hpair (α β : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure α] [IsProbabilityMeasure β]
      (hα : ∀ᵐ x ∂α, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (hβ : ∀ᵐ y ∂β, y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
      |(∫ y, ∫ x, RKHS.gaussianKernel τ₁ x y ∂α ∂β) -
          (∫ y, ∫ x, RKHS.gaussianKernel τ₂ x y ∂α ∂β)| ≤
        4 * R ^ 2 * |(τ₁ ^ 2)⁻¹ - (τ₂ ^ 2)⁻¹| := by
    have hprod_mem : ∀ᵐ p ∂(β.prod α),
        p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∧
          p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      (Measure.ae_prod_iff_ae_ae
        ((measurableSet_closedBall.preimage measurable_fst).inter
          (measurableSet_closedBall.preimage measurable_snd))).mpr
        (by filter_upwards [hβ] with y hy; filter_upwards [hα] with x hx; exact ⟨hy, hx⟩)
    have h1 := integrable_gaussianKernel_prod_swap τ₁ α β
    have h2 := integrable_gaussianKernel_prod_swap τ₂ α β
    rw [← integral_prod _ h1, ← integral_prod _ h2, ← integral_sub h1 h2, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖RKHS.gaussianKernel τ₁ p.2 p.1 - RKHS.gaussianKernel τ₂ p.2 p.1‖ ∂(β.prod α) ≤
        ∫ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (4 * R ^ 2 * |(τ₁ ^ 2)⁻¹ - (τ₂ ^ 2)⁻¹| : ℝ) ∂(β.prod α) := by
      refine integral_mono_ae (h1.sub h2).norm (integrable_const _) ?_
      filter_upwards [hprod_mem] with p ⟨hp1, hp2⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hp1 hp2
      have hdist : ‖p.2 - p.1‖ ≤ 2 * R := by
        calc ‖p.2 - p.1‖ ≤ ‖p.2‖ + ‖p.1‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hp2 hp1
          _ = 2 * R := by ring
      have hdist_sq : ‖p.2 - p.1‖ ^ 2 ≤ 4 * R ^ 2 := by
        have h0 : 0 ≤ ‖p.2 - p.1‖ := norm_nonneg _
        nlinarith
      rw [Real.norm_eq_abs, RKHS.gaussianKernel_def, RKHS.gaussianKernel_def,
        show -(1 / τ₁ ^ 2) * ‖p.2 - p.1‖ ^ 2 = -((τ₁ ^ 2)⁻¹ * ‖p.2 - p.1‖ ^ 2) by ring,
        show -(1 / τ₂ ^ 2) * ‖p.2 - p.1‖ ^ 2 = -((τ₂ ^ 2)⁻¹ * ‖p.2 - p.1‖ ^ 2) by ring]
      calc |Real.exp (-((τ₁ ^ 2)⁻¹ * ‖p.2 - p.1‖ ^ 2)) -
            Real.exp (-((τ₂ ^ 2)⁻¹ * ‖p.2 - p.1‖ ^ 2))|
          ≤ |(τ₁ ^ 2)⁻¹ * ‖p.2 - p.1‖ ^ 2 - (τ₂ ^ 2)⁻¹ * ‖p.2 - p.1‖ ^ 2| :=
            abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)
        _ = ‖p.2 - p.1‖ ^ 2 * |(τ₁ ^ 2)⁻¹ - (τ₂ ^ 2)⁻¹| := by
            rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖p.2 - p.1‖), mul_comm]
        _ ≤ 4 * R ^ 2 * |(τ₁ ^ 2)⁻¹ - (τ₂ ^ 2)⁻¹| :=
            mul_le_mul_of_nonneg_right hdist_sq (abs_nonneg _)
    simpa using hmono
  rw [gaussianMmdSq_eq_double_integral τ₁ μ ν, gaussianMmdSq_eq_double_integral τ₂ μ ν]
  set A₁ := ∫ y, ∫ x, RKHS.gaussianKernel τ₁ x y ∂μ ∂μ
  set B₁ := ∫ y, ∫ x, RKHS.gaussianKernel τ₁ x y ∂μ ∂ν
  set C₁ := ∫ y, ∫ x, RKHS.gaussianKernel τ₁ x y ∂ν ∂ν
  set A₂ := ∫ y, ∫ x, RKHS.gaussianKernel τ₂ x y ∂μ ∂μ
  set B₂ := ∫ y, ∫ x, RKHS.gaussianKernel τ₂ x y ∂μ ∂ν
  set C₂ := ∫ y, ∫ x, RKHS.gaussianKernel τ₂ x y ∂ν ∂ν
  have hA := hpair μ μ hμ hμ
  have hB := hpair μ ν hμ hν
  have hC := hpair ν ν hν hν
  have h1 := abs_add_le ((A₁ - A₂) + -(2 * (B₁ - B₂))) (C₁ - C₂)
  have h2 := abs_add_le (A₁ - A₂) (-(2 * (B₁ - B₂)))
  have h3 : |-(2 * (B₁ - B₂))| = 2 * |B₁ - B₂| := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num)]
  have heq : (A₁ - 2 * B₁ + C₁) - (A₂ - 2 * B₂ + C₂) =
      (A₁ - A₂) + -(2 * (B₁ - B₂)) + (C₁ - C₂) := by ring
  rw [heq]
  linarith

/-- Uniform bandwidth continuity on bounded-support probability measures: if `τ → τ₀ > 0` along
a filter `l`, then `|gaussianMmdSq (τ i) (μs i) (νs i) - gaussianMmdSq τ₀ (μs i) (νs i)| → 0`. -/
theorem tendsto_gaussianMmdSq_bandwidth {ι : Type*} {l : Filter ι} {τ : ι → ℝ} {τ₀ R : ℝ}
    (hτ₀ : 0 < τ₀) (hτ : Tendsto τ l (𝓝 τ₀)) {d : ℕ}
    (μs νs : ι → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (μs i)] [∀ i, IsProbabilityMeasure (νs i)]
    (hμ : ∀ i, ∀ᵐ x ∂(μs i), x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hν : ∀ i, ∀ᵐ y ∂(νs i), y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    Tendsto (fun i ↦ |gaussianMmdSq (τ i) (μs i) (νs i) - gaussianMmdSq τ₀ (μs i) (νs i)|)
      l (𝓝 0) := by
  have hinv : Tendsto (fun i ↦ |(τ i ^ 2)⁻¹ - (τ₀ ^ 2)⁻¹|) l (𝓝 0) := by
    have ht : Tendsto (fun i ↦ (τ i ^ 2)⁻¹) l (𝓝 (τ₀ ^ 2)⁻¹) :=
      (hτ.pow 2).inv₀ (pow_ne_zero 2 hτ₀.ne')
    have h0 : |(τ₀ ^ 2)⁻¹ - (τ₀ ^ 2)⁻¹| = 0 := by simp
    exact h0 ▸ (ht.sub_const (τ₀ ^ 2)⁻¹).abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hinv.const_mul (16 * R ^ 2)) (fun _ ↦ abs_nonneg _)
    (fun i ↦ abs_gaussianMmdSq_sub_le_of_closedBall (μs i) (νs i) (hμ i) (hν i))

end ConvolutionAndFourier

/-! ### 3. Exact `[0, 1]` 1D kernel integrals and copula discrepancy formula -/

section UnitIntervalAndCopula

/-- Closed-form double unit-interval integral of the 1D Gaussian kernel:
`κ(σ) = √(2π) σ (2 Φ(1/σ) - 1) - 2 σ^2 (1 - exp(-1/(2σ^2)))`. -/
noncomputable def gaussianKappa (σ : ℝ) : ℝ :=
  √(2 * Real.pi) * σ * (2 * cdf (gaussianReal 0 1) (1 / σ) - 1) -
    2 * σ ^ 2 * (1 - Real.exp (-1 / (2 * σ ^ 2)))

/-- Definitional equation for `ProbabilityTheory.gaussianKappa`. -/
theorem gaussianKappa_def (σ : ℝ) :
    gaussianKappa σ =
      √(2 * Real.pi) * σ * (2 * cdf (gaussianReal 0 1) (1 / σ) - 1) -
        2 * σ ^ 2 * (1 - Real.exp (-1 / (2 * σ ^ 2))) := by
  rfl

/-- Closed-form single unit-interval integral of the 1D Gaussian kernel:
`λ(x, σ) = √(2π) σ (Φ(x/σ) + Φ((1 - x)/σ) - 1)`. -/
noncomputable def gaussianLambda (x σ : ℝ) : ℝ :=
  √(2 * Real.pi) * σ *
    (cdf (gaussianReal 0 1) (x / σ) + cdf (gaussianReal 0 1) ((1 - x) / σ) - 1)

/-- Definitional equation for `ProbabilityTheory.gaussianLambda`. -/
theorem gaussianLambda_def (x σ : ℝ) :
    gaussianLambda x σ =
      √(2 * Real.pi) * σ *
        (cdf (gaussianReal 0 1) (x / σ) + cdf (gaussianReal 0 1) ((1 - x) / σ) - 1) := by
  rfl

/-- Exact single `[0, 1]` integral of the 1D Gaussian kernel `exp (-(x - v)^2 / (2σ^2))`. -/
theorem intervalIntegral_gaussianKernel_unitInterval {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ v in (0 : ℝ)..1, Real.exp (-(x - v) ^ 2 / (2 * σ ^ 2)) = gaussianLambda x σ := by
  let v₀ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hpdf (t : ℝ) :
      Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)) =
        √(2 * Real.pi) * σ * gaussianPDFReal x v₀ t := by
    rw [gaussianPDFReal_def]
    have hsqrt : √(2 * Real.pi * (v₀ : ℝ)) = √(2 * Real.pi) * σ := by
      change √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    change Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)) = √(2 * Real.pi) * σ *
      ((√(2 * Real.pi * (v₀ : ℝ)))⁻¹ * Real.exp (-(t - x) ^ 2 / (2 * (v₀ : ℝ))))
    rw [hsqrt, show (t - x) ^ 2 = (x - t) ^ 2 by ring]
    change Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)) = √(2 * Real.pi) * σ *
      ((√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)))
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  simp_rw [hpdf, intervalIntegral.integral_const_mul]
  rw [TauCeti.Probability.intervalIntegral_gaussianPDFReal x (v := v₀) 0 1]
  have hsqrt2 : √(2 * (v₀ : ℝ)) = √2 * σ := by
    change √(2 * σ ^ 2) = √2 * σ
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
  rw [hsqrt2, zero_sub, neg_div, TauCeti.Real.erf_neg, sub_neg_eq_add,
    gaussianLambda_def, TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  congr 1
  rw [show x / σ / √2 = x / (√2 * σ) by ring,
    show (1 - x) / σ / √2 = (1 - x) / (√2 * σ) by ring]
  ring

/-- Exact double `[0, 1] × [0, 1]` integral of the 1D Gaussian kernel
`exp (-(u - v)^2 / (2σ^2))`. -/
theorem intervalIntegral_intervalIntegral_gaussianKernel_unitInterval
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, Real.exp (-(u - v) ^ 2 / (2 * σ ^ 2)) =
      gaussianKappa σ := by
  simp_rw [intervalIntegral_gaussianKernel_unitInterval hσ, gaussianLambda_def,
    intervalIntegral.integral_const_mul]
  have hcont_cdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  let g₁ := fun u : ℝ ↦ cdf (gaussianReal 0 1) (u / σ)
  let g₂ := fun u : ℝ ↦ cdf (gaussianReal 0 1) ((1 - u) / σ)
  have hi1 : IntervalIntegrable g₁ volume 0 1 :=
    (hcont_cdf.comp (continuous_id.div_const σ)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable g₂ volume 0 1 :=
    (hcont_cdf.comp ((continuous_const.sub continuous_id).div_const σ)).intervalIntegrable 0 1
  have hsplit : ∫ u in (0 : ℝ)..1, (g₁ u + g₂ u - 1) =
      (∫ u in (0 : ℝ)..1, g₁ u) + (∫ u in (0 : ℝ)..1, g₂ u) - ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    rw [intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
      intervalIntegral.integral_add hi1 hi2]
  have hsymm : ∫ u in (0 : ℝ)..1, g₂ u = ∫ u in (0 : ℝ)..1, g₁ u := by
    convert (intervalIntegral.integral_comp_sub_left g₁ 1) using 2 <;> norm_num
  let F : ℝ → ℝ := fun u ↦ u * cdf (gaussianReal 0 1) (u / σ) +
    (σ / √(2 * Real.pi)) * Real.exp (-u ^ 2 / (2 * σ ^ 2))
  have hderiv : ∀ u : ℝ, HasDerivAt F (g₁ u) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (t / σ))
        (gaussianPDFReal 0 1 (u / σ) * (1 / σ)) u := by
      have hc := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (u / σ)).comp u
        ((hasDerivAt_id u).div_const σ)
      simpa [Function.comp_def] using hc
    have h3 : HasDerivAt (fun t : ℝ ↦ (σ / √(2 * Real.pi)) * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
        ((σ / √(2 * Real.pi)) *
          (Real.exp (-u ^ 2 / (2 * σ ^ 2)) * (-((2 : ℕ) * u ^ (2 - 1)) / (2 * σ ^ 2)))) u :=
      (((hasDerivAt_pow 2 u).neg.div_const (2 * σ ^ 2)).exp).const_mul _
    have hsum := ((hasDerivAt_id u).mul h1).add h3
    have hcancel : 1 * cdf (gaussianReal 0 1) (u / σ) +
          u * (gaussianPDFReal 0 1 (u / σ) * (1 / σ)) +
          (σ / √(2 * Real.pi)) *
            (Real.exp (-u ^ 2 / (2 * σ ^ 2)) * (-((2 : ℕ) * u ^ (2 - 1)) / (2 * σ ^ 2))) =
          g₁ u := by
      dsimp [g₁]
      rw [gaussianPDFReal_def]
      have h1_coe : ((1 : ℝ≥0) : ℝ) = 1 := rfl
      simp only [h1_coe, mul_one, sub_zero, pow_one]
      norm_num
      rw [show -(u / σ) ^ 2 / 2 = -u ^ 2 / (2 * σ ^ 2) by ring]
      field_simp; ring
    exact hcancel ▸ hsum
  rw [hsplit, hsymm, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hi1]
  dsimp [F]
  rw [gaussianKappa_def]
  have hpi : 0 < √(2 * Real.pi) := by positivity
  simp only [zero_mul, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero,
    mul_one, zero_add, one_mul, one_pow]
  field_simp; ring

private theorem gaussianKernel_toEuclidean_prod {σ : ℝ} {d : ℕ} (x y : Fin d → ℝ) :
    RKHS.gaussianKernel (√2 * σ) (toEuclidean d x) (toEuclidean d y) =
      ∏ i : Fin d, Real.exp (-(x i - y i) ^ 2 / (2 * σ ^ 2)) := by
  rw [RKHS.gaussianKernel_def, ← Real.exp_sum]
  congr 1
  have hnorm : ‖toEuclidean d x - toEuclidean d y‖ ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [show (√2 * σ) ^ 2 = 2 * σ ^ 2 by rw [mul_pow, Real.sq_sqrt zero_le_two],
    hnorm, ← Finset.sum_div, Finset.sum_neg_distrib]
  ring

/-- Closed-form squared Gaussian MMD between the Fréchet upper copula and independence copula:
for `d ≥ 1` (`[NeZero d]`) and `σ > 0`,
`gaussianMmdSq (√2 * σ)` applied to `(MultivariateCopula.frechetUpper d).measure` and
`(MultivariateCopula.indep d).measure` pushed forward by `toEuclidean d` equals
`gaussianKappa (σ / √d) + gaussianKappa σ ^ d - 2 * ∫ u in 0..1, gaussianLambda u σ ^ d`. -/
theorem gaussianMmdSq_frechetUpper_indep {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ) :
    gaussianMmdSq (√2 * σ)
        ((MultivariateCopula.frechetUpper d).measure.map (toEuclidean d))
        ((MultivariateCopula.indep d).measure.map (toEuclidean d)) =
      gaussianKappa (σ / √(d : ℝ)) + gaussianKappa σ ^ d -
        2 * ∫ u in (0 : ℝ)..1, gaussianLambda u σ ^ d := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hσd : 0 < σ / √(d : ℝ) := div_pos hσ (Real.sqrt_pos.mpr hd_pos)
  let μF : Measure (EuclideanSpace ℝ (Fin d)) :=
    (MultivariateCopula.frechetUpper d).measure.map (toEuclidean d)
  let μI : Measure (EuclideanSpace ℝ (Fin d)) :=
    (MultivariateCopula.indep d).measure.map (toEuclidean d)
  have hdiag_meas : Measurable (fun (t : ℝ) (_ : Fin d) ↦ t) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hF_eval (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : Continuous g) :
      ∫ x, g x ∂μF = ∫ t in (0 : ℝ)..1, g (toEuclidean d (fun _ ↦ t)) := by
    dsimp [μF]
    rw [(measurableEmbedding_toEuclidean d).integral_map,
      MultivariateCopula.measure_frechetUpper,
      integral_map hdiag_meas.aemeasurable
        (f := fun x ↦ g (toEuclidean d x))
        (hg.comp (continuous_toEuclidean d)).aestronglyMeasurable,
      integral_unitUniformMeasure]
  have hI_inner (x : Fin d → ℝ) :
      ∫ y, RKHS.gaussianKernel (√2 * σ) (toEuclidean d x) y ∂μI =
        ∏ i : Fin d, gaussianLambda (x i) σ := by
    dsimp [μI]
    rw [(measurableEmbedding_toEuclidean d).integral_map]
    simp_rw [gaussianKernel_toEuclidean_prod]
    rw [MultivariateCopula.measure_indep,
      integral_fintype_prod_eq_prod (fun i v ↦ Real.exp (-(x i - v) ^ 2 / (2 * σ ^ 2)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_unitUniformMeasure, intervalIntegral_gaussianKernel_unitInterval hσ (x i)]
  have hcont_int (α : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure α]
      (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (hf : Continuous (Function.uncurry f)) (hbd : ∀ x y, |f x y| ≤ 1) :
      Continuous (fun y ↦ ∫ x, f x y ∂α) :=
    continuous_of_dominated
      (fun y ↦ (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun y ↦ Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbd x y)
      (integrable_const 1)
      (Filter.Eventually.of_forall fun x ↦ hf.comp (continuous_const.prodMk continuous_id))
  have hFF : ∫ y, ∫ x, RKHS.gaussianKernel (√2 * σ) x y ∂μF ∂μF =
      gaussianKappa (σ / √(d : ℝ)) := by
    have hinner (v : ℝ) :
        ∫ x, RKHS.gaussianKernel (√2 * σ) x (toEuclidean d (fun _ ↦ v)) ∂μF =
          ∫ u in (0 : ℝ)..1, Real.exp (-(v - u) ^ 2 / (2 * (σ / √(d : ℝ)) ^ 2)) := by
      rw [hF_eval (fun x ↦ RKHS.gaussianKernel (√2 * σ) x (toEuclidean d (fun _ ↦ v)))
        ((gaussianKernel_continuous_left (√2 * σ)).comp
          (continuous_id.prodMk continuous_const))]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [RKHS.gaussianKernel_def]
      congr 1
      have hnorm : ‖toEuclidean d (fun _ ↦ u) - toEuclidean d (fun _ ↦ v)‖ ^ 2 =
          (d : ℝ) * (v - u) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, toEuclidean_apply,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [show (u - v) ^ 2 = (v - u) ^ 2 by ring]
      rw [hnorm, show (√2 * σ) ^ 2 = 2 * σ ^ 2 by rw [mul_pow, Real.sq_sqrt zero_le_two],
        show (σ / √(d : ℝ)) ^ 2 = σ ^ 2 / (d : ℝ) by rw [div_pow, Real.sq_sqrt hd_pos.le]]
      field_simp
    have hcont : Continuous (fun y ↦ ∫ x, RKHS.gaussianKernel (√2 * σ) x y ∂μF) :=
      hcont_int μF (RKHS.gaussianKernel (√2 * σ)) (gaussianKernel_continuous_left (√2 * σ))
        (fun x y ↦ abs_le.mpr ⟨by linarith [RKHS.gaussianKernel_pos (√2 * σ) x y],
          RKHS.gaussianKernel_le_one _ _ _⟩)
    rw [hF_eval _ hcont]
    simp_rw [hinner]
    exact intervalIntegral_intervalIntegral_gaussianKernel_unitInterval hσd
  have hII : ∫ y, ∫ x, RKHS.gaussianKernel (√2 * σ) x y ∂μI ∂μI = gaussianKappa σ ^ d := by
    have hinner (y : EuclideanSpace ℝ (Fin d)) :
        ∫ x, RKHS.gaussianKernel (√2 * σ) x y ∂μI = ∏ i : Fin d, gaussianLambda (y i) σ := by
      rw [show (fun x ↦ RKHS.gaussianKernel (√2 * σ) x y) =
        fun x ↦ RKHS.gaussianKernel (√2 * σ) y x by ext x; exact RKHS.gaussianKernel_symm _ _ _]
      conv_lhs => rw [← (toEuclidean d).apply_symm_apply y]
      rw [hI_inner]; rfl
    simp_rw [hinner]
    dsimp [μI]
    rw [(measurableEmbedding_toEuclidean d).integral_map, MultivariateCopula.measure_indep]
    simp only [toEuclidean_apply]
    rw [integral_fintype_prod_eq_pow (fun t ↦ gaussianLambda t σ), Fintype.card_fin,
      integral_unitUniformMeasure]
    have hl_eq : ∫ t in (0 : ℝ)..1, gaussianLambda t σ =
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, Real.exp (-(u - v) ^ 2 / (2 * σ ^ 2)) :=
      intervalIntegral.integral_congr fun u _ ↦
        (intervalIntegral_gaussianKernel_unitInterval hσ u).symm
    rw [hl_eq, intervalIntegral_intervalIntegral_gaussianKernel_unitInterval hσ]
  have hFI : ∫ y, ∫ x, RKHS.gaussianKernel (√2 * σ) x y ∂μF ∂μI =
      ∫ u in (0 : ℝ)..1, gaussianLambda u σ ^ d := by
    have hswap := integral_integral_swap (μ := μI) (ν := μF)
      (f := fun y x ↦ RKHS.gaussianKernel (√2 * σ) x y)
      (integrable_gaussianKernel_prod_swap (√2 * σ) μF μI)
    rw [hswap]
    have hcont : Continuous (fun x ↦ ∫ y, RKHS.gaussianKernel (√2 * σ) x y ∂μI) := by
      have hsymm : (fun x ↦ ∫ y, RKHS.gaussianKernel (√2 * σ) x y ∂μI) =
          fun y ↦ ∫ x, RKHS.gaussianKernel (√2 * σ) x y ∂μI := by
        ext y; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
          RKHS.gaussianKernel_symm _ _ _)
      rw [hsymm]
      exact hcont_int μI (RKHS.gaussianKernel (√2 * σ)) (gaussianKernel_continuous_left (√2 * σ))
        (fun x y ↦ abs_le.mpr ⟨by linarith [RKHS.gaussianKernel_pos (√2 * σ) x y],
          RKHS.gaussianKernel_le_one _ _ _⟩)
    rw [hF_eval _ hcont]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hI_inner]; simp
  rw [gaussianMmdSq_eq_double_integral (√2 * σ) μF μI, hFF, hII, hFI]; ring

/-- Strict positivity of `gaussianMmdSq` between the Fréchet upper copula and the independence
copula in dimension `d ≥ 2`. -/
theorem gaussianMmdSq_frechetUpper_indep_pos {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) :
    0 < gaussianMmdSq (√2 * σ)
      ((MultivariateCopula.frechetUpper d).measure.map (toEuclidean d))
      ((MultivariateCopula.indep d).measure.map (toEuclidean d)) := by
  let μF : Measure (EuclideanSpace ℝ (Fin d)) :=
    (MultivariateCopula.frechetUpper d).measure.map (toEuclidean d)
  let μI : Measure (EuclideanSpace ℝ (Fin d)) :=
    (MultivariateCopula.indep d).measure.map (toEuclidean d)
  refine lt_of_le_of_ne (gaussianMmdSq_nonneg _ _ _) fun hzero ↦ ?_
  have heq : μF = μI :=
    (gaussianMmdSq_eq_zero_iff (by positivity : 0 < √2 * σ) μF μI).mp hzero.symm
  have hcop : (MultivariateCopula.frechetUpper d).measure =
      (MultivariateCopula.indep d).measure := by
    have hmap := congrArg (Measure.map (toEuclidean d).symm) heq
    rw [Measure.map_map (measurable_toEuclidean_symm d) (measurable_toEuclidean d),
      Measure.map_map (measurable_toEuclidean_symm d) (measurable_toEuclidean d)] at hmap
    simpa [Function.comp_def] using hmap
  let u : Fin d → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  have hf := (MultivariateCopula.frechetUpper d).measureReal_forall_le u
  have hi := (MultivariateCopula.indep d).measureReal_forall_le u
  rw [hcop, hi, MultivariateCopula.frechetUpper_apply, MultivariateCopula.indep_apply] at hf
  have hFval : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin d ↦ (u i : ℝ)) = 1 / 2 := by
    simp [u]
  have hIval : ∏ i : Fin d, (u i : ℝ) = (1 / 2 : ℝ) ^ d := by simp [u]
  rw [hFval, hIval] at hf
  have hpow : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  linarith

end UnitIntervalAndCopula

/-! ### 4. Non-vacuity and sharpness witnesses -/

section NonVacuityAndWitnesses

/-- Closed-form squared Gaussian MMD between two Dirac measures:
`gaussianMmdSq σ (Measure.dirac x) (Measure.dirac y) = 2 * (1 - RKHS.gaussianKernel σ x y)`. -/
theorem gaussianMmdSq_dirac_dirac (σ : ℝ) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianMmdSq σ (Measure.dirac x) (Measure.dirac y) =
      2 * (1 - RKHS.gaussianKernel σ x y) := by
  rw [gaussianMmdSq_eq_double_integral σ (Measure.dirac x) (Measure.dirac y)]
  simp only [integral_dirac, RKHS.gaussianKernel_self]
  ring

/-- Strict positivity of `gaussianMmdSq` for distinct Dirac measures at any nonzero bandwidth. -/
theorem gaussianMmdSq_dirac_ne_pos {σ : ℝ} (hσ : σ ≠ 0) {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    0 < gaussianMmdSq σ (Measure.dirac x) (Measure.dirac y) := by
  rw [gaussianMmdSq_dirac_dirac, RKHS.gaussianKernel_def]
  have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hexp : Real.exp (-(1 / σ ^ 2) * ‖x - y‖ ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < (1 / σ ^ 2) * ‖x - y‖ ^ 2 := by positivity
    linarith
  linarith

/-- At degenerate bandwidth `σ = 0`, the Gaussian kernel collapses to the constant `1` kernel, so
`gaussianMmdSq 0 μ ν = 0` for all Borel probability measures `μ, ν`. -/
theorem gaussianMmdSq_zero {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    gaussianMmdSq 0 μ ν = 0 := by
  rw [gaussianMmdSq_eq_double_integral 0 μ ν]
  have hkern : ∀ x y : EuclideanSpace ℝ (Fin d), RKHS.gaussianKernel 0 x y = 1 := fun x y ↦ by
    simp [RKHS.gaussianKernel_def]
  simp_rw [hkern, integral_const, probReal_univ, one_smul]
  ring

/-- Sharpness witness for `gaussianMmdSq_eq_zero_iff`: at `σ = 0`, distinct probability measures
on `EuclideanSpace ℝ (Fin 1)` have `gaussianMmdSq 0 μ ν = 0`. -/
theorem exists_prob_ne_gaussianMmdSq_zero :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧ gaussianMmdSq 0 μ ν = 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := toEuclidean 1 (fun _ ↦ 1)
  have hne : x₀ ≠ x₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [x₀, x₁] at h0
  refine ⟨Measure.dirac x₀, Measure.dirac x₁, inferInstance, inferInstance, ?_,
    gaussianMmdSq_zero _ _⟩
  intro h
  exact hne (MeasureTheory.dirac_eq_dirac_iff.mp h)

end NonVacuityAndWitnesses

end ProbabilityTheory
