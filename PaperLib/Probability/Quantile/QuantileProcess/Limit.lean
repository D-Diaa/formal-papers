module

public import PaperLib.Probability.BrownianMotion.BridgeSupremum
public import PaperLib.Probability.Quantile.QuantileProcess.Basic

import PaperLib.Probability.EmpiricalProcess.CubeFunctionalCLT
import PaperLib.Probability.FunctionalLimit.ExtendedContinuousMapping
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Functional Central Limit Theorem for the Empirical Quantile Process

This module formalizes the density-scaled Brownian bridge limit process and the functional central
limit theorem in $\ell^\infty(0, 1)$ for the empirical quantile process under a continuous density
bounded away from zero on a compact interval (van der Vaart and Wellner, 1996, Lemma 3.9.23):

1. **Density-scaled Brownian bridge limit process
   (`PaperLib.ProbabilityTheory.quantileBridgeContinuous`,
   `PaperLib.ProbabilityTheory.quantileBridgeLimit`)**:
   Under `HasBoundedAwayIntervalDensity P f a b`, pointwise multiplication by the continuous weight
   `u ↦ (f (quantileExt P u))⁻¹` defines a bounded linear operator `quantileBridgeContinuous P hP`
   on `C(unitInterval, ℝ)`, and restricting along `continuousToBoundedIoo01LI` produces the
   canonical limit element `quantileBridgeLimit P hP γ ∈ measurableBoundedIoo01 ⊆ ℓ^∞(0, 1)` with
   continuous sample paths on `(0, 1)`, tight pushforward law under `stdBrownianBridgeMeasure`, and
   centered Gaussian finite-dimensional distributions with covariance kernel
   `(min u₁ u₂ - u₁ * u₂) / (f (P.quantile u₁) * f (P.quantile u₂))` (together with `HasLaw`
   transfers to any standard Brownian bridge `B : Ω' → C(unitInterval, ℝ)`).
2. **Empirical quantile functional central limit theorem in $\ell^\infty(0, 1)$
   (`PaperLib.ProbabilityTheory.empiricalQuantileProcess`,
   `PaperLib.ProbabilityTheory.tendstoInDistribution_empiricalQuantileProcess`,
   `PaperLib.ProbabilityTheory.tendstoInDistribution_empiricalQuantileProcess_seq`)**:
   Defines the normalized process
   `empiricalQuantileProcess P hP n x = √n • (empiricalQuantileBounded n x - quantileBounded P hP)`,
   establishes its continuity, Borel measurability, and membership in `measurableBoundedIoo01`, and
   proves convergence in distribution to `quantileBridgeLimit P hP` under `stdBrownianBridgeMeasure`
   for both triangular arrays and single i.i.d. sequences via the Skorokhod empirical process FCLT,
   a closed-set Portmanteau almost-sure limit-locus transfer for the uniform empirical quantile
   process, and a globally $C^1$-extended mean-value application of the Extended Continuous Mapping
   Theorem.

## Main declarations

- `PaperLib.ProbabilityTheory.quantileBridgeContinuous`,
  `PaperLib.ProbabilityTheory.quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.continuous_quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.measurable_quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.quantileBridgeLimit_mem_measurableBoundedIoo01`,
  `PaperLib.ProbabilityTheory.continuous_samplePath_quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.isTightMeasureSet_quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.isGaussianProcess_quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.integral_quantileBridgeLimit_eq_zero`,
  `PaperLib.ProbabilityTheory.covariance_quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.integral_mul_quantileBridgeLimit`.
- `PaperLib.ProbabilityTheory.HasLaw.hasLaw_quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.HasLaw.isTightMeasureSet_quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.HasLaw.isGaussianProcess_quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.HasLaw.integral_quantileBridgeLimit_eq_zero`,
  `PaperLib.ProbabilityTheory.HasLaw.covariance_quantileBridgeLimit`,
  `PaperLib.ProbabilityTheory.HasLaw.integral_mul_quantileBridgeLimit`.
- `PaperLib.ProbabilityTheory.empiricalQuantileProcess`,
  `PaperLib.ProbabilityTheory.continuous_empiricalQuantileProcess`,
  `PaperLib.ProbabilityTheory.measurable_empiricalQuantileProcess`,
  `PaperLib.ProbabilityTheory.empiricalQuantileProcess_mem_measurableBoundedIoo01`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_empiricalQuantileProcess`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_empiricalQuantileProcess_of_hasLaw`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_empiricalQuantileProcess_seq`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_empiricalQuantileProcess_seq_of_hasLaw`,
  `PaperLib.ProbabilityTheory.exists_iid_tendstoInDistribution_empiricalQuantileProcess`.
-/

public section

open Filter MeasureTheory ProbabilityTheory PaperLib.MeasureTheory.Measure Set
open scoped ENNReal NNReal ProbabilityTheory PaperLib.ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Density-scaled Brownian bridge limit process -/

section QuantileBridgeLimit

private noncomputable def invDensityWeight (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) : C(unitInterval, ℝ) :=
  ⟨(Set.Icc (0 : ℝ) 1).domRestrict fun u ↦ (f (quantileExt P u))⁻¹,
    continuousOn_iff_continuous_domRestrict.mp hP.continuousOn_inv_density_quantileExt⟩

private lemma continuous_div_density_quantileExt {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (γ : C(unitInterval, ℝ)) :
    Continuous (fun t : unitInterval ↦ γ t / f (quantileExt P (t : ℝ))) := by
  have hmul : Continuous (fun t : unitInterval ↦ γ t * (f (quantileExt P (t : ℝ)))⁻¹) :=
    Continuous.mul (f := fun t ↦ γ t) (g := fun t ↦ (f (quantileExt P (t : ℝ)))⁻¹)
      γ.continuous (invDensityWeight P hP).continuous
  simpa only [div_eq_mul_inv] using hmul

/-- Bounded continuous linear operator on `C(unitInterval, ℝ)` multiplying each continuous path `γ`
pointwise by `(f (quantileExt P t))⁻¹` under `HasBoundedAwayIntervalDensity P f a b`. -/
noncomputable def quantileBridgeContinuous (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  let w := invDensityWeight P hP
  LinearMap.mkContinuous
    { toFun γ := ⟨fun t ↦ γ t / f (quantileExt P (t : ℝ)),
        continuous_div_density_quantileExt hP γ⟩
      map_add' γ₁ γ₂ := by ext t; simp [add_div]
      map_smul' c γ := by ext t; simp [mul_div_assoc] }
    ‖w‖
    (fun γ ↦ ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg w) (norm_nonneg γ)) |>.mpr fun t ↦ by
      rw [Real.norm_eq_abs]; change |γ t / f (quantileExt P (t : ℝ))| ≤ ‖w‖ * ‖γ‖
      rw [div_eq_inv_mul, abs_mul]
      exact mul_le_mul (w.norm_coe_le_norm t) (γ.norm_coe_le_norm t) (abs_nonneg _)
        (norm_nonneg w))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.quantileBridgeContinuous` on a
path `γ`. -/
theorem quantileBridgeContinuous_def (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (γ : C(unitInterval, ℝ)) :
    quantileBridgeContinuous P hP γ =
      ⟨fun t ↦ γ t / f (quantileExt P (t : ℝ)), by
        have hw : Continuous (fun t : unitInterval ↦ (f (quantileExt P (t : ℝ)))⁻¹) :=
          continuousOn_iff_continuous_domRestrict.mp hP.continuousOn_inv_density_quantileExt
        have hmul : Continuous (fun t : unitInterval ↦ γ t * (f (quantileExt P (t : ℝ)))⁻¹) :=
          Continuous.mul (f := fun t ↦ γ t) (g := fun t ↦ (f (quantileExt P (t : ℝ)))⁻¹)
            γ.continuous hw
        simpa only [div_eq_mul_inv] using hmul⟩ :=
  (rfl)

@[simp, grind =]
theorem quantileBridgeContinuous_apply (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    quantileBridgeContinuous P hP γ t = γ t / f (quantileExt P (t : ℝ)) :=
  (rfl)

/-- The density-scaled Brownian bridge limit map `C(unitInterval, ℝ) → ℓ^∞(0, 1)` sending `γ` to
`u ↦ γ u / f (P.quantile u)` on `(0, 1)`. -/
noncomputable def quantileBridgeLimit (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (γ : C(unitInterval, ℝ)) :
    lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ :=
  continuousToBoundedIoo01LI (quantileBridgeContinuous P hP γ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.quantileBridgeLimit`. -/
theorem quantileBridgeLimit_def (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (γ : C(unitInterval, ℝ)) :
    quantileBridgeLimit P hP γ = continuousToBoundedIoo01LI (quantileBridgeContinuous P hP γ) :=
  (rfl)

@[simp, grind =]
theorem quantileBridgeLimit_apply (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (γ : C(unitInterval, ℝ))
    (u : Set.Ioo (0 : ℝ) 1) :
    quantileBridgeLimit P hP γ u = γ ⟨u.1, u.2.1.le, u.2.2.le⟩ / f (P.quantile u.1) := by
  rw [quantileBridgeLimit_def, continuousToBoundedIoo01LI_apply, quantileBridgeContinuous_apply,
    quantileExt_of_mem_Ioo P u.2]

/-- Continuity of `quantileBridgeLimit P hP` from `C(unitInterval, ℝ)` into $\ell^\infty(0, 1)$. -/
@[fun_prop]
theorem continuous_quantileBridgeLimit (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    Continuous (quantileBridgeLimit P hP) :=
  continuousToBoundedIoo01LI.continuous.comp (quantileBridgeContinuous P hP).continuous

/-- Borel measurability of `quantileBridgeLimit P hP` from `C(unitInterval, ℝ)` into
$\ell^\infty(0, 1)$. -/
@[fun_prop]
theorem measurable_quantileBridgeLimit (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    Measurable (quantileBridgeLimit P hP) :=
  (continuous_quantileBridgeLimit P hP).measurable

private lemma measurable_eval_quantileBridgeLimit (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (u : Set.Ioo (0 : ℝ) 1) :
    Measurable (fun γ : C(unitInterval, ℝ) ↦ quantileBridgeLimit P hP γ u) :=
  ((lp.lipschitzWith_one_eval ∞ u).continuous.measurable).comp (measurable_quantileBridgeLimit P hP)

/-- Every path image `quantileBridgeLimit P hP γ` belongs to the Borel-measurable subspace
`measurableBoundedIoo01`. -/
theorem quantileBridgeLimit_mem_measurableBoundedIoo01 (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (γ : C(unitInterval, ℝ)) :
    quantileBridgeLimit P hP γ ∈ measurableBoundedIoo01 :=
  continuousToBoundedIoo01LI_mem_measurableBoundedIoo01 _

/-- Sample-path continuity of `quantileBridgeLimit P hP γ` on `(0, 1)`. -/
theorem continuous_samplePath_quantileBridgeLimit (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (γ : C(unitInterval, ℝ)) :
    Continuous (fun u : Set.Ioo (0 : ℝ) 1 ↦ quantileBridgeLimit P hP γ u) := by
  simp_rw [quantileBridgeLimit_def, continuousToBoundedIoo01LI_apply]
  exact (quantileBridgeContinuous P hP γ).continuous.comp
    (Continuous.subtype_mk continuous_subtype_val fun u : Set.Ioo (0 : ℝ) 1 ↦ ⟨u.2.1.le, u.2.2.le⟩)

/-- Tightness of the pushforward law of `quantileBridgeLimit P hP` under
`stdBrownianBridgeMeasure` on $\ell^\infty(0, 1)$. -/
theorem isTightMeasureSet_quantileBridgeLimit (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    IsTightMeasureSet
      {(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (quantileBridgeLimit P hP)} := by
  let ν : Measure C(unitInterval, ℝ) :=
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (quantileBridgeContinuous P hP)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (quantileBridgeContinuous P hP).continuous.measurable.aemeasurable).mpr inferInstance
  have hmap : ν.map continuousToBoundedIoo01LI =
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (quantileBridgeLimit P hP) :=
    Measure.map_map continuousToBoundedIoo01LI.continuous.measurable
      (quantileBridgeContinuous P hP).continuous.measurable
  rw [← hmap]
  exact isTightMeasureSet_singleton_map_continuousToBoundedIoo01LI ν

/-- Under `stdBrownianBridgeMeasure`, `u ↦ quantileBridgeLimit P hP · u` on `(0, 1)` is a Gaussian
process. -/
theorem isGaussianProcess_quantileBridgeLimit (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    IsGaussianProcess
      (fun (u : Set.Ioo (0 : ℝ) 1) (γ : C(unitInterval, ℝ)) ↦ quantileBridgeLimit P hP γ u)
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  refine ((isGaussianProcess_eval_stdBrownianBridgeMeasure.comp_right
    (fun u : Set.Ioo (0 : ℝ) 1 ↦ (⟨u.1, u.2.1.le, u.2.2.le⟩ : unitInterval))).smul
    (fun u : Set.Ioo (0 : ℝ) 1 ↦ (f (P.quantile u.1))⁻¹)).congr fun u ↦ .of_forall fun γ ↦ ?_
  simp [quantileBridgeLimit_apply, div_eq_inv_mul]

/-- Every coordinate evaluation `γ ↦ quantileBridgeLimit P hP γ u` (`u ∈ (0, 1)`) has expectation
zero under `stdBrownianBridgeMeasure`. -/
theorem integral_quantileBridgeLimit_eq_zero (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (u : Set.Ioo (0 : ℝ) 1) :
    ∫ γ, quantileBridgeLimit P hP γ u
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) = 0 := by
  simp_rw [quantileBridgeLimit_apply, div_eq_inv_mul, integral_const_mul,
    integral_eval_stdBrownianBridgeMeasure, mul_zero]

/-- Covariance kernel of `quantileBridgeLimit P hP` under `stdBrownianBridgeMeasure` on `(0, 1)`. -/
theorem covariance_quantileBridgeLimit (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (u₁ u₂ : Set.Ioo (0 : ℝ) 1) :
    cov[fun γ ↦ quantileBridgeLimit P hP γ u₁, fun γ ↦ quantileBridgeLimit P hP γ u₂;
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))] =
      (min u₁.1 u₂.1 - u₁.1 * u₂.1) / (f (P.quantile u₁.1) * f (P.quantile u₂.1)) := by
  simp_rw [quantileBridgeLimit_apply, div_eq_inv_mul, covariance_const_mul_left,
    covariance_const_mul_right, covariance_eval_stdBrownianBridgeMeasure]
  ring

/-- Second mixed moment of `quantileBridgeLimit P hP` under `stdBrownianBridgeMeasure` on
`(0, 1)`. -/
theorem integral_mul_quantileBridgeLimit (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (u₁ u₂ : Set.Ioo (0 : ℝ) 1) :
    ∫ γ, quantileBridgeLimit P hP γ u₁ * quantileBridgeLimit P hP γ u₂
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) =
      (min u₁.1 u₂.1 - u₁.1 * u₂.1) / (f (P.quantile u₁.1) * f (P.quantile u₂.1)) := by
  have hgp := isGaussianProcess_quantileBridgeLimit P hP
  have hcov := covariance_eq_sub (hgp.hasGaussianLaw_eval u₁).memLp_two
    (hgp.hasGaussianLaw_eval u₂).memLp_two
  rw [integral_quantileBridgeLimit_eq_zero P hP u₁, zero_mul, sub_zero] at hcov
  exact hcov.symm.trans (covariance_quantileBridgeLimit P hP u₁ u₂)

/-- Pushforward law of `ω' ↦ quantileBridgeLimit P hP (B ω')` for any Brownian bridge `B` with law
`stdBrownianBridgeMeasure`. -/
theorem HasLaw.hasLaw_quantileBridgeLimit {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {B : Ω' → C(unitInterval, ℝ)}
    (hB : HasLaw B (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) μ')
    (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b) :
    HasLaw (fun ω' ↦ quantileBridgeLimit P hP (B ω'))
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (quantileBridgeLimit P hP))
      μ' :=
  ⟨(measurable_quantileBridgeLimit P hP).comp_aemeasurable hB.aemeasurable, by
    change μ'.map (quantileBridgeLimit P hP ∘ B) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_quantileBridgeLimit P hP).aemeasurable
      hB.aemeasurable, hB.map_eq]⟩

/-- Tightness of `μ'.map (fun ω' ↦ quantileBridgeLimit P hP (B ω'))` on $\ell^\infty(0, 1)$ for any
Brownian bridge `B` with law `stdBrownianBridgeMeasure`. -/
theorem HasLaw.isTightMeasureSet_quantileBridgeLimit {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} {B : Ω' → C(unitInterval, ℝ)}
    (hB : HasLaw B (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) μ')
    (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b) :
    IsTightMeasureSet {μ'.map (fun ω' ↦ quantileBridgeLimit P hP (B ω'))} := by
  rw [(HasLaw.hasLaw_quantileBridgeLimit hB P hP).map_eq]
  exact PaperLib.ProbabilityTheory.isTightMeasureSet_quantileBridgeLimit P hP

/-- Gaussian-process property of `ω' ↦ quantileBridgeLimit P hP (B ω') u` (`u ∈ (0, 1)`) for any
Brownian bridge `B` with law `stdBrownianBridgeMeasure`. -/
theorem HasLaw.isGaussianProcess_quantileBridgeLimit {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} {B : Ω' → C(unitInterval, ℝ)}
    (hB : HasLaw B (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) μ')
    (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b) :
    IsGaussianProcess (fun (u : Set.Ioo (0 : ℝ) 1) ω' ↦ quantileBridgeLimit P hP (B ω') u) μ' where
  hasGaussianLaw I := by
    have hlaw_std :=
      (PaperLib.ProbabilityTheory.isGaussianProcess_quantileBridgeLimit P hP).hasGaussianLaw I
    have hproj : Measurable (fun γ : C(unitInterval, ℝ) ↦
        I.restrict (fun u ↦ quantileBridgeLimit P hP γ u)) :=
      Measurable.of_eval fun u ↦ measurable_eval_quantileBridgeLimit P hP u.1
    refine ⟨hproj.comp_aemeasurable hB.aemeasurable, ?_⟩
    change IsGaussian (μ'.map ((fun γ ↦ I.restrict (fun u ↦ quantileBridgeLimit P hP γ u)) ∘ B))
    rw [← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hB.aemeasurable, hB.map_eq]
    exact hlaw_std.isGaussian_map

/-- Zero expectation of `ω' ↦ quantileBridgeLimit P hP (B ω') u` for any Brownian bridge `B` with
law `stdBrownianBridgeMeasure`. -/
theorem HasLaw.integral_quantileBridgeLimit_eq_zero {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} {B : Ω' → C(unitInterval, ℝ)}
    (hB : HasLaw B (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) μ')
    (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b)
    (u : Set.Ioo (0 : ℝ) 1) :
    ∫ ω', quantileBridgeLimit P hP (B ω') u ∂μ' = 0 := by
  have hmap := integral_map hB.aemeasurable
    (measurable_eval_quantileBridgeLimit P hP u).aestronglyMeasurable
  rw [hB.map_eq, PaperLib.ProbabilityTheory.integral_quantileBridgeLimit_eq_zero P hP u] at hmap
  exact hmap.symm

/-- Covariance kernel of `ω' ↦ quantileBridgeLimit P hP (B ω')` on `(0, 1)` for any Brownian bridge
`B` with law `stdBrownianBridgeMeasure`. -/
theorem HasLaw.covariance_quantileBridgeLimit {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} {B : Ω' → C(unitInterval, ℝ)}
    (hB : HasLaw B (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) μ')
    (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b)
    (u₁ u₂ : Set.Ioo (0 : ℝ) 1) :
    cov[fun ω' ↦ quantileBridgeLimit P hP (B ω') u₁,
      fun ω' ↦ quantileBridgeLimit P hP (B ω') u₂; μ'] =
      (min u₁.1 u₂.1 - u₁.1 * u₂.1) / (f (P.quantile u₁.1) * f (P.quantile u₂.1)) := by
  have hcov := covariance_map (measurable_eval_quantileBridgeLimit P hP u₁).aestronglyMeasurable
    (measurable_eval_quantileBridgeLimit P hP u₂).aestronglyMeasurable hB.aemeasurable
  rw [hB.map_eq, PaperLib.ProbabilityTheory.covariance_quantileBridgeLimit P hP u₁ u₂] at hcov
  exact hcov.symm

/-- Second mixed moment of `ω' ↦ quantileBridgeLimit P hP (B ω')` on `(0, 1)` for any Brownian
bridge `B` with law `stdBrownianBridgeMeasure`. -/
theorem HasLaw.integral_mul_quantileBridgeLimit {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} {B : Ω' → C(unitInterval, ℝ)}
    (hB : HasLaw B (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) μ')
    (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b)
    (u₁ u₂ : Set.Ioo (0 : ℝ) 1) :
    ∫ ω', quantileBridgeLimit P hP (B ω') u₁ * quantileBridgeLimit P hP (B ω') u₂ ∂μ' =
      (min u₁.1 u₂.1 - u₁.1 * u₂.1) / (f (P.quantile u₁.1) * f (P.quantile u₂.1)) := by
  have hev : Measurable (fun γ : C(unitInterval, ℝ) ↦
      quantileBridgeLimit P hP γ u₁ * quantileBridgeLimit P hP γ u₂) :=
    Measurable.mul (f := fun γ ↦ quantileBridgeLimit P hP γ u₁)
      (g := fun γ ↦ quantileBridgeLimit P hP γ u₂)
      (measurable_eval_quantileBridgeLimit P hP u₁)
      (measurable_eval_quantileBridgeLimit P hP u₂)
  have hmap := integral_map hB.aemeasurable hev.aestronglyMeasurable
  rw [hB.map_eq, PaperLib.ProbabilityTheory.integral_mul_quantileBridgeLimit P hP u₁ u₂] at hmap
  exact hmap.symm

end QuantileBridgeLimit

/-! ### 2. Empirical quantile process and functional central limit theorem in $\ell^\infty(0, 1)$ -/

section EmpiricalQuantileProcess

/-- Normalized empirical quantile process $\sqrt{n}(F_{n, x}^{-1} - F^{-1})$ in
$\ell^\infty(0, 1)$ for a sample `x : Fin n → ℝ` and population law `P` satisfying
`HasBoundedAwayIntervalDensity P f a b`. -/
noncomputable def empiricalQuantileProcess (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (n : ℕ) (x : Fin n → ℝ) :
    lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ :=
  Real.sqrt (n : ℝ) • (empiricalQuantileBounded n x - quantileBounded P hP)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.empiricalQuantileProcess`. -/
theorem empiricalQuantileProcess_def (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (n : ℕ) (x : Fin n → ℝ) :
    empiricalQuantileProcess P hP n x =
      Real.sqrt (n : ℝ) • (empiricalQuantileBounded n x - quantileBounded P hP) :=
  (rfl)

@[simp, grind =]
theorem empiricalQuantileProcess_apply (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (n : ℕ) (x : Fin n → ℝ)
    (u : Set.Ioo (0 : ℝ) 1) :
    empiricalQuantileProcess P hP n x u =
      Real.sqrt (n : ℝ) *
        ((TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).quantile u.1 -
          P.quantile u.1) := by
  rw [empiricalQuantileProcess_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sub,
    Pi.sub_apply, empiricalQuantileBounded_apply, quantileBounded_apply]

/-- At sample size `n = 0`, `empiricalQuantileProcess P hP 0 x` is `0` in $\ell^\infty(0, 1)$. -/
@[simp]
theorem empiricalQuantileProcess_zero (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (x : Fin 0 → ℝ) :
    empiricalQuantileProcess P hP 0 x = 0 := by
  simp [empiricalQuantileProcess_def]

/-- Continuity of `empiricalQuantileProcess P hP n : (Fin n → ℝ) → ℓ^∞(0, 1)`. -/
@[fun_prop]
theorem continuous_empiricalQuantileProcess (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (n : ℕ) :
    Continuous (empiricalQuantileProcess P hP n) := by
  change Continuous (fun x : Fin n → ℝ ↦
    Real.sqrt (n : ℝ) • (empiricalQuantileBounded n x - quantileBounded P hP))
  exact (continuous_const (y := Real.sqrt (n : ℝ))).smul
    ((continuous_empiricalQuantileBounded n).sub (continuous_const (y := quantileBounded P hP)))

/-- Borel measurability of `empiricalQuantileProcess P hP n : (Fin n → ℝ) → ℓ^∞(0, 1)`. -/
@[fun_prop]
theorem measurable_empiricalQuantileProcess (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (n : ℕ) :
    Measurable (empiricalQuantileProcess P hP n) :=
  (continuous_empiricalQuantileProcess P hP n).measurable

/-- Every finite-sample realization `empiricalQuantileProcess P hP n x` belongs to the
Borel-measurable subspace `measurableBoundedIoo01`. -/
theorem empiricalQuantileProcess_mem_measurableBoundedIoo01 (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (n : ℕ) (x : Fin n → ℝ) :
    empiricalQuantileProcess P hP n x ∈ measurableBoundedIoo01 :=
  smul_mem_measurableBoundedIoo01 _
    (sub_mem_measurableBoundedIoo01 (empiricalQuantileBounded_mem_measurableBoundedIoo01 n x)
      (quantileBounded_mem_measurableBoundedIoo01 P hP))

/-! #### Step A: Closed-set Portmanteau sequential mapping along an almost-sure limit locus -/

private lemma tendstoInDistribution_comp_seq_of_ae_limit
    {ℋ 𝒦 Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {W_n : (n : ℕ) → Ω n → ℋ} {Z : Ω' → ℋ} {g_n : ℕ → ℋ → 𝒦} {g : ℋ → 𝒦}
    (h : TendstoInDistribution W_n atTop Z μ μ')
    (h_meas_n : ∀ n, AEMeasurable (fun ω ↦ g_n n (W_n n ω)) (μ n))
    (h_meas_lim : AEMeasurable (fun ω' ↦ g (Z ω')) μ')
    (hseq : ∀ᵐ ω' ∂μ', ∀ u : ℕ → ℋ,
      Tendsto u atTop (𝓝 (Z ω')) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g (Z ω')))) :
    TendstoInDistribution (fun n ω ↦ g_n n (W_n n ω)) atTop (fun ω' ↦ g (Z ω')) μ μ' where
  forall_aemeasurable := h_meas_n
  aemeasurable_limit := h_meas_lim
  tendsto := by
    classical
    refine tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
    let B : ℕ → Set ℋ := fun m ↦ closure (⋃ n ≥ m, {w : ℋ | g_n n w ∈ F})
    have hB_closed : ∀ m, IsClosed (B m) := fun _ ↦ isClosed_closure
    have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦ (hB_closed m).measurableSet
    have hB_anti : Antitone B := fun m₁ m₂ hm ↦ closure_mono fun w hw ↦ by
      obtain ⟨n, hn, hwF⟩ := mem_iUnion₂.mp hw; exact mem_iUnion₂.mpr ⟨n, hm.trans hn, hwF⟩
    have h_step_n : ∀ m n, m ≤ n →
        ((μ n).map (fun ω ↦ g_n n (W_n n ω))) F ≤ ((μ n).map (W_n n)) (B m) := fun m n hmn ↦ by
      rw [Measure.map_apply_of_aemeasurable (h_meas_n n) hF.measurableSet,
        Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (hB_meas m)]
      exact measure_mono fun ω hω ↦ subset_closure (mem_iUnion₂.mpr ⟨n, hmn, hω⟩)
    have h_limsup_Bm : ∀ m,
        atTop.limsup (fun n ↦ ((μ n).map (fun ω ↦ g_n n (W_n n ω))) F) ≤
          (μ'.map Z) (B m) := fun m ↦
      (limsup_le_limsup ((eventually_ge_atTop m).mono (h_step_n m))).trans
        (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (hB_closed m))
    have h_lim_Bm : Tendsto (fun m ↦ (μ'.map Z) (B m)) atTop (𝓝 ((μ'.map Z) (⋂ m, B m))) :=
      tendsto_measure_iInter_atTop (fun m ↦ (hB_meas m).nullMeasurableSet) hB_anti
        ⟨0, measure_ne_top _ _⟩
    refine (ge_of_tendsto' h_lim_Bm h_limsup_Bm).trans ?_
    simp only [ProbabilityMeasure.coe_mk]
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit (MeasurableSet.iInter hB_meas),
      Measure.map_apply_of_aemeasurable h_meas_lim hF.measurableSet]
    let E : Set Ω' := {ω' | ∀ u : ℕ → ℋ,
      Tendsto u atTop (𝓝 (Z ω')) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g (Z ω')))}
    have hE_null : μ' Eᶜ = 0 := ae_iff.mp hseq
    have hpre : Z ⁻¹' (⋂ m, B m) ⊆ (fun ω' ↦ g (Z ω')) ⁻¹' F ∪ Eᶜ := fun ω' hω' ↦ by
      by_cases hE : ω' ∈ E
      · refine Or.inl ?_
        have hex : ∀ r : ℕ, ∃ n_r y,
            r ≤ n_r ∧ g_n n_r y ∈ F ∧ dist y (Z ω') < 1 / (r + 1 : ℝ) := fun r ↦ by
          obtain ⟨y, hy_mem, hy_dist⟩ :=
            Metric.mem_closure_iff.mp (mem_iInter.mp hω' r) (1 / (r + 1 : ℝ)) (by positivity)
          obtain ⟨n_r, hnr, hgy⟩ := mem_iUnion₂.mp hy_mem
          exact ⟨n_r, y, hnr, hgy, dist_comm (Z ω') y ▸ hy_dist⟩
        choose n_seq y_seq hn_seq hgy_F hy_dist using hex
        let r : ℕ → ℕ := Nat.rec 0 fun k rk ↦ max (k + 1) (n_seq rk + 1)
        let m : ℕ → ℕ := fun k ↦ n_seq (r k)
        have hr : StrictMono r := strictMono_nat_of_lt_succ fun k ↦
          (hn_seq (r k)).trans_lt ((Nat.lt_succ_self _).trans_le (le_max_right _ _))
        have hm : StrictMono m := strictMono_nat_of_lt_succ fun k ↦
          (Nat.lt_succ_self (m k)).trans_le
            ((le_max_right (k + 1) (n_seq (r k) + 1)).trans (hn_seq (r (k + 1))))
        let u : ℕ → ℋ := fun n ↦ if h : ∃ k, m k = n then y_seq (r (Classical.choose h)) else Z ω'
        have hy_lim : Tendsto y_seq atTop (𝓝 (Z ω')) := Metric.tendsto_atTop.mpr fun η hη ↦ by
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hη))
          exact ⟨K, fun j hj ↦ (hy_dist j).trans (hK j hj)⟩
        have hyr_lim := hy_lim.comp hr.tendsto_atTop
        have hu_lim : Tendsto u atTop (𝓝 (Z ω')) := Filter.tendsto_def.mpr fun U hU ↦ by
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hyr_lim.eventually hU)
          refine Filter.eventually_atTop.mpr ⟨m K, fun n hn ↦ ?_⟩
          dsimp only [u]; split_ifs with hex_k
          · exact hK _ (hm.le_iff_le.mp ((Classical.choose_spec hex_k).symm ▸ hn))
          · exact mem_of_mem_nhds hU
        have hu_sub : ∀ k, u (m k) = y_seq (r k) := fun k ↦ by
          have hex_k : ∃ j, m j = m k := ⟨k, rfl⟩
          simp only [u, hex_k, ↓reduceDIte, hm.injective (Classical.choose_spec hex_k)]
        have hsub : Tendsto (fun k ↦ g_n (m k) (y_seq (r k))) atTop (𝓝 (g (Z ω'))) :=
          ((hE u hu_lim).comp hm.tendsto_atTop).congr fun k ↦ congrArg (g_n (m k)) (hu_sub k)
        exact hF.mem_of_tendsto hsub (.of_forall fun k ↦ hgy_F (r k))
      · exact Or.inr hE
    exact (measure_mono hpre).trans ((measure_union_le _ _).trans_eq (by rw [hE_null, add_zero]))

/-! #### Step B: Uniform empirical quantile FCLT from `SkorokhodD01` -/

private lemma quantile_uniform_zero_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1) : Measure ℝ).quantile u = u := by
  let P₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP₀ := hasBoundedAwayIntervalDensity_uniform_zero_one
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  have hcdf : cdf P₀ u = u := by
    have h := P₀.measureReal_Ioc_eq_cdf_sub hu.1.le
    have hinter : Set.Ioc 0 u ∩ Set.Icc 0 1 = Set.Ioc 0 u :=
      Set.inter_eq_self_of_subset_left fun x hx ↦ ⟨hx.1.le, hx.2.trans hu.2.le⟩
    rw [hP₀.cdf_of_le_left le_rfl, sub_zero, Measure.real, Measure.restrict_apply measurableSet_Ioc,
      hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hu.1.le] at h
    exact h.symm
  calc P₀.quantile u = quantileExt P₀ u := (quantileExt_of_mem_Ioo P₀ hu).symm
    _ = quantileExt P₀ (cdf P₀ u) := by rw [hcdf]
    _ = u := hP₀.quantileExt_cdf ⟨hu.1.le, hu.2.le⟩

private def skorokhodUpperSet (n : ℕ) (w : SkorokhodD01) (u : Set.Ioo (0 : ℝ) 1) : Set ℝ :=
  {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1,
    u.1 ≤ t + (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
      DavydovZitikisSpace.eval w (fun _ ↦ ⟨t, ht⟩)} ∪ {1}

private lemma skorokhodUpperSet_nonempty (n : ℕ) (w : SkorokhodD01) (u : Set.Ioo (0 : ℝ) 1) :
    (skorokhodUpperSet n w u).Nonempty := ⟨1, Or.inr rfl⟩

private lemma skorokhodUpperSet_subset_Icc (n : ℕ) (w : SkorokhodD01) (u : Set.Ioo (0 : ℝ) 1) :
    skorokhodUpperSet n w u ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro t (⟨ht, -⟩ | rfl); exacts [ht, ⟨zero_le_one, le_rfl⟩]

private lemma skorokhodUpperSet_bddBelow (n : ℕ) (w : SkorokhodD01) (u : Set.Ioo (0 : ℝ) 1) :
    BddBelow (skorokhodUpperSet n w u) :=
  ⟨0, fun _ ht ↦ (skorokhodUpperSet_subset_Icc n w u ht).1⟩

private noncomputable def skorokhodQuantileVal (n : ℕ) (w : SkorokhodD01)
    (u : Set.Ioo (0 : ℝ) 1) : ℝ :=
  sInf (skorokhodUpperSet n w u)

private lemma skorokhodQuantileVal_mem_Icc (n : ℕ) (w : SkorokhodD01) (u : Set.Ioo (0 : ℝ) 1) :
    skorokhodQuantileVal n w u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_csInf (skorokhodUpperSet_nonempty n w u)
      fun _ ht ↦ (skorokhodUpperSet_subset_Icc n w u ht).1,
    csInf_le (skorokhodUpperSet_bddBelow n w u) (Or.inr rfl)⟩

private noncomputable def skorokhodQuantileMap (n : ℕ) (w : SkorokhodD01) :
    lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ :=
  ⟨fun u ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) * (skorokhodQuantileVal n w u - u.1),
    memℓp_infty ⟨Real.sqrt ((n + 1 : ℕ) : ℝ), by
      rintro _ ⟨u, rfl⟩; dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hq := skorokhodQuantileVal_mem_Icc n w u
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (abs_le.mpr ⟨by linarith [hq.1, u.2.2], by linarith [hq.2, u.2.1]⟩)⟩⟩

private lemma skorokhodQuantileMap_apply_empirical {Ω₀ : Type*} (n : ℕ)
    (U : ℕ → Ω₀ → Cube01 1) (ν : Measure (Cube01 1)) [IsProbabilityMeasure ν]
    (hν : ∀ x : Cube01 1, cubeCdf ν x = (x 0 : ℝ)) (ω : Ω₀) :
    skorokhodQuantileMap n (cubeEmpiricalProcessD SkorokhodD01 (n + 1) U ν ω) =
      empiricalQuantileProcess (volume.restrict (Set.Icc (0 : ℝ) 1))
        hasBoundedAwayIntervalDensity_uniform_zero_one (n + 1)
        (fun i : Fin (n + 1) ↦ (U i.1 ω 0 : ℝ)) := by
  let x : Fin (n + 1) → ℝ := fun i ↦ (U i.1 ω 0 : ℝ)
  let μ_emp : Measure ℝ := TauCeti.Probability.empiricalFiniteMeasure x
  let w : SkorokhodD01 := cubeEmpiricalProcessD SkorokhodD01 (n + 1) U ν ω
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsqrt_ne : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hcdf_emp : ∀ t : ℝ, cdf μ_emp t =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), if x i ≤ t then (1 : ℝ) else 0 := fun t ↦ by
    rw [cdf_eq_real, Measure.real,
      TauCeti.Probability.empiricalFiniteMeasure_apply measurableSet_Iic,
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    congr 1
    have hsum : (∑ i : Fin (n + 1), (Set.Iic t).indicator (1 : ℝ → ℝ≥0∞) (x i)) =
        ∑ i : Fin (n + 1), ENNReal.ofReal (if x i ≤ t then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : x i ≤ t <;> simp [hi]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by split_ifs <;> norm_num,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)]
  have heval_eq : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      t + (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
        DavydovZitikisSpace.eval w (fun _ ↦ ⟨t, ht⟩) = cdf μ_emp t := fun t ht ↦ by
    let pt : Cube01 1 := fun _ ↦ ⟨t, ht⟩
    rw [show DavydovZitikisSpace.eval w pt = cubeEmpiricalProcess (n + 1) U (cubeCdf ν) ω pt from
      eval_cubeEmpiricalProcessD SkorokhodD01 (n + 1) U ν ω pt,
      cubeEmpiricalProcess_def, hν pt, show (pt 0 : ℝ) = t from rfl,
      inv_mul_cancel_left₀ hsqrt_ne, add_sub_cancel, cubeEmpiricalCdf_def, hcdf_emp t,
      ← Fin.sum_univ_eq_sum_range]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem_iff : U i.1 ω ∈ cubeQuadrant pt ↔ x i ≤ t := by
      simp only [mem_cubeQuadrant, Fin.forall_fin_one]; exact Iff.rfl
    by_cases hxi : x i ≤ t
    · simp [cubeQuadrantIndicator_of_mem (hmem_iff.mpr hxi), hxi]
    · simp [cubeQuadrantIndicator_of_notMem (mt hmem_iff.mp hxi), hxi]
  ext u
  change Real.sqrt ((n + 1 : ℕ) : ℝ) * (skorokhodQuantileVal n w u - u.1) = _
  rw [empiricalQuantileProcess_apply, quantile_uniform_zero_one u.2]; congr 2
  rw [Measure.quantile_def]
  let T_set : Set ℝ := {t : ℝ | u.1 ≤ cdf μ_emp t}
  have h1_T : (1 : ℝ) ∈ T_set := by
    change u.1 ≤ cdf μ_emp 1
    have hall : ∀ i : Fin (n + 1), x i ≤ 1 := fun i ↦ (U i.1 ω 0).2.2
    rw [hcdf_emp 1]
    simp only [hall, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn_pos.ne']
    exact u.2.2.le
  have hT_nonneg : ∀ t ∈ T_set, 0 ≤ t := fun t ht ↦ by
    by_contra! hlt
    have hnone : ∀ i : Fin (n + 1), ¬ x i ≤ t := fun i hle ↦
      hlt.not_ge ((U i.1 ω 0).2.1.trans hle)
    have hcdf0 : cdf μ_emp t = 0 := by simp [hcdf_emp t, hnone]
    linarith [show u.1 ≤ cdf μ_emp t from ht, u.2.1]
  refine le_antisymm (le_csInf ⟨1, h1_T⟩ fun t ht ↦ ?_)
    (csInf_le_csInf ⟨0, hT_nonneg⟩ (skorokhodUpperSet_nonempty n w u) ?_)
  · rcases le_or_gt t 1 with ht1 | ht1
    · have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hT_nonneg t ht, ht1⟩
      exact csInf_le (skorokhodUpperSet_bddBelow n w u)
        (Or.inl ⟨ht_Icc, by rwa [heval_eq t ht_Icc]⟩)
    · exact (skorokhodQuantileVal_mem_Icc n w u).2.trans ht1.le
  · rintro t (⟨ht, hle⟩ | rfl)
    · rwa [heval_eq t ht] at hle
    · exact h1_T

private lemma abs_skorokhodQuantileVal_add_le {γ : C(unitInterval, ℝ)}
    (hγ0 : γ 0 = 0) (hγ1 : γ 1 = 0) (n : ℕ) (w : SkorokhodD01) {ε : ℝ} (hε : 0 ≤ ε)
    (hpt : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      |DavydovZitikisSpace.eval w (fun _ ↦ ⟨t, ht⟩) - γ ⟨t, ht⟩| ≤ ε)
    (u : Set.Ioo (0 : ℝ) 1) :
    |Real.sqrt ((n + 1 : ℕ) : ℝ) * (skorokhodQuantileVal n w u - u.1) +
        γ ⟨skorokhodQuantileVal n w u, skorokhodQuantileVal_mem_Icc n w u⟩| ≤ ε := by
  let q_n := skorokhodQuantileVal n w u
  let hq_n := skorokhodQuantileVal_mem_Icc n w u
  let s_n : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hs_pos : 0 < s_n := Real.sqrt_pos.mpr (by positivity)
  refine abs_le.mpr ⟨?_, ?_⟩
  · let L_fn : ℝ → ℝ := fun t ↦ s_n * (t - u.1) + γ (Set.projIcc 0 1 zero_le_one t) + ε
    have hL_closed : IsClosed {t : ℝ | 0 ≤ L_fn t} := isClosed_le continuous_const
      (((continuous_const.mul (continuous_id.sub continuous_const)).add
        (γ.continuous.comp continuous_projIcc)).add continuous_const)
    have hsub : skorokhodUpperSet n w u ⊆ {t : ℝ | 0 ≤ L_fn t} := by
      rintro t (⟨ht, hle⟩ | rfl)
      · change 0 ≤ s_n * (t - u.1) + γ (Set.projIcc 0 1 zero_le_one t) + ε
        rw [Set.projIcc_of_mem zero_le_one ht]
        have hev_le : DavydovZitikisSpace.eval w (fun _ ↦ ⟨t, ht⟩) ≤ γ ⟨t, ht⟩ + ε := by
          linarith [(abs_le.mp (hpt t ht)).2]
        have hmul := mul_le_mul_of_nonneg_left (hle.trans (add_le_add_right
          (mul_le_mul_of_nonneg_left hev_le (inv_nonneg.mpr hs_pos.le)) t)) hs_pos.le
        rw [mul_add, mul_inv_cancel_left₀ hs_pos.ne'] at hmul; linarith
      · change 0 ≤ s_n * (1 - u.1) + γ (Set.projIcc 0 1 zero_le_one 1) + ε
        have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 :=
          Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
        rw [hproj1, hγ1, add_zero]
        exact add_nonneg (mul_nonneg hs_pos.le (sub_nonneg.mpr u.2.2.le)) hε
    have hmem := hL_closed.closure_subset_iff.mpr hsub
      (csInf_mem_closure (skorokhodUpperSet_nonempty n w u) (skorokhodUpperSet_bddBelow n w u))
    change 0 ≤ s_n * (q_n - u.1) + γ (Set.projIcc 0 1 zero_le_one q_n) + ε at hmem
    rw [Set.projIcc_of_mem zero_le_one hq_n] at hmem; linarith
  · rcases eq_or_lt_of_le hq_n.1 with hq0 | hq_pos
    · have hq_zero : (⟨q_n, hq_n⟩ : unitInterval) = 0 := Subtype.ext hq0.symm
      rw [hq_zero, hγ0, ← hq0, zero_sub, mul_neg, add_zero]
      linarith [mul_pos hs_pos u.2.1, hε]
    · change 0 < q_n at hq_pos
      let U_fn : ℝ → ℝ := fun t ↦ s_n * (t - u.1) + γ (Set.projIcc 0 1 zero_le_one t) - ε
      have hU_closed : IsClosed {t : ℝ | U_fn t ≤ 0} := isClosed_le
        (((continuous_const.mul (continuous_id.sub continuous_const)).add
          (γ.continuous.comp continuous_projIcc)).sub continuous_const) continuous_const
      have hsub : Set.Ico (0 : ℝ) q_n ⊆ {t : ℝ | U_fn t ≤ 0} := fun t ht_Ico ↦ by
        have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_Ico.1, ht_Ico.2.le.trans hq_n.2⟩
        have hnot := notMem_of_lt_csInf ht_Ico.2 (skorokhodUpperSet_bddBelow n w u)
        have hlt : t + s_n⁻¹ * DavydovZitikisSpace.eval w (fun _ ↦ ⟨t, ht⟩) < u.1 := by
          by_contra! hge; exact hnot (Or.inl ⟨ht, hge⟩)
        have hev_ge : γ ⟨t, ht⟩ - ε ≤ DavydovZitikisSpace.eval w (fun _ ↦ ⟨t, ht⟩) := by
          linarith [(abs_le.mp (hpt t ht)).1]
        have hmul := mul_le_mul_of_nonneg_left ((add_le_add_right
          (mul_le_mul_of_nonneg_left hev_ge (inv_nonneg.mpr hs_pos.le)) t).trans hlt.le) hs_pos.le
        rw [mul_add, mul_inv_cancel_left₀ hs_pos.ne'] at hmul
        change s_n * (t - u.1) + γ (Set.projIcc 0 1 zero_le_one t) - ε ≤ 0
        rw [Set.projIcc_of_mem zero_le_one ht]; linarith
      have hmem_cl : q_n ∈ closure (Set.Ico (0 : ℝ) q_n) := by
        rw [closure_Ico hq_pos.ne]; exact ⟨hq_pos.le, le_rfl⟩
      have hmem := hU_closed.closure_subset_iff.mpr hsub hmem_cl
      change s_n * (q_n - u.1) + γ (Set.projIcc 0 1 zero_le_one q_n) - ε ≤ 0 at hmem
      rw [Set.projIcc_of_mem zero_le_one hq_n] at hmem; linarith

private lemma tendsto_skorokhodQuantileMap_of_pinned {γ : C(unitInterval, ℝ)}
    (hγ0 : γ 0 = 0) (hγ1 : γ 1 = 0) {w : ℕ → SkorokhodD01}
    (hw : Tendsto w atTop
      (𝓝 (DavydovZitikisSpace.ofContinuous (continuousMapCube01OneEquiv.symm γ)))) :
    Tendsto (fun n ↦ skorokhodQuantileMap n (w n)) atTop (𝓝 (-continuousToBoundedIoo01LI γ)) := by
  let fγ : C(Cube01 1, ℝ) := continuousMapCube01OneEquiv.symm γ
  let z₀ : SkorokhodD01 := DavydovZitikisSpace.ofContinuous fγ
  let ε : ℕ → ℝ := fun n ↦ DavydovZitikisSpace.supNormD (w n - z₀)
  have hε_nonneg : ∀ n, 0 ≤ ε n := fun _ ↦ DavydovZitikisSpace.supNormD_nonneg _
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hunif := DavydovZitikisSpace.tendstoUniformly_of_tendsto_ofContinuous hw
    refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ :=
      (Metric.tendstoUniformly_iff.mp hunif (δ / 2) (half_pos hδ)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nonneg n)]
    have hle : ε n ≤ δ / 2 := DavydovZitikisSpace.supNormD_le fun s ↦ by
      dsimp only [z₀]
      rw [DavydovZitikisSpace.eval_sub, DavydovZitikisSpace.eval_ofContinuous, abs_sub_comm]
      exact (hN n hn s).le
    linarith
  have hpt_err : ∀ (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      |DavydovZitikisSpace.eval (w n) (fun _ ↦ ⟨t, ht⟩) - γ ⟨t, ht⟩| ≤ ε n := fun n t ht ↦ by
    have h := DavydovZitikisSpace.abs_eval_le_supNormD (w n - z₀) (fun _ ↦ ⟨t, ht⟩)
    dsimp only [ε, z₀, fγ] at h ⊢
    rwa [DavydovZitikisSpace.eval_sub, DavydovZitikisSpace.eval_ofContinuous,
      continuousMapCube01OneEquiv_symm_apply] at h
  have hrate_lim : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * (‖γ‖ + ε n))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    simpa only [zero_mul] using hinv.mul (tendsto_const_nhds.add hε_lim)
  have hγ_uc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hγ_uc (η / 3) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hε_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 3))).and
      (hrate_lim.eventually (gt_mem_nhds hδ_pos)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hε_lt, hrate_lt⟩ := hN n hn
  rw [dist_eq_norm]
  refine (norm_le_of_forall_abs_le (C := 2 * η / 3) fun u ↦ ?_).trans_lt (by linarith)
  let q_n := skorokhodQuantileVal n (w n) u
  let hq_n := skorokhodQuantileVal_mem_Icc n (w n) u
  let s_n : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hs_pos : 0 < s_n := Real.sqrt_pos.mpr (by positivity)
  have hbd_u : |s_n * (q_n - u.1) + γ ⟨q_n, hq_n⟩| ≤ ε n :=
    abs_skorokhodQuantileVal_add_le hγ0 hγ1 n (w n) (hε_nonneg n) (hpt_err n) u
  have hqn_dist : |q_n - u.1| ≤ s_n⁻¹ * (‖γ‖ + ε n) := (le_inv_mul_iff₀ hs_pos).mpr <| by
    calc s_n * |q_n - u.1|
        = |s_n * (q_n - u.1)| := by rw [abs_mul, abs_of_pos hs_pos]
      _ = |(s_n * (q_n - u.1) + γ ⟨q_n, hq_n⟩) - γ ⟨q_n, hq_n⟩| := by ring_nf
      _ ≤ |s_n * (q_n - u.1) + γ ⟨q_n, hq_n⟩| + |γ ⟨q_n, hq_n⟩| := abs_sub _ _
      _ ≤ ε n + ‖γ‖ := add_le_add hbd_u (γ.norm_coe_le_norm ⟨q_n, hq_n⟩)
      _ = ‖γ‖ + ε n := add_comm _ _
  have hosc : |γ ⟨u.1, u.2.1.le, u.2.2.le⟩ - γ ⟨q_n, hq_n⟩| ≤ η / 3 := by
    have hd : dist (⟨u.1, u.2.1.le, u.2.2.le⟩ : unitInterval) ⟨q_n, hq_n⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]; exact hqn_dist.trans_lt hrate_lt
    exact (hδ hd).le
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_neg, Pi.neg_apply, continuousToBoundedIoo01LI_apply]
  change |s_n * (q_n - u.1) - -γ ⟨u.1, u.2.1.le, u.2.2.le⟩| ≤ 2 * η / 3
  calc |s_n * (q_n - u.1) - -γ ⟨u.1, u.2.1.le, u.2.2.le⟩|
      = |(s_n * (q_n - u.1) + γ ⟨q_n, hq_n⟩) +
          (γ ⟨u.1, u.2.1.le, u.2.2.le⟩ - γ ⟨q_n, hq_n⟩)| := by ring_nf
    _ ≤ |s_n * (q_n - u.1) + γ ⟨q_n, hq_n⟩| +
          |γ ⟨u.1, u.2.1.le, u.2.2.le⟩ - γ ⟨q_n, hq_n⟩| := abs_add_le _ _
    _ ≤ ε n + η / 3 := add_le_add hbd_u hosc
    _ ≤ 2 * η / 3 := by linarith

private lemma ae_eval_eq_zero_stdBrownianBridgeMeasure {t : unitInterval}
    (ht : (t : ℝ) * (1 - (t : ℝ)) = 0) :
    ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), γ t = 0 := by
  rw [ae_iff]
  have hlaw := (hasLaw_eval_stdBrownianBridgeMeasure t).map_eq
  have hv : (⟨(t : ℝ) * (1 - (t : ℝ)),
      mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)⟩ : ℝ≥0) = (0 : ℝ≥0) := Subtype.ext ht
  rw [hv, gaussianReal_zero_var] at hlaw
  have hpre : {γ : C(unitInterval, ℝ) | ¬ γ t = 0} =
      (fun γ : C(unitInterval, ℝ) ↦ γ t) ⁻¹' ({0} : Set ℝ)ᶜ := rfl
  rw [hpre, ← Measure.map_apply (ContinuousMap.measurable_eval t)
    (measurableSet_singleton 0).compl, hlaw,
    Measure.dirac_apply' 0 (measurableSet_singleton 0).compl]
  simp

private lemma ae_pinned_stdBrownianBridgeMeasure :
    ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), γ 0 = 0 ∧ γ 1 = 0 := by
  filter_upwards [ae_eval_eq_zero_stdBrownianBridgeMeasure (t := 0) (by simp),
    ae_eval_eq_zero_stdBrownianBridgeMeasure (t := 1) (by simp)] with γ h0 h1 using ⟨h0, h1⟩

private lemma stdBrownianBridgeMeasure_map_neg :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ -γ) =
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  have hw_neg : (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ -γ) =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
    let W₀ := gluedWienerProcess
    have hcont := continuous_gluedWienerProcess
    have h1 := hasLaw_unitIntervalRestrict_stdWienerMeasure
      isPreBrownianReal_gluedWienerProcess hcont
    have h2 := hasLaw_unitIntervalRestrict_stdWienerMeasure
      isPreBrownianReal_gluedWienerProcess.neg (fun ω ↦ (hcont ω).neg)
    have hcomp : unitIntervalRestrict (-W₀) (fun ω ↦ (hcont ω).neg) =
        (fun γ : C(unitInterval, ℝ) ↦ -γ) ∘ unitIntervalRestrict W₀ hcont := by
      ext ω s; simp only [Function.comp_apply, unitIntervalRestrict_apply, ContinuousMap.neg_apply]
      rfl
    calc (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ -γ)
        = (stdWienerInfinitePi.map (unitIntervalRestrict W₀ hcont)).map (fun γ ↦ -γ) := by
            rw [← h1.map_eq]
      _ = stdWienerInfinitePi.map
            ((fun γ : C(unitInterval, ℝ) ↦ -γ) ∘ unitIntervalRestrict W₀ hcont) :=
            AEMeasurable.map_map_of_aemeasurable continuous_neg.measurable.aemeasurable
              h1.aemeasurable
      _ = (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by rw [← hcomp, h2.map_eq]
  rw [coe_stdBrownianBridgeMeasure,
    Measure.map_map continuous_neg.measurable bridgeProjCLM.continuous.measurable]
  have hcomm : ((fun γ : C(unitInterval, ℝ) ↦ -γ) ∘ bridgeProjCLM) =
      bridgeProjCLM ∘ (fun γ : C(unitInterval, ℝ) ↦ -γ) := by ext γ t; simp
  rw [hcomm, ← Measure.map_map bridgeProjCLM.continuous.measurable continuous_neg.measurable,
    hw_neg]

private lemma tendstoInDistribution_uniform_empiricalQuantileProcess
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {U : (n : ℕ) → Fin n → Ω n → Cube01 1}
    (hU_meas : ∀ n i, Measurable (U n i))
    (hU_indep : ∀ n, iIndepFun (U n) (μ n))
    (hU_id : ∀ n (i j : Fin n), (μ n).map (U n i) = (μ n).map (U n j))
    (hU_cdf : ∀ n (i : Fin n) (x : Cube01 1), cubeCdf ((μ n).map (U n i)) x = (x 0 : ℝ)) :
    TendstoInDistribution
      (fun n ω ↦ empiricalQuantileProcess (volume.restrict (Set.Icc (0 : ℝ) 1))
        hasBoundedAwayIntervalDensity_uniform_zero_one n (fun i ↦ (U n i ω 0 : ℝ)))
      atTop continuousToBoundedIoo01LI μ
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  classical
  let P_unif : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP_unif := hasBoundedAwayIntervalDensity_uniform_zero_one
  let U_ext : (n : ℕ) → ℕ → Ω (n + 1) → Cube01 1 := fun n i ω ↦
    if hi : i < n + 1 then U (n + 1) ⟨i, hi⟩ ω else 0
  have hU_ext_meas : ∀ n, ∀ i < n + 1, Measurable (U_ext n i) := fun n i hi ↦ by
    simpa only [U_ext, hi, ↓reduceDIte] using hU_meas (n + 1) ⟨i, hi⟩
  have hU_ext_indep : ∀ n, iIndepFun ((Finset.range (n + 1)).restrict (U_ext n)) (μ (n + 1)) :=
    fun n ↦ by
      let emb : Finset.range (n + 1) → Fin (n + 1) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
      have hemb : Function.Injective emb := fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)
      have heq : (Finset.range (n + 1)).restrict (U_ext n) = U (n + 1) ∘ emb := by
        funext j ω; dsimp only [Finset.restrict, U_ext, Function.comp_apply, emb]
        exact dite_eq_left (Finset.mem_range.mp j.2)
      rw [heq]; exact (hU_indep (n + 1)).precomp (g := emb) hemb
  have hU_ext_iid : ∀ n, ∀ i < n + 1,
      (μ (n + 1)).map (U_ext n i) = (μ (n + 1)).map (U_ext n 0) := fun n i hi ↦ by
    simp only [U_ext, hi, Nat.succ_pos n, ↓reduceDIte]
    exact hU_id (n + 1) ⟨i, hi⟩ ⟨0, Nat.succ_pos n⟩
  have hU0_cdf : ∀ n (x : Cube01 1),
      cubeCdf ((μ (n + 1)).map (U_ext n 0)) x = (x 0 : ℝ) := fun n x ↦ by
    simpa only [U_ext, Nat.succ_pos n, ↓reduceDIte] using hU_cdf (n + 1) ⟨0, Nat.succ_pos n⟩ x
  have hJ : TendstoUniformly (fun n ↦ cubeCdf ((μ (n + 1)).map (U_ext n 0)))
      (cubeCdf (volume : Measure (Cube01 1))) atTop :=
    Metric.tendstoUniformly_iff.mpr fun ε hε ↦ .of_forall fun n x ↦ by
      rw [hU0_cdf n x, cubeCdf_volume, Fin.prod_univ_one, dist_self]; exact hε
  have hD0 := tendstoInDistribution_cubeEmpiricalProcessD SkorokhodD01 (tendsto_add_atTop_nat 1)
    hU_ext_meas hU_ext_indep hU_ext_iid (μ := (volume : Measure (Cube01 1)))
    continuous_cubeCdf_volume hJ
  let Z₀ : C(unitInterval, ℝ) → SkorokhodD01 :=
    DavydovZitikisSpace.ofContinuous ∘ continuousMapCube01OneEquiv.symm
  have hZ₀_cont : Continuous Z₀ :=
    (DavydovZitikisSpace.continuous_ofContinuous (l := 1) (D := SkorokhodD01)).comp
      continuousMapCube01OneEquiv.symm.continuous
  have hmap_bridge : (pinnedBridgeLaw (volume : Measure (Cube01 1)) continuous_cubeCdf_volume :
      Measure C(Cube01 1, ℝ)) =
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
        continuousMapCube01OneEquiv.symm := by
    have h1 := map_continuousMapCube01OneEquiv_pinnedBridgeLaw_volume_eq_stdWienerChord
    have h2 : (fun w : C(unitInterval, ℝ) ↦ (⟨fun t : unitInterval ↦ w t - (t : ℝ) * w 1,
        w.continuous.sub (continuous_subtype_val.mul continuous_const)⟩ : C(unitInterval, ℝ))) =
        ⇑bridgeProjCLM := by ext w t; rfl
    rw [h2, ← coe_stdBrownianBridgeMeasure] at h1
    rw [← h1, Measure.map_map continuousMapCube01OneEquiv.symm.continuous.measurable
      continuousMapCube01OneEquiv.continuous.measurable]; simp [Function.comp_def]
  have hD_pm : (⟨(pinnedBridgeLaw (volume : Measure (Cube01 1)) continuous_cubeCdf_volume :
        Measure C(Cube01 1, ℝ)).map DavydovZitikisSpace.ofContinuous,
      (Measure.isProbabilityMeasure_map_iff hD0.aemeasurable_limit).mpr inferInstance⟩ :
      ProbabilityMeasure SkorokhodD01) =
    ⟨(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map Z₀,
      (Measure.isProbabilityMeasure_map_iff hZ₀_cont.measurable.aemeasurable).mpr inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by
      simp only [ProbabilityMeasure.coe_mk, Z₀]
      rw [hmap_bridge, Measure.map_map DavydovZitikisSpace.continuous_ofContinuous.measurable
        continuousMapCube01OneEquiv.symm.continuous.measurable])
  have hD : TendstoInDistribution
      (fun n ω ↦ cubeEmpiricalProcessD SkorokhodD01 (n + 1) (U_ext n)
        ((μ (n + 1)).map (U_ext n 0)) ω)
      atTop Z₀ (fun n ↦ μ (n + 1)) (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) :=
    ⟨hD0.forall_aemeasurable, hZ₀_cont.measurable.aemeasurable, hD_pm ▸ hD0.tendsto⟩
  have hV_meas_all : ∀ m : ℕ, Measurable (fun ω : Ω m ↦
      empiricalQuantileProcess P_unif hP_unif m (fun i ↦ (U m i ω 0 : ℝ))) := fun m ↦
    (measurable_empiricalQuantileProcess P_unif hP_unif m).comp
      (measurable_pi_iff.mpr fun i ↦
        continuous_subtype_val.measurable.comp ((measurable_pi_apply 0).comp (hU_meas m i)))
  have hΦ_eq : ∀ n (ω : Ω (n + 1)),
      skorokhodQuantileMap n
        (cubeEmpiricalProcessD SkorokhodD01 (n + 1) (U_ext n) ((μ (n + 1)).map (U_ext n 0)) ω) =
        empiricalQuantileProcess P_unif hP_unif (n + 1)
          (fun i ↦ (U (n + 1) i ω 0 : ℝ)) := fun n ω ↦ by
    have : IsProbabilityMeasure ((μ (n + 1)).map (U_ext n 0)) :=
      (Measure.isProbabilityMeasure_map_iff
        (hU_ext_meas n 0 (Nat.succ_pos n)).aemeasurable).mpr inferInstance
    rw [skorokhodQuantileMap_apply_empirical n (U_ext n) ((μ (n + 1)).map (U_ext n 0))
      (hU0_cdf n) ω]; congr 1; ext i; dsimp only [U_ext]; rw [dite_eq_left i.2]
  let g_lim : SkorokhodD01 → lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ := fun w ↦
    if h : ∃ γ : C(unitInterval, ℝ), Z₀ γ = w then
      -continuousToBoundedIoo01LI (Classical.choose h)
    else 0
  have hg_Z₀ : ∀ γ : C(unitInterval, ℝ), g_lim (Z₀ γ) = -continuousToBoundedIoo01LI γ := fun γ ↦ by
    have hex : ∃ γ' : C(unitInterval, ℝ), Z₀ γ' = Z₀ γ := ⟨γ, rfl⟩
    have hinj : Classical.choose hex = γ := continuousMapCube01OneEquiv.symm.injective <| by
      ext s; simpa only [Z₀, Function.comp_apply, DavydovZitikisSpace.eval_ofContinuous] using
        congrFun (congrArg DavydovZitikisSpace.eval (Classical.choose_spec hex)) s
    dsimp only [g_lim]; rw [dite_eq_left hex, hinj]
  have hmeas_lim_neg : AEMeasurable (fun γ : C(unitInterval, ℝ) ↦ g_lim (Z₀ γ))
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
    simp_rw [hg_Z₀]
    exact (continuous_neg.comp continuousToBoundedIoo01LI.continuous).measurable.aemeasurable
  have hshift_neg : TendstoInDistribution
      (fun n ω ↦ empiricalQuantileProcess P_unif hP_unif (n + 1)
        (fun i ↦ (U (n + 1) i ω 0 : ℝ)))
      atTop (fun γ ↦ -continuousToBoundedIoo01LI γ) (fun n ↦ μ (n + 1))
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
    refine (tendstoInDistribution_comp_seq_of_ae_limit hD
      (fun n ↦ (hV_meas_all (n + 1)).aemeasurable.congr (.of_forall fun ω ↦ (hΦ_eq n ω).symm))
      hmeas_lim_neg (ae_pinned_stdBrownianBridgeMeasure.mono fun γ ⟨hγ0, hγ1⟩ w hw ↦ ?_)).congr
      (fun n ↦ .of_forall (hΦ_eq n)) (.of_forall hg_Z₀)
    rw [hg_Z₀ γ]; exact tendsto_skorokhodQuantileMap_of_pinned hγ0 hγ1 hw
  have hpm_neg_eq : (⟨(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
        (fun γ ↦ -continuousToBoundedIoo01LI γ),
      (Measure.isProbabilityMeasure_map_iff
        (continuous_neg.comp continuousToBoundedIoo01LI.continuous).measurable.aemeasurable).mpr
        inferInstance⟩ : ProbabilityMeasure (lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞)) =
    ⟨(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map continuousToBoundedIoo01LI,
      (Measure.isProbabilityMeasure_map_iff
        continuousToBoundedIoo01LI.continuous.measurable.aemeasurable).mpr inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective <| by
      simp only [ProbabilityMeasure.coe_mk]
      have hcomp : (fun γ : C(unitInterval, ℝ) ↦ -continuousToBoundedIoo01LI γ) =
          continuousToBoundedIoo01LI ∘ (fun γ : C(unitInterval, ℝ) ↦ -γ) := by
        ext γ : 1; exact (map_neg continuousToBoundedIoo01LI γ).symm
      rw [hcomp, ← Measure.map_map continuousToBoundedIoo01LI.continuous.measurable
        continuous_neg.measurable, stdBrownianBridgeMeasure_map_neg]
  exact
    { forall_aemeasurable := fun m ↦ (hV_meas_all m).aemeasurable
      aemeasurable_limit := continuousToBoundedIoo01LI.continuous.measurable.aemeasurable
      tendsto := (tendsto_add_atTop_iff_nat 1).mp (hpm_neg_eq ▸ hshift_neg.tendsto) }

/-! #### Step C: $C^1$-extended quantile transport and general empirical quantile FCLT -/

private noncomputable def invDensityClamped (P : Measure ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (f (quantileExt P (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)))⁻¹

private lemma uniformContinuous_invDensityClamped {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    UniformContinuous (invDensityClamped P f) := by
  have heq : invDensityClamped P f =
      (Set.Icc (0 : ℝ) 1).domRestrict (fun u ↦ (f (quantileExt P u))⁻¹) ∘
        Set.projIcc 0 1 zero_le_one := by
    ext s; rfl
  rw [heq]
  have hlip_proj : LipschitzWith 1 (Set.projIcc (0 : ℝ) 1 zero_le_one) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
        Set.abs_projIcc_sub_projIcc zero_le_one
  exact (CompactSpace.uniformContinuous_of_continuous
    (continuousOn_iff_continuous_domRestrict.mp hP.continuousOn_inv_density_quantileExt)).comp
    hlip_proj.uniformContinuous

private lemma abs_invDensityClamped_le {P : Measure ℝ} {f : ℝ → ℝ} {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ u ∈ Set.Icc (0 : ℝ) 1, c ≤ f (quantileExt P u)) (s : ℝ) :
    |invDensityClamped P f s| ≤ c⁻¹ := by
  have hge : c ≤ f (quantileExt P (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) :=
    hc _ (Set.projIcc (0 : ℝ) 1 zero_le_one s).2
  rw [invDensityClamped, abs_of_pos (inv_pos.mpr (hc_pos.trans_le hge))]
  exact inv_anti₀ hc_pos hge

private noncomputable def quantileC1Ext (P : Measure ℝ) (f : ℝ → ℝ) (a : ℝ) (t : ℝ) : ℝ :=
  a + ∫ s in (0 : ℝ)..t, invDensityClamped P f s

private lemma hasDerivAt_quantileC1Ext {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (t : ℝ) :
    HasDerivAt (quantileC1Ext P f a) (invDensityClamped P f t) t := by
  have hcont := (uniformContinuous_invDensityClamped hP).continuous
  have hadd := (hasDerivAt_const t a).add
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt)
  rwa [zero_add] at hadd

private lemma continuous_quantileC1Ext {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    Continuous (quantileC1Ext P f a) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_quantileC1Ext hP t).continuousAt

private lemma quantileC1Ext_eq_quantileExt {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quantileC1Ext P f a t = quantileExt P t := by
  let D : ℝ → ℝ := fun w ↦ quantileC1Ext P f a w - quantileExt P w
  have hD0 : D 0 = 0 := by simp [D, quantileC1Ext, hP.quantileExt_zero]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact sub_eq_zero.mp hD0
  · have hD_cont : ContinuousOn D (Set.Icc 0 t) :=
      ((continuous_quantileC1Ext hP).continuousOn.sub hP.continuousOn_quantileExt).mono
        (Set.Icc_subset_Icc le_rfl ht.2)
    have hD_deriv : ∀ w ∈ Set.Ioo 0 t, HasDerivAt D 0 w := fun w hw ↦ by
      have hw01 : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw.1, hw.2.trans_le ht.2⟩
      have hq_deriv : HasDerivAt (quantileExt P) (f (P.quantile w))⁻¹ w :=
        (hP.hasDerivAt_quantile hw01).congr_of_eventuallyEq
          (Filter.Eventually.mono (Ioo_mem_nhds hw01.1 hw01.2) fun z hz ↦
            quantileExt_of_mem_Ioo P hz)
      have hclamp_w : invDensityClamped P f w = (f (P.quantile w))⁻¹ := by
        rw [invDensityClamped,
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hw01.1.le, hw01.2.le⟩),
          quantileExt_of_mem_Ioo P hw01]
      have hsub := (hasDerivAt_quantileC1Ext hP w).sub hq_deriv
      rwa [hclamp_w, sub_self] at hsub
    obtain ⟨_, -, hslope⟩ := exists_hasDerivAt_eq_slope D (fun _ ↦ (0 : ℝ)) ht0 hD_cont hD_deriv
    rw [hD0, sub_zero, sub_zero] at hslope
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right ht0.ne')

private lemma exists_quantileC1Ext_sub_eq {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (x y : ℝ) :
    ∃ ξ ∈ Set.uIcc x y, quantileC1Ext P f a x - quantileC1Ext P f a y =
      invDensityClamped P f ξ * (x - y) := by
  have aux : ∀ {u v : ℝ}, u < v → ∃ ξ ∈ Set.Icc u v,
      quantileC1Ext P f a v - quantileC1Ext P f a u = invDensityClamped P f ξ * (v - u) :=
    fun {u v} huv ↦ by
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (quantileC1Ext P f a)
        (invDensityClamped P f) huv (continuous_quantileC1Ext hP).continuousOn
        fun w _ ↦ hasDerivAt_quantileC1Ext hP w
      exact ⟨ξ, Set.Ioo_subset_Icc_self hξ,
        by linarith [(eq_div_iff (sub_ne_zero.mpr huv.ne')).mp hslope]⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨ξ, hξ, hmv⟩ := aux hxy
    exact ⟨ξ, (Set.uIcc_of_le hxy.le).symm ▸ hξ, by linarith⟩
  · exact ⟨x, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨ξ, hξ, hmv⟩ := aux hyx
    exact ⟨ξ, by rwa [Set.uIcc_comm, Set.uIcc_of_le hyx.le], hmv⟩

private lemma abs_sqrt_mul_quantileC1Ext_diff_le {P : Measure ℝ} {f : ℝ → ℝ} {a b c : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (hc_pos : 0 < c)
    (hc : ∀ u ∈ Set.Icc (0 : ℝ) 1, c ≤ f (quantileExt P u)) (n : ℕ) (u u_base r₁ r₂ : ℝ) :
    |Real.sqrt (n : ℝ) * (quantileC1Ext P f a (u + (Real.sqrt (n : ℝ))⁻¹ * r₁) - u_base) -
        Real.sqrt (n : ℝ) * (quantileC1Ext P f a (u + (Real.sqrt (n : ℝ))⁻¹ * r₂) - u_base)| ≤
      c⁻¹ * |r₁ - r₂| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, sub_self, abs_zero]; positivity
  · have hs_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    obtain ⟨ξ, -, hmv⟩ := exists_quantileC1Ext_sub_eq hP
      (u + (Real.sqrt (n : ℝ))⁻¹ * r₁) (u + (Real.sqrt (n : ℝ))⁻¹ * r₂)
    have hdiff :
        Real.sqrt (n : ℝ) * (quantileC1Ext P f a (u + (Real.sqrt (n : ℝ))⁻¹ * r₁) - u_base) -
          Real.sqrt (n : ℝ) * (quantileC1Ext P f a (u + (Real.sqrt (n : ℝ))⁻¹ * r₂) - u_base) =
          invDensityClamped P f ξ * (r₁ - r₂) := by
      have h1 : (u + (Real.sqrt (n : ℝ))⁻¹ * r₁) - (u + (Real.sqrt (n : ℝ))⁻¹ * r₂) =
          (Real.sqrt (n : ℝ))⁻¹ * (r₁ - r₂) := by ring
      calc Real.sqrt (n : ℝ) * (quantileC1Ext P f a (u + (Real.sqrt (n : ℝ))⁻¹ * r₁) - u_base) -
            Real.sqrt (n : ℝ) * (quantileC1Ext P f a (u + (Real.sqrt (n : ℝ))⁻¹ * r₂) - u_base)
          = Real.sqrt (n : ℝ) * (quantileC1Ext P f a (u + (Real.sqrt (n : ℝ))⁻¹ * r₁) -
              quantileC1Ext P f a (u + (Real.sqrt (n : ℝ))⁻¹ * r₂)) := by ring
        _ = Real.sqrt (n : ℝ) *
              (invDensityClamped P f ξ * ((Real.sqrt (n : ℝ))⁻¹ * (r₁ - r₂))) := by rw [hmv, h1]
        _ = invDensityClamped P f ξ * (r₁ - r₂) := by field_simp [hs_pos.ne']
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_invDensityClamped_le hc_pos hc ξ) (abs_nonneg _)

private noncomputable def quantileTransportStep {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (n : ℕ)
    (h : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞) :
    lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ :=
  ⟨fun u ↦ Real.sqrt (n : ℝ) *
      (quantileC1Ext P f a (u.1 + (Real.sqrt (n : ℝ))⁻¹ * h u) - quantileC1Ext P f a u.1),
    by
      obtain ⟨c, hc_pos, hc⟩ := hP.pos_lower_bound_density_quantileExt
      refine memℓp_infty ⟨c⁻¹ * ‖h‖, ?_⟩
      rintro _ ⟨u, rfl⟩; dsimp only; rw [Real.norm_eq_abs]
      have h0 := abs_sqrt_mul_quantileC1Ext_diff_le hP hc_pos hc n u.1
        (quantileC1Ext P f a u.1) (h u) 0
      simp only [mul_zero, add_zero, sub_self, sub_zero] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (abs_apply_le_norm h u) (inv_nonneg.mpr hc_pos.le))⟩

private noncomputable def quantileTransportLimit {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b)
    (h : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞) :
    lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ :=
  ⟨fun u ↦ invDensityClamped P f u.1 * h u,
    by
      obtain ⟨c, hc_pos, hc⟩ := hP.pos_lower_bound_density_quantileExt
      refine memℓp_infty ⟨c⁻¹ * ‖h‖, ?_⟩
      rintro _ ⟨u, rfl⟩; dsimp only; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_invDensityClamped_le hc_pos hc u.1)
        (abs_apply_le_norm h u) (abs_nonneg _) (inv_nonneg.mpr hc_pos.le)⟩

private lemma measurable_quantileTransportStep {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (n : ℕ) :
    Measurable (quantileTransportStep hP n) := by
  obtain ⟨c, hc_pos, hc⟩ := hP.pos_lower_bound_density_quantileExt
  have hlip : LipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc_pos.le⟩ (quantileTransportStep hP n) := by
    refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine norm_le_of_forall_abs_le fun u ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply]
    exact (abs_sqrt_mul_quantileC1Ext_diff_le hP hc_pos hc n u.1
      (quantileC1Ext P f a u.1) (h₁ u) (h₂ u)).trans
      (mul_le_mul_of_nonneg_left (abs_apply_le_norm (h₁ - h₂) u) (inv_nonneg.mpr hc_pos.le))
  exact hlip.continuous.measurable

private lemma tendsto_quantileTransportStep {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b)
    (h_seq : ℕ → lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞)
    (h : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞) (hlim : Tendsto h_seq atTop (𝓝 h)) :
    Tendsto (fun n ↦ quantileTransportStep hP n (h_seq n)) atTop
      (𝓝 (quantileTransportLimit hP h)) := by
  obtain ⟨c, hc_pos, hc⟩ := hP.pos_lower_bound_density_quantileExt
  have hrate : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * ‖h_seq n‖) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [zero_mul] using hinv.mul hlim.norm
  have hdiff_lim : Tendsto (fun n ↦ c⁻¹ * ‖h_seq n - h‖) atTop (𝓝 0) := by
    simpa only [dist_self, mul_zero, ← dist_eq_norm] using
      (tendsto_const_nhds (x := c⁻¹)).mul (hlim.dist (tendsto_const_nhds (x := h)))
  refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
  have hden_pos : 0 < 3 * (‖h‖ + 1) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp (uniformContinuous_invDensityClamped hP)
    (η / (3 * (‖h‖ + 1))) (div_pos hη hden_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((eventually_ge_atTop 1).and (hrate.eventually (gt_mem_nhds hδ_pos))).and
      (hdiff_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 3))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨hn1, hrate_lt⟩, hdiff_lt⟩ := hN n hn
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  rw [dist_eq_norm]
  refine (norm_le_of_forall_abs_le (C := 2 * η / 3) fun u ↦ ?_).trans_lt (by linarith)
  obtain ⟨ξ, hξ_mem, hmv⟩ := exists_quantileC1Ext_sub_eq hP
    (u.1 + (Real.sqrt (n : ℝ))⁻¹ * h_seq n u) u.1
  rw [add_sub_cancel_left] at hmv
  have hgn_eq : quantileTransportStep hP n (h_seq n) u = invDensityClamped P f ξ * h_seq n u := by
    dsimp only [quantileTransportStep]; rw [hmv]; field_simp [hs_pos.ne']
  have hξ_dist : dist ξ u.1 < δ := by
    rw [Real.dist_eq]
    have hξ_le : |ξ - u.1| ≤ |(u.1 + (Real.sqrt (n : ℝ))⁻¹ * h_seq n u) - u.1| := by
      rcases Set.mem_uIcc.mp hξ_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)] at hξ_le
    exact (hξ_le.trans (mul_le_mul_of_nonneg_left (abs_apply_le_norm (h_seq n) u)
      (inv_pos.mpr hs_pos).le)).trans_lt hrate_lt
  rw [lp.coeFn_sub, Pi.sub_apply]
  change |quantileTransportStep hP n (h_seq n) u - quantileTransportLimit hP h u| ≤ 2 * η / 3
  rw [hgn_eq]; dsimp only [quantileTransportLimit]
  calc |invDensityClamped P f ξ * h_seq n u - invDensityClamped P f u.1 * h u|
      = |invDensityClamped P f ξ * (h_seq n u - h u) +
          (invDensityClamped P f ξ - invDensityClamped P f u.1) * h u| := by ring_nf
    _ ≤ |invDensityClamped P f ξ| * |h_seq n u - h u| +
          |invDensityClamped P f ξ - invDensityClamped P f u.1| * |h u| := by
          simpa only [abs_mul] using abs_add_le
            (invDensityClamped P f ξ * (h_seq n u - h u))
            ((invDensityClamped P f ξ - invDensityClamped P f u.1) * h u)
    _ ≤ c⁻¹ * ‖h_seq n - h‖ + (η / (3 * (‖h‖ + 1))) * (‖h‖ + 1) :=
          add_le_add (mul_le_mul (abs_invDensityClamped_le hc_pos hc ξ)
            (abs_apply_le_norm (h_seq n - h) u) (abs_nonneg _) (inv_nonneg.mpr hc_pos.le))
            (mul_le_mul (hδ hξ_dist).le ((abs_apply_le_norm h u).trans (by linarith))
              (abs_nonneg _) (div_pos hη hden_pos).le)
    _ = c⁻¹ * ‖h_seq n - h‖ + η / 3 := by congr 1; field_simp [hden_pos.ne']
    _ ≤ 2 * η / 3 := by linarith

/-- **Functional Central Limit Theorem for the empirical quantile process** (triangular-array form):
under `HasBoundedAwayIntervalDensity P f a b`, if for each `n : ℕ` the variables
`X n 0, ..., X n (n - 1)` are independent with common law `P`, then
`empiricalQuantileProcess P hP n (fun i ↦ X n i ω)` converges in distribution in
$\ell^\infty(0, 1)$ to `quantileBridgeLimit P hP` under `stdBrownianBridgeMeasure`. -/
theorem tendstoInDistribution_empiricalQuantileProcess (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hindep : ∀ n, iIndepFun (X n) (μ n))
    (hX : ∀ n i, HasLaw (X n i) P (μ n)) :
    TendstoInDistribution
      (fun n ω ↦ empiricalQuantileProcess P hP n (fun i ↦ X n i ω))
      atTop (quantileBridgeLimit P hP) μ
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have : NullSingletonClass P := hP.nullSingletonClass
  let X₀ : (n : ℕ) → Fin n → Ω n → ℝ := fun n i ↦ (hX n i).aemeasurable.mk (X n i)
  have hX₀_meas : ∀ n i, Measurable (X₀ n i) := fun n i ↦ (hX n i).aemeasurable.measurable_mk
  have hX₀_ae : ∀ n i, X n i =ᵐ[μ n] X₀ n i := fun n i ↦ (hX n i).aemeasurable.ae_eq_mk
  have hX₀_indep : ∀ n, iIndepFun (X₀ n) (μ n) := fun n ↦ (hindep n).congr (hX₀_ae n)
  have hX₀_law : ∀ n i, HasLaw (X₀ n i) P (μ n) := fun n i ↦ (hX n i).congr (hX₀_ae n i).symm
  let uMap : ℝ → Cube01 1 := fun x _ ↦ Set.projIcc 0 1 zero_le_one (cdf P x)
  have huMap_meas : Measurable uMap :=
    measurable_pi_iff.mpr fun _ ↦ continuous_projIcc.measurable.comp hP.continuous_cdf.measurable
  let U : (n : ℕ) → Fin n → Ω n → Cube01 1 := fun n i ω ↦ uMap (X₀ n i ω)
  have hU_meas : ∀ n i, Measurable (U n i) := fun n i ↦ huMap_meas.comp (hX₀_meas n i)
  have hU_indep : ∀ n, iIndepFun (U n) (μ n) := fun n ↦
    (hX₀_indep n).comp (fun _ ↦ uMap) (fun _ ↦ huMap_meas)
  have hU_map_eq : ∀ n (i : Fin n), (μ n).map (U n i) = P.map uMap := fun n i ↦ by
    rw [show U n i = uMap ∘ X₀ n i from rfl,
      ← Measure.map_map huMap_meas (hX₀_meas n i), (hX₀_law n i).map_eq]
  have hU_id : ∀ n (i j : Fin n), (μ n).map (U n i) = (μ n).map (U n j) := fun n i j ↦ by
    rw [hU_map_eq n i, hU_map_eq n j]
  have hU_cdf : ∀ n (i : Fin n) (x : Cube01 1),
      cubeCdf ((μ n).map (U n i)) x = (x 0 : ℝ) := fun n i x ↦ by
    rw [hU_map_eq n i, cubeCdf_def, Measure.real,
      Measure.map_apply huMap_meas (measurableSet_cubeQuadrant x)]
    have hpre : uMap ⁻¹' cubeQuadrant x = cdf P ⁻¹' Set.Iic (x 0 : ℝ) := by
      ext z; simp only [Set.mem_preimage, mem_cubeQuadrant, Fin.forall_fin_one, uMap]
      change (Set.projIcc 0 1 zero_le_one (cdf P z) : ℝ) ≤ (x 0 : ℝ) ↔ cdf P z ≤ (x 0 : ℝ)
      rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨cdf_nonneg P z, cdf_le_one P z⟩)]
    rw [hpre, ← Measure.map_apply hP.continuous_cdf.measurable measurableSet_Iic,
      P.cdf_map_eq_volume_restrict, Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic (x 0 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (x 0 : ℝ) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨htx, h0, _⟩ ↦ ⟨h0, htx⟩, fun ⟨h0, htx⟩ ↦ ⟨htx, h0, htx.trans (x 0).2.2⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (x 0).2.1]
  have hV_td := tendstoInDistribution_uniform_empiricalQuantileProcess hU_meas hU_indep hU_id hU_cdf
  refine (PaperLib.MeasureTheory.TendstoInDistribution.comp_seq_of_measurable hV_td
    (tendsto_quantileTransportStep hP) (measurable_quantileTransportStep hP)).congr
    (fun n ↦ ?_) (.of_forall fun γ ↦ ?_)
  · rcases eq_or_ne n 0 with rfl | hn
    · exact .of_forall fun ω ↦ by ext u; simp [quantileTransportStep]
    · have : NeZero n := ⟨hn⟩
      have hs_pos : 0 < Real.sqrt (n : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hae_Ioo : ∀ᵐ ω ∂(μ n), ∀ i : Fin n, X₀ n i ω ∈ Set.Ioo a b :=
        ae_all_iff.mpr fun i ↦ (ae_map_iff (hX₀_meas n i).aemeasurable measurableSet_Ioo).mp
          ((hX₀_law n i).map_eq ▸ hP.ae_mem_Ioo)
      filter_upwards [hae_Ioo, ae_all_iff.mpr (hX₀_ae n)] with ω hω_Ioo hω_eq
      ext u
      let u_s : Fin n → ℝ := fun i ↦ (U n i ω 0 : ℝ)
      have hu_s_eq : ∀ i : Fin n, u_s i = cdf P (X₀ n i ω) := fun i ↦
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨cdf_nonneg P _, cdf_le_one P _⟩)
      have hu_s_Icc : ∀ i : Fin n, u_s i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ (U n i ω 0).2
      have hcomp_sample : (fun i : Fin n ↦ X n i ω) = quantileExt P ∘ u_s := by
        ext i; rw [hω_eq i, Function.comp_apply, hu_s_eq i,
          hP.quantileExt_cdf (Set.Ioo_subset_Icc_self (hω_Ioo i))]
      have hq_bdd : ∀ v ∈ Set.Ioo (0 : ℝ) 1, |P.quantile v| ≤ max |a| |b| := fun v hv ↦ by
        have hq := hP.quantile_mem_Ioo hv
        exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hq.1],
          hq.2.le.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
      have hmono : MonotoneOn (quantileExt P) (Set.Icc (0 : ℝ) 1) :=
        (monotone_quantileExt hq_bdd).monotoneOn _
      let Γ_inv : ℝ := (TauCeti.Probability.empiricalFiniteMeasure u_s : Measure ℝ).quantile u.1
      have hΓ_Icc : Γ_inv ∈ Set.Icc (0 : ℝ) 1 := by
        obtain ⟨k, hk_lt, hu_le⟩ := exists_fin_mem_step_interval (n := n) u.2
        dsimp only [Γ_inv]
        rw [empiricalFiniteMeasure_quantile_eq_sortTuple u_s hk_lt hu_le u.2.2,
          sortTuple_apply, TauCeti.orderStatistic_def]
        exact hu_s_Icc (Tuple.sort u_s k)
      have harg_eq : u.1 + (Real.sqrt (n : ℝ))⁻¹ *
          empiricalQuantileProcess (volume.restrict (Set.Icc (0 : ℝ) 1))
            hasBoundedAwayIntervalDensity_uniform_zero_one n u_s u = Γ_inv := by
        rw [empiricalQuantileProcess_apply, quantile_uniform_zero_one u.2,
          inv_mul_cancel_left₀ hs_pos.ne', add_sub_cancel]
      change quantileTransportStep hP n _ u = empiricalQuantileProcess P hP n (fun i ↦ X n i ω) u
      dsimp only [quantileTransportStep]
      rw [harg_eq, quantileC1Ext_eq_quantileExt hP hΓ_Icc,
        quantileC1Ext_eq_quantileExt hP ⟨u.2.1.le, u.2.2.le⟩,
        quantileExt_of_mem_Ioo P u.2, hcomp_sample, empiricalQuantileProcess_apply,
        empiricalFiniteMeasure_comp_quantile_of_monotoneOn u_s hu_s_Icc hmono u.2]
  · ext u; dsimp only [quantileTransportLimit]
    rw [continuousToBoundedIoo01LI_apply, quantileBridgeLimit_apply, invDensityClamped,
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨u.2.1.le, u.2.2.le⟩),
      quantileExt_of_mem_Ioo P u.2, div_eq_inv_mul]

/-- Transfer of `tendstoInDistribution_empiricalQuantileProcess` to any standard Brownian bridge
`B : Ω' → C(unitInterval, ℝ)` satisfying `HasLaw B stdBrownianBridgeMeasure μ'`. -/
theorem tendstoInDistribution_empiricalQuantileProcess_of_hasLaw
    (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {B : Ω' → C(unitInterval, ℝ)}
    (hB : HasLaw B (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) μ')
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hindep : ∀ n, iIndepFun (X n) (μ n))
    (hX : ∀ n i, HasLaw (X n i) P (μ n)) :
    TendstoInDistribution
      (fun n ω ↦ empiricalQuantileProcess P hP n (fun i ↦ X n i ω))
      atTop (fun ω' ↦ quantileBridgeLimit P hP (B ω')) μ μ' := by
  have hbase := tendstoInDistribution_empiricalQuantileProcess P hP hindep hX
  have hlaw := HasLaw.hasLaw_quantileBridgeLimit hB P hP
  have hpm : (⟨μ'.map (fun ω' ↦ quantileBridgeLimit P hP (B ω')),
      (Measure.isProbabilityMeasure_map_iff hlaw.aemeasurable).mpr inferInstance⟩ :
      ProbabilityMeasure (lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞)) =
    ⟨(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (quantileBridgeLimit P hP),
      (Measure.isProbabilityMeasure_map_iff hbase.aemeasurable_limit).mpr inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hlaw.map_eq
  exact ⟨hbase.forall_aemeasurable, hlaw.aemeasurable, hpm.symm ▸ hbase.tendsto⟩

/-- **Functional Central Limit Theorem for the empirical quantile process** (single i.i.d. sequence
form): under `HasBoundedAwayIntervalDensity P f a b`, if `X : ℕ → Ω → ℝ` is an independent sequence
with common law `P`, then `empiricalQuantileProcess P hP n (fun i : Fin n ↦ X i ω)` converges in
distribution in $\ell^\infty(0, 1)$ to `quantileBridgeLimit P hP` under
`stdBrownianBridgeMeasure`. -/
theorem tendstoInDistribution_empiricalQuantileProcess_seq (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) :
    TendstoInDistribution
      (fun n ω ↦ empiricalQuantileProcess P hP n (fun i : Fin n ↦ X i ω))
      atTop (quantileBridgeLimit P hP) (fun _ ↦ μ)
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) :=
  tendstoInDistribution_empiricalQuantileProcess P hP
    (fun _ ↦ hindep.precomp Fin.val_injective) (fun _ i ↦ hX i)

/-- Single-sequence i.i.d. transfer of `tendstoInDistribution_empiricalQuantileProcess_seq` to any
standard Brownian bridge `B : Ω' → C(unitInterval, ℝ)` with law `stdBrownianBridgeMeasure`. -/
theorem tendstoInDistribution_empiricalQuantileProcess_seq_of_hasLaw
    (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {B : Ω' → C(unitInterval, ℝ)}
    (hB : HasLaw B (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) μ')
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) :
    TendstoInDistribution
      (fun n ω ↦ empiricalQuantileProcess P hP n (fun i : Fin n ↦ X i ω))
      atTop (fun ω' ↦ quantileBridgeLimit P hP (B ω')) (fun _ ↦ μ) μ' :=
  tendstoInDistribution_empiricalQuantileProcess_of_hasLaw P hP hB
    (fun _ ↦ hindep.precomp Fin.val_injective) (fun _ i ↦ hX i)

/-- Intended-domain inhabitation and non-degeneracy witness: for every probability law `P`
satisfying `HasBoundedAwayIntervalDensity P f a b`, the infinite product space `(ℕ → ℝ, P^ℕ)`
carries a genuine i.i.d. sequence whose empirical quantile processes converge in distribution in
$\ell^\infty(0, 1)$ to `quantileBridgeLimit P hP` with strictly positive midpoint variance. -/
theorem exists_iid_tendstoInDistribution_empiricalQuantileProcess
    (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b) :
    let uhalf : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    0 < cov[fun γ ↦ quantileBridgeLimit P hP γ uhalf,
      fun γ ↦ quantileBridgeLimit P hP γ uhalf;
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))] ∧
    ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ) (X : ℕ → (ℕ → ℝ) → ℝ),
      iIndepFun X μ ∧ (∀ i, HasLaw (X i) P μ) ∧
      TendstoInDistribution
        (fun n ω ↦ empiricalQuantileProcess P hP n (fun i : Fin n ↦ X i ω))
        atTop (quantileBridgeLimit P hP) (fun _ ↦ μ)
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  intro uhalf
  refine ⟨?_, Measure.infinitePi (fun _ : ℕ ↦ P), inferInstance, fun i ω ↦ ω i,
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P),
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩, ?_⟩
  · obtain ⟨c, hc_pos, hc⟩ := hP.exists_pos_lower_bound
    have hq_mem : P.quantile uhalf.1 ∈ Set.Icc a b :=
      Set.Ioo_subset_Icc_self (hP.quantile_mem_Ioo uhalf.2)
    have hf_pos : 0 < f (P.quantile uhalf.1) := hc_pos.trans_le (hc _ hq_mem)
    rw [covariance_quantileBridgeLimit P hP uhalf uhalf]
    have hnum : (0 : ℝ) < min uhalf.1 uhalf.1 - uhalf.1 * uhalf.1 := by norm_num [uhalf]
    exact div_pos hnum (mul_pos hf_pos hf_pos)
  · exact tendstoInDistribution_empiricalQuantileProcess_seq P hP
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P))
      (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩)

end EmpiricalQuantileProcess

end PaperLib.ProbabilityTheory
