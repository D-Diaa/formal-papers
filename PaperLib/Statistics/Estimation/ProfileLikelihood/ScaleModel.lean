/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gamma
public import PaperLib.Probability.Cdf.SublevelLimit

import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Stratified Scale Transformation Models, Profile Likelihood Invariance, and Bootstrap Exactness

Finite-sample equivariance and pivot-invariance theory for homogeneous and stratified scale
transformation models (`y_{ij} = σ_i u_{ij}` with unit-scale density kernels `g₀ i j u ψ`):
1. Scale-family densities `PaperLib.ProbabilityTheory.scaleFamilyDensity`, sample scaling maps
   and bundled equivalences, Lebesgue `withDensity` and product pushforwards, and Jacobian shifts
   for `PaperLib.ProbabilityTheory.scaleLogLik` and
   `PaperLib.ProbabilityTheory.stratifiedScaleLogLik`.
2. Constrained and joint `IsMaxOn` MLE scale equivariance and exact scale invariance of profile
   log-likelihood differences, likelihood ratios, and the signed likelihood root.
3. `PaperLib.ProbabilityTheory.IsStratifiedScaleInvariant`,
   `PaperLib.ProbabilityTheory.stratifiedScaleMeasure`, exact nuisance-free pushforward laws and
   `ProbabilityTheory.sublevelCdf`, finite-sample constrained bootstrap exactness,
   `ProbabilityTheory.gammaMeasure` specialization via `TauCeti`, and a finite-sample sharpness
   witness separating `sublevelCdf` across `ψ₁ ≠ ψ₂`.

## Main declarations

- `PaperLib.ProbabilityTheory.scaleFamilyDensity`, `PaperLib.ProbabilityTheory.scaleVec`,
  `PaperLib.ProbabilityTheory.scaleStratifiedSample`,
  `PaperLib.ProbabilityTheory.scaleStratifiedSampleEquiv`,
  `PaperLib.ProbabilityTheory.scaleStratifiedSampleMeasurableEquiv`,
  `PaperLib.ProbabilityTheory.map_const_mul_withDensity_scaleFamilyDensity`,
  `PaperLib.ProbabilityTheory.map_scaleVec_pi`,
  `PaperLib.ProbabilityTheory.map_scaleStratifiedSample_pi`,
  `PaperLib.ProbabilityTheory.scaleLogLik`,
  `PaperLib.ProbabilityTheory.scaleLogLik_mul_scaleVec`,
  `PaperLib.ProbabilityTheory.stratifiedScaleLogLik`,
  `PaperLib.ProbabilityTheory.stratifiedScaleLogLik_mul_scaleStratifiedSample`.
- `PaperLib.ProbabilityTheory.isMaxOn_stratifiedScaleLogLik_scaleStratifiedSample`,
  `PaperLib.ProbabilityTheory.isMaxOn_prod_stratifiedScaleLogLik_scaleStratifiedSample`,
  `PaperLib.ProbabilityTheory.stratifiedScaleLogLik_sub_eq`,
  `PaperLib.ProbabilityTheory.exp_scaleLogLik_sub_eq_prod`,
  `PaperLib.ProbabilityTheory.prod_scaleFamily_likelihoodRatio_cancel`,
  `PaperLib.ProbabilityTheory.stratifiedScale_signedLikelihoodRoot_eq`.
- `PaperLib.ProbabilityTheory.IsStratifiedScaleInvariant`,
  `PaperLib.ProbabilityTheory.stratifiedScaleMeasure`,
  `PaperLib.ProbabilityTheory.map_stratifiedScaleMeasure_of_isStratifiedScaleInvariant`,
  `PaperLib.ProbabilityTheory.sublevelCdf_stratifiedScaleMeasure_of_isStratifiedScaleInvariant`,
  `PaperLib.ProbabilityTheory.sublevelCdf_stratifiedScaleMeasure_constrainedBootstrap_eq`,
  `PaperLib.ProbabilityTheory.map_const_mul_gammaMeasure_one`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_inv_eq_scaleFamilyDensity`,
  `PaperLib.ProbabilityTheory.map_pi_gammaMeasure_of_isStratifiedScaleInvariant`,
  `PaperLib.ProbabilityTheory.sublevelCdf_pi_gammaMeasure_of_isStratifiedScaleInvariant`,
  `PaperLib.ProbabilityTheory.exists_isStratifiedScaleInvariant_sublevelCdf_ne_of_interest`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Scale-family densities, sample scaling, pushforwards, and log-likelihood shifts -/

section UnivariateScaleDensity

/-- Univariate scale-family density `σ⁻¹ * g₀ (y / σ) ψ` generated from a unit-scale kernel `g₀`. -/
noncomputable def scaleFamilyDensity (g₀ : ℝ → ℝ → ℝ) (ψ σ y : ℝ) : ℝ := σ⁻¹ * g₀ (y / σ) ψ

/-- Defining formula for `PaperLib.ProbabilityTheory.scaleFamilyDensity`. -/
theorem scaleFamilyDensity_def (g₀ : ℝ → ℝ → ℝ) (ψ σ : ℝ) :
    scaleFamilyDensity g₀ ψ σ = fun y ↦ σ⁻¹ * g₀ (y / σ) ψ := by rfl

@[simp, grind =] theorem scaleFamilyDensity_apply (g₀ : ℝ → ℝ → ℝ) (ψ σ y : ℝ) :
    scaleFamilyDensity g₀ ψ σ y = σ⁻¹ * g₀ (y / σ) ψ := by rfl

@[simp high] theorem scaleFamilyDensity_one (g₀ : ℝ → ℝ → ℝ) (ψ y : ℝ) :
    scaleFamilyDensity g₀ ψ 1 y = g₀ y ψ := by simp [scaleFamilyDensity_apply]

/-- `PaperLib.ProbabilityTheory.scaleFamilyDensity` is nonnegative for `σ > 0` whenever
`g₀ · ψ ≥ 0`. -/
theorem scaleFamilyDensity_nonneg {g₀ : ℝ → ℝ → ℝ} {ψ σ : ℝ} (hσ : 0 < σ)
    (hg₀ : ∀ u, 0 ≤ g₀ u ψ) (y : ℝ) : 0 ≤ scaleFamilyDensity g₀ ψ σ y :=
  mul_nonneg (inv_nonneg.mpr hσ.le) (hg₀ (y / σ))

/-- `PaperLib.ProbabilityTheory.scaleFamilyDensity` is positive when `σ > 0` and
`0 < g₀ (y / σ) ψ`. -/
theorem scaleFamilyDensity_pos {g₀ : ℝ → ℝ → ℝ} {ψ σ y : ℝ} (hσ : 0 < σ)
    (hg₀ : 0 < g₀ (y / σ) ψ) : 0 < scaleFamilyDensity g₀ ψ σ y :=
  mul_pos (inv_pos.mpr hσ) hg₀

/-- Multiplicative Jacobian covariance of `PaperLib.ProbabilityTheory.scaleFamilyDensity` for
`σ ≠ 0`. -/
theorem scaleFamilyDensity_mul (g₀ : ℝ → ℝ → ℝ) (ψ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (τ y : ℝ) :
    scaleFamilyDensity g₀ ψ (σ * τ) (σ * y) = σ⁻¹ * scaleFamilyDensity g₀ ψ τ y := by
  rw [scaleFamilyDensity_apply, scaleFamilyDensity_apply, mul_inv,
    mul_div_mul_left y τ hσ, mul_assoc]

/-- Pushing forward `volume.withDensity (fun u ↦ ENNReal.ofReal (g₀ u ψ))` along `u ↦ σ * u`
(`0 < σ`) yields `volume.withDensity (fun y ↦ ENNReal.ofReal (scaleFamilyDensity g₀ ψ σ y))`. -/
theorem map_const_mul_withDensity_scaleFamilyDensity {g₀ : ℝ → ℝ → ℝ} {ψ σ : ℝ}
    (hσ : 0 < σ) (hg₀ : Measurable fun u ↦ g₀ u ψ) :
    Measure.map (fun u : ℝ ↦ σ * u) (volume.withDensity fun u ↦ ENNReal.ofReal (g₀ u ψ)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (scaleFamilyDensity g₀ ψ σ y) := by
  have hT : Measurable fun u : ℝ ↦ σ * u := measurable_const_mul σ
  let F : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g₀ (y / σ) ψ)
  have hF : Measurable F := (hg₀.comp (measurable_id.div_const σ)).ennreal_ofReal
  ext s hs; rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs]
  have hcongr : ∀ u : ℝ, ENNReal.ofReal (g₀ u ψ) = F (σ * u) := fun u ↦ by
    dsimp [F]; rw [mul_div_cancel_left₀ u hσ.ne']
  calc
    ∫⁻ u in (fun u ↦ σ * u) ⁻¹' s, ENNReal.ofReal (g₀ u ψ)
      = ∫⁻ u in (fun u ↦ σ * u) ⁻¹' s, F (σ * u) := by simp_rw [hcongr]
    _ = ∫⁻ y in s, F y ∂Measure.map (fun u ↦ σ * u) volume := (setLIntegral_map hs hF hT).symm
    _ = ENNReal.ofReal σ⁻¹ * ∫⁻ y in s, F y := by
        rw [Real.map_volume_mul_left hσ.ne', setLIntegral_smul_measure, smul_eq_mul,
          abs_of_pos (inv_pos.mpr hσ)]
    _ = ∫⁻ y in s, ENNReal.ofReal σ⁻¹ * F y := (lintegral_const_mul _ hF).symm
    _ = ∫⁻ y in s, ENNReal.ofReal (scaleFamilyDensity g₀ ψ σ y) :=
        lintegral_congr fun _ ↦ (ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)).symm

end UnivariateScaleDensity

section SampleScaling

/-- Homogeneous single-sample coordinate scaling `j ↦ σ * y j` on `n → ℝ`. -/
def scaleVec {n : Type*} (σ : ℝ) (y : n → ℝ) : n → ℝ := fun j ↦ σ * y j

/-- Defining formula for `PaperLib.ProbabilityTheory.scaleVec`. -/
theorem scaleVec_def {n : Type*} (σ : ℝ) : scaleVec (n := n) σ = fun y j ↦ σ * y j := by rfl

@[simp, grind =] theorem scaleVec_apply {n : Type*} (σ : ℝ) (y : n → ℝ) (j : n) :
    scaleVec σ y j = σ * y j := by rfl

@[simp, grind =] theorem scaleVec_one {n : Type*} (y : n → ℝ) : scaleVec 1 y = y := by ext j; simp

/-- Multiplicative composition of `PaperLib.ProbabilityTheory.scaleVec`. -/
theorem scaleVec_mul {n : Type*} (σ τ : ℝ) (y : n → ℝ) :
    scaleVec (σ * τ) y = scaleVec σ (scaleVec τ y) := by ext j; simp [mul_assoc]

/-- Coordinate scaling `PaperLib.ProbabilityTheory.scaleVec σ` is product-measurable for every
`σ : ℝ`. -/
theorem measurable_scaleVec {n : Type*} (σ : ℝ) : Measurable (scaleVec (n := n) σ) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_const_mul σ).comp (measurable_pi_apply j)

/-- Pushing forward a finite product of `σ`-finite real measures along `scaleVec σ` (`0 < σ`)
factors coordinatewise. -/
theorem map_scaleVec_pi {n : Type*} [Fintype n] (μ₀ : n → Measure ℝ)
    [∀ j, SigmaFinite (μ₀ j)] {σ : ℝ} (hσ : 0 < σ) :
    Measure.map (scaleVec σ) (Measure.pi μ₀) =
      Measure.pi fun j ↦ Measure.map (fun u ↦ σ * u) (μ₀ j) := by
  have (j : n) : SigmaFinite (Measure.map (fun u ↦ σ * u) (μ₀ j)) :=
    (MeasurableEquiv.mulLeft₀ σ hσ.ne').sigmaFinite_map
  exact Measure.pi_map_pi fun _ ↦ (measurable_const_mul σ).aemeasurable

variable {ι : Type*}

/-- Stratified sample scaling `(i, j) ↦ σ i * y i j` on `∀ i, m i → ℝ`. -/
def scaleStratifiedSample {m : ι → Type*} (σ : ι → ℝ) (y : ∀ i, m i → ℝ) : ∀ i, m i → ℝ :=
  fun i j ↦ σ i * y i j

/-- Defining formula for `PaperLib.ProbabilityTheory.scaleStratifiedSample`. -/
theorem scaleStratifiedSample_def {m : ι → Type*} (σ : ι → ℝ) :
    scaleStratifiedSample (m := m) σ = fun y i j ↦ σ i * y i j := by rfl

@[simp, grind =] theorem scaleStratifiedSample_apply {m : ι → Type*} (σ : ι → ℝ) (y : ∀ i, m i → ℝ)
    (i : ι) (j : m i) : scaleStratifiedSample σ y i j = σ i * y i j := by rfl

@[simp, grind =] theorem scaleStratifiedSample_one {m : ι → Type*} (y : ∀ i, m i → ℝ) :
    scaleStratifiedSample 1 y = y := by ext i j; simp

/-- Multiplicative composition of `PaperLib.ProbabilityTheory.scaleStratifiedSample`. -/
theorem scaleStratifiedSample_mul {m : ι → Type*} (σ τ : ι → ℝ) (y : ∀ i, m i → ℝ) :
    scaleStratifiedSample (fun i ↦ σ i * τ i) y =
      scaleStratifiedSample σ (scaleStratifiedSample τ y) := by ext i j; simp [mul_assoc]

/-- `PaperLib.ProbabilityTheory.scaleStratifiedSample σ` is measurable on `∀ i, m i → ℝ`. -/
theorem measurable_scaleStratifiedSample {m : ι → Type*} (σ : ι → ℝ) :
    Measurable (scaleStratifiedSample (m := m) σ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_const_mul (σ i)).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

/-- Bundled bijection `(∀ i, m i → ℝ) ≃ (∀ i, m i → ℝ)` induced by `scaleStratifiedSample σ`
when `∀ i, 0 < σ i`. -/
noncomputable def scaleStratifiedSampleEquiv (m : ι → Type*) (σ : ι → ℝ)
    (hσ : ∀ i, 0 < σ i) : (∀ i, m i → ℝ) ≃ (∀ i, m i → ℝ) where
  toFun := scaleStratifiedSample σ
  invFun := scaleStratifiedSample fun i ↦ (σ i)⁻¹
  left_inv y := by
    rw [← scaleStratifiedSample_mul,
      show (fun i ↦ (σ i)⁻¹ * σ i) = 1 from funext fun i ↦ inv_mul_cancel₀ (hσ i).ne',
      scaleStratifiedSample_one]
  right_inv y := by
    rw [← scaleStratifiedSample_mul,
      show (fun i ↦ σ i * (σ i)⁻¹) = 1 from funext fun i ↦ mul_inv_cancel₀ (hσ i).ne',
      scaleStratifiedSample_one]

@[simp, grind =] theorem scaleStratifiedSampleEquiv_apply (m : ι → Type*) (σ : ι → ℝ)
    (hσ : ∀ i, 0 < σ i) (y : ∀ i, m i → ℝ) :
    scaleStratifiedSampleEquiv m σ hσ y = scaleStratifiedSample σ y := by rfl

@[simp, grind =] theorem scaleStratifiedSampleEquiv_symm_apply (m : ι → Type*) (σ : ι → ℝ)
    (hσ : ∀ i, 0 < σ i) (y : ∀ i, m i → ℝ) :
    (scaleStratifiedSampleEquiv m σ hσ).symm y =
      scaleStratifiedSample (fun i ↦ (σ i)⁻¹) y := by rfl

/-- Bundled measurable equivalence `(∀ i, m i → ℝ) ≃ᵐ (∀ i, m i → ℝ)` induced by
`scaleStratifiedSample σ` when `∀ i, 0 < σ i`. -/
noncomputable def scaleStratifiedSampleMeasurableEquiv (m : ι → Type*) (σ : ι → ℝ)
    (hσ : ∀ i, 0 < σ i) : (∀ i, m i → ℝ) ≃ᵐ (∀ i, m i → ℝ) where
  toEquiv := scaleStratifiedSampleEquiv m σ hσ
  measurable_toFun := measurable_scaleStratifiedSample σ
  measurable_invFun := measurable_scaleStratifiedSample fun i ↦ (σ i)⁻¹

@[simp, grind =] theorem scaleStratifiedSampleMeasurableEquiv_apply (m : ι → Type*) (σ : ι → ℝ)
    (hσ : ∀ i, 0 < σ i) (y : ∀ i, m i → ℝ) :
    scaleStratifiedSampleMeasurableEquiv m σ hσ y = scaleStratifiedSample σ y := by rfl

@[simp, grind =] theorem scaleStratifiedSampleMeasurableEquiv_symm_apply (m : ι → Type*)
    (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) (y : ∀ i, m i → ℝ) :
    (scaleStratifiedSampleMeasurableEquiv m σ hσ).symm y =
      scaleStratifiedSample (fun i ↦ (σ i)⁻¹) y := by rfl

@[simp] theorem scaleStratifiedSampleMeasurableEquiv_toEquiv (m : ι → Type*) (σ : ι → ℝ)
    (hσ : ∀ i, 0 < σ i) :
    (scaleStratifiedSampleMeasurableEquiv m σ hσ).toEquiv =
      scaleStratifiedSampleEquiv m σ hσ := by rfl

/-- Pushing forward a stratified product of `σ`-finite real measures along `scaleStratifiedSample σ`
(`∀ i, 0 < σ i`) factors across all strata and within-stratum observations. -/
theorem map_scaleStratifiedSample_pi {m : ι → Type*} [Fintype ι] [∀ i, Fintype (m i)]
    (μ₀ : ∀ i, m i → Measure ℝ) [∀ i j, SigmaFinite (μ₀ i j)] {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    Measure.map (scaleStratifiedSample σ) (Measure.pi fun i ↦ Measure.pi fun j ↦ μ₀ i j) =
      Measure.pi fun i ↦ Measure.pi fun j ↦ Measure.map (fun u ↦ σ i * u) (μ₀ i j) := by
  have hinner (i : ι) : Measure.map (scaleVec (σ i)) (Measure.pi fun j ↦ μ₀ i j) =
      Measure.pi fun j ↦ Measure.map (fun u ↦ σ i * u) (μ₀ i j) :=
    map_scaleVec_pi (fun j ↦ μ₀ i j) (hσ i)
  have (i : ι) (j : m i) : SigmaFinite (Measure.map (fun u ↦ σ i * u) (μ₀ i j)) :=
    (MeasurableEquiv.mulLeft₀ (σ i) (hσ i).ne').sigmaFinite_map
  have (i : ι) : SigmaFinite (Measure.map (scaleVec (σ i)) (Measure.pi fun j ↦ μ₀ i j)) := by
    rw [hinner i]; infer_instance
  have houter := Measure.pi_map_pi (μ := fun i ↦ Measure.pi fun j ↦ μ₀ i j)
    (f := fun i ↦ scaleVec (σ i)) fun i ↦ (measurable_scaleVec (σ i)).aemeasurable
  have hfun : (fun (x : ∀ i, m i → ℝ) i ↦ scaleVec (σ i) (x i)) = scaleStratifiedSample σ := rfl
  rw [← hfun, houter]; congr 1; funext i; exact hinner i

end SampleScaling

section ScaleLogLikelihood

/-- Homogeneous single-sample scale-family log-likelihood. -/
noncomputable def scaleLogLik {n : Type*} [Fintype n] (g₀ : ℝ → ℝ → ℝ) (ψ σ : ℝ) (y : n → ℝ) : ℝ :=
  ∑ j, Real.log (scaleFamilyDensity g₀ ψ σ (y j))

/-- Defining formula for `PaperLib.ProbabilityTheory.scaleLogLik`. -/
theorem scaleLogLik_def {n : Type*} [Fintype n] (g₀ : ℝ → ℝ → ℝ) (ψ σ : ℝ) :
    scaleLogLik (n := n) g₀ ψ σ = fun y ↦ ∑ j, Real.log (scaleFamilyDensity g₀ ψ σ (y j)) := by rfl

@[simp, grind =] theorem scaleLogLik_apply {n : Type*} [Fintype n] (g₀ : ℝ → ℝ → ℝ) (ψ σ : ℝ)
    (y : n → ℝ) : scaleLogLik g₀ ψ σ y = ∑ j, Real.log (scaleFamilyDensity g₀ ψ σ (y j)) := by rfl

@[simp high] theorem scaleLogLik_one {n : Type*} [Fintype n] (g₀ : ℝ → ℝ → ℝ) (ψ : ℝ)
    (y : n → ℝ) : scaleLogLik g₀ ψ 1 y = ∑ j, Real.log (g₀ (y j) ψ) := by simp [scaleLogLik_apply]

/-- Homogeneous single-sample scale log-likelihood Jacobian shift under `scaleVec σ`. -/
theorem scaleLogLik_mul_scaleVec {n : Type*} [Fintype n] (g₀ : ℝ → ℝ → ℝ) (ψ : ℝ)
    {σ τ : ℝ} {y : n → ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hg₀ : ∀ j, 0 < g₀ (y j / τ) ψ) :
    scaleLogLik g₀ ψ (σ * τ) (scaleVec σ y) =
      scaleLogLik g₀ ψ τ y - (Fintype.card n : ℝ) * Real.log σ := by
  rw [scaleLogLik_apply, scaleLogLik_apply]
  have hterm : ∀ j : n, Real.log (scaleFamilyDensity g₀ ψ (σ * τ) (scaleVec σ y j)) =
      Real.log (scaleFamilyDensity g₀ ψ τ (y j)) - Real.log σ := fun j ↦ by
    rw [scaleVec_apply, scaleFamilyDensity_mul g₀ ψ hσ.ne' τ (y j),
      Real.log_mul (inv_pos.mpr hσ).ne' (scaleFamilyDensity_pos hτ (hg₀ j)).ne', Real.log_inv]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {ι : Type*} {m : ι → Type*} [Fintype ι] [∀ i, Fintype (m i)]

/-- Stratified scale-family log-likelihood. -/
noncomputable def stratifiedScaleLogLik (g₀ : ∀ i, m i → ℝ → ℝ → ℝ) (ψ : ℝ) (σ : ι → ℝ)
    (y : ∀ i, m i → ℝ) : ℝ :=
  ∑ i, ∑ j, Real.log (scaleFamilyDensity (g₀ i j) ψ (σ i) (y i j))

/-- Defining formula for `PaperLib.ProbabilityTheory.stratifiedScaleLogLik`. -/
theorem stratifiedScaleLogLik_def (g₀ : ∀ i, m i → ℝ → ℝ → ℝ) (ψ : ℝ) (σ : ι → ℝ) :
    stratifiedScaleLogLik g₀ ψ σ =
      fun y ↦ ∑ i, ∑ j, Real.log (scaleFamilyDensity (g₀ i j) ψ (σ i) (y i j)) := by rfl

@[simp, grind =] theorem stratifiedScaleLogLik_apply (g₀ : ∀ i, m i → ℝ → ℝ → ℝ) (ψ : ℝ)
    (σ : ι → ℝ) (y : ∀ i, m i → ℝ) :
    stratifiedScaleLogLik g₀ ψ σ y =
      ∑ i, ∑ j, Real.log (scaleFamilyDensity (g₀ i j) ψ (σ i) (y i j)) := by rfl

@[simp high] theorem stratifiedScaleLogLik_one (g₀ : ∀ i, m i → ℝ → ℝ → ℝ) (ψ : ℝ)
    (y : ∀ i, m i → ℝ) :
    stratifiedScaleLogLik g₀ ψ 1 y = ∑ i, ∑ j, Real.log (g₀ i j (y i j) ψ) := by
  simp [stratifiedScaleLogLik_apply]

/-- Stratified scale log-likelihood Jacobian shift: rescaling stratum `i` of both `τ` and `y` by
`σ i > 0` subtracts `∑ i, (Fintype.card (m i) : ℝ) * Real.log (σ i)`, independently of `ψ`. -/
theorem stratifiedScaleLogLik_mul_scaleStratifiedSample (g₀ : ∀ i, m i → ℝ → ℝ → ℝ) (ψ : ℝ)
    {σ τ : ι → ℝ} {y : ∀ i, m i → ℝ} (hσ : ∀ i, 0 < σ i) (hτ : ∀ i, 0 < τ i)
    (hg₀ : ∀ i j, 0 < g₀ i j (y i j / τ i) ψ) :
    stratifiedScaleLogLik g₀ ψ (fun i ↦ σ i * τ i) (scaleStratifiedSample σ y) =
      stratifiedScaleLogLik g₀ ψ τ y - ∑ i, (Fintype.card (m i) : ℝ) * Real.log (σ i) := by
  rw [stratifiedScaleLogLik_apply, stratifiedScaleLogLik_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ j : m i,
      Real.log (scaleFamilyDensity (g₀ i j) ψ (σ i * τ i) (scaleStratifiedSample σ y i j)) =
        Real.log (scaleFamilyDensity (g₀ i j) ψ (τ i) (y i j)) - Real.log (σ i) := fun j ↦ by
    rw [scaleStratifiedSample_apply, scaleFamilyDensity_mul (g₀ i j) ψ (hσ i).ne' (τ i) (y i j),
      Real.log_mul (inv_pos.mpr (hσ i)).ne' (scaleFamilyDensity_pos (hτ i) (hg₀ i j)).ne',
      Real.log_inv]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Specialization of `PaperLib.ProbabilityTheory.stratifiedScaleLogLik_mul_scaleStratifiedSample`
at `1`. -/
theorem stratifiedScaleLogLik_scaleStratifiedSample_one (g₀ : ∀ i, m i → ℝ → ℝ → ℝ) (ψ : ℝ)
    {σ : ι → ℝ} {y : ∀ i, m i → ℝ} (hσ : ∀ i, 0 < σ i) (hg₀ : ∀ i j, 0 < g₀ i j (y i j) ψ) :
    stratifiedScaleLogLik g₀ ψ σ (scaleStratifiedSample σ y) =
      stratifiedScaleLogLik g₀ ψ 1 y - ∑ i, (Fintype.card (m i) : ℝ) * Real.log (σ i) := by
  simpa only [Pi.one_apply, mul_one] using
    stratifiedScaleLogLik_mul_scaleStratifiedSample g₀ ψ hσ (τ := 1) (fun _ ↦ one_pos)
      (fun i j ↦ by simpa using hg₀ i j)

end ScaleLogLikelihood

/-- Over `Unit` with homogeneous kernel `g₀`, `stratifiedScaleLogLik` reduces to `scaleLogLik`. -/
theorem stratifiedScaleLogLik_unit {n : Type*} [Fintype n] (g₀ : ℝ → ℝ → ℝ) (ψ : ℝ)
    (σ : Unit → ℝ) (y : Unit → n → ℝ) :
    stratifiedScaleLogLik (fun _ _ ↦ g₀) ψ σ y = scaleLogLik g₀ ψ (σ ()) (y ()) := by
  simp [stratifiedScaleLogLik_apply, scaleLogLik_apply]

/-! ### 2. Constrained and joint MLE equivariance and invariance of profile likelihood pivots -/

section MLEEquivariance

variable {ι : Type*} {m : ι → Type*} [Fintype ι] [∀ i, Fintype (m i)]

/-- Constrained MLE scale equivariance on `{τ | ∀ i, 0 < τ i}`. -/
theorem isMaxOn_stratifiedScaleLogLik_scaleStratifiedSample
    (g₀ : ∀ i, m i → ℝ → ℝ → ℝ) (ψ : ℝ) {σ τ₀ : ι → ℝ} {y : ∀ i, m i → ℝ} (hτ₀ : ∀ i, 0 < τ₀ i)
    (hmax : IsMaxOn (fun τ ↦ stratifiedScaleLogLik g₀ ψ τ y) {τ | ∀ i, 0 < τ i} τ₀)
    (hg₀ : ∀ τ : ι → ℝ, (∀ i, 0 < τ i) → ∀ i j, 0 < g₀ i j (y i j / τ i) ψ) (hσ : ∀ i, 0 < σ i) :
    IsMaxOn (fun lam ↦ stratifiedScaleLogLik g₀ ψ lam (scaleStratifiedSample σ y))
      {lam | ∀ i, 0 < lam i} (fun i ↦ σ i * τ₀ i) := by
  rw [isMaxOn_iff] at hmax ⊢; intro lam hlam; rw [mem_ofPred_eq] at hlam
  let τ : ι → ℝ := fun i ↦ lam i / σ i
  have hτ : ∀ i, 0 < τ i := fun i ↦ div_pos (hlam i) (hσ i)
  rw [← show (fun i ↦ σ i * τ i) = lam from funext fun i ↦ mul_div_cancel₀ (lam i) (hσ i).ne',
    stratifiedScaleLogLik_mul_scaleStratifiedSample g₀ ψ hσ hτ (hg₀ τ hτ),
    stratifiedScaleLogLik_mul_scaleStratifiedSample g₀ ψ hσ hτ₀ (hg₀ τ₀ hτ₀)]
  exact sub_le_sub_right (hmax τ hτ) _

/-- Joint (unconstrained) MLE scale equivariance on `Ψ ×ˢ {τ | ∀ i, 0 < τ i}`. -/
theorem isMaxOn_prod_stratifiedScaleLogLik_scaleStratifiedSample
    (g₀ : ∀ i, m i → ℝ → ℝ → ℝ) {Ψ : Set ℝ} {ψHat : ℝ} {σ τHat : ι → ℝ} {y : ∀ i, m i → ℝ}
    (hψHat : ψHat ∈ Ψ) (hτHat : ∀ i, 0 < τHat i)
    (hmax : IsMaxOn (fun p : ℝ × (ι → ℝ) ↦ stratifiedScaleLogLik g₀ p.1 p.2 y)
      (Ψ ×ˢ {τ | ∀ i, 0 < τ i}) (ψHat, τHat))
    (hg₀ : ∀ ψ' ∈ Ψ, ∀ τ : ι → ℝ, (∀ i, 0 < τ i) → ∀ i j, 0 < g₀ i j (y i j / τ i) ψ')
    (hσ : ∀ i, 0 < σ i) :
    IsMaxOn (fun p : ℝ × (ι → ℝ) ↦
        stratifiedScaleLogLik g₀ p.1 p.2 (scaleStratifiedSample σ y))
      (Ψ ×ˢ {lam | ∀ i, 0 < lam i}) (ψHat, fun i ↦ σ i * τHat i) := by
  rw [isMaxOn_iff] at hmax ⊢
  rintro ⟨ψ', lam⟩ ⟨hψ', hlam⟩; dsimp only at hψ' hlam ⊢; rw [mem_ofPred_eq] at hlam
  let τ : ι → ℝ := fun i ↦ lam i / σ i
  have hτ : ∀ i, 0 < τ i := fun i ↦ div_pos (hlam i) (hσ i)
  rw [← show (fun i ↦ σ i * τ i) = lam from funext fun i ↦ mul_div_cancel₀ (lam i) (hσ i).ne',
    stratifiedScaleLogLik_mul_scaleStratifiedSample g₀ ψ' hσ hτ (hg₀ ψ' hψ' τ hτ),
    stratifiedScaleLogLik_mul_scaleStratifiedSample g₀ ψHat hσ hτHat (hg₀ ψHat hψHat τHat hτHat)]
  exact sub_le_sub_right (hmax (ψ', τ) ⟨hψ', hτ⟩) _

/-- Nonnegativity of `l(ψHat, τHat) - l(ψ, τCon)` at a joint maximizer `(ψHat, τHat)`. -/
theorem stratifiedScaleLogLik_sub_nonneg_of_isMaxOn
    (g₀ : ∀ i, m i → ℝ → ℝ → ℝ) {Ψ : Set ℝ} {ψ ψHat : ℝ} {τHat τCon : ι → ℝ} {y : ∀ i, m i → ℝ}
    (hψ : ψ ∈ Ψ) (hτCon : ∀ i, 0 < τCon i)
    (hmax : IsMaxOn (fun p : ℝ × (ι → ℝ) ↦ stratifiedScaleLogLik g₀ p.1 p.2 y)
      (Ψ ×ˢ {τ | ∀ i, 0 < τ i}) (ψHat, τHat)) :
    0 ≤ stratifiedScaleLogLik g₀ ψHat τHat y - stratifiedScaleLogLik g₀ ψ τCon y :=
  sub_nonneg.mpr (isMaxOn_iff.mp hmax (ψ, τCon) ⟨hψ, hτCon⟩)

end MLEEquivariance

section PivotInvariance

section StratifiedPivots

variable {ι : Type*} {m : ι → Type*} [Fintype ι] [∀ i, Fintype (m i)]
  (g₀ : ∀ i, m i → ℝ → ℝ → ℝ) (ψ : ℝ) (ψHat : (∀ i, m i → ℝ) → ℝ)
  (σHat : (∀ i, m i → ℝ) → ι → ℝ) (σHatConstrained : ℝ → (∀ i, m i → ℝ) → ι → ℝ)
  {σ : ι → ℝ} {y : ∀ i, m i → ℝ} (hσ : ∀ i, 0 < σ i)
  (hψHat : ψHat (scaleStratifiedSample σ y) = ψHat y)
  (hσHat : σHat (scaleStratifiedSample σ y) = fun i ↦ σ i * σHat y i)
  (hσCon : σHatConstrained ψ (scaleStratifiedSample σ y) = fun i ↦ σ i * σHatConstrained ψ y i)
  (hσHat_pos : ∀ i, 0 < σHat y i) (hσCon_pos : ∀ i, 0 < σHatConstrained ψ y i)
  (hg₀_full : ∀ i j, 0 < g₀ i j (y i j / σHat y i) (ψHat y))
  (hg₀_con : ∀ i j, 0 < g₀ i j (y i j / σHatConstrained ψ y i) ψ)

include hσ hψHat hσHat hσCon hσHat_pos hσCon_pos hg₀_full hg₀_con in
/-- Exact cancellation of the stratum-scale Jacobian in `l(ψ̂, σ̂) - l(ψ, σ̂_ψ)`. -/
theorem stratifiedScaleLogLik_sub_eq :
    stratifiedScaleLogLik g₀ (ψHat (scaleStratifiedSample σ y))
        (σHat (scaleStratifiedSample σ y)) (scaleStratifiedSample σ y) -
      stratifiedScaleLogLik g₀ ψ
        (σHatConstrained ψ (scaleStratifiedSample σ y)) (scaleStratifiedSample σ y) =
    stratifiedScaleLogLik g₀ (ψHat y) (σHat y) y -
      stratifiedScaleLogLik g₀ ψ (σHatConstrained ψ y) y := by
  rw [hψHat, hσHat, hσCon,
    stratifiedScaleLogLik_mul_scaleStratifiedSample g₀ (ψHat y) hσ hσHat_pos hg₀_full,
    stratifiedScaleLogLik_mul_scaleStratifiedSample g₀ ψ hσ hσCon_pos hg₀_con,
    sub_sub_sub_cancel_right]

include hσ hψHat hσHat hσCon hσHat_pos hσCon_pos hg₀_full hg₀_con in
/-- Exact stratified scale invariance of `exp (l(ψ̂, σ̂) - l(ψ, σ̂_ψ))`. -/
theorem exp_stratifiedScaleLogLik_sub_eq :
    Real.exp (stratifiedScaleLogLik g₀ (ψHat (scaleStratifiedSample σ y))
        (σHat (scaleStratifiedSample σ y)) (scaleStratifiedSample σ y) -
      stratifiedScaleLogLik g₀ ψ
        (σHatConstrained ψ (scaleStratifiedSample σ y)) (scaleStratifiedSample σ y)) =
    Real.exp (stratifiedScaleLogLik g₀ (ψHat y) (σHat y) y -
      stratifiedScaleLogLik g₀ ψ (σHatConstrained ψ y) y) :=
  congrArg Real.exp (stratifiedScaleLogLik_sub_eq g₀ ψ ψHat σHat σHatConstrained hσ hψHat hσHat
    hσCon hσHat_pos hσCon_pos hg₀_full hg₀_con)

include hσ hψHat hσHat hσCon hσHat_pos hσCon_pos hg₀_full hg₀_con in
/-- Exact stratified scale invariance of the signed likelihood root statistic. -/
theorem stratifiedScale_signedLikelihoodRoot_eq :
    Real.sign (ψHat (scaleStratifiedSample σ y) - ψ) *
        √(2 * (stratifiedScaleLogLik g₀ (ψHat (scaleStratifiedSample σ y))
            (σHat (scaleStratifiedSample σ y)) (scaleStratifiedSample σ y) -
          stratifiedScaleLogLik g₀ ψ
            (σHatConstrained ψ (scaleStratifiedSample σ y)) (scaleStratifiedSample σ y))) =
      Real.sign (ψHat y - ψ) *
        √(2 * (stratifiedScaleLogLik g₀ (ψHat y) (σHat y) y -
          stratifiedScaleLogLik g₀ ψ (σHatConstrained ψ y) y)) := by
  rw [stratifiedScaleLogLik_sub_eq g₀ ψ ψHat σHat σHatConstrained hσ hψHat hσHat hσCon
      hσHat_pos hσCon_pos hg₀_full hg₀_con, hψHat]

end StratifiedPivots

/-- Homogeneous single-sample product representation of the profile likelihood ratio. -/
theorem exp_scaleLogLik_sub_eq_prod {n : Type*} [Fintype n] (g₀ : ℝ → ℝ → ℝ)
    (ψ ψHat : ℝ) {lamHat lamHatΨ : ℝ} {y : n → ℝ} (hlamHat : 0 < lamHat) (hlamHatΨ : 0 < lamHatΨ)
    (hg₀_full : ∀ j, 0 < g₀ (y j / lamHat) ψHat) (hg₀_con : ∀ j, 0 < g₀ (y j / lamHatΨ) ψ) :
    Real.exp (scaleLogLik g₀ ψHat lamHat y - scaleLogLik g₀ ψ lamHatΨ y) =
      ∏ j : n, (lamHatΨ * g₀ (y j / lamHat) ψHat) / (lamHat * g₀ (y j / lamHatΨ) ψ) := by
  rw [scaleLogLik_apply, scaleLogLik_apply, ← Finset.sum_sub_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.exp_sub, Real.exp_log (scaleFamilyDensity_pos hlamHat (hg₀_full j)),
    Real.exp_log (scaleFamilyDensity_pos hlamHatΨ (hg₀_con j)),
    scaleFamilyDensity_apply, scaleFamilyDensity_apply]
  field_simp [hlamHat.ne', hlamHatΨ.ne', (hg₀_con j).ne']

/-- Direct single-sample product likelihood-ratio cancellation for any `lam ≠ 0`. -/
theorem prod_scaleFamily_likelihoodRatio_cancel {n : Type*} [Fintype n] (g₀ : ℝ → ℝ → ℝ)
    (ψ ψHat : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (lamHat₀ lamHatΨ₀ : ℝ) (y₀ : n → ℝ) :
    (∏ j : n, (lam * lamHatΨ₀ * g₀ (scaleVec lam y₀ j / (lam * lamHat₀)) ψHat) /
        (lam * lamHat₀ * g₀ (scaleVec lam y₀ j / (lam * lamHatΨ₀)) ψ)) =
      ∏ j : n, (lamHatΨ₀ * g₀ (y₀ j / lamHat₀) ψHat) / (lamHat₀ * g₀ (y₀ j / lamHatΨ₀) ψ) := by
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [scaleVec_apply, mul_div_mul_left (y₀ j) lamHat₀ hlam,
    mul_div_mul_left (y₀ j) lamHatΨ₀ hlam, mul_assoc lam lamHatΨ₀ _,
    mul_assoc lam lamHat₀ _, mul_div_mul_left _ _ hlam]

end PivotInvariance

/-! ### 3. Nuisance-free pivot laws, constrained bootstrap exactness, and Gamma specialization -/

/-- A statistic `W : (∀ i, m i → ℝ) → α` is stratified scale-invariant if rescaling each
stratum `i` by any `σ i > 0` leaves `W` unchanged. -/
def IsStratifiedScaleInvariant {ι : Type*} {m : ι → Type*} {α : Type*}
    (W : (∀ i, m i → ℝ) → α) : Prop :=
  ∀ (σ : ι → ℝ) (y : ∀ i, m i → ℝ), (∀ i, 0 < σ i) → W (scaleStratifiedSample σ y) = W y

/-- Defining equation for `PaperLib.ProbabilityTheory.IsStratifiedScaleInvariant`. -/
theorem isStratifiedScaleInvariant_def {ι : Type*} {m : ι → Type*} {α : Type*}
    (W : (∀ i, m i → ℝ) → α) :
    IsStratifiedScaleInvariant W =
      ∀ (σ : ι → ℝ) (y : ∀ i, m i → ℝ), (∀ i, 0 < σ i) → W (scaleStratifiedSample σ y) = W y := by
  rfl

@[grind =] theorem isStratifiedScaleInvariant_iff {ι : Type*} {m : ι → Type*} {α : Type*}
    {W : (∀ i, m i → ℝ) → α} :
    IsStratifiedScaleInvariant W ↔
      ∀ (σ : ι → ℝ) (y : ∀ i, m i → ℝ), (∀ i, 0 < σ i) → W (scaleStratifiedSample σ y) = W y := by
  rfl

section NuisanceFreeBootstrap

variable {ι : Type*} {m : ι → Type*} [Fintype ι] [∀ i, Fintype (m i)]

/-- Stratified scale-family product measure on `∀ i, m i → ℝ` obtained from unit-scale base
measures `μ₀ : ∀ i, m i → Measure ℝ` by rescaling stratum `i` via `u ↦ σ i * u`. -/
noncomputable def stratifiedScaleMeasure (μ₀ : ∀ i, m i → Measure ℝ) (σ : ι → ℝ) :
    Measure (∀ i, m i → ℝ) :=
  Measure.pi fun i ↦ Measure.pi fun j ↦ Measure.map (fun u ↦ σ i * u) (μ₀ i j)

/-- Defining formula for `PaperLib.ProbabilityTheory.stratifiedScaleMeasure`. -/
theorem stratifiedScaleMeasure_def (μ₀ : ∀ i, m i → Measure ℝ) (σ : ι → ℝ) :
    stratifiedScaleMeasure μ₀ σ =
      Measure.pi fun i ↦ Measure.pi fun j ↦ Measure.map (fun u ↦ σ i * u) (μ₀ i j) := by rfl

@[simp, grind =] theorem stratifiedScaleMeasure_one (μ₀ : ∀ i, m i → Measure ℝ) :
    stratifiedScaleMeasure μ₀ 1 = Measure.pi fun i ↦ Measure.pi fun j ↦ μ₀ i j := by
  simp [stratifiedScaleMeasure_def]

/-- `stratifiedScaleMeasure μ₀ σ` is a probability measure when every `μ₀ i j` is. -/
instance isProbabilityMeasure_stratifiedScaleMeasure (μ₀ : ∀ i, m i → Measure ℝ)
    [∀ i j, IsProbabilityMeasure (μ₀ i j)] (σ : ι → ℝ) :
    IsProbabilityMeasure (stratifiedScaleMeasure μ₀ σ) := by
  rw [stratifiedScaleMeasure_def]; infer_instance

/-- Pushforward characterization of `stratifiedScaleMeasure μ₀ σ` for `∀ i, 0 < σ i`. -/
theorem stratifiedScaleMeasure_eq_map_scaleStratifiedSample (μ₀ : ∀ i, m i → Measure ℝ)
    [∀ i j, SigmaFinite (μ₀ i j)] {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    stratifiedScaleMeasure μ₀ σ =
      Measure.map (scaleStratifiedSample σ) (Measure.pi fun i ↦ Measure.pi fun j ↦ μ₀ i j) :=
  (map_scaleStratifiedSample_pi μ₀ hσ).symm

/-- Exact nuisance-free pushforward law (a.e.-measurable form). -/
theorem map_stratifiedScaleMeasure_of_isStratifiedScaleInvariant_aemeasurable
    {α : Type*} [MeasurableSpace α] (μ₀ : ∀ i, m i → Measure ℝ) [∀ i j, SigmaFinite (μ₀ i j)]
    {W : (∀ i, m i → ℝ) → α} (hW_inv : IsStratifiedScaleInvariant W)
    (hW_meas : AEMeasurable W (Measure.pi fun i ↦ Measure.pi fun j ↦ μ₀ i j))
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    Measure.map W (stratifiedScaleMeasure μ₀ σ) =
      Measure.map W (Measure.pi fun i ↦ Measure.pi fun j ↦ μ₀ i j) := by
  let e := scaleStratifiedSampleMeasurableEquiv m σ hσ
  have heq : W ∘ e = W := funext fun y ↦ hW_inv σ y hσ
  have hW_map : AEMeasurable W (Measure.map e (Measure.pi fun i ↦ Measure.pi fun j ↦ μ₀ i j)) := by
    rw [e.measurableEmbedding.aemeasurable_map_iff, heq]; exact hW_meas
  rw [stratifiedScaleMeasure_eq_map_scaleStratifiedSample μ₀ hσ]
  change Measure.map W (Measure.map e (Measure.pi fun i ↦ Measure.pi fun j ↦ μ₀ i j)) = _
  rw [AEMeasurable.map_map_of_aemeasurable hW_map e.measurable.aemeasurable, heq]

/-- Exact nuisance-free pushforward law for measurable `IsStratifiedScaleInvariant` statistics. -/
theorem map_stratifiedScaleMeasure_of_isStratifiedScaleInvariant
    {α : Type*} [MeasurableSpace α] (μ₀ : ∀ i, m i → Measure ℝ) [∀ i j, SigmaFinite (μ₀ i j)]
    {W : (∀ i, m i → ℝ) → α} (hW_inv : IsStratifiedScaleInvariant W) (hW_meas : Measurable W)
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    Measure.map W (stratifiedScaleMeasure μ₀ σ) =
      Measure.map W (Measure.pi fun i ↦ Measure.pi fun j ↦ μ₀ i j) :=
  map_stratifiedScaleMeasure_of_isStratifiedScaleInvariant_aemeasurable μ₀ hW_inv
    hW_meas.aemeasurable hσ

/-- Exact nuisance-free `sublevelCdf` for measurable `IsStratifiedScaleInvariant` statistics. -/
theorem sublevelCdf_stratifiedScaleMeasure_of_isStratifiedScaleInvariant
    (μ₀ : ∀ i, m i → Measure ℝ) [∀ i j, SigmaFinite (μ₀ i j)] {W : (∀ i, m i → ℝ) → ℝ}
    (hW_inv : IsStratifiedScaleInvariant W) (hW_meas : Measurable W)
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    sublevelCdf (stratifiedScaleMeasure μ₀ σ) W =
      sublevelCdf (Measure.pi fun i ↦ Measure.pi fun j ↦ μ₀ i j) W := by
  ext z
  have hmap := map_stratifiedScaleMeasure_of_isStratifiedScaleInvariant μ₀ hW_inv hW_meas hσ
  have hpre : {ω : ∀ i, m i → ℝ | W ω ≤ z} = W ⁻¹' Iic z := rfl
  rw [sublevelCdf_apply, sublevelCdf_apply, hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply hW_meas measurableSet_Iic, hmap,
    Measure.map_apply hW_meas measurableSet_Iic]

/-- Exact finite-sample constrained bootstrap validity in stratified scale transformation models. -/
theorem sublevelCdf_stratifiedScaleMeasure_constrainedBootstrap_eq
    (μ₀ : ∀ i, m i → Measure ℝ) [∀ i j, SigmaFinite (μ₀ i j)] {W : (∀ i, m i → ℝ) → ℝ}
    (hW_inv : IsStratifiedScaleInvariant W) (hW_meas : Measurable W)
    (σHatΨ : (∀ i, m i → ℝ) → ι → ℝ) (y : ∀ i, m i → ℝ) (hσHatΨ : ∀ i, 0 < σHatΨ y i)
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    sublevelCdf (stratifiedScaleMeasure μ₀ (σHatΨ y)) W =
      sublevelCdf (stratifiedScaleMeasure μ₀ σ) W := by
  rw [sublevelCdf_stratifiedScaleMeasure_of_isStratifiedScaleInvariant μ₀ hW_inv hW_meas hσHatΨ,
    sublevelCdf_stratifiedScaleMeasure_of_isStratifiedScaleInvariant μ₀ hW_inv hW_meas hσ]

end NuisanceFreeBootstrap

section GammaSpecializationAndSharpness

/-- Pushing forward `gammaMeasure a 1` along `u ↦ β * u` (`0 < β`) gives `gammaMeasure a β⁻¹`. -/
theorem map_const_mul_gammaMeasure_one (a : ℝ) {β : ℝ} (hβ : 0 < β) :
    Measure.map (fun u : ℝ ↦ β * u) (gammaMeasure a 1) = gammaMeasure a β⁻¹ := by
  simpa only [one_div] using TauCeti.Probability.gammaMeasure_map_const_mul (a := a) (r := 1) hβ

/-- The Gamma density `gammaPDFReal a β⁻¹ y` (`0 < β`) equals `scaleFamilyDensity` generated from
`u ↦ p ↦ gammaPDFReal p 1 u`. -/
theorem gammaPDFReal_inv_eq_scaleFamilyDensity (a : ℝ) {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    gammaPDFReal a β⁻¹ y = scaleFamilyDensity (fun u p ↦ gammaPDFReal p 1 u) a β y := by
  rw [scaleFamilyDensity_apply]; rcases le_or_gt 0 y with hy | hy
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hy,
      TauCeti.Probability.gammaPDFReal_of_nonneg (div_nonneg hy hβ.le)]
    by_cases hGa : Real.Gamma a = 0; · simp [hGa]
    rw [Real.one_rpow, show -(1 * (y / β)) = -(β⁻¹ * y) by ring]
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · by_cases ha1 : a = 1; · subst ha1; simp
      simp [zero_div, Real.zero_rpow (sub_ne_zero.mpr ha1)]
    · have hβ_pow : β⁻¹ / β ^ (a - 1) = (β⁻¹) ^ a := by
        rw [Real.inv_rpow hβ.le, div_eq_mul_inv, ← Real.rpow_neg hβ.le,
          ← Real.rpow_neg_one β, ← Real.rpow_add hβ, ← Real.rpow_neg hβ.le]
        congr 1; ring
      rw [Real.div_rpow hy_pos.le hβ.le (a - 1), ← hβ_pow]; ring
  · rw [gammaPDFReal, ite_eq_right (not_le.mpr hy),
      gammaPDFReal, ite_eq_right (not_le.mpr (div_neg_of_neg_of_pos hy hβ)), mul_zero]

section StratifiedGamma

variable {ι : Type*} {m : ι → Type*} [Fintype ι] [∀ i, Fintype (m i)]

/-- Stratified product of `gammaMeasure (exp ψ) (exp (-lam i))` as a `stratifiedScaleMeasure`. -/
theorem pi_gammaMeasure_exp_neg_eq_stratifiedScaleMeasure (ψ : ℝ) (lam : ι → ℝ) :
    (Measure.pi fun i ↦ Measure.pi fun _ : m i ↦ gammaMeasure (Real.exp ψ) (Real.exp (-lam i))) =
      stratifiedScaleMeasure (m := m)
        (fun _ _ ↦ gammaMeasure (Real.exp ψ) 1) (fun i ↦ Real.exp (lam i)) := by
  rw [stratifiedScaleMeasure_def]; congr with i; congr with _
  rw [map_const_mul_gammaMeasure_one (Real.exp ψ) (Real.exp_pos (lam i)), Real.exp_neg]

/-- Nuisance-free pushforward law in the log-parameterized stratified Gamma model. -/
theorem map_pi_gammaMeasure_of_isStratifiedScaleInvariant {α : Type*} [MeasurableSpace α]
    {W : (∀ i, m i → ℝ) → α} (hW_inv : IsStratifiedScaleInvariant W) (hW_meas : Measurable W)
    (ψ : ℝ) (lam : ι → ℝ) :
    Measure.map W (Measure.pi fun i ↦ Measure.pi fun _ : m i ↦
        gammaMeasure (Real.exp ψ) (Real.exp (-lam i))) =
      Measure.map W (Measure.pi fun i : ι ↦ Measure.pi fun _ : m i ↦
        gammaMeasure (Real.exp ψ) 1) := by
  rw [pi_gammaMeasure_exp_neg_eq_stratifiedScaleMeasure ψ lam]
  exact map_stratifiedScaleMeasure_of_isStratifiedScaleInvariant
    (fun _ _ ↦ gammaMeasure (Real.exp ψ) 1) hW_inv hW_meas (fun i ↦ Real.exp_pos (lam i))

/-- Nuisance-free `sublevelCdf` in the log-parameterized stratified Gamma model. -/
theorem sublevelCdf_pi_gammaMeasure_of_isStratifiedScaleInvariant {W : (∀ i, m i → ℝ) → ℝ}
    (hW_inv : IsStratifiedScaleInvariant W) (hW_meas : Measurable W) (ψ : ℝ) (lam : ι → ℝ) :
    sublevelCdf (Measure.pi fun i ↦ Measure.pi fun _ : m i ↦
        gammaMeasure (Real.exp ψ) (Real.exp (-lam i))) W =
      sublevelCdf (Measure.pi fun i : ι ↦ Measure.pi fun _ : m i ↦
        gammaMeasure (Real.exp ψ) 1) W := by
  rw [pi_gammaMeasure_exp_neg_eq_stratifiedScaleMeasure ψ lam]
  exact sublevelCdf_stratifiedScaleMeasure_of_isStratifiedScaleInvariant
    (fun _ _ ↦ gammaMeasure (Real.exp ψ) 1) hW_inv hW_meas (fun i ↦ Real.exp_pos (lam i))

/-- Exact finite-sample constrained bootstrap validity in the stratified Gamma model. -/
theorem sublevelCdf_pi_gammaMeasure_constrainedBootstrap_eq {W : (∀ i, m i → ℝ) → ℝ}
    (hW_inv : IsStratifiedScaleInvariant W) (hW_meas : Measurable W)
    (ψ : ℝ) (lamHatΨ : (∀ i, m i → ℝ) → ι → ℝ) (y : ∀ i, m i → ℝ) (lam : ι → ℝ) :
    sublevelCdf (Measure.pi fun i ↦ Measure.pi fun _ : m i ↦
        gammaMeasure (Real.exp ψ) (Real.exp (-lamHatΨ y i))) W =
      sublevelCdf (Measure.pi fun i ↦ Measure.pi fun _ : m i ↦
        gammaMeasure (Real.exp ψ) (Real.exp (-lam i))) W := by
  rw [sublevelCdf_pi_gammaMeasure_of_isStratifiedScaleInvariant hW_inv hW_meas ψ (lamHatΨ y),
    sublevelCdf_pi_gammaMeasure_of_isStratifiedScaleInvariant hW_inv hW_meas ψ lam]

end StratifiedGamma

private noncomputable def twoPointPosMeasure (c : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac c

private instance isProbabilityMeasure_twoPointPosMeasure (c : ℝ) :
    IsProbabilityMeasure (twoPointPosMeasure c) where
  measure_univ := by
    simp only [twoPointPosMeasure, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

private noncomputable def twoSampleRatioStat (y : Fin 1 → Fin 2 → ℝ) : ℝ :=
  if 0 < y 0 0 ∧ 0 < y 0 1 then y 0 0 / y 0 1 else 0

private lemma measurable_twoSampleRatioStat : Measurable twoSampleRatioStat := by
  have hy0 : Measurable fun y : Fin 1 → Fin 2 → ℝ ↦ y 0 0 :=
    (measurable_pi_apply (0 : Fin 2)).comp (measurable_pi_apply (0 : Fin 1))
  have hy1 : Measurable fun y : Fin 1 → Fin 2 → ℝ ↦ y 0 1 :=
    (measurable_pi_apply (1 : Fin 2)).comp (measurable_pi_apply (0 : Fin 1))
  exact Measurable.ite ((hy0 measurableSet_Ioi).inter (hy1 measurableSet_Ioi))
    (hy0.div hy1) measurable_const

private lemma isStratifiedScaleInvariant_twoSampleRatioStat :
    IsStratifiedScaleInvariant twoSampleRatioStat := fun σ y hσ ↦ by
  simp only [twoSampleRatioStat, scaleStratifiedSample_apply, mul_pos_iff_of_pos_left (hσ 0),
    mul_div_mul_left _ _ (hσ 0).ne']

/-- Finite-sample sharpness of constrained versus unconstrained bootstrap: there exist unit-scale
probability measures `μ₀ ψ` supported on `(0, ∞)`, a measurable `IsStratifiedScaleInvariant` real
statistic `W : (Fin 1 → Fin 2 → ℝ) → ℝ`, distinct `ψ₁ ≠ ψ₂`, and `z : ℝ` such that
`sublevelCdf (stratifiedScaleMeasure (μ₀ ψ₁) σ₁) W z ≠
sublevelCdf (stratifiedScaleMeasure (μ₀ ψ₂) σ₂) W z` for all positive scale vectors `σ₁, σ₂`. -/
theorem exists_isStratifiedScaleInvariant_sublevelCdf_ne_of_interest :
    ∃ (μ₀ : ℝ → Fin 1 → Fin 2 → Measure ℝ) (_ : ∀ ψ i j, IsProbabilityMeasure (μ₀ ψ i j))
      (W : (Fin 1 → Fin 2 → ℝ) → ℝ) (ψ₁ ψ₂ z : ℝ),
      (∀ ψ i j, μ₀ ψ i j (Ioi 0) = 1) ∧ Measurable W ∧ IsStratifiedScaleInvariant W ∧ ψ₁ ≠ ψ₂ ∧
      ∀ (σ₁ σ₂ : Fin 1 → ℝ), (∀ i, 0 < σ₁ i) → (∀ i, 0 < σ₂ i) →
        sublevelCdf (stratifiedScaleMeasure (μ₀ ψ₁) σ₁) W z ≠
          sublevelCdf (stratifiedScaleMeasure (μ₀ ψ₂) σ₂) W z := by
  let μ₀ : ℝ → Fin 1 → Fin 2 → Measure ℝ := fun ψ _ _ ↦ twoPointPosMeasure (Real.exp ψ)
  refine ⟨μ₀, inferInstance, twoSampleRatioStat, Real.log 2, Real.log 4, 3,
    ?_, measurable_twoSampleRatioStat, isStratifiedScaleInvariant_twoSampleRatioStat, ?_, ?_⟩
  · intro ψ _ _; have hexp : Real.exp ψ ∈ Ioi (0 : ℝ) := Real.exp_pos ψ
    simp [μ₀, twoPointPosMeasure, Measure.dirac_apply' _ measurableSet_Ioi,
      indicator_of_mem hexp, ENNReal.inv_two_add_inv_two]
  · intro hlog
    have h24 : (2 : ℝ) = 4 := by
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (by norm_num : (0 : ℝ) < 4)] using congrArg Real.exp hlog
    norm_num at h24
  · intro σ₁ σ₂ hσ₁ hσ₂
    rw [congrFun (sublevelCdf_stratifiedScaleMeasure_of_isStratifiedScaleInvariant
        (μ₀ (Real.log 2)) isStratifiedScaleInvariant_twoSampleRatioStat
        measurable_twoSampleRatioStat hσ₁) 3,
      congrFun (sublevelCdf_stratifiedScaleMeasure_of_isStratifiedScaleInvariant
        (μ₀ (Real.log 4)) isStratifiedScaleInvariant_twoSampleRatioStat
        measurable_twoSampleRatioStat hσ₂) 3]
    have hexp_log {c : ℝ} (hc : 0 < c) : μ₀ (Real.log c) = fun _ _ ↦ twoPointPosMeasure c := by
      ext _ _ _ _; dsimp only [μ₀]; rw [Real.exp_log hc]
    rw [hexp_log (by norm_num : (0 : ℝ) < 2), hexp_log (by norm_num : (0 : ℝ) < 4)]
    let P₂ := Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 2 ↦ twoPointPosMeasure 2
    let P₄ := Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 2 ↦ twoPointPosMeasure 4
    let S₂ : Set (Fin 1 → Fin 2 → ℝ) := univ.pi fun _ ↦ univ.pi fun _ ↦ ({1, 2} : Set ℝ)
    have hS₂_sub : S₂ ⊆ {y | twoSampleRatioStat y ≤ 3} := fun y hy ↦ by
      have h0 : y 0 0 = 1 ∨ y 0 0 = 2 := by simpa [S₂] using hy 0 trivial 0 trivial
      have h1 : y 0 1 = 1 ∨ y 0 1 = 2 := by simpa [S₂] using hy 0 trivial 1 trivial
      rw [mem_ofPred_eq]; dsimp only [twoSampleRatioStat]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    have hν2_pair : twoPointPosMeasure 2 ({1, 2} : Set ℝ) = 1 := by
      have hm : MeasurableSet ({1, 2} : Set ℝ) :=
        (measurableSet_singleton 1).union (measurableSet_singleton 2)
      simp [twoPointPosMeasure, Measure.dirac_apply' _ hm, ENNReal.inv_two_add_inv_two]
    have hcdf2 : sublevelCdf P₂ twoSampleRatioStat 3 = 1 := by
      refine le_antisymm (sublevelCdf_le_one P₂ twoSampleRatioStat 3) ?_
      have hpi2 : P₂ S₂ = 1 := by simp [P₂, S₂, Measure.pi_pi, hν2_pair]
      have hmono := measureReal_mono hS₂_sub (measure_ne_top P₂ _)
      rw [sublevelCdf_apply]; rwa [measureReal_def, hpi2, ENNReal.toReal_one] at hmono
    let yStar : Fin 1 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 4 else 1
    have hyStar_not_mem : yStar ∉ {y | twoSampleRatioStat y ≤ 3} := by
      rw [mem_ofPred_eq]; dsimp only [twoSampleRatioStat, yStar]; norm_num
    have hsub_compl : {y | twoSampleRatioStat y ≤ 3} ⊆ ({yStar} : Set (Fin 1 → Fin 2 → ℝ))ᶜ :=
      fun _ hy hy_eq ↦ hyStar_not_mem (hy_eq ▸ hy)
    have hyStar_mass : (4⁻¹ : ℝ≥0∞) ≤ P₄ {yStar} := by
      have hν4_four : (2⁻¹ : ℝ≥0∞) ≤ twoPointPosMeasure 4 {4} := by
        simp [twoPointPosMeasure, Measure.dirac_apply' _ (measurableSet_singleton (4 : ℝ))]
      have hν4_one : (2⁻¹ : ℝ≥0∞) ≤ twoPointPosMeasure 4 {1} := by
        simp [twoPointPosMeasure, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ))]
      dsimp only [P₄]
      rw [Measure.pi_singleton, Fin.prod_univ_one, Measure.pi_singleton, Fin.prod_univ_two]
      dsimp only [yStar]; simp only [↓reduceIte, Fin.one_eq_zero_iff]
      rw [show (4⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) * 2⁻¹ by
        rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num]
      exact mul_le_mul' hν4_four hν4_one
    have hcdf4_lt : sublevelCdf P₄ twoSampleRatioStat 3 < 1 := by
      rw [sublevelCdf_apply]
      have hle := measureReal_mono hsub_compl (measure_ne_top P₄ _)
      have hcompl := probReal_compl_eq_one_sub (μ := P₄) (MeasurableSet.singleton yStar)
      have hpos : (4⁻¹ : ℝ) ≤ P₄.real {yStar} := by
        rw [measureReal_def, ← show (4⁻¹ : ℝ≥0∞).toReal = (4⁻¹ : ℝ) by norm_num]
        exact ENNReal.toReal_mono (measure_ne_top P₄ _) hyStar_mass
      linarith
    rw [hcdf2]; exact hcdf4_lt.ne'

end GammaSpecializationAndSharpness

end PaperLib.ProbabilityTheory
