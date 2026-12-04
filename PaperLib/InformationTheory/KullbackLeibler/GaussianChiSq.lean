module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Likelihood-Ratio Moments, Chi-Squared Divergence, and Total Variation

This module develops closed-form Radon–Nikodym likelihood-ratio products, Pearson `χ²`-divergence
identities, and exact total-variation formulas and bounds for univariate, finite-product, and
identity-covariance multivariate Gaussian probability measures (`ProbabilityTheory.gaussianReal` and
`ProbabilityTheory.multivariateGaussian _ 1`) under standard Lean axioms.

1. **Gaussian likelihood-ratio identities**:
   For `v ≠ 0`, `gaussianReal m₁ v` and `gaussianReal m₂ v` are mutually absolutely continuous with
   `volume` and with each other, and `((gaussianReal m₁ v).rnDeriv (gaussianReal m₂ v) x).toReal`
   agrees almost everywhere with `exp ((m₁ - m₂) * (x - m₂) / v - (m₁ - m₂) ^ 2 / (2 * v))`,
   yielding the univariate likelihood-ratio product formula
   `∫ x, ((gaussianReal m₁ v).rnDeriv (gaussianReal θ v) x).toReal *
     ((gaussianReal m₂ v).rnDeriv (gaussianReal θ v) x).toReal ∂gaussianReal θ v =
     exp ((m₁ - θ) * (m₂ - θ) / v)`.
   For finite `ι` and `G m := Measure.pi fun i : ι ↦ gaussianReal (m i) 1`, we identify
   `(G μ).rnDeriv (G θ)` via `TauCeti.pi_withDensity` and prove both the product-space identity
   `∫ x, ((G μ).rnDeriv (G θ) x).toReal * ((G ν).rnDeriv (G θ) x).toReal ∂(G θ) =
     exp (∑ i, (μ i - θ i) * (ν i - θ i))`
   and the `EuclideanSpace ℝ ι` / `multivariateGaussian _ 1` identity with `exp ⟪μ - θ, ν - θ⟫_ℝ`.
2. **Closed-form Pearson `χ²`-divergence between equal-variance Gaussians**:
   Exact formulas for `chiSqDiv (gaussianReal m₁ v) (gaussianReal m₂ v)` (`v ≠ 0`),
   `chiSqDiv (G μ) (G θ)`, and `chiSqDiv (multivariateGaussian μ 1) (multivariateGaussian θ 1)`,
   together with finiteness (`ne_top`) and `.toReal` specializations.
3. **Exact total variation between equal-variance univariate Gaussians**:
   Using `TauCeti.Probability.cdf_gaussianReal_eq` and Scheffé's integral identity
   `tvDist μ ν = ∫ x, |(μ.rnDeriv volume x).toReal - (ν.rnDeriv volume x).toReal| ∂volume`, we
   establish `probTvDist (gaussianReal m₁ v) (gaussianReal m₂ v) = erf (|m₁ - m₂| / (2 * √(2 * v)))`
   for `v ≠ 0`, together with the linear upper bound `≤ |m₁ - m₂| / √(2 * Real.pi * v)` and strict
   contraction `< |m₁ - m₂|` at unit variance whenever `m₁ ≠ m₂`.
4. **Domain-authentic non-vacuity and sharpness witnesses**:
   Explicit `Fin 2 → ℝ` / `EuclideanSpace ℝ (Fin 2)` orthogonal vs. aligned perturbations showing
   `0 < chiSqDiv ... < ∞` and exact `exp ⟪μ - θ, ν - θ⟫_ℝ`, plus `0 < probTvDist ... < 1 / 2` for
   `gaussianReal 0 1` vs. `gaussianReal (1 / 2) 1`.

## Main declarations

* `InformationTheory.rnDeriv_gaussianReal_same_var_ae`,
  `InformationTheory.integral_toReal_rnDeriv_mul_gaussianReal`,
  `InformationTheory.rnDeriv_pi_gaussianReal_one_ae`,
  `InformationTheory.integral_toReal_rnDeriv_mul_pi_gaussianReal`,
  `InformationTheory.rnDeriv_multivariateGaussian_one_ae`,
  `InformationTheory.integral_toReal_rnDeriv_mul_multivariateGaussian_one`:
  Gaussian Radon–Nikodym identifications and likelihood-ratio product identities.
* `InformationTheory.chiSqDiv_gaussianReal_same_var_ne_top`,
  `InformationTheory.toReal_chiSqDiv_gaussianReal_same_var`,
  `InformationTheory.chiSqDiv_gaussianReal_same_var`,
  `InformationTheory.chiSqDiv_pi_gaussianReal_one_ne_top`,
  `InformationTheory.toReal_chiSqDiv_pi_gaussianReal_one`,
  `InformationTheory.chiSqDiv_pi_gaussianReal_one`,
  `InformationTheory.chiSqDiv_multivariateGaussian_one_ne_top`,
  `InformationTheory.toReal_chiSqDiv_multivariateGaussian_one`,
  `InformationTheory.chiSqDiv_multivariateGaussian_one`:
  closed-form Pearson `χ²`-divergence formulas for equal-variance univariate, finite-product, and
  identity-covariance multivariate Gaussians.
* `InformationTheory.probTvDist_gaussianReal_same_var`,
  `InformationTheory.probTvDist_gaussianReal_le`,
  `InformationTheory.probTvDist_gaussianReal_one_le`,
  `InformationTheory.probTvDist_gaussianReal_one_lt`:
  exact error-function total variation and linear upper bounds for equal-variance Gaussians.
* `InformationTheory.exists_pi_gaussianReal_chiSqDiv_and_lr_witness`,
  `InformationTheory.exists_multivariateGaussian_one_lr_orth_aligned_witness`,
  `InformationTheory.probTvDist_gaussianReal_zero_half_bounds`:
  domain-authentic non-vacuity and sharpness witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### 1. Gaussian likelihood-ratio identifications and product identities -/

section LikelihoodRatio

private lemma gaussianPDFReal_div_eq_exp (m θ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal m v x / gaussianPDFReal θ v x =
      Real.exp ((m - θ) * (x - θ) / (v : ℝ) - (m - θ) ^ 2 / (2 * (v : ℝ))) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hsqrt : √(2 * π * (v : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [gaussianPDFReal, gaussianPDFReal, mul_div_mul_left _ _ (inv_ne_zero hsqrt),
    ← Real.exp_sub]
  congr 1
  field_simp [hv']
  ring

private lemma gaussianReal_eq_withDensity_same_var (m θ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v = (gaussianReal θ v).withDensity
      (fun x ↦ ENNReal.ofReal
        (Real.exp ((m - θ) * (x - θ) / (v : ℝ) - (m - θ) ^ 2 / (2 * (v : ℝ))))) := by
  rw [gaussianReal_of_var_ne_zero m hv, gaussianReal_of_var_ne_zero θ hv,
    ← withDensity_mul volume (measurable_gaussianPDF θ v) (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hpθ : 0 < gaussianPDFReal θ v x := gaussianPDFReal_pos θ v x hv
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul hpθ.le]
  congr 1
  rw [← gaussianPDFReal_div_eq_exp m θ hv x, mul_div_cancel₀ _ hpθ.ne']

/-- For nonzero variance `v`, the Radon–Nikodym derivative of `gaussianReal m v` with respect to
`gaussianReal θ v` agrees `gaussianReal θ v`-almost everywhere with
`x ↦ ENNReal.ofReal (exp ((m - θ) * (x - θ) / v - (m - θ) ^ 2 / (2 * v)))`. -/
theorem rnDeriv_gaussianReal_same_var_ae (m θ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).rnDeriv (gaussianReal θ v) =ᵐ[gaussianReal θ v]
      fun x ↦ ENNReal.ofReal
        (Real.exp ((m - θ) * (x - θ) / (v : ℝ) - (m - θ) ^ 2 / (2 * (v : ℝ)))) := by
  conv_lhs => rw [gaussianReal_eq_withDensity_same_var m θ hv]
  exact Measure.rnDeriv_withDensity (gaussianReal θ v) (by fun_prop)

private lemma toReal_rnDeriv_gaussianReal_same_var_ae (m θ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (fun x ↦ ((gaussianReal m v).rnDeriv (gaussianReal θ v) x).toReal) =ᵐ[gaussianReal θ v]
      fun x ↦ Real.exp ((m - θ) * (x - θ) / (v : ℝ) - (m - θ) ^ 2 / (2 * (v : ℝ))) := by
  filter_upwards [rnDeriv_gaussianReal_same_var_ae m θ hv] with x hx
  rw [hx, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- **Univariate Gaussian likelihood-ratio product identity**: for `m₁ m₂ θ : ℝ` and `v ≠ 0`,
`∫ x, ((gaussianReal m₁ v).rnDeriv (gaussianReal θ v) x).toReal *
  ((gaussianReal m₂ v).rnDeriv (gaussianReal θ v) x).toReal ∂gaussianReal θ v =
  Real.exp ((m₁ - θ) * (m₂ - θ) / v)`. -/
theorem integral_toReal_rnDeriv_mul_gaussianReal (m₁ m₂ θ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, ((gaussianReal m₁ v).rnDeriv (gaussianReal θ v) x).toReal *
        ((gaussianReal m₂ v).rnDeriv (gaussianReal θ v) x).toReal ∂gaussianReal θ v =
      Real.exp ((m₁ - θ) * (m₂ - θ) / (v : ℝ)) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hae : (fun x ↦ ((gaussianReal m₁ v).rnDeriv (gaussianReal θ v) x).toReal *
        ((gaussianReal m₂ v).rnDeriv (gaussianReal θ v) x).toReal) =ᵐ[gaussianReal θ v]
      fun x ↦ Real.exp (-((m₁ - θ) * θ / (v : ℝ) + (m₂ - θ) * θ / (v : ℝ) +
          (m₁ - θ) ^ 2 / (2 * (v : ℝ)) + (m₂ - θ) ^ 2 / (2 * (v : ℝ)))) *
        Real.exp (((m₁ - θ) / (v : ℝ) + (m₂ - θ) / (v : ℝ)) * x) := by
    filter_upwards [toReal_rnDeriv_gaussianReal_same_var_ae m₁ θ hv,
      toReal_rnDeriv_gaussianReal_same_var_ae m₂ θ hv] with x h₁ h₂
    rw [h₁, h₂, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hv']
    ring
  have hmgf := congrFun (mgf_id_gaussianReal (μ := θ) (v := v))
    ((m₁ - θ) / (v : ℝ) + (m₂ - θ) / (v : ℝ))
  change ∫ x, Real.exp (((m₁ - θ) / (v : ℝ) + (m₂ - θ) / (v : ℝ)) * x) ∂gaussianReal θ v = _ at hmgf
  rw [integral_congr_ae hae, integral_const_mul, hmgf, ← Real.exp_add]
  congr 1
  field_simp [hv']
  ring

private lemma pi_gaussianReal_one_eq_withDensity {ι : Type*} [Fintype ι] (μ θ : ι → ℝ) :
    Measure.pi (fun i : ι ↦ gaussianReal (μ i) 1) =
      (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1).withDensity
        (fun x ↦ ENNReal.ofReal
          (Real.exp (∑ i : ι, ((μ i - θ i) * (x i - θ i) - (μ i - θ i) ^ 2 / 2)))) := by
  have hfac : (fun i : ι ↦ (gaussianReal (μ i) 1 : Measure ℝ)) =
      fun i : ι ↦ (gaussianReal (θ i) 1).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp ((μ i - θ i) * (y - θ i) - (μ i - θ i) ^ 2 / 2))) := by
    funext i
    simpa only [NNReal.coe_one, div_one, mul_one] using
      gaussianReal_eq_withDensity_same_var (μ i) (θ i) one_ne_zero
  have hsf : ∀ i : ι, SigmaFinite ((gaussianReal (θ i) 1).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp ((μ i - θ i) * (y - θ i) - (μ i - θ i) ^ 2 / 2)))) := by
    intro i
    have heq : (gaussianReal (θ i) 1).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp ((μ i - θ i) * (y - θ i) - (μ i - θ i) ^ 2 / 2))) =
        gaussianReal (μ i) 1 := by
      simpa only [NNReal.coe_one, div_one, mul_one] using
        (gaussianReal_eq_withDensity_same_var (μ i) (θ i) one_ne_zero).symm
    rw [heq]
    infer_instance
  rw [hfac, TauCeti.pi_withDensity _ (fun _ ↦ by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.exp_nonneg _), Real.exp_sum]

/-- For a finite index type `ι` and mean vectors `μ θ : ι → ℝ`, the Radon–Nikodym derivative
between the product Gaussians `Measure.pi fun i ↦ gaussianReal (μ i) 1` and
`Measure.pi fun i ↦ gaussianReal (θ i) 1` agrees almost everywhere with the exponential of the
linear log-likelihood ratio `∑ i, ((μ i - θ i) * (x i - θ i) - (μ i - θ i) ^ 2 / 2)`. -/
theorem rnDeriv_pi_gaussianReal_one_ae {ι : Type*} [Fintype ι] (μ θ : ι → ℝ) :
    (Measure.pi fun i : ι ↦ gaussianReal (μ i) 1).rnDeriv
        (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) =ᵐ[
          Measure.pi fun i : ι ↦ gaussianReal (θ i) 1]
      fun x ↦ ENNReal.ofReal
        (Real.exp (∑ i : ι, ((μ i - θ i) * (x i - θ i) - (μ i - θ i) ^ 2 / 2))) := by
  conv_lhs => rw [pi_gaussianReal_one_eq_withDensity μ θ]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

private lemma toReal_rnDeriv_pi_gaussianReal_one_ae {ι : Type*} [Fintype ι] (μ θ : ι → ℝ) :
    (fun x ↦ ((Measure.pi fun i : ι ↦ gaussianReal (μ i) 1).rnDeriv
        (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) x).toReal) =ᵐ[
          Measure.pi fun i : ι ↦ gaussianReal (θ i) 1]
      fun x ↦ ∏ i : ι, ((gaussianReal (μ i) 1).rnDeriv (gaussianReal (θ i) 1) (x i)).toReal := by
  have hprod : (fun x : ι → ℝ ↦
        ∏ i : ι, ((gaussianReal (μ i) 1).rnDeriv (gaussianReal (θ i) 1) (x i)).toReal) =ᵐ[
          Measure.pi fun i : ι ↦ gaussianReal (θ i) 1]
      fun x ↦ Real.exp (∑ i : ι, ((μ i - θ i) * (x i - θ i) - (μ i - θ i) ^ 2 / 2)) := by
    have hcoord : ∀ i : ι, ∀ᵐ x ∂(Measure.pi fun j : ι ↦ gaussianReal (θ j) 1),
        ((gaussianReal (μ i) 1).rnDeriv (gaussianReal (θ i) 1) (x i)).toReal =
          Real.exp ((μ i - θ i) * (x i - θ i) - (μ i - θ i) ^ 2 / 2) := fun i ↦ by
      have hmp := measurePreserving_eval (fun j : ι ↦ gaussianReal (θ j) 1) i
      exact (hmp.quasiMeasurePreserving.ae
        (toReal_rnDeriv_gaussianReal_same_var_ae (μ i) (θ i) one_ne_zero)).mono fun y hy ↦ by
          simpa only [NNReal.coe_one, div_one, mul_one, Function.eval] using hy
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ hx i
  filter_upwards [rnDeriv_pi_gaussianReal_one_ae μ θ, hprod] with x hx1 hx2
  rw [hx1, ENNReal.toReal_ofReal (Real.exp_nonneg _), hx2]

/-- **Product Gaussian likelihood-ratio product identity**: for finite `ι` and `θ μ ν : ι → ℝ`,
writing `G m := Measure.pi fun i : ι ↦ gaussianReal (m i) 1`,
`∫ x, ((G μ).rnDeriv (G θ) x).toReal * ((G ν).rnDeriv (G θ) x).toReal ∂(G θ) =
  Real.exp (∑ i, (μ i - θ i) * (ν i - θ i))`. -/
theorem integral_toReal_rnDeriv_mul_pi_gaussianReal {ι : Type*} [Fintype ι] (θ μ ν : ι → ℝ) :
    ∫ x, ((Measure.pi fun i : ι ↦ gaussianReal (μ i) 1).rnDeriv
          (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) x).toReal *
        ((Measure.pi fun i : ι ↦ gaussianReal (ν i) 1).rnDeriv
          (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) x).toReal
        ∂(Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) =
      Real.exp (∑ i : ι, (μ i - θ i) * (ν i - θ i)) := by
  set G := fun m : ι → ℝ ↦ Measure.pi fun i : ι ↦ gaussianReal (m i) 1
  have hae : (fun x ↦ ((G μ).rnDeriv (G θ) x).toReal * ((G ν).rnDeriv (G θ) x).toReal) =ᵐ[G θ]
      fun x ↦ ∏ i : ι, (((gaussianReal (μ i) 1).rnDeriv (gaussianReal (θ i) 1) (x i)).toReal *
        ((gaussianReal (ν i) 1).rnDeriv (gaussianReal (θ i) 1) (x i)).toReal) := by
    filter_upwards [toReal_rnDeriv_pi_gaussianReal_one_ae μ θ,
      toReal_rnDeriv_pi_gaussianReal_one_ae ν θ] with x hμ hν
    rw [hμ, hν, Finset.prod_mul_distrib]
  rw [integral_congr_ae hae,
    integral_fintype_prod_eq_prod (f := fun i (y : ℝ) ↦
      ((gaussianReal (μ i) 1).rnDeriv (gaussianReal (θ i) 1) y).toReal *
        ((gaussianReal (ν i) 1).rnDeriv (gaussianReal (θ i) 1) y).toReal),
    Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa only [NNReal.coe_one, div_one] using
    integral_toReal_rnDeriv_mul_gaussianReal (μ i) (ν i) (θ i) one_ne_zero

private lemma multivariateGaussian_one_eq_map_toLp_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m (1 : Matrix ι ι ℝ) =
      (Measure.pi fun i : ι ↦ gaussianReal (m.ofLp i) 1).map
        (MeasurableEquiv.toLp 2 (ι → ℝ)) := by
  simpa only [MeasurableEquiv.coe_toLp] using
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi m

/-- For finite `ι` and `μ θ : EuclideanSpace ℝ ι`, the Radon–Nikodym derivative of
`multivariateGaussian μ 1` with respect to `multivariateGaussian θ 1` agrees almost everywhere with
`x ↦ ENNReal.ofReal (exp (⟪μ - θ, x - θ⟫ - ‖μ - θ‖ ^ 2 / 2))`. -/
theorem rnDeriv_multivariateGaussian_one_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ θ : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ (1 : Matrix ι ι ℝ)).rnDeriv
        (multivariateGaussian θ (1 : Matrix ι ι ℝ)) =ᵐ[
          multivariateGaussian θ (1 : Matrix ι ι ℝ)]
      fun x ↦ ENNReal.ofReal (Real.exp (⟪μ - θ, x - θ⟫ - ‖μ - θ‖ ^ 2 / 2)) := by
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.toLp 2 (ι → ℝ)
  have he_emb : MeasurableEmbedding e := e.measurableEmbedding
  rw [multivariateGaussian_one_eq_map_toLp_pi μ, multivariateGaussian_one_eq_map_toLp_pi θ]
  have hrn_pi := rnDeriv_pi_gaussianReal_one_ae μ.ofLp θ.ofLp
  have hmap_rn := he_emb.rnDeriv_map (Measure.pi fun i : ι ↦ gaussianReal (μ.ofLp i) 1)
    (Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1)
  rw [Filter.EventuallyEq, he_emb.ae_map_iff]
  change ∀ᵐ x ∂(Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1),
    ((Measure.pi fun i : ι ↦ gaussianReal (μ.ofLp i) 1).map e).rnDeriv
        ((Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1).map e) (e x) =
      ENNReal.ofReal (Real.exp (⟪μ - θ, e x - θ⟫ - ‖μ - θ‖ ^ 2 / 2))
  filter_upwards [hmap_rn, hrn_pi] with x h1 h2
  rw [h1, h2]
  congr 2
  rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, e, MeasurableEquiv.toLp_apply]
  change (μ.ofLp i - θ.ofLp i) * (x i - θ.ofLp i) - (μ.ofLp i - θ.ofLp i) ^ 2 / 2 =
    (x i - θ.ofLp i) * (μ.ofLp i - θ.ofLp i) - (μ.ofLp i - θ.ofLp i) ^ 2 / 2
  ring

/-- **Multivariate identity-covariance Gaussian likelihood-ratio product identity**: for finite `ι`
and `θ μ ν : EuclideanSpace ℝ ι`,
`∫ x, ((multivariateGaussian μ 1).rnDeriv (multivariateGaussian θ 1) x).toReal *
  ((multivariateGaussian ν 1).rnDeriv (multivariateGaussian θ 1) x).toReal
  ∂multivariateGaussian θ 1 = Real.exp ⟪μ - θ, ν - θ⟫`. -/
theorem integral_toReal_rnDeriv_mul_multivariateGaussian_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (θ μ ν : EuclideanSpace ℝ ι) :
    ∫ x, ((multivariateGaussian μ (1 : Matrix ι ι ℝ)).rnDeriv
          (multivariateGaussian θ (1 : Matrix ι ι ℝ)) x).toReal *
        ((multivariateGaussian ν (1 : Matrix ι ι ℝ)).rnDeriv
          (multivariateGaussian θ (1 : Matrix ι ι ℝ)) x).toReal
        ∂multivariateGaussian θ (1 : Matrix ι ι ℝ) =
      Real.exp ⟪μ - θ, ν - θ⟫ := by
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.toLp 2 (ι → ℝ)
  have he_emb : MeasurableEmbedding e := e.measurableEmbedding
  have hm₁ := he_emb.rnDeriv_map (Measure.pi fun i : ι ↦ gaussianReal (μ.ofLp i) 1)
    (Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1)
  have hm₂ := he_emb.rnDeriv_map (Measure.pi fun i : ι ↦ gaussianReal (ν.ofLp i) 1)
    (Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1)
  rw [multivariateGaussian_one_eq_map_toLp_pi μ, multivariateGaussian_one_eq_map_toLp_pi ν,
    multivariateGaussian_one_eq_map_toLp_pi θ,
    integral_map e.measurable.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have hae : (fun x : ι → ℝ ↦
        (((Measure.pi fun i : ι ↦ gaussianReal (μ.ofLp i) 1).map e).rnDeriv
          ((Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1).map e) (e x)).toReal *
        (((Measure.pi fun i : ι ↦ gaussianReal (ν.ofLp i) 1).map e).rnDeriv
          ((Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1).map e) (e x)).toReal) =ᵐ[
            Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1]
      fun x ↦ ((Measure.pi fun i : ι ↦ gaussianReal (μ.ofLp i) 1).rnDeriv
          (Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1) x).toReal *
        ((Measure.pi fun i : ι ↦ gaussianReal (ν.ofLp i) 1).rnDeriv
          (Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1) x).toReal := by
    filter_upwards [hm₁, hm₂] with x hx₁ hx₂
    change (((Measure.pi fun i : ι ↦ gaussianReal (μ.ofLp i) 1).map e).rnDeriv
        ((Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1).map e) (e x)).toReal *
      (((Measure.pi fun i : ι ↦ gaussianReal (ν.ofLp i) 1).map e).rnDeriv
        ((Measure.pi fun i : ι ↦ gaussianReal (θ.ofLp i) 1).map e) (e x)).toReal = _
    rw [hx₁, hx₂]
  rw [integral_congr_ae hae, integral_toReal_rnDeriv_mul_pi_gaussianReal]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  exact mul_comm _ _

end LikelihoodRatio

/-! ### 2. Closed-form Pearson chi-squared divergence between equal-variance Gaussians -/

section GaussianChiSq

private lemma integrable_sq_sub_one_of_integral_sq {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hint2 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) ν) :
    Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) ν := by
  have hint1 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have heq : (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) =
      fun x ↦ (μ.rnDeriv ν x).toReal ^ 2 - 2 * (μ.rnDeriv ν x).toReal + 1 := by
    ext x; ring
  rw [heq]
  exact (hint2.sub (hint1.const_mul 2)).add (integrable_const 1)

private lemma chiSqDiv_eq_ofReal_integral_sq_sub_one {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    (hint2 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) ν) :
    chiSqDiv μ ν = ENNReal.ofReal ((∫ x, (μ.rnDeriv ν x).toReal ^ 2 ∂ν) - 1) := by
  have hint1 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hint_sub : Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) ν :=
    integrable_sq_sub_one_of_integral_sq hint2
  rw [chiSqDiv_of_ac hμν, ← ofReal_integral_eq_lintegral_ofReal hint_sub
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  congr 1
  have heq : (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) =
      fun x ↦ (μ.rnDeriv ν x).toReal ^ 2 - 2 * (μ.rnDeriv ν x).toReal + 1 := by
    ext x; ring
  rw [heq, integral_add (f := fun x ↦ (μ.rnDeriv ν x).toReal ^ 2 - 2 * (μ.rnDeriv ν x).toReal)
      (hint2.sub (hint1.const_mul 2)) (integrable_const 1),
    integral_sub (f := fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) hint2 (hint1.const_mul 2),
    integral_const_mul, Measure.integral_toReal_rnDeriv hμν, integral_const, probReal_univ,
    probReal_univ, smul_eq_mul]
  ring

private lemma gaussianReal_absolutelyContinuous_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m₁ v ≪ gaussianReal m₂ v := by
  rw [gaussianReal_eq_withDensity_same_var m₁ m₂ hv]
  exact withDensity_absolutelyContinuous _ _

private lemma integrable_sq_rnDeriv_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x ↦ ((gaussianReal m₁ v).rnDeriv (gaussianReal m₂ v) x).toReal ^ 2)
      (gaussianReal m₂ v) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hae : (fun x ↦ ((gaussianReal m₁ v).rnDeriv (gaussianReal m₂ v) x).toReal ^ 2) =ᵐ[
        gaussianReal m₂ v]
      fun x ↦ Real.exp (-2 * (m₁ - m₂) * m₂ / (v : ℝ) - (m₁ - m₂) ^ 2 / (v : ℝ)) *
        Real.exp (2 * ((m₁ - m₂) / (v : ℝ)) * x) := by
    filter_upwards [toReal_rnDeriv_gaussianReal_same_var_ae m₁ m₂ hv] with x hx
    rw [hx, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hv']
    ring
  refine (integrable_congr hae).mpr ?_
  exact (integrable_exp_mul_gaussianReal _).const_mul _

/-- **Closed-form Pearson `χ²`-divergence between equal-variance univariate Gaussians**: for
`m₁ m₂ : ℝ` and `v ≠ 0`,
`chiSqDiv (gaussianReal m₁ v) (gaussianReal m₂ v) = ENNReal.ofReal (exp ((m₁ - m₂) ^ 2 / v) - 1)`.
-/
theorem chiSqDiv_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    chiSqDiv (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ENNReal.ofReal (Real.exp ((m₁ - m₂) ^ 2 / (v : ℝ)) - 1) := by
  have hac := gaussianReal_absolutelyContinuous_same_var m₁ m₂ hv
  have hint2 := integrable_sq_rnDeriv_gaussianReal_same_var m₁ m₂ hv
  rw [chiSqDiv_eq_ofReal_integral_sq_sub_one hac hint2]
  have hsq : ∫ x, ((gaussianReal m₁ v).rnDeriv (gaussianReal m₂ v) x).toReal ^ 2
        ∂gaussianReal m₂ v =
      Real.exp ((m₁ - m₂) ^ 2 / (v : ℝ)) := by
    simpa only [← sq] using integral_toReal_rnDeriv_mul_gaussianReal m₁ m₁ m₂ hv
  rw [hsq]

/-- Pearson `χ²`-divergence between two equal-variance nondegenerate univariate Gaussians is
finite. -/
theorem chiSqDiv_gaussianReal_same_var_ne_top (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    chiSqDiv (gaussianReal m₁ v) (gaussianReal m₂ v) ≠ ∞ := by
  rw [chiSqDiv_gaussianReal_same_var m₁ m₂ hv]
  exact ENNReal.ofReal_ne_top

/-- Real-valued closed-form Pearson `χ²`-divergence between equal-variance univariate Gaussians. -/
theorem toReal_chiSqDiv_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (chiSqDiv (gaussianReal m₁ v) (gaussianReal m₂ v)).toReal =
      Real.exp ((m₁ - m₂) ^ 2 / (v : ℝ)) - 1 := by
  have hnn : 0 ≤ Real.exp ((m₁ - m₂) ^ 2 / (v : ℝ)) - 1 := by
    linarith [Real.one_le_exp (div_nonneg (sq_nonneg (m₁ - m₂)) (NNReal.coe_nonneg v))]
  rw [chiSqDiv_gaussianReal_same_var m₁ m₂ hv, ENNReal.toReal_ofReal hnn]

private lemma pi_gaussianReal_one_absolutelyContinuous {ι : Type*} [Fintype ι] (μ θ : ι → ℝ) :
    Measure.pi (fun i : ι ↦ gaussianReal (μ i) 1) ≪
      Measure.pi (fun i : ι ↦ gaussianReal (θ i) 1) := by
  rw [pi_gaussianReal_one_eq_withDensity μ θ]
  exact withDensity_absolutelyContinuous _ _

private lemma integrable_sq_rnDeriv_pi_gaussianReal_one {ι : Type*} [Fintype ι] (μ θ : ι → ℝ) :
    Integrable (fun x ↦ ((Measure.pi fun i : ι ↦ gaussianReal (μ i) 1).rnDeriv
        (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) x).toReal ^ 2)
      (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) := by
  have hae : (fun x ↦ ((Measure.pi fun i : ι ↦ gaussianReal (μ i) 1).rnDeriv
        (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) x).toReal ^ 2) =ᵐ[
          Measure.pi fun i : ι ↦ gaussianReal (θ i) 1]
      fun x ↦ ∏ i : ι,
          ((gaussianReal (μ i) 1).rnDeriv (gaussianReal (θ i) 1) (x i)).toReal ^ 2 := by
    filter_upwards [toReal_rnDeriv_pi_gaussianReal_one_ae μ θ] with x hx
    rw [hx, Finset.prod_pow]
  refine (integrable_congr hae).mpr ?_
  exact MeasureTheory.Integrable.fintype_prod fun i ↦
    integrable_sq_rnDeriv_gaussianReal_same_var (μ i) (θ i) one_ne_zero

/-- **Closed-form Pearson `χ²`-divergence between product unit-variance Gaussians**: for finite
`ι` and `μ θ : ι → ℝ`,
`chiSqDiv (Measure.pi fun i ↦ gaussianReal (μ i) 1) (Measure.pi fun i ↦ gaussianReal (θ i) 1) =
  ENNReal.ofReal (Real.exp (∑ i, (μ i - θ i) ^ 2) - 1)`. -/
theorem chiSqDiv_pi_gaussianReal_one {ι : Type*} [Fintype ι] (μ θ : ι → ℝ) :
    chiSqDiv (Measure.pi fun i : ι ↦ gaussianReal (μ i) 1)
        (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) =
      ENNReal.ofReal (Real.exp (∑ i : ι, (μ i - θ i) ^ 2) - 1) := by
  have hac := pi_gaussianReal_one_absolutelyContinuous μ θ
  have hint2 := integrable_sq_rnDeriv_pi_gaussianReal_one μ θ
  rw [chiSqDiv_eq_ofReal_integral_sq_sub_one hac hint2]
  have hsq : ∫ x, ((Measure.pi fun i : ι ↦ gaussianReal (μ i) 1).rnDeriv
        (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) x).toReal ^ 2
        ∂(Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) =
      Real.exp (∑ i : ι, (μ i - θ i) ^ 2) := by
    simpa only [← sq] using integral_toReal_rnDeriv_mul_pi_gaussianReal θ μ μ
  rw [hsq]

/-- Pearson `χ²`-divergence between finite-product unit-variance Gaussians is finite. -/
theorem chiSqDiv_pi_gaussianReal_one_ne_top {ι : Type*} [Fintype ι] (μ θ : ι → ℝ) :
    chiSqDiv (Measure.pi fun i : ι ↦ gaussianReal (μ i) 1)
        (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1) ≠ ∞ := by
  rw [chiSqDiv_pi_gaussianReal_one μ θ]
  exact ENNReal.ofReal_ne_top

/-- Real-valued closed-form Pearson `χ²`-divergence between finite-product unit-variance Gaussians.
-/
theorem toReal_chiSqDiv_pi_gaussianReal_one {ι : Type*} [Fintype ι] (μ θ : ι → ℝ) :
    (chiSqDiv (Measure.pi fun i : ι ↦ gaussianReal (μ i) 1)
        (Measure.pi fun i : ι ↦ gaussianReal (θ i) 1)).toReal =
      Real.exp (∑ i : ι, (μ i - θ i) ^ 2) - 1 := by
  have hnn : 0 ≤ Real.exp (∑ i : ι, (μ i - θ i) ^ 2) - 1 := by
    linarith [Real.one_le_exp (Finset.sum_nonneg fun (i : ι) (_ : i ∈ Finset.univ) ↦
      sq_nonneg (μ i - θ i))]
  rw [chiSqDiv_pi_gaussianReal_one μ θ, ENNReal.toReal_ofReal hnn]

private lemma chiSqDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    chiSqDiv (μ.map e) (ν.map e) = chiSqDiv μ ν := by
  have h_ac_iff : μ.map e ≪ ν.map e ↔ μ ≪ ν := by
    constructor
    · intro hac
      refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
      have heq1 : μ s = μ.map e (e '' s) := by
        rw [Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image.mpr hs),
          e.preimage_image]
      have heq2 : ν s = ν.map e (e '' s) := by
        rw [Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image.mpr hs),
          e.preimage_image]
      rw [heq1]
      exact hac (by rwa [← heq2])
    · exact fun h ↦ h.map e.measurable
  by_cases hμν : μ ≪ ν
  · have hmap_ac : μ.map e ≪ ν.map e := h_ac_iff.mpr hμν
    have he_emb : MeasurableEmbedding e := e.measurableEmbedding
    rw [chiSqDiv_of_ac hmap_ac, chiSqDiv_of_ac hμν,
      lintegral_map (by fun_prop) e.measurable]
    refine lintegral_congr_ae ?_
    filter_upwards [he_emb.rnDeriv_map μ ν] with x hx
    rw [hx]
  · rw [chiSqDiv_of_not_ac (mt h_ac_iff.mp hμν), chiSqDiv_of_not_ac hμν]

/-- **Closed-form Pearson `χ²`-divergence between identity-covariance multivariate Gaussians**:
for finite `ι` and `μ θ : EuclideanSpace ℝ ι`,
`chiSqDiv (multivariateGaussian μ 1) (multivariateGaussian θ 1) =
  ENNReal.ofReal (Real.exp ‖μ - θ‖ ^ 2 - 1)`. -/
theorem chiSqDiv_multivariateGaussian_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ θ : EuclideanSpace ℝ ι) :
    chiSqDiv (multivariateGaussian μ (1 : Matrix ι ι ℝ))
        (multivariateGaussian θ (1 : Matrix ι ι ℝ)) =
      ENNReal.ofReal (Real.exp (‖μ - θ‖ ^ 2) - 1) := by
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.toLp 2 (ι → ℝ)
  rw [multivariateGaussian_one_eq_map_toLp_pi μ, multivariateGaussian_one_eq_map_toLp_pi θ,
    chiSqDiv_map_measurableEquiv e, chiSqDiv_pi_gaussianReal_one, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Pearson `χ²`-divergence between identity-covariance multivariate Gaussians is finite. -/
theorem chiSqDiv_multivariateGaussian_one_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ θ : EuclideanSpace ℝ ι) :
    chiSqDiv (multivariateGaussian μ (1 : Matrix ι ι ℝ))
        (multivariateGaussian θ (1 : Matrix ι ι ℝ)) ≠ ∞ := by
  rw [chiSqDiv_multivariateGaussian_one μ θ]
  exact ENNReal.ofReal_ne_top

/-- Real-valued closed-form Pearson `χ²`-divergence between identity-covariance multivariate
Gaussians. -/
theorem toReal_chiSqDiv_multivariateGaussian_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ θ : EuclideanSpace ℝ ι) :
    (chiSqDiv (multivariateGaussian μ (1 : Matrix ι ι ℝ))
        (multivariateGaussian θ (1 : Matrix ι ι ℝ))).toReal =
      Real.exp (‖μ - θ‖ ^ 2) - 1 := by
  have hnn : 0 ≤ Real.exp (‖μ - θ‖ ^ 2) - 1 := by
    linarith [Real.one_le_exp (sq_nonneg ‖μ - θ‖)]
  rw [chiSqDiv_multivariateGaussian_one μ θ, ENNReal.toReal_ofReal hnn]

end GaussianChiSq

/-! ### 3. Exact total variation between equal-variance univariate Gaussians -/

section GaussianTV

private lemma probTvDist_gaussianReal_of_le (m₁ m₂ : ℝ) (hm : m₁ ≤ m₂) {v : ℝ≥0} (hv : v ≠ 0) :
    probTvDist (gaussianReal m₁ v) (gaussianReal m₂ v) =
      TauCeti.Real.erf ((m₂ - m₁) / (2 * √(2 * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set c : ℝ := (m₁ + m₂) / 2
  have hc_sub₁ : c - m₁ = (m₂ - m₁) / 2 := by dsimp [c]; ring
  have hc_sub₂ : c - m₂ = -(m₂ - m₁) / 2 := by dsimp [c]; ring
  have htv_eq : tvDist (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ∫ x, |gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x| := by
    rw [tvDist_eq_integral_abs_rnDeriv_of_ac (gaussianReal_absolutelyContinuous_same_var m₁ m₂ hv)]
    have hae : (fun x ↦ |1 - ((gaussianReal m₁ v).rnDeriv (gaussianReal m₂ v) x).toReal|) =ᵐ[
          gaussianReal m₂ v]
        fun x ↦ |1 - gaussianPDFReal m₁ v x / gaussianPDFReal m₂ v x| := by
      filter_upwards [toReal_rnDeriv_gaussianReal_same_var_ae m₁ m₂ hv] with x hx
      rw [hx, ← gaussianPDFReal_div_eq_exp m₁ m₂ hv x]
    rw [integral_congr_ae hae, integral_gaussianReal_eq_integral_smul hv]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hp₂ : 0 < gaussianPDFReal m₂ v x := gaussianPDFReal_pos m₂ v x hv
    change gaussianPDFReal m₂ v x * |1 - gaussianPDFReal m₁ v x / gaussianPDFReal m₂ v x| =
      |gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x|
    rw [← abs_of_pos hp₂, ← abs_mul, abs_of_pos hp₂, abs_sub_comm]
    congr 1
    field_simp [hp₂.ne']
  have hint_diff : Integrable (fun x ↦ gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x) :=
    (integrable_gaussianPDFReal m₁ v).sub (integrable_gaussianPDFReal m₂ v)
  have hint_abs : Integrable (fun x ↦ |gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x|) :=
    hint_diff.abs
  have hle_c : ∀ x ∈ Set.Iic c,
      gaussianPDFReal m₂ v x ≤ gaussianPDFReal m₁ v x := fun x hx ↦ by
    have hsq : (x - m₁) ^ 2 ≤ (x - m₂) ^ 2 := by
      have hx' : x ≤ (m₁ + m₂) / 2 := hx
      nlinarith
    rw [gaussianPDFReal, gaussianPDFReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  have hge_c : ∀ x ∈ (Set.Iic c)ᶜ,
      gaussianPDFReal m₁ v x ≤ gaussianPDFReal m₂ v x := fun x hx ↦ by
    have hx' : (m₁ + m₂) / 2 < x := not_le.mp hx
    have hsq : (x - m₂) ^ 2 ≤ (x - m₁) ^ 2 := by nlinarith
    rw [gaussianPDFReal, gaussianPDFReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  have hIic_abs : ∫ x in Set.Iic c, |gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x| =
      ∫ x in Set.Iic c, (gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x) :=
    setIntegral_congr_fun measurableSet_Iic fun x hx ↦ abs_of_nonneg (sub_nonneg.mpr (hle_c x hx))
  have hIoi_abs : ∫ x in (Set.Iic c)ᶜ, |gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x| =
      ∫ x in (Set.Iic c)ᶜ, (gaussianPDFReal m₂ v x - gaussianPDFReal m₁ v x) :=
    setIntegral_congr_fun measurableSet_Iic.compl fun x hx ↦ by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hge_c x hx))]
  have htot : (∫ x in Set.Iic c, (gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x)) +
      (∫ x in (Set.Iic c)ᶜ, (gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x)) = 0 := by
    rw [integral_add_compl measurableSet_Iic hint_diff,
      integral_sub (integrable_gaussianPDFReal m₁ v) (integrable_gaussianPDFReal m₂ v),
      integral_gaussianPDFReal_eq_one m₁ hv, integral_gaussianPDFReal_eq_one m₂ hv, sub_self]
  have hcompl_neg : ∫ x in (Set.Iic c)ᶜ, (gaussianPDFReal m₂ v x - gaussianPDFReal m₁ v x) =
      -(∫ x in (Set.Iic c)ᶜ, (gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x)) := by
    rw [← integral_neg]
    congr 1 with x
    ring
  have hIic_split : ∫ x in Set.Iic c, (gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x) =
      (∫ x in Set.Iic c, gaussianPDFReal m₁ v x) -
        ∫ x in Set.Iic c, gaussianPDFReal m₂ v x :=
    integral_sub (integrable_gaussianPDFReal m₁ v).integrableOn
      (integrable_gaussianPDFReal m₂ v).integrableOn
  rw [probTvDist_def, htv_eq, ← integral_add_compl measurableSet_Iic hint_abs, hIic_abs, hIoi_abs,
    hcompl_neg]
  have hIic_double : (∫ x in Set.Iic c, (gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x)) +
      -(∫ x in (Set.Iic c)ᶜ, (gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x)) =
      2 * ∫ x in Set.Iic c, (gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x) := by
    linarith
  rw [hIic_double, hIic_split,
    TauCeti.Probability.integral_Iic_gaussianPDFReal m₁ hv c,
    TauCeti.Probability.integral_Iic_gaussianPDFReal m₂ hv c,
    hc_sub₁, hc_sub₂]
  have harg₁ : (m₂ - m₁) / 2 / √(2 * (v : ℝ)) = (m₂ - m₁) / (2 * √(2 * (v : ℝ))) := by ring
  have harg₂ : -(m₂ - m₁) / 2 / √(2 * (v : ℝ)) = -((m₂ - m₁) / (2 * √(2 * (v : ℝ)))) := by ring
  rw [harg₁, harg₂, TauCeti.Real.erf_neg]
  ring

/-- **Exact total variation distance between equal-variance univariate Gaussians**: for
`m₁ m₂ : ℝ` and `v ≠ 0`,
`probTvDist (gaussianReal m₁ v) (gaussianReal m₂ v) = erf (|m₁ - m₂| / (2 * √(2 * v)))`. -/
theorem probTvDist_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probTvDist (gaussianReal m₁ v) (gaussianReal m₂ v) =
      TauCeti.Real.erf (|m₁ - m₂| / (2 * √(2 * (v : ℝ)))) := by
  rcases le_total m₁ m₂ with hm | hm
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm)]
    exact probTvDist_gaussianReal_of_le m₁ m₂ hm hv
  · rw [probTvDist_comm, abs_of_nonneg (sub_nonneg.mpr hm)]
    exact probTvDist_gaussianReal_of_le m₂ m₁ hm hv

/-- **Elementary linear upper bound on the error function**: for all `x ≥ 0`,
`TauCeti.Real.erf x ≤ (2 / √Real.pi) * x`. -/
theorem erf_le_two_div_sqrt_pi_mul {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erf x ≤ (2 / √Real.pi) * x := by
  rw [TauCeti.Real.erf_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint : ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) ≤ ∫ _ in (0 : ℝ)..x, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hx
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 x)
      intervalIntegrable_const fun t _ ↦
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hint

/-- **Strict linear upper bound on the error function**: for all `x > 0`,
`TauCeti.Real.erf x < (2 / √Real.pi) * x`. -/
theorem erf_lt_two_div_sqrt_pi_mul {x : ℝ} (hx : 0 < x) :
    TauCeti.Real.erf x < (2 / √Real.pi) * x := by
  rw [TauCeti.Real.erf_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hcont : Continuous (fun t : ℝ ↦ (1 : ℝ) - Real.exp (-t ^ 2)) := by fun_prop
  have hnonneg : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 x)), 0 ≤ (1 : ℝ) - Real.exp (-t ^ 2) :=
    ae_of_all _ fun t ↦ by
      linarith [Real.exp_le_one_iff.mpr (show -t ^ 2 ≤ 0 by nlinarith [sq_nonneg t])]
  have hsub_int : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) - Real.exp (-t ^ 2)) (Set.Ioc 0 x) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsupp : 0 < volume (Function.support (fun t : ℝ ↦ (1 : ℝ) - Real.exp (-t ^ 2)) ∩
      Set.Ioc 0 x) := by
    have hopen : IsOpen (Function.support (fun t : ℝ ↦ (1 : ℝ) - Real.exp (-t ^ 2)) ∩
        Set.Ioo 0 x) := hcont.isOpen_support.inter isOpen_Ioo
    refine lt_of_lt_of_le (hopen.measure_pos volume ⟨x / 2, ?_, ⟨by linarith, by linarith⟩⟩)
      (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
    simp only [Function.mem_support, ne_eq]
    have hlt1 : Real.exp (-(x / 2) ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_ne_zero (by linarith)))
    linarith
  have hint_pos : 0 < ∫ t in (0 : ℝ)..x, ((1 : ℝ) - Real.exp (-t ^ 2)) := by
    rw [intervalIntegral.integral_of_le hx.le]
    exact (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hsub_int).mpr hsupp
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 x),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint_pos
  linarith

/-- **Linear upper bound on total variation between equal-variance univariate Gaussians**: for
`m₁ m₂ : ℝ` and `v ≠ 0`,
`probTvDist (gaussianReal m₁ v) (gaussianReal m₂ v) ≤ |m₁ - m₂| / √(2 * Real.pi * v)`. -/
theorem probTvDist_gaussianReal_le (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probTvDist (gaussianReal m₁ v) (gaussianReal m₂ v) ≤
      |m₁ - m₂| / √(2 * Real.pi * (v : ℝ)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [probTvDist_gaussianReal_same_var m₁ m₂ hv]
  refine (erf_le_two_div_sqrt_pi_mul (by positivity)).trans_eq ?_
  have hsqrt : √Real.pi * √(2 * (v : ℝ)) = √(2 * Real.pi * (v : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    congr 1
    ring
  rw [← hsqrt]
  have hπne : √Real.pi ≠ 0 := by positivity
  have hvne : √(2 * (v : ℝ)) ≠ 0 := by positivity
  field_simp [hπne, hvne]

/-- At unit variance `v = 1`,
`probTvDist (gaussianReal m₁ 1) (gaussianReal m₂ 1) ≤ |m₁ - m₂| / √(2 * Real.pi)`. -/
theorem probTvDist_gaussianReal_one_le (m₁ m₂ : ℝ) :
    probTvDist (gaussianReal m₁ 1) (gaussianReal m₂ 1) ≤ |m₁ - m₂| / √(2 * Real.pi) := by
  simpa only [NNReal.coe_one, mul_one] using probTvDist_gaussianReal_le m₁ m₂ one_ne_zero

/-- At unit variance `v = 1`, total variation is strictly smaller than the mean separation
whenever `m₁ ≠ m₂`: `probTvDist (gaussianReal m₁ 1) (gaussianReal m₂ 1) < |m₁ - m₂|`. -/
theorem probTvDist_gaussianReal_one_lt {m₁ m₂ : ℝ} (hne : m₁ ≠ m₂) :
    probTvDist (gaussianReal m₁ 1) (gaussianReal m₂ 1) < |m₁ - m₂| := by
  have hpos : 0 < |m₁ - m₂| := abs_sub_pos.mpr hne
  have h1lt : (1 : ℝ) < √(2 * Real.pi) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  exact (probTvDist_gaussianReal_one_le m₁ m₂).trans_lt (div_lt_self hpos h1lt)

end GaussianTV

/-! ### 4. Domain-authentic non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete two-dimensional product Gaussian witness on `Fin 2 → ℝ` with distinct means `μ ≠ θ`:
the Pearson `χ²`-divergence is strictly positive and finite, equals `exp (∑ i, (μ i - θ i)^2) - 1`,
and the likelihood-ratio product under `G θ` distinguishes orthogonal (`exp 0 = 1`) from aligned
(`exp ‖μ - θ‖^2 > 1`) perturbations. -/
theorem exists_pi_gaussianReal_chiSqDiv_and_lr_witness :
    ∃ θ μ ν_orth : Fin 2 → ℝ,
      μ ≠ θ ∧
      (∑ i : Fin 2, (μ i - θ i) * (ν_orth i - θ i) = 0) ∧
      0 < chiSqDiv (Measure.pi fun i : Fin 2 ↦ gaussianReal (μ i) 1)
        (Measure.pi fun i : Fin 2 ↦ gaussianReal (θ i) 1) ∧
      chiSqDiv (Measure.pi fun i : Fin 2 ↦ gaussianReal (μ i) 1)
        (Measure.pi fun i : Fin 2 ↦ gaussianReal (θ i) 1) < ∞ ∧
      ∫ x, ((Measure.pi fun i : Fin 2 ↦ gaussianReal (μ i) 1).rnDeriv
            (Measure.pi fun i : Fin 2 ↦ gaussianReal (θ i) 1) x).toReal *
          ((Measure.pi fun i : Fin 2 ↦ gaussianReal (ν_orth i) 1).rnDeriv
            (Measure.pi fun i : Fin 2 ↦ gaussianReal (θ i) 1) x).toReal
          ∂(Measure.pi fun i : Fin 2 ↦ gaussianReal (θ i) 1) = 1 ∧
      1 < ∫ x, ((Measure.pi fun i : Fin 2 ↦ gaussianReal (μ i) 1).rnDeriv
            (Measure.pi fun i : Fin 2 ↦ gaussianReal (θ i) 1) x).toReal ^ 2
          ∂(Measure.pi fun i : Fin 2 ↦ gaussianReal (θ i) 1) := by
  let θ : Fin 2 → ℝ := fun _ ↦ 0
  let μ : Fin 2 → ℝ := ![1, 0]
  let ν_orth : Fin 2 → ℝ := ![0, 1]
  refine ⟨θ, μ, ν_orth, ?_, ?_, ?_,
    (chiSqDiv_pi_gaussianReal_one_ne_top μ θ).lt_top, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num [θ, μ] at h0
  · simp [Fin.sum_univ_two, θ, μ, ν_orth]
  · rw [chiSqDiv_pi_gaussianReal_one, ENNReal.ofReal_pos]
    have hsum : (∑ i : Fin 2, (μ i - θ i) ^ 2) = 1 := by
      simp [Fin.sum_univ_two, θ, μ]
    rw [hsum]
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  · rw [integral_toReal_rnDeriv_mul_pi_gaussianReal]
    simp [Fin.sum_univ_two, θ, μ, ν_orth]
  · have hsq : ∫ x, ((Measure.pi fun i : Fin 2 ↦ gaussianReal (μ i) 1).rnDeriv
          (Measure.pi fun i : Fin 2 ↦ gaussianReal (θ i) 1) x).toReal ^ 2
          ∂(Measure.pi fun i : Fin 2 ↦ gaussianReal (θ i) 1) =
        Real.exp (∑ i : Fin 2, (μ i - θ i) ^ 2) := by
      simpa only [← sq] using integral_toReal_rnDeriv_mul_pi_gaussianReal θ μ μ
    rw [hsq]
    have hsum : (∑ i : Fin 2, (μ i - θ i) ^ 2) = 1 := by
      simp [Fin.sum_univ_two, θ, μ]
    rw [hsum]
    exact Real.one_lt_exp_iff.mpr zero_lt_one

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness contrasting orthogonal (`⟪μ, ν⟫ = 0`,
giving likelihood-ratio inner product `1`) and aligned (`ν = μ`, giving `exp 1 > 1` and
`0 < chiSqDiv < ∞`) perturbations around `multivariateGaussian 0 1`. -/
theorem exists_multivariateGaussian_one_lr_orth_aligned_witness :
    ∃ μ ν : EuclideanSpace ℝ (Fin 2),
      ⟪μ, ν⟫ = 0 ∧ 0 < ‖μ‖ ∧
      0 < chiSqDiv (multivariateGaussian μ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      chiSqDiv (multivariateGaussian μ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) < ∞ ∧
      ∫ x, ((multivariateGaussian μ (1 : Matrix (Fin 2) (Fin 2) ℝ)).rnDeriv
            (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) x).toReal *
          ((multivariateGaussian ν (1 : Matrix (Fin 2) (Fin 2) ℝ)).rnDeriv
            (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) x).toReal
          ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      1 < ∫ x, ((multivariateGaussian μ (1 : Matrix (Fin 2) (Fin 2) ℝ)).rnDeriv
            (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) x).toReal ^ 2
          ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let ν : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hμnorm : ‖μ‖ = 1 := by simp [μ, PiLp.norm_single]
  have hinner0 : ⟪μ, ν⟫ = 0 := by simp [μ, ν, PiLp.inner_apply]
  refine ⟨μ, ν, hinner0, by rw [hμnorm]; exact zero_lt_one, ?_,
    (chiSqDiv_multivariateGaussian_one_ne_top μ 0).lt_top, ?_, ?_⟩
  · rw [chiSqDiv_multivariateGaussian_one, sub_zero, hμnorm, one_pow, ENNReal.ofReal_pos]
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  · rw [integral_toReal_rnDeriv_mul_multivariateGaussian_one, sub_zero, sub_zero, hinner0,
      Real.exp_zero]
  · have hsq : ∫ x, ((multivariateGaussian μ (1 : Matrix (Fin 2) (Fin 2) ℝ)).rnDeriv
          (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) x).toReal ^ 2
          ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Real.exp ⟪μ - 0, μ - 0⟫ := by
      simpa only [← sq] using integral_toReal_rnDeriv_mul_multivariateGaussian_one 0 μ μ
    rw [hsq, sub_zero, real_inner_self_eq_norm_sq, hμnorm, one_pow]
    exact Real.one_lt_exp_iff.mpr zero_lt_one

/-- Concrete univariate witness establishing
`0 < probTvDist (gaussianReal 0 1) (gaussianReal (1 / 2) 1) < 1 / 2`. -/
theorem probTvDist_gaussianReal_zero_half_bounds :
    0 < probTvDist (gaussianReal 0 1) (gaussianReal (1 / 2) 1) ∧
      probTvDist (gaussianReal 0 1) (gaussianReal (1 / 2) 1) < 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [probTvDist_gaussianReal_same_var 0 (1 / 2) one_ne_zero]
    refine TauCeti.Real.erf_pos (div_pos (abs_sub_pos.mpr (by norm_num)) (by positivity))
  · have hlt := probTvDist_gaussianReal_one_lt (m₁ := (0 : ℝ)) (m₂ := 1 / 2) (by norm_num)
    simpa only [zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hlt

end Witnesses

end InformationTheory
