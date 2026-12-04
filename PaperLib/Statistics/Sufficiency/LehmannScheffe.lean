/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Sufficiency.GaussianCompleteness

import Mathlib.MeasureTheory.Function.FactorsThrough
import PaperLib.Probability.Decision.Admissibility.RaoBlackwell
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Unbiased Estimation, Neyman–Fisher Density Factorization, and the Lehmann–Scheffé Theorem

Estimator-level theory of unbiasedness, $U$-estimability, and uniformly minimum variance unbiased
estimators (UMVUEs), Neyman–Fisher conditional-expectation sufficiency from factorized densities,
penalized / maximum a posteriori log-likelihood reduction through sufficient statistics, the
Rao–Blackwell and Lehmann–Scheffé UMVUE existence and uniqueness theorems, and Gaussian location
and scale non-vacuity and sharpness witnesses. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.IsUnbiasedEstimator`: unbiasedness of an estimator `δ : Ω → ℝ` for a
  parametric functional `f : Θ → ℝ` under a family of measures `P : Θ → Measure Ω`.
* `ProbabilityTheory.IsUEstimable`: second-moment $U$-estimability of `f : Θ → ℝ` under `P`.
* `ProbabilityTheory.IsUMVUE`: uniformly minimum variance unbiased estimator of `f` under `P`.
* `ProbabilityTheory.HasFactorizedDensity`: Neyman–Fisher density factorization
  `P θ = μ.withDensity (fun ω ↦ g θ (T ω) * k ω)` through a statistic `T : Ω → S`.
* `ProbabilityTheory.IsStatisticSufficientFor`: conditional-expectation sufficiency of `T` for
  square-integrable observables under `P`.

## Main results

* `ProbabilityTheory.isUMVUE_iff_mse_le`, `ProbabilityTheory.IsUMVUE.ae_eq_of_isUMVUE`:
  mean-squared-error characterization of UMVUEs and almost-everywhere uniqueness via the $L^2$
  parallelogram identity.
* `ProbabilityTheory.condExp_withDensity_comp_ae_eq`,
  `ProbabilityTheory.condExp_eq_comp_of_hasFactorizedDensity`,
  `ProbabilityTheory.isStatisticSufficientFor_of_hasFactorizedDensity`,
  `ProbabilityTheory.isStatisticSufficientFor_of_hasFactorizedDensity_ofReal`: conditional
  expectation invariance under $\sigma(T)$-measurable reweighting and the Neyman–Fisher
  factorization sufficiency theorem on arbitrary base measures.
* `ProbabilityTheory.isMaxOn_add_prior_iff_of_logLikelihood_decomp`,
  `ProbabilityTheory.argmaxSet_eq_of_logLikelihood_decomp`,
  `ProbabilityTheory.isMaxOn_log_add_prior_iff_of_density_factorization`,
  `ProbabilityTheory.argmaxSet_log_add_prior_eq_of_density_factorization`: penalized
  log-likelihood and maximum a posteriori (MAP) maximizer reduction through factorized
  densities.
* `ProbabilityTheory.rao_blackwell_of_isStatisticSufficientFor`,
  `ProbabilityTheory.ae_eq_of_complete_unbiased_comp`,
  `ProbabilityTheory.isUMVUE_of_complete_sufficient_unbiased`,
  `ProbabilityTheory.variance_eq_iff_ae_eq_of_complete_sufficient_unbiased`,
  `ProbabilityTheory.exists_isUMVUE_of_complete_sufficient`,
  `ProbabilityTheory.exists_isUMVUE_iff_isUEstimable_of_complete_sufficient`: Rao–Blackwell
  variance reduction and the Lehmann–Scheffé UMVUE characterization and existence theorems.
* `ProbabilityTheory.isCompleteFamily_gaussianReal_loc`,
  `ProbabilityTheory.isUMVUE_id_gaussianReal_loc`,
  `ProbabilityTheory.isUMVUE_sq_sub_var_gaussianReal_loc`,
  `ProbabilityTheory.exists_unbiased_comp_not_ae_eq_gaussianReal_zero`,
  `ProbabilityTheory.not_isUMVUE_id_gaussianReal_zero`: Gaussian location UMVUEs and centered
  Gaussian scale sharpness counterexamples.

## References

* E. L. Lehmann and H. Scheffé, *Completeness, similar regions, and unbiased estimation—Part I*,
  Sankhyā **10** (1950), 305–340; reprinted in *Selected Works of E. L. Lehmann*, Springer, 2011,
  233–268, `doi:10.1007/978-1-4614-1412-4_23`.
* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer Texts in
  Statistics, Springer, New York, 1998, `doi:10.1007/b98854`.
* L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer Texts in
  Statistics, Springer, New York, 2004, `doi:10.1007/978-0-387-21736-9`, ISBN 0-387-40272-1.
* P. R. Halmos and L. J. Savage, *Application of the Radon–Nikodym theorem to the theory of
  sufficient statistics*, Ann. Math. Statist. **20** (1949), no. 2, 225–241,
  `doi:10.1214/aoms/1177730031`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Unbiased estimators, $U$-estimability, and UMVUEs -/

section UnbiasedAndUMVUE

variable {Θ Ω : Type*} [MeasurableSpace Ω]
  {P : Θ → Measure Ω} {f f₁ f₂ : Θ → ℝ} {δ δ' δ₀ δ₁ δ₂ : Ω → ℝ}

/-- An estimator $\delta : \Omega \to \mathbb{R}$ is **unbiased** for a parametric functional
$f : \Theta \to \mathbb{R}$ under a family of measures $P : \Theta \to \mathrm{Measure}\,\Omega$
if $\delta$ is $P(\theta)$-integrable with $\int \delta\,\mathrm{d}P(\theta) = f(\theta)$ for
every $\theta \in \Theta$. -/
@[expose] def IsUnbiasedEstimator (P : Θ → Measure Ω) (f : Θ → ℝ) (δ : Ω → ℝ) : Prop :=
  ∀ θ, Integrable δ (P θ) ∧ ∫ ω, δ ω ∂(P θ) = f θ

/-- Definitional equality for `ProbabilityTheory.IsUnbiasedEstimator`. -/
theorem isUnbiasedEstimator_def (P : Θ → Measure Ω) (f : Θ → ℝ) (δ : Ω → ℝ) :
    IsUnbiasedEstimator P f δ = (∀ θ, Integrable δ (P θ) ∧ ∫ ω, δ ω ∂(P θ) = f θ) := rfl

/-- Characterization of `ProbabilityTheory.IsUnbiasedEstimator` as pointwise integrability and
expectation equality across all parameter values. -/
@[simp, grind =]
theorem isUnbiasedEstimator_iff :
    IsUnbiasedEstimator P f δ ↔ ∀ θ, Integrable δ (P θ) ∧ ∫ ω, δ ω ∂(P θ) = f θ := Iff.rfl

/-- An unbiased estimator $\delta$ is $P(\theta)$-integrable at every $\theta \in \Theta$. -/
theorem IsUnbiasedEstimator.integrable (h : IsUnbiasedEstimator P f δ) (θ : Θ) :
    Integrable δ (P θ) := (h θ).1

/-- Expectation identity for an unbiased estimator $\delta$ of $f$ at $\theta \in \Theta$. -/
theorem IsUnbiasedEstimator.integral_eq (h : IsUnbiasedEstimator P f δ) (θ : Θ) :
    ∫ ω, δ ω ∂(P θ) = f θ := (h θ).2

/-- Unbiasedness is invariant under $P(\theta)$-almost-everywhere modification across $\Theta$. -/
theorem IsUnbiasedEstimator.congr_ae (h : IsUnbiasedEstimator P f δ) (hae : ∀ θ, δ =ᵐ[P θ] δ') :
    IsUnbiasedEstimator P f δ' := fun θ ↦
  ⟨(h.integrable θ).congr (hae θ), (integral_congr_ae (hae θ)).symm.trans (h.integral_eq θ)⟩

/-- Under a family of probability measures, the constant estimator $\omega \mapsto c$ is unbiased
for the constant functional $\theta \mapsto c$. -/
theorem isUnbiasedEstimator_const (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)] (c : ℝ) :
    IsUnbiasedEstimator P (fun _ ↦ c) (fun _ ↦ c) := fun _ ↦ ⟨integrable_const c, by simp⟩

/-- Pointwise sum of unbiased estimators is unbiased for the sum of their estimands. -/
theorem IsUnbiasedEstimator.add (h₁ : IsUnbiasedEstimator P f₁ δ₁)
    (h₂ : IsUnbiasedEstimator P f₂ δ₂) :
    IsUnbiasedEstimator P (fun θ ↦ f₁ θ + f₂ θ) (fun ω ↦ δ₁ ω + δ₂ ω) := fun θ ↦
  ⟨(h₁.integrable θ).add (h₂.integrable θ), by
    rw [integral_add (h₁.integrable θ) (h₂.integrable θ), h₁.integral_eq θ, h₂.integral_eq θ]⟩

/-- Pointwise negation of an unbiased estimator is unbiased for the negated estimand. -/
theorem IsUnbiasedEstimator.neg (h : IsUnbiasedEstimator P f δ) :
    IsUnbiasedEstimator P (fun θ ↦ -f θ) (fun ω ↦ -δ ω) := fun θ ↦
  ⟨(h.integrable θ).neg, by rw [integral_neg, h.integral_eq θ]⟩

/-- Pointwise difference of unbiased estimators is unbiased for the difference of their
estimands. -/
theorem IsUnbiasedEstimator.sub (h₁ : IsUnbiasedEstimator P f₁ δ₁)
    (h₂ : IsUnbiasedEstimator P f₂ δ₂) :
    IsUnbiasedEstimator P (fun θ ↦ f₁ θ - f₂ θ) (fun ω ↦ δ₁ ω - δ₂ ω) := fun θ ↦
  ⟨(h₁.integrable θ).sub (h₂.integrable θ), by
    rw [integral_sub (h₁.integrable θ) (h₂.integrable θ), h₁.integral_eq θ, h₂.integral_eq θ]⟩

/-- Scalar multiple of an unbiased estimator is unbiased for the scalar multiple of its
estimand. -/
theorem IsUnbiasedEstimator.const_mul (h : IsUnbiasedEstimator P f δ) (c : ℝ) :
    IsUnbiasedEstimator P (fun θ ↦ c * f θ) (fun ω ↦ c * δ ω) := fun θ ↦
  ⟨(h.integrable θ).const_mul c, by rw [integral_const_mul, h.integral_eq θ]⟩

/-- For an almost-everywhere measurable unbiased estimator $\delta$ of $f$, the variance under
$P(\theta)$ equals the mean squared error $\int (\delta(\omega) - f(\theta))^2\,
\mathrm{d}P(\theta)$. -/
theorem IsUnbiasedEstimator.variance_eq_mse (h : IsUnbiasedEstimator P f δ) {θ : Θ}
    (hδ : AEMeasurable δ (P θ)) : Var[δ; P θ] = ∫ ω, (δ ω - f θ) ^ 2 ∂(P θ) := by
  rw [variance_eq_integral hδ, h.integral_eq θ]

/-- A parametric functional $f : \Theta \to \mathbb{R}$ is **$U$-estimable** (in second moments)
under $P : \Theta \to \mathrm{Measure}\,\Omega$ if there exists a measurable estimator
$\delta : \Omega \to \mathbb{R}$ belonging to $\mathcal{L}^2(P(\theta))$ for every $\theta$ that
is unbiased for $f$. -/
@[expose] def IsUEstimable (P : Θ → Measure Ω) (f : Θ → ℝ) : Prop :=
  ∃ δ : Ω → ℝ, Measurable δ ∧ (∀ θ, MemLp δ 2 (P θ)) ∧ IsUnbiasedEstimator P f δ

/-- Definitional equality for `ProbabilityTheory.IsUEstimable`. -/
theorem isUEstimable_def (P : Θ → Measure Ω) (f : Θ → ℝ) :
    IsUEstimable P f =
      (∃ δ : Ω → ℝ, Measurable δ ∧ (∀ θ, MemLp δ 2 (P θ)) ∧ IsUnbiasedEstimator P f δ) := rfl

/-- Characterization of `ProbabilityTheory.IsUEstimable` as existence of a measurable
$\mathcal{L}^2$ unbiased estimator. -/
@[simp, grind =]
theorem isUEstimable_iff :
    IsUEstimable P f ↔
      ∃ δ : Ω → ℝ, Measurable δ ∧ (∀ θ, MemLp δ 2 (P θ)) ∧ IsUnbiasedEstimator P f δ := Iff.rfl

/-- Under a family of probability measures, every constant functional $\theta \mapsto c$ is
$U$-estimable. -/
theorem isUEstimable_const (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)] (c : ℝ) :
    IsUEstimable P (fun _ ↦ c) :=
  ⟨fun _ ↦ c, measurable_const, fun _ ↦ memLp_const c, isUnbiasedEstimator_const P c⟩

/-- Closure of $U$-estimable functionals under addition. -/
theorem IsUEstimable.add (h₁ : IsUEstimable P f₁) (h₂ : IsUEstimable P f₂) :
    IsUEstimable P (fun θ ↦ f₁ θ + f₂ θ) := by
  obtain ⟨δ₁, hm₁, hlp₁, hunb₁⟩ := h₁; obtain ⟨δ₂, hm₂, hlp₂, hunb₂⟩ := h₂
  exact ⟨fun ω ↦ δ₁ ω + δ₂ ω, hm₁.add hm₂, fun θ ↦ (hlp₁ θ).add (hlp₂ θ), hunb₁.add hunb₂⟩

/-- Closure of $U$-estimable functionals under negation. -/
theorem IsUEstimable.neg (h : IsUEstimable P f) : IsUEstimable P (fun θ ↦ -f θ) := by
  obtain ⟨δ, hm, hlp, hunb⟩ := h
  exact ⟨fun ω ↦ -δ ω, hm.neg, fun θ ↦ (hlp θ).neg, hunb.neg⟩

/-- Closure of $U$-estimable functionals under subtraction. -/
theorem IsUEstimable.sub (h₁ : IsUEstimable P f₁) (h₂ : IsUEstimable P f₂) :
    IsUEstimable P (fun θ ↦ f₁ θ - f₂ θ) := by
  obtain ⟨δ₁, hm₁, hlp₁, hunb₁⟩ := h₁; obtain ⟨δ₂, hm₂, hlp₂, hunb₂⟩ := h₂
  exact ⟨fun ω ↦ δ₁ ω - δ₂ ω, hm₁.sub hm₂, fun θ ↦ (hlp₁ θ).sub (hlp₂ θ), hunb₁.sub hunb₂⟩

/-- Closure of $U$-estimable functionals under scalar multiplication. -/
theorem IsUEstimable.const_mul (h : IsUEstimable P f) (c : ℝ) :
    IsUEstimable P (fun θ ↦ c * f θ) := by
  obtain ⟨δ, hm, hlp, hunb⟩ := h
  exact ⟨fun ω ↦ c * δ ω, hm.const_mul c, fun θ ↦ (hlp θ).const_mul c, hunb.const_mul c⟩

/-- An estimator $\delta_0 : \Omega \to \mathbb{R}$ is a **uniformly minimum variance unbiased
estimator (UMVUE)** of $f : \Theta \to \mathbb{R}$ under $P : \Theta \to \mathrm{Measure}\,\Omega$
if $\delta_0$ is measurable, belongs to $\mathcal{L}^2(P(\theta))$ for every $\theta$, is unbiased
for $f$, and satisfies $\mathrm{Var}_{P(\theta)}(\delta_0) \le \mathrm{Var}_{P(\theta)}(\delta)$
for every competing measurable $\mathcal{L}^2$ unbiased estimator $\delta$ of $f$ and every
$\theta \in \Theta$. -/
@[expose] def IsUMVUE (P : Θ → Measure Ω) (f : Θ → ℝ) (δ₀ : Ω → ℝ) : Prop :=
  Measurable δ₀ ∧ (∀ θ, MemLp δ₀ 2 (P θ)) ∧ IsUnbiasedEstimator P f δ₀ ∧
    ∀ δ : Ω → ℝ, Measurable δ → (∀ θ, MemLp δ 2 (P θ)) →
      IsUnbiasedEstimator P f δ → ∀ θ, Var[δ₀; P θ] ≤ Var[δ; P θ]

/-- Definitional equality for `ProbabilityTheory.IsUMVUE`. -/
theorem isUMVUE_def (P : Θ → Measure Ω) (f : Θ → ℝ) (δ₀ : Ω → ℝ) :
    IsUMVUE P f δ₀ =
      (Measurable δ₀ ∧ (∀ θ, MemLp δ₀ 2 (P θ)) ∧ IsUnbiasedEstimator P f δ₀ ∧
        ∀ δ : Ω → ℝ, Measurable δ → (∀ θ, MemLp δ 2 (P θ)) →
          IsUnbiasedEstimator P f δ → ∀ θ, Var[δ₀; P θ] ≤ Var[δ; P θ]) := rfl

/-- Characterization of `ProbabilityTheory.IsUMVUE` by measurability, second-moment membership,
unbiasedness, and uniform variance optimality. -/
@[simp, grind =]
theorem isUMVUE_iff :
    IsUMVUE P f δ₀ ↔
      Measurable δ₀ ∧ (∀ θ, MemLp δ₀ 2 (P θ)) ∧ IsUnbiasedEstimator P f δ₀ ∧
        ∀ δ : Ω → ℝ, Measurable δ → (∀ θ, MemLp δ 2 (P θ)) →
          IsUnbiasedEstimator P f δ → ∀ θ, Var[δ₀; P θ] ≤ Var[δ; P θ] := Iff.rfl

/-- Measurability projection from `ProbabilityTheory.IsUMVUE`. -/
theorem IsUMVUE.measurable (h : IsUMVUE P f δ₀) : Measurable δ₀ := h.1

/-- Second-moment membership projection from `ProbabilityTheory.IsUMVUE`. -/
theorem IsUMVUE.memLp (h : IsUMVUE P f δ₀) (θ : Θ) : MemLp δ₀ 2 (P θ) := h.2.1 θ

/-- Unbiasedness projection from `ProbabilityTheory.IsUMVUE`. -/
theorem IsUMVUE.isUnbiasedEstimator (h : IsUMVUE P f δ₀) : IsUnbiasedEstimator P f δ₀ := h.2.2.1

/-- Variance-optimality projection from `ProbabilityTheory.IsUMVUE`. -/
theorem IsUMVUE.variance_le (h : IsUMVUE P f δ₀) (hm : Measurable δ) (hlp : ∀ θ, MemLp δ 2 (P θ))
    (hunb : IsUnbiasedEstimator P f δ) (θ : Θ) : Var[δ₀; P θ] ≤ Var[δ; P θ] :=
  h.2.2.2 δ hm hlp hunb θ

/-- Existence of a UMVUE implies $U$-estimability of the target functional. -/
theorem IsUMVUE.isUEstimable (h : IsUMVUE P f δ₀) : IsUEstimable P f :=
  ⟨δ₀, h.measurable, h.memLp, h.isUnbiasedEstimator⟩

/-- Mean-squared-error characterization of `ProbabilityTheory.IsUMVUE`: variance dominance across
unbiased estimators is equivalent to expected squared-error dominance around $f(\theta)$. -/
theorem isUMVUE_iff_mse_le :
    IsUMVUE P f δ₀ ↔
      Measurable δ₀ ∧ (∀ θ, MemLp δ₀ 2 (P θ)) ∧ IsUnbiasedEstimator P f δ₀ ∧
        ∀ δ : Ω → ℝ, Measurable δ → (∀ θ, MemLp δ 2 (P θ)) →
          IsUnbiasedEstimator P f δ →
            ∀ θ, ∫ ω, (δ₀ ω - f θ) ^ 2 ∂(P θ) ≤ ∫ ω, (δ ω - f θ) ^ 2 ∂(P θ) := by
  rw [isUMVUE_iff]
  refine and_congr_right fun hm₀ ↦ and_congr_right fun _ ↦ and_congr_right fun hunb₀ ↦ ?_
  refine forall₄_congr fun δ hm _ hunb ↦ forall_congr' fun θ ↦ ?_
  rw [hunb₀.variance_eq_mse hm₀.aemeasurable, hunb.variance_eq_mse hm.aemeasurable]

/-- Under a family of probability measures, the constant estimator $\omega \mapsto c$ is a UMVUE
of $\theta \mapsto c$. -/
theorem isUMVUE_const (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)] (c : ℝ) :
    IsUMVUE P (fun _ ↦ c) (fun _ ↦ c) := by
  refine ⟨measurable_const, fun _ ↦ memLp_const c, isUnbiasedEstimator_const P c,
    fun δ _ _ _ θ ↦ ?_⟩
  rw [variance_eq_integral aemeasurable_const]
  simp only [integral_const, probReal_univ, one_smul, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  exact variance_nonneg δ (P θ)

/-- **Almost-everywhere uniqueness of UMVUEs**: under any family of finite measures (in particular,
probability measures), any two UMVUEs $\delta_0$ and $\delta_1$ of the same functional
$f : \Theta \to \mathbb{R}$ agree $P(\theta)$-almost everywhere for every $\theta \in \Theta$. -/
theorem IsUMVUE.ae_eq_of_isUMVUE {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {f : Θ → ℝ} {δ₀ δ₁ : Ω → ℝ} (h₀ : IsUMVUE P f δ₀) (h₁ : IsUMVUE P f δ₁) (θ : Θ) :
    δ₀ =ᵐ[P θ] δ₁ := by
  -- Step 1: Form the midpoint estimator `(δ₀ + δ₁) / 2` and compare its variance.
  let δm : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * δ₀ ω + (1 / 2 : ℝ) * δ₁ ω
  have hδm_meas : Measurable δm :=
    (h₀.measurable.const_mul (1 / 2)).add (h₁.measurable.const_mul (1 / 2))
  have hδm_lp : ∀ θ', MemLp δm 2 (P θ') := fun θ' ↦
    ((h₀.memLp θ').const_mul (1 / 2)).add ((h₁.memLp θ').const_mul (1 / 2))
  have hδm_unb : IsUnbiasedEstimator P f δm := by
    have hsum := (h₀.isUnbiasedEstimator.const_mul (1 / 2)).add
      (h₁.isUnbiasedEstimator.const_mul (1 / 2))
    simpa only [show (fun θ' ↦ (1 / 2 : ℝ) * f θ' + (1 / 2 : ℝ) * f θ') = f by ext; ring]
      using hsum
  have hv_le_m : Var[δ₀; P θ] ≤ Var[δm; P θ] := h₀.variance_le hδm_meas hδm_lp hδm_unb θ
  have hv_eq : Var[δ₁; P θ] = Var[δ₀; P θ] :=
    le_antisymm (h₁.variance_le h₀.measurable h₀.memLp h₀.isUnbiasedEstimator θ)
      (h₀.variance_le h₁.measurable h₁.memLp h₁.isUnbiasedEstimator θ)
  -- Step 2: Apply the integrated `L²` parallelogram identity to force `∫ (δ₀ - δ₁)^2 = 0`.
  have hu₀_int : Integrable (fun ω ↦ (δ₀ ω - f θ) ^ 2) (P θ) :=
    ((h₀.memLp θ).sub (memLp_const (f θ))).integrable_sq
  have hu₁_int : Integrable (fun ω ↦ (δ₁ ω - f θ) ^ 2) (P θ) :=
    ((h₁.memLp θ).sub (memLp_const (f θ))).integrable_sq
  have hum_int : Integrable (fun ω ↦ (δm ω - f θ) ^ 2) (P θ) :=
    ((hδm_lp θ).sub (memLp_const (f θ))).integrable_sq
  have hdiff_int : Integrable (fun ω ↦ (δ₀ ω - δ₁ ω) ^ 2) (P θ) :=
    ((h₀.memLp θ).sub (h₁.memLp θ)).integrable_sq
  have hpara : Var[δm; P θ] + (1 / 4 : ℝ) * ∫ ω, (δ₀ ω - δ₁ ω) ^ 2 ∂(P θ) =
      (1 / 2 : ℝ) * Var[δ₀; P θ] + (1 / 2 : ℝ) * Var[δ₁; P θ] := by
    rw [hδm_unb.variance_eq_mse hδm_meas.aemeasurable,
      h₀.isUnbiasedEstimator.variance_eq_mse h₀.measurable.aemeasurable,
      h₁.isUnbiasedEstimator.variance_eq_mse h₁.measurable.aemeasurable,
      ← integral_const_mul, ← integral_add hum_int (hdiff_int.const_mul (1 / 4)),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hu₀_int.const_mul (1 / 2)) (hu₁_int.const_mul (1 / 2))]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [δm]; ring
  have hnonneg : 0 ≤ ∫ ω, (δ₀ ω - δ₁ ω) ^ 2 ∂(P θ) := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_zero : ∫ ω, (δ₀ ω - δ₁ ω) ^ 2 ∂(P θ) = 0 := by linarith
  have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ ↦ sq_nonneg _) hdiff_int).mp hint_zero
  filter_upwards [hae_sq] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

end UnbiasedAndUMVUE

/-! ### Sufficiency and Neyman–Fisher density factorization -/

section FactorizedDensityDefs

variable {Θ Ω S : Type*} [MeasurableSpace Ω]

/-- A family of measures $P : \Theta \to \mathrm{Measure}\,\Omega$ **has factorized density**
$(g, k)$ through $T : \Omega \to S$ with respect to a base measure $\mu$ if
$\mathrm{d}P(\theta)(\omega) = g(\theta, T(\omega))\,k(\omega)\,\mathrm{d}\mu(\omega)$ for every
$\theta \in \Theta$. -/
@[expose] def HasFactorizedDensity (μ : Measure Ω) (P : Θ → Measure Ω) (T : Ω → S)
    (g : Θ → S → ℝ≥0∞) (k : Ω → ℝ≥0∞) : Prop :=
  ∀ θ, P θ = μ.withDensity (fun ω ↦ g θ (T ω) * k ω)

/-- Definitional equality for `ProbabilityTheory.HasFactorizedDensity`. -/
theorem hasFactorizedDensity_def (μ : Measure Ω) (P : Θ → Measure Ω) (T : Ω → S)
    (g : Θ → S → ℝ≥0∞) (k : Ω → ℝ≥0∞) :
    HasFactorizedDensity μ P T g k =
      (∀ θ, P θ = μ.withDensity (fun ω ↦ g θ (T ω) * k ω)) := rfl

/-- Characterization of `ProbabilityTheory.HasFactorizedDensity` as the density factorization
identity across all parameter values. -/
@[simp, grind =]
theorem hasFactorizedDensity_iff {μ : Measure Ω} {P : Θ → Measure Ω} {T : Ω → S}
    {g : Θ → S → ℝ≥0∞} {k : Ω → ℝ≥0∞} :
    HasFactorizedDensity μ P T g k ↔
      ∀ θ, P θ = μ.withDensity (fun ω ↦ g θ (T ω) * k ω) := Iff.rfl

/-- Elimination rule extracting the density identity at $\theta \in \Theta$ from
`ProbabilityTheory.HasFactorizedDensity`. -/
theorem HasFactorizedDensity.measure_eq {μ : Measure Ω} {P : Θ → Measure Ω} {T : Ω → S}
    {g : Θ → S → ℝ≥0∞} {k : Ω → ℝ≥0∞} (h : HasFactorizedDensity μ P T g k) (θ : Θ) :
    P θ = μ.withDensity (fun ω ↦ g θ (T ω) * k ω) := h θ

/-- Any family of density measures $P(\theta) = \mu.\mathrm{withDensity}(g(\theta))$ has factorized
density through $\mathrm{id} : \Omega \to \Omega$ with unit carrier factor $k = 1$. -/
theorem hasFactorizedDensity_id {μ : Measure Ω} {P : Θ → Measure Ω} {g : Θ → Ω → ℝ≥0∞}
    (h : ∀ θ, P θ = μ.withDensity (g θ)) :
    HasFactorizedDensity μ P id g 1 := fun θ ↦ by simpa using h θ

end FactorizedDensityDefs

section Factorization

variable {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]

/-- A statistic $T : \Omega \to S$ is **sufficient** for a family of measures
$P : \Theta \to \mathrm{Measure}\,\Omega$ (on second-moment observables) if for every measurable
$\delta : \Omega \to \mathbb{R}$ belonging to $\mathcal{L}^2(P(\theta))$ for all $\theta$, there
exists a parameter-free measurable function $g : S \to \mathbb{R}$ such that
$\mathbb{E}_{P(\theta)}[\delta \mid \sigma(T)] = g \circ T$ $P(\theta)$-almost everywhere for
every $\theta \in \Theta$. -/
@[expose] def IsStatisticSufficientFor (P : Θ → Measure Ω) (T : Ω → S) : Prop :=
  ∀ δ : Ω → ℝ, Measurable δ → (∀ θ, MemLp δ 2 (P θ)) →
    ∃ g : S → ℝ, Measurable g ∧ ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T

/-- Definitional equality for `ProbabilityTheory.IsStatisticSufficientFor`. -/
theorem isStatisticSufficientFor_def (P : Θ → Measure Ω) (T : Ω → S) :
    IsStatisticSufficientFor P T =
      (∀ δ : Ω → ℝ, Measurable δ → (∀ θ, MemLp δ 2 (P θ)) →
        ∃ g : S → ℝ, Measurable g ∧
          ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T) := rfl

/-- Characterization of `ProbabilityTheory.IsStatisticSufficientFor` via parameter-free
conditional expectations of square-integrable observables. -/
@[simp, grind =]
theorem isStatisticSufficientFor_iff {P : Θ → Measure Ω} {T : Ω → S} :
    IsStatisticSufficientFor P T ↔
      ∀ δ : Ω → ℝ, Measurable δ → (∀ θ, MemLp δ 2 (P θ)) →
        ∃ g : S → ℝ, Measurable g ∧
          ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T := Iff.rfl

/-- For any family of finite measures, the identity statistic $\mathrm{id} : \Omega \to \Omega$ is
sufficient. -/
theorem isStatisticSufficientFor_id (P : Θ → Measure Ω) [∀ θ, IsFiniteMeasure (P θ)] :
    IsStatisticSufficientFor P (id : Ω → Ω) := by
  intro δ hδ_meas hδ_lp
  refine ⟨δ, hδ_meas, fun θ ↦ ?_⟩
  rw [MeasurableSpace.comap_id]
  exact EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable le_rfl hδ_meas.stronglyMeasurable
      ((hδ_lp θ).integrable one_le_two))

/-- Sufficiency is preserved under post-composing a statistic with a measurable equivalence. -/
theorem IsStatisticSufficientFor.comp_measurableEquiv {S' : Type*} [mS' : MeasurableSpace S']
    {P : Θ → Measure Ω} {T : Ω → S} (h : IsStatisticSufficientFor P T) (e : S ≃ᵐ S') :
    IsStatisticSufficientFor P (e ∘ T) := by
  have hcomap : MeasurableSpace.comap (e ∘ T) mS' = MeasurableSpace.comap T mS := by
    rw [← MeasurableSpace.comap_comp, e.measurableEmbedding.comap_eq]
  intro δ hδ_meas hδ_lp
  obtain ⟨g, hg, hcond⟩ := h δ hδ_meas hδ_lp
  refine ⟨g ∘ e.symm, hg.comp e.symm.measurable, fun θ ↦ ?_⟩
  rw [hcomap]
  exact (hcond θ).trans (EventuallyEq.of_eq (by ext; simp))

/-- **Conditional-expectation invariance under $\sigma(T)$-measurable reweighting**: if
$\nu|_{\sigma(T)}$ is $\sigma$-finite, $r : S \to \mathbb{R}_{\ge 0}^\infty$ is measurable with
$Q := \nu.\mathrm{withDensity}(r \circ T)$ finite, and $\delta : \Omega \to \mathbb{R}$ is
integrable under both $\nu$ and $Q$, then
$\mathbb{E}_Q[\delta \mid \sigma(T)] = \mathbb{E}_\nu[\delta \mid \sigma(T)]$ $Q$-almost
everywhere. -/
theorem condExp_withDensity_comp_ae_eq {ν : Measure Ω} {T : Ω → S} (hT : Measurable T)
    [SigmaFinite (ν.trim hT.comap_le)] {r : S → ℝ≥0∞} (hr : Measurable r)
    [IsFiniteMeasure (ν.withDensity (r ∘ T))] {δ : Ω → ℝ}
    (hδ_ν : Integrable δ ν) (hδ_Q : Integrable δ (ν.withDensity (r ∘ T))) :
    (ν.withDensity (r ∘ T))[δ | MeasurableSpace.comap T mS] =ᵐ[ν.withDensity (r ∘ T)]
      ν[δ | MeasurableSpace.comap T mS] := by
  -- Step 1: Establish `σ(T)`-measurability and `ν`-integrability of the weight `w = r ∘ T`.
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  let w : Ω → ℝ≥0∞ := r ∘ T
  have hw_m : Measurable[MeasurableSpace.comap T mS] w := hr.comp (comap_measurable T)
  have hw : Measurable w := hr.comp hT
  have hmass : ∫⁻ ω, w ω ∂ν ≠ ⊤ :=
    isFiniteMeasure_withDensity_iff.mp (inferInstance : IsFiniteMeasure (ν.withDensity w))
  have htop : ∀ᵐ ω ∂ν, w ω < ⊤ := ae_lt_top hw hmass
  have hw_int : Integrable (fun ω ↦ (w ω).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hw.aemeasurable hmass
  have hw_sm : StronglyMeasurable[MeasurableSpace.comap T mS] (fun ω ↦ (w ω).toReal) :=
    hw_m.ennreal_toReal.stronglyMeasurable
  have hw_ce : ν[fun ω ↦ (w ω).toReal | MeasurableSpace.comap T mS] = fun ω ↦ (w ω).toReal :=
    condExp_of_stronglyMeasurable hm hw_sm hw_int
  -- Step 2: Pull `w.toReal` out of the conditional expectation and cancel via the Bayes ratio.
  have hwδ_int : Integrable (fun ω ↦ (w ω).toReal * δ ω) ν := by
    have hsmul := (integrable_withDensity_iff_integrable_smul₀' hw.aemeasurable htop).mp hδ_Q
    simpa only [smul_eq_mul] using hsmul
  have hpull : ν[fun ω ↦ (w ω).toReal * δ ω | MeasurableSpace.comap T mS] =ᵐ[ν]
      fun ω ↦ (w ω).toReal * ν[δ | MeasurableSpace.comap T mS] ω :=
    condExp_mul_of_stronglyMeasurable_left hw_sm hwδ_int hδ_ν
  have hpull_Q :
      ν[fun ω ↦ (w ω).toReal * δ ω | MeasurableSpace.comap T mS] =ᵐ[ν.withDensity w]
        fun ω ↦ (w ω).toReal * ν[δ | MeasurableSpace.comap T mS] ω :=
    (withDensity_absolutelyContinuous ν w).ae_le hpull
  have hpos_Q : ∀ᵐ ω ∂ν.withDensity w,
      0 < ν[fun y ↦ (w y).toReal | MeasurableSpace.comap T mS] ω :=
    condExp_toReal_pos_withDensity hm hw.aemeasurable
  have hbayes := condExp_withDensity_eq_div hm hw.aemeasurable hδ_Q
  filter_upwards [hbayes, hpull_Q, hpos_Q] with ω hω_div hω_pull hω_pos
  rw [hw_ce] at hω_div hω_pos
  rw [hω_div, hω_pull, mul_div_cancel_left₀ _ hω_pos.ne']

/-- **Carrier-measure Neyman–Fisher conditional invariance**: under
`HasFactorizedDensity μ P T g k` with each $P(\theta)$ finite and
$(\mu.\mathrm{withDensity}\,k)|_{\sigma(T)}$ $\sigma$-finite (in particular when the carrier
measure $\mu.\mathrm{withDensity}\,k$ is finite), every $\nu$-integrable $\delta$ that is
$P(\theta)$-integrable for all $\theta$ admits a parameter-free measurable conditional expectation
$g_\delta \circ T$ without any positivity hypothesis on $g$. -/
theorem condExp_eq_comp_of_hasFactorizedDensity {μ : Measure Ω} {P : Θ → Measure Ω}
    [∀ θ, IsFiniteMeasure (P θ)] {T : Ω → S} (hT : Measurable T)
    {g : Θ → S → ℝ≥0∞} {k : Ω → ℝ≥0∞} (hg : ∀ θ, Measurable (g θ)) (hk : Measurable k)
    [SigmaFinite ((μ.withDensity k).trim hT.comap_le)] (hfac : HasFactorizedDensity μ P T g k)
    {δ : Ω → ℝ} (hδ_ν : Integrable δ (μ.withDensity k)) (hδ_P : ∀ θ, Integrable δ (P θ)) :
    ∃ g_δ : S → ℝ, Measurable g_δ ∧
      ∀ θ, (P θ)[δ | MeasurableSpace.comap T mS] =ᵐ[P θ] g_δ ∘ T := by
  let ν := μ.withDensity k
  obtain ⟨g_δ, hg_δ_sm, hg_δ_eq⟩ :=
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap T mS)
      (μ := ν) (f := δ)).exists_eq_measurable_comp
  refine ⟨g_δ, hg_δ_sm.measurable, fun θ ↦ ?_⟩
  have hPθ : P θ = ν.withDensity (g θ ∘ T) := by
    rw [hfac.measure_eq θ, ← withDensity_mul μ hk ((hg θ).comp hT)]
    congr 1 with ω; exact mul_comm (g θ (T ω)) (k ω)
  have hfin : IsFiniteMeasure (ν.withDensity (g θ ∘ T)) := hPθ ▸ inferInstance
  have hint_Q : Integrable δ (ν.withDensity (g θ ∘ T)) := hPθ ▸ hδ_P θ
  have hae := condExp_withDensity_comp_ae_eq hT (hg θ) hδ_ν hint_Q
  rw [← hPθ] at hae
  exact hae.trans (EventuallyEq.of_eq hg_δ_eq)

/-- **Neyman–Fisher Factorization Theorem**: if $P : \Theta \to \mathrm{Measure}\,\Omega$ is a
family of finite measures satisfying `HasFactorizedDensity μ P T g k` for measurable $T$,
$g(\theta)$, and $k$, and there exists a reference parameter $\theta_0 \in \Theta$ whose factor
$g(\theta_0, s)$ is nonzero and finite for all $s \in S$ (requiring no finiteness or
$\sigma$-finiteness of $\mu$), then $T$ is sufficient for $P$. -/
theorem isStatisticSufficientFor_of_hasFactorizedDensity {μ : Measure Ω} {P : Θ → Measure Ω}
    [∀ θ, IsFiniteMeasure (P θ)] {T : Ω → S} (hT : Measurable T)
    {g : Θ → S → ℝ≥0∞} {k : Ω → ℝ≥0∞} (hg : ∀ θ, Measurable (g θ)) (hk : Measurable k)
    (hfac : HasFactorizedDensity μ P T g k) (hpos : ∃ θ₀, ∀ s, g θ₀ s ≠ 0 ∧ g θ₀ s ≠ ⊤) :
    IsStatisticSufficientFor P T := by
  obtain ⟨θ₀, hθ₀⟩ := hpos
  intro δ _ hδ_lp
  obtain ⟨g_δ, hg_δ_sm, hg_δ_eq⟩ :=
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap T mS)
      (μ := P θ₀) (f := δ)).exists_eq_measurable_comp
  refine ⟨g_δ, hg_δ_sm.measurable, fun θ ↦ ?_⟩
  let r : S → ℝ≥0∞ := fun s ↦ g θ s / g θ₀ s
  have hr : Measurable r := (hg θ).div (hg θ₀)
  have hPθ : P θ = (P θ₀).withDensity (r ∘ T) := by
    rw [hfac.measure_eq θ, hfac.measure_eq θ₀,
      ← withDensity_mul μ (f := fun ω ↦ g θ₀ (T ω) * k ω)
        (((hg θ₀).comp hT).mul hk) (hr.comp hT)]
    congr 1 with ω
    dsimp only [Pi.mul_apply, Function.comp_apply, r]
    rw [mul_right_comm (g θ₀ (T ω)) (k ω) _, mul_comm (g θ₀ (T ω)) _,
      ENNReal.div_mul_cancel (hθ₀ (T ω)).1 (hθ₀ (T ω)).2]
  have hfin : IsFiniteMeasure ((P θ₀).withDensity (r ∘ T)) := hPθ ▸ inferInstance
  have hδ₀ : Integrable δ (P θ₀) := (hδ_lp θ₀).integrable one_le_two
  have hδ_Q : Integrable δ ((P θ₀).withDensity (r ∘ T)) :=
    hPθ ▸ (hδ_lp θ).integrable one_le_two
  have hae := condExp_withDensity_comp_ae_eq hT hr hδ₀ hδ_Q
  rw [← hPθ] at hae
  exact hae.trans (EventuallyEq.of_eq hg_δ_eq)

/-- Real-valued density specialization of the Neyman–Fisher factorization theorem: if each
$P(\theta)$ has density $\omega \mapsto \mathrm{ofReal}(g_{\mathbb{R}}(\theta, T(\omega)) \cdot
k_{\mathbb{R}}(\omega))$ with nonnegative measurable factors and a reference parameter $\theta_0$
satisfying $g_{\mathbb{R}}(\theta_0, s) > 0$ for all $s \in S$, then $T$ is sufficient for $P$. -/
theorem isStatisticSufficientFor_of_hasFactorizedDensity_ofReal
    {μ : Measure Ω} {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)] {T : Ω → S} (hT : Measurable T)
    {gReal : Θ → S → ℝ} {kReal : Ω → ℝ} (hg : ∀ θ, Measurable (gReal θ))
    (hg_nn : ∀ θ s, 0 ≤ gReal θ s) (hk : Measurable kReal)
    (hdens : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (gReal θ (T ω) * kReal ω)))
    (hpos : ∃ θ₀, ∀ s, 0 < gReal θ₀ s) :
    IsStatisticSufficientFor P T := by
  have hfac : HasFactorizedDensity μ P T
      (fun θ s ↦ ENNReal.ofReal (gReal θ s)) (fun ω ↦ ENNReal.ofReal (kReal ω)) := fun θ ↦ by
    rw [hdens θ]; congr 1 with ω; exact ENNReal.ofReal_mul (hg_nn θ (T ω))
  obtain ⟨θ₀, hθ₀⟩ := hpos
  refine isStatisticSufficientFor_of_hasFactorizedDensity hT
    (fun θ ↦ (hg θ).ennreal_ofReal) hk.ennreal_ofReal hfac ⟨θ₀, fun s ↦ ?_⟩
  exact ⟨(ENNReal.ofReal_pos.mpr (hθ₀ s)).ne', ENNReal.ofReal_ne_top⟩

end Factorization

/-! ### Penalized / MAP log-likelihood reduction through sufficient statistics -/

section PenalizedLogLikelihood

variable {Θ Ω S : Type*}

/-- **Penalized / MAP maximizer equivalence under additive log-likelihood decomposition**: if
$\ell(\theta, \omega) = \ell_{\mathrm{red}}(\theta, T(\omega)) + c(\omega)$ for all $\theta \in U$,
then $\theta_0 \in U$ maximizes $\theta \mapsto \ell(\theta, \omega) + \tilde{\ell}(\theta)$ on $U$
if and only if $\theta_0$ maximizes $\theta \mapsto \ell_{\mathrm{red}}(\theta, T(\omega)) +
\tilde{\ell}(\theta)$ on $U$. -/
theorem isMaxOn_add_prior_iff_of_logLikelihood_decomp
    {l : Θ → Ω → ℝ} {lRed : Θ → S → ℝ} {c : Ω → ℝ} {T : Ω → S}
    {lTilde : Θ → ℝ} {U : Set Θ} {ω : Ω} {θ₀ : Θ}
    (hdecomp : ∀ θ ∈ U, l θ ω = lRed θ (T ω) + c ω) (hθ₀ : θ₀ ∈ U) :
    IsMaxOn (fun θ ↦ l θ ω + lTilde θ) U θ₀ ↔
      IsMaxOn (fun θ ↦ lRed θ (T ω) + lTilde θ) U θ₀ := by
  simp only [isMaxOn_iff]
  refine forall₂_congr fun θ hθ ↦ ?_
  rw [hdecomp θ hθ, hdecomp θ₀ hθ₀]
  constructor <;> intro h <;> linarith

/-- **Equality of constrained argmax sets under additive log-likelihood decomposition**: when
$\ell(\theta, \omega) = \ell_{\mathrm{red}}(\theta, T(\omega)) + c(\omega)$ on $U$, the maximizer
set of the penalized log-likelihood on $U$ depends on $\omega$ only through $T(\omega)$. -/
theorem argmaxSet_eq_of_logLikelihood_decomp
    {l : Θ → Ω → ℝ} {lRed : Θ → S → ℝ} {c : Ω → ℝ} {T : Ω → S}
    {lTilde : Θ → ℝ} {U : Set Θ} {ω : Ω}
    (hdecomp : ∀ θ ∈ U, l θ ω = lRed θ (T ω) + c ω) :
    {θ ∈ U | IsMaxOn (fun θ' ↦ l θ' ω + lTilde θ') U θ} =
      {θ ∈ U | IsMaxOn (fun θ' ↦ lRed θ' (T ω) + lTilde θ') U θ} := by
  ext θ; simp only [mem_sep_iff]
  exact and_congr_right fun hθ ↦ isMaxOn_add_prior_iff_of_logLikelihood_decomp hdecomp hθ

/-- **Penalized log-density decomposition**: if a positive real density factorizes at
$(\theta, \omega)$ as $q(\theta, \omega) = g(\theta, T(\omega))\,k(\omega)$ with
$g(\theta, T(\omega)) > 0$ and $k(\omega) > 0$, then $\log q(\theta, \omega) +
\tilde{\ell}(\theta) = (\log g(\theta, T(\omega)) + \tilde{\ell}(\theta)) + \log k(\omega)$. -/
theorem log_mul_add_prior_of_density_factorization
    {q : Θ → Ω → ℝ} {gReal : Θ → S → ℝ} {kReal : Ω → ℝ} {T : Ω → S}
    (lTilde : Θ → ℝ) {θ : Θ} {ω : Ω} (hfac : q θ ω = gReal θ (T ω) * kReal ω)
    (hg : 0 < gReal θ (T ω)) (hk : 0 < kReal ω) :
    Real.log (q θ ω) + lTilde θ =
      (Real.log (gReal θ (T ω)) + lTilde θ) + Real.log (kReal ω) := by
  rw [hfac, Real.log_mul hg.ne' hk.ne']; ring

/-- **Penalized / MAP maximizer equivalence under positive real density factorization**: if
$q(\theta, \omega) = g(\theta, T(\omega))\,k(\omega)$ on $U$ with $k(\omega) > 0$ and
$g(\theta, T(\omega)) > 0$ for all $\theta \in U$, then $\theta_0 \in U$ maximizes
$\theta \mapsto \log q(\theta, \omega) + \tilde{\ell}(\theta)$ on $U$ if and only if $\theta_0$
maximizes $\theta \mapsto \log g(\theta, T(\omega)) + \tilde{\ell}(\theta)$ on $U$. -/
theorem isMaxOn_log_add_prior_iff_of_density_factorization
    {q : Θ → Ω → ℝ} {gReal : Θ → S → ℝ} {kReal : Ω → ℝ} {T : Ω → S}
    {lTilde : Θ → ℝ} {U : Set Θ} {ω : Ω} {θ₀ : Θ}
    (hfac : ∀ θ ∈ U, q θ ω = gReal θ (T ω) * kReal ω)
    (hk : 0 < kReal ω) (hg : ∀ θ ∈ U, 0 < gReal θ (T ω)) (hθ₀ : θ₀ ∈ U) :
    IsMaxOn (fun θ ↦ Real.log (q θ ω) + lTilde θ) U θ₀ ↔
      IsMaxOn (fun θ ↦ Real.log (gReal θ (T ω)) + lTilde θ) U θ₀ := by
  refine isMaxOn_add_prior_iff_of_logLikelihood_decomp (l := fun θ y ↦ Real.log (q θ y))
    (lRed := fun θ s ↦ Real.log (gReal θ s)) (c := fun y ↦ Real.log (kReal y))
    (fun θ hθ ↦ ?_) hθ₀
  rw [hfac θ hθ, Real.log_mul (hg θ hθ).ne' hk.ne']

/-- **Equality of constrained MAP / penalized MLE maximizer sets under positive density
factorization**: on $U \subseteq \Theta$, maximizing $\log q(\cdot, \omega) + \tilde{\ell}$ yields
the exact same argmax set as maximizing $\log g(\cdot, T(\omega)) + \tilde{\ell}$. -/
theorem argmaxSet_log_add_prior_eq_of_density_factorization
    {q : Θ → Ω → ℝ} {gReal : Θ → S → ℝ} {kReal : Ω → ℝ} {T : Ω → S}
    {lTilde : Θ → ℝ} {U : Set Θ} {ω : Ω}
    (hfac : ∀ θ ∈ U, q θ ω = gReal θ (T ω) * kReal ω)
    (hk : 0 < kReal ω) (hg : ∀ θ ∈ U, 0 < gReal θ (T ω)) :
    {θ ∈ U | IsMaxOn (fun θ' ↦ Real.log (q θ' ω) + lTilde θ') U θ} =
      {θ ∈ U | IsMaxOn (fun θ' ↦ Real.log (gReal θ' (T ω)) + lTilde θ') U θ} := by
  ext θ; simp only [mem_sep_iff]
  exact and_congr_right fun hθ ↦
    isMaxOn_log_add_prior_iff_of_density_factorization hfac hk hg hθ

end PenalizedLogLikelihood

/-! ### Rao–Blackwell improvement and Lehmann–Scheffé UMVUE theorems -/

section RaoBlackwellLehmannScheffe

variable {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]

/-- **Rao–Blackwell estimator improvement under sufficiency**: if $T : \Omega \to S$ is a
measurable sufficient statistic for a family of probability measures $P$, then for every
measurable $\mathcal{L}^2$ unbiased estimator $\delta$ of $f : \Theta \to \mathbb{R}$, there
exists a measurable $g : S \to \mathbb{R}$ such that $g \circ T$ belongs to $\mathcal{L}^2$, is
unbiased for $f$, and satisfies $\mathrm{Var}_{P(\theta)}(g \circ T) \le
\mathrm{Var}_{P(\theta)}(\delta)$ for all $\theta \in \Theta$, with equality at $\theta$ if and
only if $\delta = g \circ T$ $P(\theta)$-almost everywhere. -/
theorem rao_blackwell_of_isStatisticSufficientFor
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T) (hsuff : IsStatisticSufficientFor P T)
    {f : Θ → ℝ} {δ : Ω → ℝ} (hδ_meas : Measurable δ)
    (hδ_lp : ∀ θ, MemLp δ 2 (P θ)) (hδ_unb : IsUnbiasedEstimator P f δ) :
    ∃ g : S → ℝ, Measurable g ∧ (∀ θ, MemLp (g ∘ T) 2 (P θ)) ∧
      IsUnbiasedEstimator P f (g ∘ T) ∧ (∀ θ, Var[g ∘ T; P θ] ≤ Var[δ; P θ]) ∧
      (∀ θ, Var[g ∘ T; P θ] = Var[δ; P θ] ↔ δ =ᵐ[P θ] g ∘ T) := by
  obtain ⟨g, hg, hcond⟩ := hsuff δ hδ_meas hδ_lp
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  have hg_lp : ∀ θ, MemLp (g ∘ T) 2 (P θ) := fun θ ↦ by
    have hcond_ae : (condExpL2 ℝ ℝ hm ((hδ_lp θ).toLp δ) : Ω → ℝ) =ᵐ[P θ]
        (P θ)[δ | MeasurableSpace.comap T mS] := (hδ_lp θ).condExpL2_ae_eq_condExp hm
    exact (Lp.memLp (condExpL2 ℝ ℝ hm ((hδ_lp θ).toLp δ) : Lp ℝ 2 (P θ))).ae_eq
      (hcond_ae.trans (hcond θ))
  have hg_unb : IsUnbiasedEstimator P f (g ∘ T) := fun θ ↦
    ⟨(hg_lp θ).integrable one_le_two, by
      rw [← integral_congr_ae (hcond θ), integral_condExp_eq hm δ, hδ_unb.integral_eq θ]⟩
  have hvar_cond : ∀ θ, Var[g ∘ T; P θ] =
      ∫ ω, ‖(P θ)[δ | MeasurableSpace.comap T mS] ω - f θ‖ ^ 2 ∂(P θ) := fun θ ↦ by
    rw [hg_unb.variance_eq_mse (hg.comp hT).aemeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hcond θ] with ω hω
    dsimp only [Function.comp_apply] at hω ⊢
    rw [← hω, Real.norm_eq_abs, sq_abs]
  have hvar_δ : ∀ θ, Var[δ; P θ] = ∫ ω, ‖δ ω - f θ‖ ^ 2 ∂(P θ) := fun θ ↦ by
    rw [hδ_unb.variance_eq_mse hδ_meas.aemeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  refine ⟨g, hg, hg_lp, hg_unb, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [hvar_cond θ, hvar_δ θ]
    exact integral_norm_condExp_sub_sq_le hm (hδ_lp θ) (f θ)
  · rw [hvar_cond θ, hvar_δ θ, integral_norm_condExp_sub_sq_eq_iff hm (hδ_lp θ) (f θ)]
    exact ⟨fun h ↦ h.trans (hcond θ), fun h ↦ h.trans (hcond θ).symm⟩

/-- **Uniqueness of unbiased $T$-measurable estimators under completeness**: if the pushforward
family $\theta \mapsto P(\theta)_* T$ is complete, then any two measurable functions
$g_1, g_2 : S \to \mathbb{R}$ for which $g_1 \circ T$ and $g_2 \circ T$ are unbiased estimators of
the same $f : \Theta \to \mathbb{R}$ satisfy $g_1 \circ T = g_2 \circ T$ $P(\theta)$-almost
everywhere for every $\theta \in \Theta$. -/
theorem ae_eq_of_complete_unbiased_comp
    {P : Θ → Measure Ω} {T : Ω → S} (hT : Measurable T)
    (hcomp : IsCompleteFamily (fun θ ↦ (P θ).map T))
    {f : Θ → ℝ} {g₁ g₂ : S → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hunb₁ : IsUnbiasedEstimator P f (g₁ ∘ T)) (hunb₂ : IsUnbiasedEstimator P f (g₂ ∘ T)) :
    ∀ θ, g₁ ∘ T =ᵐ[P θ] g₂ ∘ T :=
  lehmann_scheffe_unique hT hcomp hg₁ hg₂ hunb₁.integrable hunb₂.integrable fun θ ↦
    (hunb₁.integral_eq θ).trans (hunb₂.integral_eq θ).symm

/-- **Lehmann–Scheffé UMVUE sufficiency criterion**: if $T : \Omega \to S$ is complete and
sufficient for a family of probability measures $P$, and $g_0 : S \to \mathbb{R}$ is measurable
with $g_0 \circ T \in \mathcal{L}^2(P(\theta))$ unbiased for $f : \Theta \to \mathbb{R}$, then
$g_0 \circ T$ is a UMVUE of $f$. -/
theorem isUMVUE_of_complete_sufficient_unbiased
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)] {T : Ω → S} (hT : Measurable T)
    (hcomp : IsCompleteFamily (fun θ ↦ (P θ).map T)) (hsuff : IsStatisticSufficientFor P T)
    {f : Θ → ℝ} {g₀ : S → ℝ} (hg₀ : Measurable g₀)
    (hmem₀ : ∀ θ, MemLp (g₀ ∘ T) 2 (P θ)) (hunb₀ : IsUnbiasedEstimator P f (g₀ ∘ T)) :
    IsUMVUE P f (g₀ ∘ T) := by
  rw [isUMVUE_iff_mse_le]
  refine ⟨hg₀.comp hT, hmem₀, hunb₀, fun δ hδ_meas hδ_lp hδ_unb θ ↦ ?_⟩
  exact (lehmann_scheffe_umvue hT hcomp hg₀ hmem₀ hunb₀.integral_eq hδ_lp hδ_unb.integral_eq
    (hsuff δ hδ_meas hδ_lp)).2.1 θ

/-- **Lehmann–Scheffé pointwise variance equality characterization**: under completeness and
sufficiency of $T$, any measurable $\mathcal{L}^2$ unbiased estimator $\delta$ of $f$ achieves
$\mathrm{Var}_{P(\theta)}(\delta) = \mathrm{Var}_{P(\theta)}(g_0 \circ T)$ at a given
$\theta \in \Theta$ if and only if $\delta = g_0 \circ T$ $P(\theta)$-almost everywhere. -/
theorem variance_eq_iff_ae_eq_of_complete_sufficient_unbiased
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)] {T : Ω → S} (hT : Measurable T)
    (hcomp : IsCompleteFamily (fun θ ↦ (P θ).map T)) (hsuff : IsStatisticSufficientFor P T)
    {f : Θ → ℝ} {g₀ : S → ℝ} (hg₀ : Measurable g₀)
    (hmem₀ : ∀ θ, MemLp (g₀ ∘ T) 2 (P θ)) (hunb₀ : IsUnbiasedEstimator P f (g₀ ∘ T))
    {δ : Ω → ℝ} (hδ_meas : Measurable δ)
    (hδ_lp : ∀ θ, MemLp δ 2 (P θ)) (hδ_unb : IsUnbiasedEstimator P f δ) (θ : Θ) :
    Var[δ; P θ] = Var[g₀ ∘ T; P θ] ↔ δ =ᵐ[P θ] g₀ ∘ T := by
  rw [hδ_unb.variance_eq_mse hδ_meas.aemeasurable,
    hunb₀.variance_eq_mse (hg₀.comp hT).aemeasurable, eq_comm]
  exact (lehmann_scheffe_umvue hT hcomp hg₀ hmem₀ hunb₀.integral_eq hδ_lp hδ_unb.integral_eq
    (hsuff δ hδ_meas hδ_lp)).2.2 θ

/-- **Lehmann–Scheffé UMVUE existence theorem**: if $T : \Omega \to S$ is a complete sufficient
statistic for a family of probability measures $P$, then every $U$-estimable functional
$f : \Theta \to \mathbb{R}$ admits a measurable function $g_0 : S \to \mathbb{R}$ such that
$g_0 \circ T$ is a UMVUE of $f$. -/
theorem exists_isUMVUE_of_complete_sufficient
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)] {T : Ω → S} (hT : Measurable T)
    (hcomp : IsCompleteFamily (fun θ ↦ (P θ).map T)) (hsuff : IsStatisticSufficientFor P T)
    {f : Θ → ℝ} (hf : IsUEstimable P f) :
    ∃ g₀ : S → ℝ, Measurable g₀ ∧ IsUMVUE P f (g₀ ∘ T) := by
  obtain ⟨δ, hδ_meas, hδ_lp, hδ_unb⟩ := hf
  obtain ⟨g₀, hg₀, hg₀_lp, hg₀_unb, -, -⟩ :=
    rao_blackwell_of_isStatisticSufficientFor hT hsuff hδ_meas hδ_lp hδ_unb
  exact ⟨g₀, hg₀, isUMVUE_of_complete_sufficient_unbiased hT hcomp hsuff hg₀ hg₀_lp hg₀_unb⟩

/-- Under a complete sufficient statistic $T$, a parametric functional $f : \Theta \to \mathbb{R}$
admits a UMVUE if and only if $f$ is $U$-estimable. -/
theorem exists_isUMVUE_iff_isUEstimable_of_complete_sufficient
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)] {T : Ω → S} (hT : Measurable T)
    (hcomp : IsCompleteFamily (fun θ ↦ (P θ).map T)) (hsuff : IsStatisticSufficientFor P T)
    {f : Θ → ℝ} : (∃ δ₀ : Ω → ℝ, IsUMVUE P f δ₀) ↔ IsUEstimable P f := by
  refine ⟨fun ⟨_, h⟩ ↦ h.isUEstimable, fun hf ↦ ?_⟩
  obtain ⟨g₀, -, humvue⟩ := exists_isUMVUE_of_complete_sufficient hT hcomp hsuff hf
  exact ⟨g₀ ∘ T, humvue⟩

end RaoBlackwellLehmannScheffe

/-! ### Non-vacuity and sharpness witnesses on Gaussian location and scale families -/

section GaussianWitnesses

private lemma gaussianPDFReal_eq_exp_mul_zero {v : ℝ≥0} (hv : v ≠ 0) (θ x : ℝ) :
    gaussianPDFReal θ v x = Real.exp ((θ * x - θ ^ 2 / 2) / v) * gaussianPDFReal 0 v x := by
  have hv_ne : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne'
  rw [gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only
  have hexp : Real.exp (-(x - θ) ^ 2 / (2 * v)) =
      Real.exp ((θ * x - θ ^ 2 / 2) / v) * Real.exp (-(x - 0) ^ 2 / (2 * v)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hv_ne]; ring
  rw [hexp]; ring

/-- **Exponential-tilt density factorization of the Gaussian location family**: for any fixed
variance $v \ne 0$, the normal location family $\{\mathcal{N}(\theta, v) : \theta \in \mathbb{R}\}$
has factorized density through $\mathrm{id} : \mathbb{R} \to \mathbb{R}$ with respect to Lebesgue
measure on $\mathbb{R}$. -/
theorem hasFactorizedDensity_gaussianReal_loc {v : ℝ≥0} (hv : v ≠ 0) :
    HasFactorizedDensity volume (fun θ : ℝ ↦ gaussianReal θ v) id
      (fun θ x ↦ ENNReal.ofReal (Real.exp ((θ * x - θ ^ 2 / 2) / v)))
      (gaussianPDF 0 v) := fun θ ↦ by
  dsimp only; rw [gaussianReal_of_var_ne_zero θ hv]; congr 1 with x
  rw [gaussianPDF, gaussianPDF, id_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    gaussianPDFReal_eq_exp_mul_zero hv θ x]

/-- Sufficiency of $\mathrm{id} : \mathbb{R} \to \mathbb{R}$ for the normal location family
$\{\mathcal{N}(\theta, v) : \theta \in \mathbb{R}\}$ ($v \ne 0$), derived via the Neyman–Fisher
factorization theorem on the infinite Lebesgue base measure. -/
theorem isStatisticSufficientFor_gaussianReal_loc {v : ℝ≥0} (hv : v ≠ 0) :
    IsStatisticSufficientFor (fun θ : ℝ ↦ gaussianReal θ v) (id : ℝ → ℝ) := by
  refine isStatisticSufficientFor_of_hasFactorizedDensity measurable_id
    (fun θ ↦ by fun_prop) (measurable_gaussianPDF 0 v)
    (hasFactorizedDensity_gaussianReal_loc hv) ⟨0, fun s ↦ ?_⟩
  exact ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩

private lemma gaussianReal_eq_withDensity_zero {v : ℝ≥0} (hv : v ≠ 0) (θ : ℝ) :
    gaussianReal θ v = (gaussianReal 0 v).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp ((θ * x - θ ^ 2 / 2) / v))) := by
  rw [gaussianReal_of_var_ne_zero θ hv, gaussianReal_of_var_ne_zero 0 hv,
    ← withDensity_mul volume (measurable_gaussianPDF 0 v) (by fun_prop)]
  congr 1 with x
  rw [Pi.mul_apply, mul_comm, gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, gaussianPDFReal_eq_exp_mul_zero hv θ x]

private lemma exp_tilt_mul_var {v : ℝ≥0} (hv : v ≠ 0) (t x : ℝ) :
    Real.exp (((t * v) * x - (t * v) ^ 2 / 2) / v) =
      Real.exp (-((t * v) ^ 2 / (2 * v))) * Real.exp (t * x) := by
  have hv_ne : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne'
  rw [← Real.exp_add]; congr 1; field_simp [hv_ne]; ring

/-- **Completeness of the Gaussian location family**: for any fixed variance $v \ne 0$, the family
$\{\mathcal{N}(\theta, v) : \theta \in \mathbb{R}\}$ is complete. -/
theorem isCompleteFamily_gaussianReal_loc {v : ℝ≥0} (hv : v ≠ 0) :
    IsCompleteFamily (fun θ : ℝ ↦ gaussianReal θ v) := by
  rw [isCompleteFamily_iff]
  intro g hint hzero
  -- Step 1: Translate integrability under `𝒩(t * v, v)` to exponential-tilt integrability.
  have hint_exp : ∀ t ∈ Ioo (-1 : ℝ) 1,
      Integrable (fun x ↦ g x * Real.exp (t * x)) (gaussianReal 0 v) := by
    intro t _
    have hθ_int : Integrable g (gaussianReal (t * v) v) := hint (t * v)
    rw [gaussianReal_eq_withDensity_zero hv (t * v), integrable_withDensity_iff (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hθ_int
    refine (hθ_int.mul_const (Real.exp ((t * v) ^ 2 / (2 * v)))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, exp_tilt_mul_var hv t x]
    have hcancel : Real.exp (-((t * v) ^ 2 / (2 * v))) * Real.exp ((t * v) ^ 2 / (2 * v)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      g x * (Real.exp (-((t * v) ^ 2 / (2 * v))) * Real.exp (t * x)) *
          Real.exp ((t * v) ^ 2 / (2 * v))
        = g x * Real.exp (t * x) *
            (Real.exp (-((t * v) ^ 2 / (2 * v))) * Real.exp ((t * v) ^ 2 / (2 * v))) := by ring
      _ = g x * Real.exp (t * x) := by rw [hcancel, mul_one]
  -- Step 2: Translate vanishing expectations under `𝒩(t * v, v)` to vanishing Laplace transforms.
  have hzero_exp : ∀ t ∈ Ioo (-1 : ℝ) 1,
      ∫ x, g x * Real.exp (t * x) ∂(gaussianReal 0 v) = 0 := by
    intro t _
    have hz : ∫ x, g x ∂(gaussianReal (t * v) v) = 0 := hzero (t * v)
    rw [gaussianReal_eq_withDensity_zero hv (t * v), integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hz
    have hrew : (∫ x, (ENNReal.ofReal (Real.exp (((t * v) * x - (t * v) ^ 2 / 2) / v))).toReal •
        g x ∂(gaussianReal 0 v)) =
        Real.exp (-((t * v) ^ 2 / (2 * v))) *
          ∫ x, g x * Real.exp (t * x) ∂(gaussianReal 0 v) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, exp_tilt_mul_var hv t x]
      ring
    rw [hrew] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'
  -- Step 3: Conclude `g = 0` a.e. under `𝒩(0, v)` and transfer to `𝒩(θ, v)` by equivalence.
  have hae₀ : g =ᵐ[gaussianReal 0 v] 0 :=
    ae_eq_zero_of_integral_exp_mul_eq_zero (hint 0).aestronglyMeasurable
      (by norm_num : (-1 : ℝ) < 1) hint_exp hzero_exp
  intro θ
  exact ((gaussianReal_absolutelyContinuous θ hv).trans
    (gaussianReal_absolutelyContinuous' 0 hv)).ae_le hae₀

/-- Unit-variance specialization: $\{\mathcal{N}(\theta, 1) : \theta \in \mathbb{R}\}$ is a
complete family of probability measures. -/
theorem isCompleteFamily_gaussianReal_one :
    IsCompleteFamily (fun θ : ℝ ↦ gaussianReal θ 1) :=
  isCompleteFamily_gaussianReal_loc one_ne_zero

/-- The identity estimator $x \mapsto x$ is unbiased for the mean $\theta \mapsto \theta$ under
$\{\mathcal{N}(\theta, v) : \theta \in \mathbb{R}\}$ for every $v \in \mathbb{R}_{\ge 0}$. -/
theorem isUnbiasedEstimator_id_gaussianReal (v : ℝ≥0) :
    IsUnbiasedEstimator (fun θ : ℝ ↦ gaussianReal θ v) id id := fun _ ↦
  ⟨(memLp_id_gaussianReal 1).integrable le_rfl, integral_id_gaussianReal⟩

/-- **Positive UMVUE witness (mean of Gaussian location family)**: for any $v \ne 0$, the identity
statistic $x \mapsto x$ is the UMVUE of $\theta \mapsto \theta$ under
$\{\mathcal{N}(\theta, v) : \theta \in \mathbb{R}\}$. -/
theorem isUMVUE_id_gaussianReal_loc {v : ℝ≥0} (hv : v ≠ 0) :
    IsUMVUE (fun θ : ℝ ↦ gaussianReal θ v) id id := by
  have hcomp : IsCompleteFamily (fun θ : ℝ ↦ (gaussianReal θ v).map id) := by
    simpa only [Measure.map_id] using isCompleteFamily_gaussianReal_loc hv
  exact isUMVUE_of_complete_sufficient_unbiased measurable_id hcomp
    (isStatisticSufficientFor_gaussianReal_loc hv) measurable_id
    (fun _ ↦ memLp_id_gaussianReal 2) (isUnbiasedEstimator_id_gaussianReal v)

/-- Unit-variance specialization: $x \mapsto x$ is the UMVUE of $\theta \mapsto \theta$ under
$\{\mathcal{N}(\theta, 1) : \theta \in \mathbb{R}\}$. -/
theorem isUMVUE_id_gaussianReal_one :
    IsUMVUE (fun θ : ℝ ↦ gaussianReal θ 1) id id :=
  isUMVUE_id_gaussianReal_loc one_ne_zero

/-- **Positive nonlinear UMVUE witness (squared mean of Gaussian location family)**: for any
$v \ne 0$, the quadratic estimator $x \mapsto x^2 - v$ is the UMVUE of $\theta \mapsto \theta^2$
under $\{\mathcal{N}(\theta, v) : \theta \in \mathbb{R}\}$. -/
theorem isUMVUE_sq_sub_var_gaussianReal_loc {v : ℝ≥0} (hv : v ≠ 0) :
    IsUMVUE (fun θ : ℝ ↦ gaussianReal θ v) (fun θ ↦ θ ^ 2) (fun x ↦ x ^ 2 - (v : ℝ)) := by
  have hcomp : IsCompleteFamily (fun θ : ℝ ↦ (gaussianReal θ v).map id) := by
    simpa only [Measure.map_id] using isCompleteFamily_gaussianReal_loc hv
  have hmem : ∀ θ : ℝ, MemLp (fun x : ℝ ↦ x ^ 2 - (v : ℝ)) 2 (gaussianReal θ v) := fun θ ↦
    (TauCeti.memLp_two_eval_gaussianReal θ v (Polynomial.X ^ 2 - Polynomial.C (v : ℝ))).ae_eq
      (ae_of_all _ fun x ↦ by
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C])
  have hunb : IsUnbiasedEstimator (fun θ : ℝ ↦ gaussianReal θ v)
      (fun θ ↦ θ ^ 2) (fun x ↦ x ^ 2 - (v : ℝ)) := fun θ ↦ by
    refine ⟨(hmem θ).integrable one_le_two, ?_⟩
    rw [integral_sub (TauCeti.integrable_pow_gaussianReal θ v 2) (integrable_const (v : ℝ)),
      TauCeti.Probability.integral_sq_gaussianReal θ v, integral_const, probReal_univ, one_smul]
    ring
  exact isUMVUE_of_complete_sufficient_unbiased (T := id) (g₀ := fun x : ℝ ↦ x ^ 2 - (v : ℝ))
    measurable_id hcomp (isStatisticSufficientFor_gaussianReal_loc hv) (by fun_prop) hmem hunb

/-- Unit-variance specialization: $x \mapsto x^2 - 1$ is the UMVUE of $\theta \mapsto \theta^2$
under $\{\mathcal{N}(\theta, 1) : \theta \in \mathbb{R}\}$. -/
theorem isUMVUE_sq_sub_one_gaussianReal_one :
    IsUMVUE (fun θ : ℝ ↦ gaussianReal θ 1) (fun θ ↦ θ ^ 2) (fun x ↦ x ^ 2 - 1) := by
  simpa using isUMVUE_sq_sub_var_gaussianReal_loc (v := 1) one_ne_zero

private lemma isProbabilityMeasure_gaussianReal_scale (σ : {σ : ℝ // 0 < σ}) :
    IsProbabilityMeasure (gaussianReal 0 ⟨σ.1 ^ 2, sq_nonneg σ.1⟩) :=
  instIsProbabilityMeasureGaussianReal 0 ⟨σ.1 ^ 2, sq_nonneg σ.1⟩

private lemma gaussianReal_scale_one_eq :
    gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ = gaussianReal 0 (1 : ℝ≥0) := by
  congr 1; exact NNReal.eq (by change (1 : ℝ) ^ 2 = ((1 : ℝ≥0) : ℝ); norm_num)

/-- **Sharpness of completeness in `ae_eq_of_complete_unbiased_comp`**: on the nontrivial centered
Gaussian scale family $\{\mathcal{N}(0, \sigma^2) : \sigma > 0\}$, $T = \mathrm{id}$ is sufficient
and both $0$ and $\mathrm{id}$ define measurable $\mathcal{L}^2$ unbiased estimators of $0$, yet
they are not almost-everywhere equal across the family. -/
theorem exists_unbiased_comp_not_ae_eq_gaussianReal_zero :
    IsStatisticSufficientFor
        (fun σ : {σ : ℝ // 0 < σ} ↦ gaussianReal 0 ⟨σ.1 ^ 2, sq_nonneg σ.1⟩) (id : ℝ → ℝ) ∧
      IsUnbiasedEstimator (fun σ : {σ : ℝ // 0 < σ} ↦ gaussianReal 0 ⟨σ.1 ^ 2, sq_nonneg σ.1⟩)
        (fun _ ↦ 0) ((fun _ : ℝ ↦ (0 : ℝ)) ∘ id) ∧
      IsUnbiasedEstimator (fun σ : {σ : ℝ // 0 < σ} ↦ gaussianReal 0 ⟨σ.1 ^ 2, sq_nonneg σ.1⟩)
        (fun _ ↦ 0) (id ∘ id) ∧
      ¬ (∀ σ : {σ : ℝ // 0 < σ},
        ((fun _ : ℝ ↦ (0 : ℝ)) ∘ id) =ᵐ[gaussianReal 0 ⟨σ.1 ^ 2, sq_nonneg σ.1⟩] (id ∘ id)) := by
  have hprob := isProbabilityMeasure_gaussianReal_scale
  have hfin : ∀ σ : {σ : ℝ // 0 < σ},
      IsFiniteMeasure (gaussianReal 0 ⟨σ.1 ^ 2, sq_nonneg σ.1⟩) := fun _ ↦ inferInstance
  refine ⟨isStatisticSufficientFor_id _, isUnbiasedEstimator_const _ 0,
    fun _ ↦ ⟨(memLp_id_gaussianReal 1).integrable le_rfl, integral_id_gaussianReal⟩, fun hae ↦ ?_⟩
  have hae₁ : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[gaussianReal 0 (1 : ℝ≥0)] id := by
    have hraw := hae ⟨1, one_pos⟩; dsimp only [Function.comp_def] at hraw
    rwa [gaussianReal_scale_one_eq] at hraw
  have hvar1 : Var[id; gaussianReal 0 (1 : ℝ≥0)] = 1 := by rw [variance_id_gaussianReal]; norm_num
  have hvar0 : Var[id; gaussianReal 0 (1 : ℝ≥0)] = 0 := by
    rw [variance_eq_integral measurable_id.aemeasurable,
      show ∫ x : ℝ, id x ∂gaussianReal 0 (1 : ℝ≥0) = 0 from integral_id_gaussianReal]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae₁] with x hx; change 0 = x at hx; simp [← hx]
  linarith

/-- **Sharpness of completeness in `isUMVUE_of_complete_sufficient_unbiased`**: on the centered
Gaussian scale family $\{\mathcal{N}(0, \sigma^2) : \sigma > 0\}$, the unbiased $\mathcal{L}^2$
estimator $\mathrm{id} : \mathbb{R} \to \mathbb{R}$ of $0$ is not a UMVUE. -/
theorem not_isUMVUE_id_gaussianReal_zero :
    ¬ IsUMVUE (fun σ : {σ : ℝ // 0 < σ} ↦ gaussianReal 0 ⟨σ.1 ^ 2, sq_nonneg σ.1⟩)
        (fun _ ↦ 0) id := by
  have hprob := isProbabilityMeasure_gaussianReal_scale
  have hfin : ∀ σ : {σ : ℝ // 0 < σ},
      IsFiniteMeasure (gaussianReal 0 ⟨σ.1 ^ 2, sq_nonneg σ.1⟩) := fun _ ↦ inferInstance
  intro humvue
  have hle := humvue.variance_le (δ := (0 : ℝ → ℝ)) measurable_const
    (fun σ ↦ by have := hfin σ; exact memLp_const 0) (isUnbiasedEstimator_const _ 0) ⟨1, one_pos⟩
  dsimp only at hle
  rw [gaussianReal_scale_one_eq, variance_id_gaussianReal, variance_zero] at hle; norm_num at hle

/-- **Negative witness for `IsUnbiasedEstimator`**: the shifted estimator $x \mapsto x + 1$ is
biased for $\theta \mapsto \theta$ under $\{\mathcal{N}(\theta, 1) : \theta \in \mathbb{R}\}$. -/
theorem not_isUnbiasedEstimator_add_one_gaussianReal_one :
    ¬ IsUnbiasedEstimator (fun θ : ℝ ↦ gaussianReal θ 1) id (fun x ↦ x + 1) := by
  intro hunb; have heq := hunb.integral_eq 0
  have hint : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add hint (integrable_const 1), integral_id_gaussianReal, integral_const,
    probReal_univ, one_smul, id_eq] at heq
  linarith

/-- **Negative witness for `IsUEstimable`**: under the unidentifiable folded-mean Gaussian family
$\{\mathcal{N}(\theta^2, 1) : \theta \in \mathbb{R}\}$, the identity functional
$\theta \mapsto \theta$ is not $U$-estimable. -/
theorem not_isUEstimable_id_gaussianReal_sq :
    ¬ IsUEstimable (fun θ : ℝ ↦ gaussianReal (θ ^ 2) 1) id := by
  rintro ⟨δ, -, -, hunb⟩
  have h1 := hunb.integral_eq 1; have hm1 := hunb.integral_eq (-1)
  rw [show (-1 : ℝ) ^ 2 = (1 : ℝ) ^ 2 by norm_num, h1] at hm1; norm_num at hm1

/-- **Negative witness for `IsStatisticSufficientFor`**: the constant statistic $x \mapsto 0$ is
not sufficient for $\{\mathcal{N}(\theta, 1) : \theta \in \mathbb{R}\}$. -/
theorem not_isStatisticSufficientFor_const_gaussianReal_one :
    ¬ IsStatisticSufficientFor (fun θ : ℝ ↦ gaussianReal θ 1) (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro hsuff
  obtain ⟨g, -, hcond⟩ := hsuff id measurable_id (fun _ ↦ memLp_id_gaussianReal 2)
  have hm : MeasurableSpace.comap (fun _ : ℝ ↦ (0 : ℝ)) inferInstance ≤
      (inferInstance : MeasurableSpace ℝ) := measurable_const.comap_le
  have heval : ∀ θ : ℝ, θ = g 0 := fun θ ↦ by
    have h1 : ∫ x : ℝ, id x ∂(gaussianReal θ 1) = θ := integral_id_gaussianReal
    have h2 : ∫ x : ℝ, id x ∂(gaussianReal θ 1) =
        ∫ x : ℝ, (g ∘ fun _ : ℝ ↦ (0 : ℝ)) x ∂(gaussianReal θ 1) := by
      rw [← integral_condExp_eq hm id]; exact integral_congr_ae (hcond θ)
    rw [h1, Function.comp_def, integral_const, probReal_univ, one_smul] at h2; exact h2
  have h0 := heval 0; have h1 := heval 1; linarith

end GaussianWitnesses

end ProbabilityTheory
