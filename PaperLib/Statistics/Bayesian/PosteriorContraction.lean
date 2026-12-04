module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.ConditionalProbability

/-!
# Bayesian Posterior Probability, KL-Variance Neighborhoods, and Posterior Contraction

This module formalizes Bayesian posterior probabilities on general measurable spaces,
Kullback--Leibler divergence and variance neighborhoods around a data-generating measure `P₀`,
Ghosal--van der Vaart (2017) Lemma 8.1 (evidence lower bound on KL-variance neighborhoods),
Ghosal--van der Vaart (2017) Theorem 8.23 (general posterior contraction via tests, sieves, and
evidence lower bounds), asymptotic posterior contraction filters, a concrete Gaussian location
Bayes contraction witness on `ℝ`, and a sharpness counterexample when the KL prior mass condition
fails.

## Main declarations

* `ProbabilityTheory.bayesPosteriorProb`: Bayesian posterior probability $\Pi(A \mid y)$
  defined via Lebesgue integration of `ENNReal.ofReal (r θ y)`.
* `ProbabilityTheory.klVarianceNeighborhood`: Kullback--Leibler divergence and variance
  neighborhood $B_{\mathrm{KL}}(P_0; \eta_1, \eta_2)$ of parameters $\theta$ with positive
  likelihood ratios, $L^1(P_0)$ and $L^2(P_0)$ log-ratios, $\mathbb{E}_{P_0}[-\log r_\theta] \le
  \eta_1$, and $\mathrm{Var}_{P_0}[-\log r_\theta] \le \eta_2$.
* `ProbabilityTheory.measureReal_evidence_le_of_klVarianceNeighborhood`: Ghosal--van der Vaart
  (2017) Lemma 8.1 bounding the $P_0$-probability of small marginal likelihood (evidence).
* `ProbabilityTheory.integral_bayesPosteriorProb_le_of_test`,
  `ProbabilityTheory.integral_bayesPosteriorProb_le_of_evidence`,
  `ProbabilityTheory.integral_bayesPosteriorProb_le_of_finset_test`,
  `ProbabilityTheory.tendsto_integral_bayesPosteriorProb_zero`: Ghosal--van der Vaart (2017)
  Theorem 8.23 non-asymptotic and asymptotic posterior contraction bounds in full generality.
* `ProbabilityTheory.tendsto_integral_bayesPosteriorProb_gaussianReal`,
  `ProbabilityTheory.integral_bayesPosteriorProb_eq_one_of_compl_null`: concrete Gaussian location
  posterior contraction witness on `ℝ` and sharpness when KL prior mass fails.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section BayesPosteriorProb

variable {Θ 𝓨 : Type*} [MeasurableSpace Θ]

/-- Bayesian posterior probability $\Pi(A \mid y) = \frac{\int_A r(\theta, y)_+ \, \mathrm{d}\Pi}
{\int_\Theta r(\theta, y)_+ \, \mathrm{d}\Pi}$ of a parameter set $A \subseteq \Theta$ given
observation $y \in \mathcal{Y}$, with $0 / 0 = 0$ and $a / \infty = 0$ in `ℝ≥0∞`. -/
noncomputable def bayesPosteriorProb (π : Measure Θ) (r : Θ → 𝓨 → ℝ) (A : Set Θ)
    (y : 𝓨) : ℝ :=
  ((∫⁻ θ in A, ENNReal.ofReal (r θ y) ∂π) / (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π)).toReal

/-- Unfolding equation for `ProbabilityTheory.bayesPosteriorProb`. -/
lemma bayesPosteriorProb_def (π : Measure Θ) (r : Θ → 𝓨 → ℝ) (A : Set Θ) (y : 𝓨) :
    bayesPosteriorProb π r A y =
      ((∫⁻ θ in A, ENNReal.ofReal (r θ y) ∂π) /
        (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π)).toReal :=
  rfl

/-- Posterior probability of the empty set is zero. -/
@[simp, grind =]
lemma bayesPosteriorProb_empty (π : Measure Θ) (r : Θ → 𝓨 → ℝ) (y : 𝓨) :
    bayesPosteriorProb π r ∅ y = 0 := by
  simp [bayesPosteriorProb_def]

/-- Posterior probability under the zero prior measure is zero. -/
@[simp]
lemma bayesPosteriorProb_zero (r : Θ → 𝓨 → ℝ) (A : Set Θ) (y : 𝓨) :
    bayesPosteriorProb (0 : Measure Θ) r A y = 0 := by
  simp [bayesPosteriorProb_def]

/-- Bayesian posterior probability is always nonnegative. -/
lemma bayesPosteriorProb_nonneg (π : Measure Θ) (r : Θ → 𝓨 → ℝ) (A : Set Θ) (y : 𝓨) :
    0 ≤ bayesPosteriorProb π r A y :=
  ENNReal.toReal_nonneg

private lemma lintegral_set_div_lintegral_le_one (π : Measure Θ) (f : Θ → ℝ≥0∞) (A : Set Θ) :
    (∫⁻ θ in A, f θ ∂π) / (∫⁻ θ, f θ ∂π) ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  simpa using lintegral_mono_set (Set.subset_univ A)

/-- Bayesian posterior probability is at most `1`. -/
lemma bayesPosteriorProb_le_one (π : Measure Θ) (r : Θ → 𝓨 → ℝ) (A : Set Θ) (y : 𝓨) :
    bayesPosteriorProb π r A y ≤ 1 := by
  rw [bayesPosteriorProb_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using lintegral_set_div_lintegral_le_one π (fun θ ↦ ENNReal.ofReal (r θ y)) A)

/-- Monotonicity of `ProbabilityTheory.bayesPosteriorProb` in the parameter set $A$. -/
lemma bayesPosteriorProb_mono (π : Measure Θ) (r : Θ → 𝓨 → ℝ) {A₁ A₂ : Set Θ}
    (hA : A₁ ⊆ A₂) (y : 𝓨) :
    bayesPosteriorProb π r A₁ y ≤ bayesPosteriorProb π r A₂ y := by
  rw [bayesPosteriorProb_def, bayesPosteriorProb_def]
  have h_ne_top :
      (∫⁻ θ in A₂, ENNReal.ofReal (r θ y) ∂π) / (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) ≠ ∞ :=
    (lt_of_le_of_lt (lintegral_set_div_lintegral_le_one π _ A₂) ENNReal.one_lt_top).ne
  exact ENNReal.toReal_mono h_ne_top (ENNReal.div_le_div_right (lintegral_mono_set hA) _)

/-- Finite subadditivity of `ProbabilityTheory.bayesPosteriorProb` for a binary union. -/
lemma bayesPosteriorProb_union_le (π : Measure Θ) (r : Θ → 𝓨 → ℝ) (A₁ A₂ : Set Θ) (y : 𝓨) :
    bayesPosteriorProb π r (A₁ ∪ A₂) y ≤
      bayesPosteriorProb π r A₁ y + bayesPosteriorProb π r A₂ y := by
  rw [bayesPosteriorProb_def, bayesPosteriorProb_def, bayesPosteriorProb_def]
  have h_ne_top : ∀ A : Set Θ,
      (∫⁻ θ in A, ENNReal.ofReal (r θ y) ∂π) / (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) ≠ ∞ :=
    fun A ↦ (lt_of_le_of_lt (lintegral_set_div_lintegral_le_one π _ A) ENNReal.one_lt_top).ne
  have h_union :
      (∫⁻ θ in A₁ ∪ A₂, ENNReal.ofReal (r θ y) ∂π) / (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) ≤
      (∫⁻ θ in A₁, ENNReal.ofReal (r θ y) ∂π) / (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) +
      (∫⁻ θ in A₂, ENNReal.ofReal (r θ y) ∂π) / (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) := by
    rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right
      ((lintegral_mono' (Measure.restrict_union_le A₁ A₂) le_rfl).trans_eq
        (lintegral_add_measure _ _ _)) _
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h_ne_top A₁, h_ne_top A₂⟩) h_union).trans_eq
    (ENNReal.toReal_add (h_ne_top A₁) (h_ne_top A₂))

/-- When `θ ↦ r θ y` is nonnegative, `π`-integrable, and has positive integral,
`ProbabilityTheory.bayesPosteriorProb` equals the ratio of Bochner integrals
`(∫ θ in A, r θ y ∂π) / (∫ θ, r θ y ∂π)`. -/
theorem bayesPosteriorProb_eq_integral_div (π : Measure Θ) (r : Θ → 𝓨 → ℝ) (A : Set Θ)
    (y : 𝓨) (h_int : Integrable (fun θ ↦ r θ y) π) (h_nonneg : ∀ θ, 0 ≤ r θ y)
    (h_pos : 0 < ∫ θ, r θ y ∂π) :
    bayesPosteriorProb π r A y = (∫ θ in A, r θ y ∂π) / (∫ θ, r θ y ∂π) := by
  have h_num_nn : 0 ≤ ∫ θ in A, r θ y ∂π := integral_nonneg fun θ ↦ h_nonneg θ
  rw [bayesPosteriorProb_def,
    ← ofReal_integral_eq_lintegral_ofReal h_int.restrict (ae_of_all _ h_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ h_nonneg),
    ← ENNReal.ofReal_div_of_pos h_pos,
    ENNReal.toReal_ofReal (div_nonneg h_num_nn h_pos.le)]

/-- Measurability of `y ↦ bayesPosteriorProb π r A y` when `r` is jointly measurable and `π` is
`σ`-finite. -/
lemma measurable_bayesPosteriorProb [MeasurableSpace 𝓨] {π : Measure Θ} [SFinite π]
    {r : Θ → 𝓨 → ℝ} (hr_meas : Measurable (Function.uncurry r)) (A : Set Θ) :
    Measurable (bayesPosteriorProb π r A) :=
  ((Measurable.lintegral_prod_left (μ := π.restrict A)
      (f := fun θ y ↦ ENNReal.ofReal (r θ y)) hr_meas.ennreal_ofReal).div
    (Measurable.lintegral_prod_left (μ := π)
      (f := fun θ y ↦ ENNReal.ofReal (r θ y)) hr_meas.ennreal_ofReal)).ennreal_toReal

/-- Integrability of `y ↦ bayesPosteriorProb π r A y` against any finite measure `P₀` when
`r` is jointly measurable and `π` is `σ`-finite. -/
lemma integrable_bayesPosteriorProb [MeasurableSpace 𝓨] {π : Measure Θ} [SFinite π]
    {P₀ : Measure 𝓨} [IsFiniteMeasure P₀] {r : Θ → 𝓨 → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) (A : Set Θ) :
    Integrable (bayesPosteriorProb π r A) P₀ :=
  Integrable.of_bound (measurable_bayesPosteriorProb hr_meas A).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (bayesPosteriorProb_nonneg π r A y)]
      exact bayesPosteriorProb_le_one π r A y)

end BayesPosteriorProb

section KLVarianceNeighborhood

variable {Θ 𝓨 : Type*} [MeasurableSpace 𝓨]

/-- Kullback--Leibler divergence and variance neighborhood of parameters `θ : Θ` whose
log-likelihood ratio `-Real.log (r θ ·)` is $L^1(P_0) \cap L^2(P_0)$ with
$\mathbb{E}_{P_0}[-\log r(\theta, \cdot)] \le \eta_1$ and
$\mathrm{Var}_{P_0}[-\log r(\theta, \cdot)] \le \eta_2$, and with $r(\theta, y) > 0$ everywhere. -/
def klVarianceNeighborhood (P₀ : Measure 𝓨) (r : Θ → 𝓨 → ℝ) (η₁ η₂ : ℝ) : Set Θ :=
  {θ : Θ | (∀ y, 0 < r θ y) ∧
    Integrable (fun y ↦ -Real.log (r θ y)) P₀ ∧
    Integrable (fun y ↦ (-Real.log (r θ y)) ^ 2) P₀ ∧
    (∫ y, -Real.log (r θ y) ∂P₀) ≤ η₁ ∧
    Var[fun y ↦ -Real.log (r θ y); P₀] ≤ η₂}

/-- Unfolding equation for `ProbabilityTheory.klVarianceNeighborhood`. -/
lemma klVarianceNeighborhood_def (P₀ : Measure 𝓨) (r : Θ → 𝓨 → ℝ) (η₁ η₂ : ℝ) :
    klVarianceNeighborhood P₀ r η₁ η₂ =
      {θ : Θ | (∀ y, 0 < r θ y) ∧
        Integrable (fun y ↦ -Real.log (r θ y)) P₀ ∧
        Integrable (fun y ↦ (-Real.log (r θ y)) ^ 2) P₀ ∧
        (∫ y, -Real.log (r θ y) ∂P₀) ≤ η₁ ∧
        Var[fun y ↦ -Real.log (r θ y); P₀] ≤ η₂} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.klVarianceNeighborhood`. -/
@[simp, grind =]
lemma mem_klVarianceNeighborhood_iff {P₀ : Measure 𝓨} {r : Θ → 𝓨 → ℝ} {η₁ η₂ : ℝ} {θ : Θ} :
    θ ∈ klVarianceNeighborhood P₀ r η₁ η₂ ↔
      (∀ y, 0 < r θ y) ∧
      Integrable (fun y ↦ -Real.log (r θ y)) P₀ ∧
      Integrable (fun y ↦ (-Real.log (r θ y)) ^ 2) P₀ ∧
      (∫ y, -Real.log (r θ y) ∂P₀) ≤ η₁ ∧
      Var[fun y ↦ -Real.log (r θ y); P₀] ≤ η₂ :=
  Iff.rfl

/-- Monotonicity of `ProbabilityTheory.klVarianceNeighborhood` in `η₁` and `η₂`. -/
lemma klVarianceNeighborhood_mono (P₀ : Measure 𝓨) (r : Θ → 𝓨 → ℝ)
    {η₁ η₁' η₂ η₂' : ℝ} (h₁ : η₁ ≤ η₁') (h₂ : η₂ ≤ η₂') :
    klVarianceNeighborhood P₀ r η₁ η₂ ⊆ klVarianceNeighborhood P₀ r η₁' η₂' := by
  intro θ hθ
  rw [mem_klVarianceNeighborhood_iff] at hθ ⊢
  exact ⟨hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1.trans h₁, hθ.2.2.2.2.trans h₂⟩

end KLVarianceNeighborhood

section Lemma8_1

variable {Θ 𝓨 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓨]

private lemma measurable_lintegral_ofReal (π : Measure Θ) [SFinite π] {r : Θ → 𝓨 → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) :
    Measurable (fun y ↦ ∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) :=
  Measurable.lintegral_prod_left (μ := π)
    (f := fun θ y ↦ ENNReal.ofReal (r θ y)) hr_meas.ennreal_ofReal

/-- Measurability of the small-evidence set `{y | (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) < a}`. -/
lemma measurableSet_evidence_lt (π : Measure Θ) [SFinite π] {r : Θ → 𝓨 → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) (a : ℝ≥0∞) :
    MeasurableSet {y | (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) < a} :=
  measurableSet_lt (measurable_lintegral_ofReal π hr_meas) measurable_const

/-- Measurability of the large-evidence set `{y | a ≤ ∫⁻ θ, ENNReal.ofReal (r θ y) ∂π}`. -/
lemma measurableSet_evidence_le (π : Measure Θ) [SFinite π] {r : Θ → 𝓨 → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) (a : ℝ≥0∞) :
    MeasurableSet {y | a ≤ ∫⁻ θ, ENNReal.ofReal (r θ y) ∂π} :=
  measurableSet_le measurable_const (measurable_lintegral_ofReal π hr_meas)

private lemma integral_neg_log_nonneg_of_lintegral_le_one {P₀ : Measure 𝓨}
    [IsProbabilityMeasure P₀] {f : 𝓨 → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ y, 0 < f y) (hf_log_int : Integrable (fun y ↦ -Real.log (f y)) P₀)
    (h_le : ∫⁻ y, ENNReal.ofReal (f y) ∂P₀ ≤ 1) :
    0 ≤ ∫ y, -Real.log (f y) ∂P₀ := by
  have hf_int : Integrable f P₀ := ⟨hf_meas.aestronglyMeasurable, by
    have h_eq : (fun y ↦ ‖f y‖ₑ) = fun y ↦ ENNReal.ofReal (f y) := by
      ext y; rw [Real.eNorm_of_nonneg (hf_pos y).le]
    rw [HasFiniteIntegral, h_eq]
    exact lt_of_le_of_lt h_le ENNReal.one_lt_top⟩
  have hf_int_le : ∫ y, f y ∂P₀ ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
      ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun y ↦ (hf_pos y).le)]
    exact h_le
  have h_jensen : Real.exp (∫ y, Real.log (f y) ∂P₀) ≤ ∫ y, f y ∂P₀ := by
    have h_int_exp : Integrable (fun y ↦ Real.exp (Real.log (f y))) P₀ :=
      hf_int.congr (ae_of_all _ fun y ↦ (Real.exp_log (hf_pos y)).symm)
    have h_int_log : Integrable (fun y ↦ Real.log (f y)) P₀ :=
      hf_log_int.neg.congr (ae_of_all _ fun _ ↦ neg_neg _)
    calc Real.exp (∫ y, Real.log (f y) ∂P₀)
        ≤ ∫ y, Real.exp (Real.log (f y)) ∂P₀ :=
          convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
            (ae_of_all _ fun _ ↦ Set.mem_univ _) h_int_log h_int_exp
      _ = ∫ y, f y ∂P₀ := integral_congr_ae (ae_of_all _ fun y ↦ Real.exp_log (hf_pos y))
  have h_le_zero : ∫ y, Real.log (f y) ∂P₀ ≤ 0 :=
    Real.exp_le_exp.mp (by simpa only [Real.exp_zero] using h_jensen.trans hf_int_le)
  have h_neg : -∫ y, -Real.log (f y) ∂P₀ = ∫ y, Real.log (f y) ∂P₀ := by
    rw [← integral_neg]; simp
  linarith

private lemma evidence_ge_exp_neg_of_integrable {π : Measure Θ} [IsProbabilityMeasure π]
    {B : Set Θ} (hB_meas : MeasurableSet B) {r : Θ → ℝ} (hr_pos : ∀ θ ∈ B, 0 < r θ)
    (h_int : Integrable (fun θ ↦ -Real.log (r θ)) π[|B]) :
    ENNReal.ofReal (π.real B * Real.exp (-∫ θ, -Real.log (r θ) ∂π[|B])) ≤
      ∫⁻ θ, ENNReal.ofReal (r θ) ∂π := by
  by_cases hB0 : π B = 0
  · simp [measureReal_def, hB0]
  have hπB : IsProbabilityMeasure π[|B] := cond_isProbabilityMeasure hB0
  have hB_ae : ∀ᵐ θ ∂π[|B], θ ∈ B := ae_cond_mem hB_meas
  have h_cond_mul_le : π B * ∫⁻ θ, ENNReal.ofReal (r θ) ∂π[|B] ≤
      ∫⁻ θ, ENNReal.ofReal (r θ) ∂π := by
    calc π B * ∫⁻ θ, ENNReal.ofReal (r θ) ∂π[|B]
        = ∫⁻ θ in B, ENNReal.ofReal (r θ) ∂π := by
          rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel hB0 (measure_ne_top π B), one_mul]
      _ ≤ ∫⁻ θ, ENNReal.ofReal (r θ) ∂π := by
          simpa using lintegral_mono_set (μ := π) (f := fun θ ↦ ENNReal.ofReal (r θ))
            (Set.subset_univ B)
  have h_eq_exp : (fun θ ↦ ENNReal.ofReal (Real.exp (Real.log (r θ)))) =ᵐ[π[|B]]
      fun θ ↦ ENNReal.ofReal (r θ) :=
    hB_ae.mono fun θ hθ ↦ congrArg ENNReal.ofReal (Real.exp_log (hr_pos θ hθ))
  have h_int_log : Integrable (fun θ ↦ Real.log (r θ)) π[|B] :=
    h_int.neg.congr (ae_of_all _ fun _ ↦ neg_neg _)
  by_cases h_exp_int : Integrable (fun θ ↦ Real.exp (Real.log (r θ))) π[|B]
  · have h_jensen : Real.exp (∫ θ, Real.log (r θ) ∂π[|B]) ≤
        ∫ θ, Real.exp (Real.log (r θ)) ∂π[|B] :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ Set.mem_univ _) h_int_log h_exp_int
    have h_neg_int : -∫ θ, -Real.log (r θ) ∂π[|B] = ∫ θ, Real.log (r θ) ∂π[|B] := by
      rw [← integral_neg]; simp
    have h_nn_ae : 0 ≤ᵐ[π[|B]] fun θ ↦ Real.exp (Real.log (r θ)) :=
      ae_of_all _ fun _ ↦ (Real.exp_pos _).le
    have h_lint_eq : ∫⁻ θ, ENNReal.ofReal (r θ) ∂π[|B] =
        ENNReal.ofReal (∫ θ, Real.exp (Real.log (r θ)) ∂π[|B]) := by
      rw [← lintegral_congr_ae h_eq_exp, ← ofReal_integral_eq_lintegral_ofReal h_exp_int h_nn_ae]
    have h_cond_le :
        ENNReal.ofReal (Real.exp (-∫ θ, -Real.log (r θ) ∂π[|B])) ≤
          ∫⁻ θ, ENNReal.ofReal (r θ) ∂π[|B] := by
      rw [h_neg_int, h_lint_eq]
      exact ENNReal.ofReal_le_ofReal h_jensen
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top π B)]
    exact (mul_le_mul' le_rfl h_cond_le).trans h_cond_mul_le
  · have h_lin_top : ∫⁻ θ, ENNReal.ofReal (r θ) ∂π[|B] = ∞ := by
      by_contra h_ne_top
      have h_hasFin : HasFiniteIntegral (fun θ ↦ Real.exp (Real.log (r θ))) π[|B] := by
        have h_enorm : (fun θ ↦ ‖Real.exp (Real.log (r θ))‖ₑ) =
            fun θ ↦ ENNReal.ofReal (Real.exp (Real.log (r θ))) := by
          ext θ; rw [Real.eNorm_of_nonneg (Real.exp_pos _).le]
        rw [HasFiniteIntegral, h_enorm, lintegral_congr_ae h_eq_exp]
        exact lt_top_iff_ne_top.mpr h_ne_top
      exact h_exp_int
        ⟨Real.continuous_exp.comp_aestronglyMeasurable h_int_log.aestronglyMeasurable, h_hasFin⟩
    have h_top : ∫⁻ θ, ENNReal.ofReal (r θ) ∂π = ∞ :=
      top_unique ((by rw [h_lin_top, ENNReal.mul_top hB0] :
        π B * ∫⁻ θ, ENNReal.ofReal (r θ) ∂π[|B] = ∞) ▸ h_cond_mul_le)
    rw [h_top]
    exact le_top

/-- **Ghosal--van der Vaart (2017) Lemma 8.1**: On probability spaces `(Θ, π)` and `(𝓨, P₀)`,
if $B \subseteq \mathrm{klVarianceNeighborhood}(P_0, r, \eta_1, \eta_2)$ is measurable with
$\pi(B) > 0$ and $\int_{\mathcal{Y}} r(\theta, y)_+\,\mathrm{d}P_0(y) \le 1$ for all
$\theta \in B$, then for every $c > 0$,
$$P_0\Bigl(\int_\Theta r(\theta, y)_+\,\mathrm{d}\pi(\theta) < \pi(B)\exp(-\eta_1 - c)\Bigr)
\le \frac{\eta_2}{c^2}.$$ -/
theorem measureReal_evidence_le_of_klVarianceNeighborhood
    {π : Measure Θ} {P₀ : Measure 𝓨} [IsProbabilityMeasure π] [IsProbabilityMeasure P₀]
    {r : Θ → 𝓨 → ℝ} (hr_meas : Measurable (Function.uncurry r))
    {B : Set Θ} (hB_meas : MeasurableSet B) (hB_pos : 0 < π.real B)
    {η₁ η₂ c : ℝ} (hc_pos : 0 < c)
    (hB_sub : B ⊆ klVarianceNeighborhood P₀ r η₁ η₂)
    (h_int_le : ∀ θ ∈ B, ∫⁻ y, ENNReal.ofReal (r θ y) ∂P₀ ≤ 1) :
    P₀.real {y | (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) <
        ENNReal.ofReal (π.real B * Real.exp (-η₁ - c))} ≤
      η₂ / c ^ 2 := by
  have hB_ne_zero : π B ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hB_pos
  let πB : Measure Θ := π[|B]
  have hπB_prob : IsProbabilityMeasure πB := cond_isProbabilityMeasure hB_ne_zero
  have hB_ae : ∀ᵐ θ ∂πB, θ ∈ B := ae_cond_mem hB_meas
  let F : Θ × 𝓨 → ℝ := fun p ↦ -Real.log (r p.1 p.2)
  have hF_meas : Measurable F := (hr_meas.log).neg
  have h_pt_sq_le : ∀ θ ∈ B, ∫ y, (F (θ, y)) ^ 2 ∂P₀ ≤ η₂ + η₁ ^ 2 := by
    intro θ hθ
    obtain ⟨h_pos, h_int1, h_int2, h_kl_le, h_var_le⟩ :=
      (mem_klVarianceNeighborhood_iff).mp (hB_sub hθ)
    have h_memLp : MemLp (fun y ↦ F (θ, y)) 2 P₀ :=
      (memLp_two_iff_integrable_sq h_int1.aestronglyMeasurable).mpr h_int2
    have h_kl_nn : 0 ≤ ∫ y, F (θ, y) ∂P₀ :=
      integral_neg_log_nonneg_of_lintegral_le_one (hr_meas.comp measurable_prodMk_left)
        h_pos h_int1 (h_int_le θ hθ)
    have h_var_eq := variance_eq_sub h_memLp
    dsimp [Pi.pow_def] at h_var_eq
    linarith [sq_le_sq' (by linarith) h_kl_le]
  have hF2_int : Integrable (fun p : Θ × 𝓨 ↦ (F p) ^ 2) (πB.prod P₀) := by
    refine (integrable_prod_iff (hF_meas.pow_const 2).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact hB_ae.mono fun θ hθ ↦ ((mem_klVarianceNeighborhood_iff).mp (hB_sub hθ)).2.2.1
    · refine Integrable.of_bound
        ((hF_meas.pow_const 2).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
        (η₂ + η₁ ^ 2) (hB_ae.mono fun θ hθ ↦ ?_)
      have h_eq : (∫ y, ‖(F (θ, y)) ^ 2‖ ∂P₀) = ∫ y, (F (θ, y)) ^ 2 ∂P₀ :=
        integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (sq_nonneg _))
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h_eq]
      exact h_pt_sq_le θ hθ
  have hF_memLp : MemLp F 2 (πB.prod P₀) :=
    (memLp_two_iff_integrable_sq hF_meas.aestronglyMeasurable).mpr hF2_int
  have hF_int : Integrable F (πB.prod P₀) := hF_memLp.integrable one_le_two
  let m : Θ → ℝ := fun θ ↦ ∫ y, F (θ, y) ∂P₀
  let Z : 𝓨 → ℝ := fun y ↦ ∫ θ, F (θ, y) ∂πB
  have hm_int : Integrable m πB := hF_int.integral_prod_left
  have hZ_int : Integrable Z P₀ := hF_int.integral_prod_right
  have hm_memLp : MemLp m 2 πB := by
    refine (memLp_two_iff_integrable_sq hm_int.aestronglyMeasurable).mpr ?_
    refine Integrable.of_bound (hm_int.aestronglyMeasurable.pow 2) (η₂ + η₁ ^ 2)
      (hB_ae.mono fun θ hθ ↦ ?_)
    obtain ⟨_, h_int1, h_int2, _, _⟩ := (mem_klVarianceNeighborhood_iff).mp (hB_sub hθ)
    have h_memLp : MemLp (fun y ↦ F (θ, y)) 2 P₀ :=
      (memLp_two_iff_integrable_sq h_int1.aestronglyMeasurable).mpr h_int2
    have h_m_sq : (m θ) ^ 2 ≤ ∫ y, (F (θ, y)) ^ 2 ∂P₀ := by
      have h_var_nn : 0 ≤ Var[fun y ↦ F (θ, y); P₀] := variance_nonneg _ _
      have h_var_eq := variance_eq_sub h_memLp
      dsimp [m, Pi.pow_def] at h_var_eq ⊢
      linarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h_m_sq.trans (h_pt_sq_le θ hθ)
  let G : Θ × 𝓨 → ℝ := fun p ↦ F p - m p.1
  have hG2_int : Integrable (fun p : Θ × 𝓨 ↦ (G p) ^ 2) (πB.prod P₀) :=
    (hF_memLp.sub (hm_memLp.comp_fst P₀)).integrable_sq
  have h_EZ_le : ∫ y, Z y ∂P₀ ≤ η₁ := by
    rw [show ∫ y, Z y ∂P₀ = ∫ θ, m θ ∂πB from (integral_integral_swap hF_int).symm]
    calc ∫ θ, m θ ∂πB
        ≤ ∫ _ : Θ, η₁ ∂πB := integral_mono_ae hm_int (integrable_const η₁)
          (hB_ae.mono fun θ hθ ↦ ((mem_klVarianceNeighborhood_iff).mp (hB_sub hθ)).2.2.2.1)
      _ = η₁ := by simp
  have h_ae_diff_sq : ∀ᵐ y ∂P₀, (Z y - ∫ y', Z y' ∂P₀) ^ 2 ≤ ∫ θ, (G (θ, y)) ^ 2 ∂πB := by
    have hμZ_eq : ∫ y', Z y' ∂P₀ = ∫ θ, m θ ∂πB := (integral_integral_swap hF_int).symm
    filter_upwards [hF_int.prod_left_ae, hF2_int.prod_left_ae] with y hy1 hy2
    have hG_y_memLp : MemLp (fun θ ↦ G (θ, y)) 2 πB :=
      ((memLp_two_iff_integrable_sq hy1.aestronglyMeasurable).mpr hy2).sub hm_memLp
    have h_int_Gy : ∫ θ, G (θ, y) ∂πB = Z y - ∫ y', Z y' ∂P₀ := by
      rw [integral_sub hy1 hm_int, hμZ_eq]
    rw [← h_int_Gy]
    have h_var_nn : 0 ≤ Var[fun θ ↦ G (θ, y); πB] := variance_nonneg _ _
    have h_var_eq := variance_eq_sub hG_y_memLp
    dsimp [Pi.pow_def] at h_var_eq
    linarith
  have hZ_sub_sq_int : Integrable (fun y ↦ (Z y - ∫ y', Z y' ∂P₀) ^ 2) P₀ := by
    refine Integrable.mono' hG2_int.integral_prod_right
      ((hZ_int.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)
      (h_ae_diff_sq.mono fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hy
  have hZ_memLp : MemLp Z 2 P₀ := by
    have h_sub : MemLp (fun y ↦ Z y - ∫ y', Z y' ∂P₀) 2 P₀ :=
      (memLp_two_iff_integrable_sq
        (hZ_int.aestronglyMeasurable.sub aestronglyMeasurable_const)).mpr hZ_sub_sq_int
    convert h_sub.add (memLp_const (∫ y', Z y' ∂P₀)) using 1
    ext y; simp
  have h_varZ_le : Var[Z; P₀] ≤ η₂ := by
    rw [variance_eq_integral hZ_int.aestronglyMeasurable.aemeasurable]
    calc ∫ y, (Z y - ∫ y', Z y' ∂P₀) ^ 2 ∂P₀
        ≤ ∫ y, ∫ θ, (G (θ, y)) ^ 2 ∂πB ∂P₀ :=
          integral_mono_ae hZ_sub_sq_int hG2_int.integral_prod_right h_ae_diff_sq
      _ = ∫ θ, ∫ y, (G (θ, y)) ^ 2 ∂P₀ ∂πB := (integral_integral_swap hG2_int).symm
      _ ≤ ∫ _ : Θ, η₂ ∂πB := by
          refine integral_mono_ae hG2_int.integral_prod_left (integrable_const η₂)
            (hB_ae.mono fun θ hθ ↦ ?_)
          have h_int1 := ((mem_klVarianceNeighborhood_iff).mp (hB_sub hθ)).2.1
          have h_var := ((mem_klVarianceNeighborhood_iff).mp (hB_sub hθ)).2.2.2.2
          dsimp only [G, F, m]
          rwa [← variance_eq_integral h_int1.aestronglyMeasurable.aemeasurable]
      _ = η₂ := by simp
  let S_bad : Set 𝓨 := {y | (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) <
      ENNReal.ofReal (π.real B * Real.exp (-η₁ - c))}
  let S_nonint : Set 𝓨 := {y | ¬ Integrable (fun θ ↦ F (θ, y)) πB}
  let S_dev : Set 𝓨 := {y | c ≤ |Z y - ∫ y', Z y' ∂P₀|}
  have hS_sub : S_bad ⊆ S_nonint ∪ S_dev := by
    intro y hy
    by_cases hy_int : Integrable (fun θ ↦ F (θ, y)) πB
    · right
      change c ≤ |Z y - ∫ y', Z y' ∂P₀|
      by_contra h_not
      push Not at h_not
      have hZ_lt : Z y < η₁ + c := by
        linarith [le_abs_self (Z y - ∫ y', Z y' ∂P₀), h_EZ_le]
      have h_mul_lt : π.real B * Real.exp (-η₁ - c) < π.real B * Real.exp (-Z y) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hB_pos
      have h_ev_le := evidence_ge_exp_neg_of_integrable hB_meas
        (fun θ hθ ↦ ((mem_klVarianceNeighborhood_iff).mp (hB_sub hθ)).1 y) hy_int
      have h_lt : ENNReal.ofReal (π.real B * Real.exp (-η₁ - c)) <
          ENNReal.ofReal (π.real B * Real.exp (-Z y)) :=
        (ENNReal.ofReal_lt_ofReal_iff (mul_pos hB_pos (Real.exp_pos _))).mpr h_mul_lt
      exact (lt_of_lt_of_le hy (h_lt.le.trans h_ev_le)).false
    · exact Or.inl hy_int
  have h_meas_le : P₀ S_bad ≤ ENNReal.ofReal (η₂ / c ^ 2) := by
    calc P₀ S_bad
        ≤ P₀ (S_nonint ∪ S_dev) := measure_mono hS_sub
      _ ≤ P₀ S_nonint + P₀ S_dev := measure_union_le _ _
      _ = P₀ S_dev := by rw [ae_iff.mp hF_int.prod_left_ae, zero_add]
      _ ≤ ENNReal.ofReal (Var[Z; P₀] / c ^ 2) := meas_ge_le_variance_div_sq hZ_memLp hc_pos
      _ ≤ ENNReal.ofReal (η₂ / c ^ 2) := by gcongr
  change (P₀ S_bad).toReal ≤ η₂ / c ^ 2
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (by
    obtain ⟨θ, hθ⟩ : B.Nonempty := nonempty_of_measure_ne_zero hB_ne_zero
    exact (variance_nonneg _ _).trans ((mem_klVarianceNeighborhood_iff).mp (hB_sub hθ)).2.2.2.2)
    (sq_nonneg c)) h_meas_le

/-- **Ghosal--van der Vaart (2017) Lemma 8.1** (Bochner integral hypothesis version):
version assuming `Integrable (r θ) P₀` and `∫ y, r θ y ∂P₀ ≤ 1` for `θ ∈ B`. -/
theorem measureReal_evidence_le_of_klVarianceNeighborhood_of_integral
    {π : Measure Θ} {P₀ : Measure 𝓨} [IsProbabilityMeasure π] [IsProbabilityMeasure P₀]
    {r : Θ → 𝓨 → ℝ} (hr_meas : Measurable (Function.uncurry r))
    {B : Set Θ} (hB_meas : MeasurableSet B) (hB_pos : 0 < π.real B)
    {η₁ η₂ c : ℝ} (hc_pos : 0 < c)
    (hB_sub : B ⊆ klVarianceNeighborhood P₀ r η₁ η₂)
    (h_r_int : ∀ θ ∈ B, Integrable (fun y ↦ r θ y) P₀)
    (h_r_le : ∀ θ ∈ B, ∫ y, r θ y ∂P₀ ≤ 1) :
    P₀.real {y | (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) <
        ENNReal.ofReal (π.real B * Real.exp (-η₁ - c))} ≤
      η₂ / c ^ 2 := by
  refine measureReal_evidence_le_of_klVarianceNeighborhood hr_meas hB_meas hB_pos hc_pos hB_sub ?_
  intro θ hθ
  have h_pos := ((mem_klVarianceNeighborhood_iff).mp (hB_sub hθ)).1
  rw [← ofReal_integral_eq_lintegral_ofReal (h_r_int θ hθ) (ae_of_all _ fun y ↦ (h_pos y).le)]
  exact ENNReal.ofReal_le_one.mpr (h_r_le θ hθ)

/-- **Ghosal--van der Vaart (2017) Lemma 8.1** (symmetric radius $c = \eta_1$ corollary):
for $\eta_1 > 0$,
$$P_0\Bigl(\int_\Theta r(\theta, y)_+\,\mathrm{d}\pi(\theta) < \pi(B)\exp(-2\eta_1)\Bigr)
\le \frac{\eta_2}{\eta_1^2}.$$ -/
theorem measureReal_evidence_le_of_klVarianceNeighborhood_self
    {π : Measure Θ} {P₀ : Measure 𝓨} [IsProbabilityMeasure π] [IsProbabilityMeasure P₀]
    {r : Θ → 𝓨 → ℝ} (hr_meas : Measurable (Function.uncurry r))
    {B : Set Θ} (hB_meas : MeasurableSet B) (hB_pos : 0 < π.real B)
    {η₁ η₂ : ℝ} (hη₁_pos : 0 < η₁)
    (hB_sub : B ⊆ klVarianceNeighborhood P₀ r η₁ η₂)
    (h_int_le : ∀ θ ∈ B, ∫⁻ y, ENNReal.ofReal (r θ y) ∂P₀ ≤ 1) :
    P₀.real {y | (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) <
        ENNReal.ofReal (π.real B * Real.exp (-2 * η₁))} ≤
      η₂ / η₁ ^ 2 := by
  have h := measureReal_evidence_le_of_klVarianceNeighborhood hr_meas hB_meas hB_pos hη₁_pos
    hB_sub h_int_le
  rwa [show -η₁ - η₁ = -2 * η₁ from by ring] at h

end Lemma8_1

section Theorem8_23

variable {Θ 𝓨 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓨]

omit [MeasurableSpace 𝓨] in
private lemma bayesPosteriorProb_compl_test_le_ennreal (π : Measure Θ) (r : Θ → 𝓨 → ℝ)
    (A F : Set Θ) (E : Set 𝓨) (φ : 𝓨 → ℝ) (C : ℝ)
    (hφ_mem : ∀ y, φ y ∈ Set.Icc 0 1)
    (h_ev : ∀ y ∈ E, ENNReal.ofReal (Real.exp (-C)) ≤ ∫⁻ θ, ENNReal.ofReal (r θ y) ∂π)
    (y : 𝓨) :
    ENNReal.ofReal (bayesPosteriorProb π r A y) ≤
      ENNReal.ofReal (φ y) + ENNReal.ofReal (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) +
        ENNReal.ofReal (Real.exp C) *
          ((∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π) +
            (∫⁻ θ in A ∩ F, ENNReal.ofReal ((1 - φ y) * r θ y) ∂π)) := by
  have h1mφ_nn : 0 ≤ 1 - φ y := sub_nonneg.mpr (hφ_mem y).2
  by_cases hyE : y ∈ E
  · have h_ev_y := h_ev y hyE
    have h_den_pos : 0 < ∫⁻ θ, ENNReal.ofReal (r θ y) ∂π :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le h_ev_y
    have h_inv_den : (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π)⁻¹ ≤ ENNReal.ofReal (Real.exp C) := by
      calc (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π)⁻¹
          ≤ (ENNReal.ofReal (Real.exp (-C)))⁻¹ := ENNReal.inv_le_inv.mpr h_ev_y
        _ = ENNReal.ofReal (Real.exp C) := by
            rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg, inv_inv]
    have h_split_A : A ⊆ (A \ F) ∪ (A ∩ F) := fun θ hθ ↦
      by_cases (fun h : θ ∈ F ↦ Or.inr ⟨hθ, h⟩) (fun h ↦ Or.inl ⟨hθ, h⟩)
    have h_lint_le :
        ENNReal.ofReal (1 - φ y) * (∫⁻ θ in A, ENNReal.ofReal (r θ y) ∂π) ≤
          (∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π) +
            (∫⁻ θ in A ∩ F, ENNReal.ofReal ((1 - φ y) * r θ y) ∂π) := by
      calc ENNReal.ofReal (1 - φ y) * (∫⁻ θ in A, ENNReal.ofReal (r θ y) ∂π)
          ≤ ENNReal.ofReal (1 - φ y) * ((∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π) +
              (∫⁻ θ in A ∩ F, ENNReal.ofReal (r θ y) ∂π)) := by
            refine mul_le_mul' le_rfl ((lintegral_mono_set h_split_A).trans ?_)
            exact (lintegral_mono' (Measure.restrict_union_le (A \ F) (A ∩ F)) le_rfl).trans_eq
              (lintegral_add_measure _ _ _)
        _ = ENNReal.ofReal (1 - φ y) * (∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π) +
              ENNReal.ofReal (1 - φ y) * (∫⁻ θ in A ∩ F, ENNReal.ofReal (r θ y) ∂π) :=
            mul_add _ _ _
        _ ≤ (∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π) +
              (∫⁻ θ in A ∩ F, ENNReal.ofReal ((1 - φ y) * r θ y) ∂π) := by
            refine add_le_add
              (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by linarith [(hφ_mem y).1]))) ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono fun θ ↦ (ENNReal.ofReal_mul h1mφ_nn).ge
    have h_split :
        ENNReal.ofReal (1 - φ y) * ENNReal.ofReal (bayesPosteriorProb π r A y) ≤
          ENNReal.ofReal (Real.exp C) *
            ((∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π) +
              (∫⁻ θ in A ∩ F, ENNReal.ofReal ((1 - φ y) * r θ y) ∂π)) := by
      by_cases h_den_top : (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) = ∞
      · simp [bayesPosteriorProb_def, h_den_top]
      · have h_post_le : ENNReal.ofReal (bayesPosteriorProb π r A y) ≤
            (∫⁻ θ in A, ENNReal.ofReal (r θ y) ∂π) / (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) := by
          rw [bayesPosteriorProb_def, ENNReal.ofReal_toReal]
          have h_num_lt : (∫⁻ θ in A, ENNReal.ofReal (r θ y) ∂π) < ∞ :=
            lt_of_le_of_lt ((lintegral_mono_set (Set.subset_univ A)).trans_eq (by simp))
              (lt_top_iff_ne_top.mpr h_den_top)
          exact ENNReal.div_ne_top h_num_lt.ne h_den_pos.ne'
        calc ENNReal.ofReal (1 - φ y) * ENNReal.ofReal (bayesPosteriorProb π r A y)
            ≤ ENNReal.ofReal (1 - φ y) *
                ((∫⁻ θ in A, ENNReal.ofReal (r θ y) ∂π) / (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π)) :=
              mul_le_mul' le_rfl h_post_le
          _ = (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π)⁻¹ *
                (ENNReal.ofReal (1 - φ y) * (∫⁻ θ in A, ENNReal.ofReal (r θ y) ∂π)) := by
              rw [div_eq_mul_inv]; ring
          _ ≤ _ := mul_le_mul' h_inv_den h_lint_le
    have h_add_compl :
        bayesPosteriorProb π r A y ≤ φ y + (1 - φ y) * bayesPosteriorProb π r A y := by
      have h_le1 := bayesPosteriorProb_le_one π r A y
      nlinarith [(hφ_mem y).1]
    calc ENNReal.ofReal (bayesPosteriorProb π r A y)
        ≤ ENNReal.ofReal (φ y + (1 - φ y) * bayesPosteriorProb π r A y) :=
          ENNReal.ofReal_le_ofReal h_add_compl
      _ = ENNReal.ofReal (φ y) +
            ENNReal.ofReal (1 - φ y) * ENNReal.ofReal (bayesPosteriorProb π r A y) := by
          rw [ENNReal.ofReal_add (hφ_mem y).1
              (mul_nonneg h1mφ_nn (bayesPosteriorProb_nonneg π r A y)),
            ENNReal.ofReal_mul h1mφ_nn]
      _ ≤ _ := by
          rw [add_assoc]
          gcongr
          exact h_split.trans le_add_self
  · have h_ind : Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y = 1 := indicator_of_mem hyE _
    calc ENNReal.ofReal (bayesPosteriorProb π r A y)
        ≤ 1 := ENNReal.ofReal_le_one.mpr (bayesPosteriorProb_le_one π r A y)
      _ = ENNReal.ofReal (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) := by rw [h_ind, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (φ y) + ENNReal.ofReal (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) := le_add_self
      _ ≤ _ := le_self_add

/-- **Ghosal--van der Vaart (2017) Theorem 8.23**: On probability spaces `(Θ, π)` and `(𝓨, P₀)`,
if $r : \Theta \times \mathcal{Y} \to [0, \infty)$ is jointly measurable, $A, F \subseteq \Theta$
and $E \subseteq \mathcal{Y}$ are measurable, $\varphi : \mathcal{Y} \to [0, 1]$ is measurable, the
evidence satisfies $\int_\Theta r(\theta, y)\,\mathrm{d}\pi(\theta) \ge e^{-C}$ on $E$,
$\int_{\mathcal{Y}} r(\theta, y)\,\mathrm{d}P_0(y) \le 1$ on $A \setminus F$, and
$\int_{\mathcal{Y}} (1 - \varphi(y)) r(\theta, y)\,\mathrm{d}P_0(y) \le \beta$ on $A \cap F$,
then
$$\int_{\mathcal{Y}} \pi(A \mid y)\,\mathrm{d}P_0(y)
\le \int_{\mathcal{Y}} \varphi(y)\,\mathrm{d}P_0(y) + P_0(E^c)
+ e^C\bigl(\pi(A \setminus F) + \beta \pi(A \cap F)\bigr).$$ -/
theorem integral_bayesPosteriorProb_le_of_test
    {π : Measure Θ} {P₀ : Measure 𝓨} [IsProbabilityMeasure π] [IsProbabilityMeasure P₀]
    {r : Θ → 𝓨 → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_nonneg : ∀ θ y, 0 ≤ r θ y)
    {A F : Set Θ} (hA : MeasurableSet A) (hF : MeasurableSet F)
    {E : Set 𝓨} (hE : MeasurableSet E)
    {φ : 𝓨 → ℝ} (hφ_meas : Measurable φ) (hφ_mem : ∀ y, φ y ∈ Set.Icc 0 1)
    {C β : ℝ} (hβ : 0 ≤ β)
    (h_ev : ∀ y ∈ E, ENNReal.ofReal (Real.exp (-C)) ≤ ∫⁻ θ, ENNReal.ofReal (r θ y) ∂π)
    (h_prior_out : ∀ θ ∈ A \ F, ∫⁻ y, ENNReal.ofReal (r θ y) ∂P₀ ≤ 1)
    (h_test_err : ∀ θ ∈ A ∩ F, ∫⁻ y, ENNReal.ofReal ((1 - φ y) * r θ y) ∂P₀ ≤ ENNReal.ofReal β) :
    (∫ y, bayesPosteriorProb π r A y ∂P₀) ≤
      (∫ y, φ y ∂P₀) + P₀.real Eᶜ + Real.exp C * (π.real (A \ F) + β * π.real (A ∩ F)) := by
  have _ := hr_nonneg
  have hφ_int : Integrable φ P₀ := Integrable.of_bound hφ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hφ_mem y).1]; exact (hφ_mem y).2)
  have h_rhs_nn :
      0 ≤ (∫ y, φ y ∂P₀) + P₀.real Eᶜ + Real.exp C * (π.real (A \ F) + β * π.real (A ∩ F)) :=
    add_nonneg (add_nonneg (integral_nonneg fun y ↦ (hφ_mem y).1) measureReal_nonneg)
      (mul_nonneg (Real.exp_pos _).le (add_nonneg measureReal_nonneg
        (mul_nonneg hβ measureReal_nonneg)))
  rw [← ENNReal.ofReal_le_ofReal_iff h_rhs_nn,
    ofReal_integral_eq_lintegral_ofReal (integrable_bayesPosteriorProb hr_meas A)
      (ae_of_all _ (bayesPosteriorProb_nonneg π r A))]
  have h_m1 : Measurable (fun y ↦ ENNReal.ofReal (φ y)) := hφ_meas.ennreal_ofReal
  have h_m2 : Measurable (fun y ↦ ENNReal.ofReal (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y)) :=
    (measurable_const.indicator hE.compl).ennreal_ofReal
  have h_m3 : Measurable (fun y ↦ ∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π) :=
    Measurable.lintegral_prod_left (μ := π.restrict (A \ F))
      (f := fun θ y ↦ ENNReal.ofReal (r θ y)) hr_meas.ennreal_ofReal
  have h_m4 : Measurable (fun y ↦ ∫⁻ θ in A ∩ F, ENNReal.ofReal ((1 - φ y) * r θ y) ∂π) :=
    Measurable.lintegral_prod_left (μ := π.restrict (A ∩ F))
      (f := fun θ y ↦ ENNReal.ofReal ((1 - φ y) * r θ y))
      (((measurable_const.sub hφ_meas).comp measurable_snd).mul hr_meas).ennreal_ofReal
  have h_swap_out : ∫⁻ y, ∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π ∂P₀ ≤ π (A \ F) := by
    rw [lintegral_lintegral_swap (hr_meas.comp measurable_swap).ennreal_ofReal.aemeasurable]
    exact (setLIntegral_mono_ae' (hA.diff hF) (ae_of_all _ h_prior_out)).trans_eq (by simp)
  have h_swap_err : ∫⁻ y, ∫⁻ θ in A ∩ F, ENNReal.ofReal ((1 - φ y) * r θ y) ∂π ∂P₀ ≤
      ENNReal.ofReal β * π (A ∩ F) := by
    have h_meas_prod : AEMeasurable (fun p : 𝓨 × Θ ↦ ENNReal.ofReal ((1 - φ p.1) * r p.2 p.1))
        (P₀.prod (π.restrict (A ∩ F))) :=
      (((measurable_const.sub hφ_meas).comp measurable_fst).mul
        (hr_meas.comp measurable_swap)).ennreal_ofReal.aemeasurable
    rw [lintegral_lintegral_swap h_meas_prod]
    exact (setLIntegral_mono_ae' (hA.inter hF) (ae_of_all _ h_test_err)).trans_eq (by simp)
  have h_ind_eq : ∫⁻ y, ENNReal.ofReal (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) ∂P₀ = P₀ Eᶜ := by
    have h_eq : (fun y ↦ ENNReal.ofReal (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y)) =
        Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : y ∈ Eᶜ <;> simp [hy]
    rw [h_eq, lintegral_indicator hE.compl, setLIntegral_const, one_mul]
  have h_m12 : Measurable (fun y ↦
      ENNReal.ofReal (φ y) + ENNReal.ofReal (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y)) := h_m1.add h_m2
  have h_m34 : Measurable (fun y ↦
      (∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π) +
        (∫⁻ θ in A ∩ F, ENNReal.ofReal ((1 - φ y) * r θ y) ∂π)) := h_m3.add h_m4
  calc ∫⁻ y, ENNReal.ofReal (bayesPosteriorProb π r A y) ∂P₀
      ≤ ∫⁻ y, ENNReal.ofReal (φ y) + ENNReal.ofReal (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) +
          ENNReal.ofReal (Real.exp C) *
            ((∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π) +
              (∫⁻ θ in A ∩ F, ENNReal.ofReal ((1 - φ y) * r θ y) ∂π)) ∂P₀ :=
        lintegral_mono (bayesPosteriorProb_compl_test_le_ennreal π r A F E φ C hφ_mem h_ev)
    _ = (∫⁻ y, ENNReal.ofReal (φ y) ∂P₀) +
          (∫⁻ y, ENNReal.ofReal (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) ∂P₀) +
          ENNReal.ofReal (Real.exp C) *
            ((∫⁻ y, ∫⁻ θ in A \ F, ENNReal.ofReal (r θ y) ∂π ∂P₀) +
              (∫⁻ y, ∫⁻ θ in A ∩ F, ENNReal.ofReal ((1 - φ y) * r θ y) ∂π ∂P₀)) := by
        rw [lintegral_add_left h_m12, lintegral_add_left h_m1,
          lintegral_const_mul _ h_m34, lintegral_add_left h_m3]
    _ ≤ (∫⁻ y, ENNReal.ofReal (φ y) ∂P₀) +
          (∫⁻ y, ENNReal.ofReal (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) y) ∂P₀) +
          ENNReal.ofReal (Real.exp C) * (π (A \ F) + ENNReal.ofReal β * π (A ∩ F)) := by
        gcongr
    _ = ENNReal.ofReal
          ((∫ y, φ y ∂P₀) + P₀.real Eᶜ +
            Real.exp C * (π.real (A \ F) + β * π.real (A ∩ F))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ fun y ↦ (hφ_mem y).1),
          h_ind_eq, ← ofReal_measureReal (s := Eᶜ), ← ofReal_measureReal (s := A \ F),
          ← ofReal_measureReal (s := A ∩ F), ← ENNReal.ofReal_mul hβ,
          ← ENNReal.ofReal_add measureReal_nonneg (mul_nonneg hβ measureReal_nonneg),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (integral_nonneg fun y ↦ (hφ_mem y).1) measureReal_nonneg,
          ← ENNReal.ofReal_add (add_nonneg (integral_nonneg fun y ↦ (hφ_mem y).1)
              measureReal_nonneg)
            (mul_nonneg (Real.exp_pos _).le
              (add_nonneg measureReal_nonneg (mul_nonneg hβ measureReal_nonneg)))]

/-- **Ghosal--van der Vaart (2017) Theorem 8.23** (pure-prior / dimension-recovery
specialization $\varphi \equiv 0$, $F = \emptyset$):
$$\int_{\mathcal{Y}} \pi(A \mid y)\,\mathrm{d}P_0(y) \le P_0(E^c) + e^C \pi(A).$$ -/
theorem integral_bayesPosteriorProb_le_of_evidence
    {π : Measure Θ} {P₀ : Measure 𝓨} [IsProbabilityMeasure π] [IsProbabilityMeasure P₀]
    {r : Θ → 𝓨 → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_nonneg : ∀ θ y, 0 ≤ r θ y)
    {A : Set Θ} (hA : MeasurableSet A)
    {E : Set 𝓨} (hE : MeasurableSet E) {C : ℝ}
    (h_ev : ∀ y ∈ E, ENNReal.ofReal (Real.exp (-C)) ≤ ∫⁻ θ, ENNReal.ofReal (r θ y) ∂π)
    (h_prior : ∀ θ ∈ A, ∫⁻ y, ENNReal.ofReal (r θ y) ∂P₀ ≤ 1) :
    (∫ y, bayesPosteriorProb π r A y ∂P₀) ≤ P₀.real Eᶜ + Real.exp C * π.real A := by
  simpa using integral_bayesPosteriorProb_le_of_test hr_meas hr_nonneg hA MeasurableSet.empty hE
    (φ := fun _ ↦ 0) measurable_const (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (C := C) (β := 0) le_rfl
    h_ev (fun θ hθ ↦ h_prior θ hθ.1) (fun θ hθ ↦ False.elim hθ.2)

/-- **Ghosal--van der Vaart (2017) Theorem 8.23** (finite covering of tests on a sieve):
given a finite family `t : Finset ι` of sets `U i` covering $A \cap F$ and measurable tests
$\varphi_i : \mathcal{Y} \to [0, 1]$ with Type-I error at most $\alpha_1$ and Type-II error
at most $\alpha_2 \ge 0$ on $U_i$, taking the pointwise maximum test $\varphi = \max_{i \in t}
\varphi_i$ yields
$$\int_{\mathcal{Y}} \pi(A \mid y)\,\mathrm{d}P_0(y) \le |t|\alpha_1 + P_0(E^c) +
e^C\bigl(\pi(A \setminus F) + \alpha_2\bigr).$$ -/
theorem integral_bayesPosteriorProb_le_of_finset_test
    {ι : Type*} {π : Measure Θ} {P₀ : Measure 𝓨}
    [IsProbabilityMeasure π] [IsProbabilityMeasure P₀]
    {r : Θ → 𝓨 → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_nonneg : ∀ θ y, 0 ≤ r θ y)
    {A F : Set Θ} (hA : MeasurableSet A) (hF : MeasurableSet F)
    {E : Set 𝓨} (hE : MeasurableSet E)
    {t : Finset ι} {U : ι → Set Θ} (h_cov : A ∩ F ⊆ ⋃ i ∈ t, U i)
    {φ_i : ι → 𝓨 → ℝ} (hφ_meas : ∀ i ∈ t, Measurable (φ_i i))
    (hφ_mem : ∀ i ∈ t, ∀ y, φ_i i y ∈ Set.Icc 0 1)
    {C α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂)
    (h_ev : ∀ y ∈ E, ENNReal.ofReal (Real.exp (-C)) ≤ ∫⁻ θ, ENNReal.ofReal (r θ y) ∂π)
    (h_prior_out : ∀ θ ∈ A \ F, ∫⁻ y, ENNReal.ofReal (r θ y) ∂P₀ ≤ 1)
    (h_type1 : ∀ i ∈ t, ∫ y, φ_i i y ∂P₀ ≤ α₁)
    (h_type2 : ∀ i ∈ t, ∀ θ ∈ U i,
      ∫⁻ y, ENNReal.ofReal ((1 - φ_i i y) * r θ y) ∂P₀ ≤ ENNReal.ofReal α₂) :
    (∫ y, bayesPosteriorProb π r A y ∂P₀) ≤
      (t.card : ℝ) * α₁ + P₀.real Eᶜ + Real.exp C * (π.real (A \ F) + α₂) := by
  classical
  let φ : 𝓨 → ℝ := fun y ↦ if ht : t.Nonempty then t.sup' ht (fun i ↦ φ_i i y) else 0
  have hφ_meas' : Measurable φ := by
    by_cases ht : t.Nonempty
    · have h_eq : φ = t.sup' ht fun i y ↦ φ_i i y := by
        ext y; simp [φ, ht]
      rw [h_eq]
      exact Finset.measurable_sup' ht fun i hi ↦ hφ_meas i hi
    · have h_eq : φ = fun _ ↦ 0 := by
        ext y; simp [φ, ht]
      rw [h_eq]
      exact measurable_const
  have hφ_mem' : ∀ y, φ y ∈ Set.Icc 0 1 := fun y ↦ by
    dsimp [φ]; split_ifs with ht
    · obtain ⟨i₀, hi₀⟩ := id ht
      exact ⟨(hφ_mem i₀ hi₀ y).1.trans (Finset.le_sup' (fun i ↦ φ_i i y) hi₀),
        Finset.sup'_le ht _ fun i hi ↦ (hφ_mem i hi y).2⟩
    · norm_num
  have h_test_err : ∀ θ ∈ A ∩ F,
      ∫⁻ y, ENNReal.ofReal ((1 - φ y) * r θ y) ∂P₀ ≤ ENNReal.ofReal α₂ := by
    intro θ hθ
    have hθ_cov : θ ∈ ⋃ i ∈ t, U i := h_cov hθ
    simp only [Set.mem_iUnion, exists_prop] at hθ_cov
    obtain ⟨i, hi, hθU⟩ := hθ_cov
    have hφ_ge : ∀ y, φ_i i y ≤ φ y := fun y ↦ by
      dsimp [φ]; split_ifs with ht
      · exact Finset.le_sup' (fun j ↦ φ_i j y) hi
      · exact absurd ⟨i, hi⟩ ht
    refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_).trans (h_type2 i hi θ hθU)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hφ_ge y) 1) (hr_nonneg θ y)
  have h_base := integral_bayesPosteriorProb_le_of_test hr_meas hr_nonneg hA hF hE hφ_meas'
    hφ_mem' hα₂ h_ev h_prior_out h_test_err
  have h_φ_int : Integrable φ P₀ := Integrable.of_bound hφ_meas'.aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hφ_mem' y).1]; exact (hφ_mem' y).2)
  have h_φi_int : ∀ i ∈ t, Integrable (φ_i i) P₀ := fun i hi ↦
    Integrable.of_bound (hφ_meas i hi).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hφ_mem i hi y).1]; exact (hφ_mem i hi y).2)
  have h_int_le : ∫ y, φ y ∂P₀ ≤ (t.card : ℝ) * α₁ := by
    calc ∫ y, φ y ∂P₀
        ≤ ∫ y, ∑ i ∈ t, φ_i i y ∂P₀ := by
          refine integral_mono h_φ_int (integrable_finsetSum t h_φi_int) fun y ↦ ?_
          dsimp [φ]; split_ifs with ht
          · exact Finset.sup'_le ht _ fun i hi ↦
              Finset.single_le_sum (fun j hj ↦ (hφ_mem j hj y).1) hi
          · exact Finset.sum_nonneg fun j hj ↦ (hφ_mem j hj y).1
      _ = ∑ i ∈ t, ∫ y, φ_i i y ∂P₀ := integral_finsetSum t h_φi_int
      _ ≤ ∑ _ ∈ t, α₁ := Finset.sum_le_sum h_type1
      _ = (t.card : ℝ) * α₁ := by simp
  have h_AF_le : α₂ * π.real (A ∩ F) ≤ α₂ := by
    simpa using mul_le_mul_of_nonneg_left measureReal_le_one hα₂
  calc (∫ y, bayesPosteriorProb π r A y ∂P₀)
      ≤ (∫ y, φ y ∂P₀) + P₀.real Eᶜ + Real.exp C * (π.real (A \ F) + α₂ * π.real (A ∩ F)) :=
        h_base
    _ ≤ (t.card : ℝ) * α₁ + P₀.real Eᶜ + Real.exp C * (π.real (A \ F) + α₂) := by gcongr

/-- Combined non-asymptotic Ghosal--van der Vaart contraction bound combining Lemma 8.1 and
Theorem 8.23 on a KL-variance neighborhood $B \subseteq \mathrm{klVarianceNeighborhood}(P_0, r,
\eta_1, \eta_2)$. -/
theorem integral_bayesPosteriorProb_le_of_klVarianceNeighborhood_of_test
    {π : Measure Θ} {P₀ : Measure 𝓨} [IsProbabilityMeasure π] [IsProbabilityMeasure P₀]
    {r : Θ → 𝓨 → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr_nonneg : ∀ θ y, 0 ≤ r θ y)
    {A F B : Set Θ} (hA : MeasurableSet A) (hF : MeasurableSet F) (hB : MeasurableSet B)
    (hB_pos : 0 < π.real B) {η₁ η₂ c : ℝ} (hc_pos : 0 < c)
    (hB_sub : B ⊆ klVarianceNeighborhood P₀ r η₁ η₂)
    (hB_int : ∀ θ ∈ B, ∫⁻ y, ENNReal.ofReal (r θ y) ∂P₀ ≤ 1)
    {φ : 𝓨 → ℝ} (hφ_meas : Measurable φ) (hφ_mem : ∀ y, φ y ∈ Set.Icc 0 1)
    {β : ℝ} (hβ : 0 ≤ β)
    (h_prior_out : ∀ θ ∈ A \ F, ∫⁻ y, ENNReal.ofReal (r θ y) ∂P₀ ≤ 1)
    (h_test_err : ∀ θ ∈ A ∩ F, ∫⁻ y, ENNReal.ofReal ((1 - φ y) * r θ y) ∂P₀ ≤ ENNReal.ofReal β) :
    (∫ y, bayesPosteriorProb π r A y ∂P₀) ≤
      (∫ y, φ y ∂P₀) + η₂ / c ^ 2 +
        (Real.exp (η₁ + c) / π.real B) * (π.real (A \ F) + β * π.real (A ∩ F)) := by
  let a := ENNReal.ofReal (π.real B * Real.exp (-η₁ - c))
  let E : Set 𝓨 := {y | a ≤ ∫⁻ θ, ENNReal.ofReal (r θ y) ∂π}
  let C : ℝ := -Real.log (π.real B) + η₁ + c
  have h_exp_negC : Real.exp (-C) = π.real B * Real.exp (-η₁ - c) := by
    rw [show -C = Real.log (π.real B) + (-η₁ - c) from by ring, Real.exp_add,
      Real.exp_log hB_pos]
  have h_exp_C : Real.exp C = Real.exp (η₁ + c) / π.real B := by
    rw [show C = (η₁ + c) + (-Real.log (π.real B)) from by ring, Real.exp_add,
      Real.exp_neg, Real.exp_log hB_pos, div_eq_mul_inv]
  have h_base := integral_bayesPosteriorProb_le_of_test hr_meas hr_nonneg hA hF
    (measurableSet_evidence_le π hr_meas a) hφ_meas hφ_mem hβ
    (fun y hy ↦ by rwa [h_exp_negC]) h_prior_out h_test_err
  have h_lem8_1 := measureReal_evidence_le_of_klVarianceNeighborhood hr_meas hB hB_pos hc_pos
    hB_sub hB_int
  have hEc_eq : Eᶜ = {y | (∫⁻ θ, ENNReal.ofReal (r θ y) ∂π) < a} := by ext y; simp [E]
  rw [hEc_eq, h_exp_C] at h_base
  linarith

/-- **Asymptotic Ghosal--van der Vaart (2017) Theorem 8.23**: along a sequence of priors,
likelihood ratios, alternative events, sieves, evidence events, and tests, if the Type-I test
error, complementary evidence probability, sieve excess mass, and weighted Type-II test error
all tend to `0`, then $\int \pi_n(A_n \mid y)\,\mathrm{d}P_{0,n}(y) \to 0$. -/
theorem tendsto_integral_bayesPosteriorProb_zero
    {Θ 𝓨 : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (𝓨 n)]
    {π : ∀ n, Measure (Θ n)} {P₀ : ∀ n, Measure (𝓨 n)}
    [∀ n, IsProbabilityMeasure (π n)] [∀ n, IsProbabilityMeasure (P₀ n)]
    {r : ∀ n, Θ n → 𝓨 n → ℝ} {A F : ∀ n, Set (Θ n)} {E : ∀ n, Set (𝓨 n)}
    {φ : ∀ n, 𝓨 n → ℝ} {C β : ℕ → ℝ}
    (hr_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (r n)))
    (hr_nonneg : ∀ᶠ n in atTop, ∀ θ y, 0 ≤ r n θ y)
    (hA : ∀ᶠ n in atTop, MeasurableSet (A n)) (hF : ∀ᶠ n in atTop, MeasurableSet (F n))
    (hE : ∀ᶠ n in atTop, MeasurableSet (E n)) (hφ_meas : ∀ᶠ n in atTop, Measurable (φ n))
    (hφ_mem : ∀ᶠ n in atTop, ∀ y, φ n y ∈ Set.Icc 0 1) (hβ : ∀ᶠ n in atTop, 0 ≤ β n)
    (h_ev : ∀ᶠ n in atTop,
      ∀ y ∈ E n, ENNReal.ofReal (Real.exp (-C n)) ≤ ∫⁻ θ, ENNReal.ofReal (r n θ y) ∂(π n))
    (h_prior_out : ∀ᶠ n in atTop,
      ∀ θ ∈ A n \ F n, ∫⁻ y, ENNReal.ofReal (r n θ y) ∂(P₀ n) ≤ 1)
    (h_test_err : ∀ᶠ n in atTop,
      ∀ θ ∈ A n ∩ F n,
        ∫⁻ y, ENNReal.ofReal ((1 - φ n y) * r n θ y) ∂(P₀ n) ≤ ENNReal.ofReal (β n))
    (h_lim_test : Tendsto (fun n ↦ ∫ y, φ n y ∂(P₀ n)) atTop (𝓝 0))
    (h_lim_ev : Tendsto (fun n ↦ (P₀ n).real (E n)ᶜ) atTop (𝓝 0))
    (h_lim_sieve : Tendsto (fun n ↦ Real.exp (C n) * (π n).real (A n \ F n)) atTop (𝓝 0))
    (h_lim_err :
      Tendsto (fun n ↦ Real.exp (C n) * (β n * (π n).real (A n ∩ F n))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ y, bayesPosteriorProb (π n) (r n) (A n) y ∂(P₀ n)) atTop (𝓝 0) := by
  have h_bound : ∀ᶠ n in atTop,
      (∫ y, bayesPosteriorProb (π n) (r n) (A n) y ∂(P₀ n)) ≤
        (∫ y, φ n y ∂(P₀ n)) + (P₀ n).real (E n)ᶜ +
          Real.exp (C n) * (π n).real (A n \ F n) +
          Real.exp (C n) * (β n * (π n).real (A n ∩ F n)) := by
    filter_upwards [hr_meas, hr_nonneg, hA, hF, hE, hφ_meas, hφ_mem, hβ, h_ev, h_prior_out,
      h_test_err] with n hr_m hr_nn hAn hFn hEn hφm hφmem hβn hevn hout herr
    linarith [integral_bayesPosteriorProb_le_of_test hr_m hr_nn hAn hFn hEn hφm hφmem hβn
      hevn hout herr]
  exact squeeze_zero'
    (Eventually.of_forall fun n ↦ integral_nonneg fun y ↦ bayesPosteriorProb_nonneg _ _ _ y)
    h_bound
    (by simpa only [add_zero] using ((h_lim_test.add h_lim_ev).add h_lim_sieve).add h_lim_err)

/-- **Asymptotic Ghosal--van der Vaart (2017) contraction via KL-variance neighborhoods**:
combines Lemma 8.1 and Theorem 8.23 along sequences `(π n, P₀ n, r n, A n, F n, B n, φ n)`. -/
theorem tendsto_integral_bayesPosteriorProb_zero_of_klVarianceNeighborhood
    {Θ 𝓨 : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (𝓨 n)]
    {π : ∀ n, Measure (Θ n)} {P₀ : ∀ n, Measure (𝓨 n)}
    [∀ n, IsProbabilityMeasure (π n)] [∀ n, IsProbabilityMeasure (P₀ n)]
    {r : ∀ n, Θ n → 𝓨 n → ℝ} {A F B : ∀ n, Set (Θ n)} {φ : ∀ n, 𝓨 n → ℝ}
    {η₁ η₂ c β : ℕ → ℝ}
    (hr_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (r n)))
    (hr_nonneg : ∀ᶠ n in atTop, ∀ θ y, 0 ≤ r n θ y)
    (hA : ∀ᶠ n in atTop, MeasurableSet (A n)) (hF : ∀ᶠ n in atTop, MeasurableSet (F n))
    (hB : ∀ᶠ n in atTop, MeasurableSet (B n)) (hB_pos : ∀ᶠ n in atTop, 0 < (π n).real (B n))
    (hc_pos : ∀ᶠ n in atTop, 0 < c n)
    (hB_sub : ∀ᶠ n in atTop, B n ⊆ klVarianceNeighborhood (P₀ n) (r n) (η₁ n) (η₂ n))
    (hB_int : ∀ᶠ n in atTop, ∀ θ ∈ B n, ∫⁻ y, ENNReal.ofReal (r n θ y) ∂(P₀ n) ≤ 1)
    (hφ_meas : ∀ᶠ n in atTop, Measurable (φ n))
    (hφ_mem : ∀ᶠ n in atTop, ∀ y, φ n y ∈ Set.Icc 0 1) (hβ : ∀ᶠ n in atTop, 0 ≤ β n)
    (h_prior_out : ∀ᶠ n in atTop,
      ∀ θ ∈ A n \ F n, ∫⁻ y, ENNReal.ofReal (r n θ y) ∂(P₀ n) ≤ 1)
    (h_test_err : ∀ᶠ n in atTop,
      ∀ θ ∈ A n ∩ F n,
        ∫⁻ y, ENNReal.ofReal ((1 - φ n y) * r n θ y) ∂(P₀ n) ≤ ENNReal.ofReal (β n))
    (h_lim_test : Tendsto (fun n ↦ ∫ y, φ n y ∂(P₀ n)) atTop (𝓝 0))
    (h_lim_kl : Tendsto (fun n ↦ η₂ n / (c n) ^ 2) atTop (𝓝 0))
    (h_lim_sieve :
      Tendsto (fun n ↦ (Real.exp (η₁ n + c n) / (π n).real (B n)) * (π n).real (A n \ F n))
        atTop (𝓝 0))
    (h_lim_err :
      Tendsto
        (fun n ↦
        (Real.exp (η₁ n + c n) / (π n).real (B n)) *
          ((β n) * (π n).real (A n ∩ F n))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ y, bayesPosteriorProb (π n) (r n) (A n) y ∂(P₀ n)) atTop (𝓝 0) := by
  have h_bound : ∀ᶠ n in atTop,
      (∫ y, bayesPosteriorProb (π n) (r n) (A n) y ∂(P₀ n)) ≤
        (∫ y, φ n y ∂(P₀ n)) + η₂ n / (c n) ^ 2 +
          (Real.exp (η₁ n + c n) / (π n).real (B n)) * (π n).real (A n \ F n) +
            (Real.exp (η₁ n + c n) / (π n).real (B n)) *
              ((β n) * (π n).real (A n ∩ F n)) := by
    filter_upwards [hr_meas, hr_nonneg, hA, hF, hB, hB_pos, hc_pos, hB_sub, hB_int, hφ_meas,
      hφ_mem, hβ, h_prior_out, h_test_err] with
      n hr_m hr_nn hAn hFn hBn hBp hcp hBsub hBint hφm hφmem hβn hout herr
    linarith [integral_bayesPosteriorProb_le_of_klVarianceNeighborhood_of_test hr_m hr_nn
      hAn hFn hBn hBp hcp hBsub hBint hφm hφmem hβn hout herr]
  exact squeeze_zero'
    (Eventually.of_forall fun n ↦ integral_nonneg fun y ↦ bayesPosteriorProb_nonneg _ _ _ y)
    h_bound
    (by simpa only [add_zero] using ((h_lim_test.add h_lim_kl).add h_lim_sieve).add h_lim_err)

end Theorem8_23

section GaussianWitnessAndSharpness

private noncomputable def gaussianLocLikelihoodRatio (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) : ℝ :=
  Real.exp (θ * (∑ i : Fin n, y i) - (n : ℝ) * θ ^ 2 / 2)

private lemma gaussianLocLikelihoodRatio_pos (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    0 < gaussianLocLikelihoodRatio n θ y :=
  Real.exp_pos _

private lemma measurable_uncurry_gaussianLocLikelihoodRatio (n : ℕ) :
    Measurable (Function.uncurry (gaussianLocLikelihoodRatio n)) := by
  have h_sum : Measurable (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  exact ((measurable_fst.mul (h_sum.comp measurable_snd)).sub
    ((measurable_const.mul (measurable_fst.pow_const 2)).div_const 2)).exp

private lemma integrable_pi_gaussianReal_exp_linear (n : ℕ) (u : ℝ) :
    Integrable (fun y : Fin n → ℝ ↦ Real.exp (u * ∑ i : Fin n, y i))
      (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) := by
  have h_eq : (fun y : Fin n → ℝ ↦ Real.exp (u * ∑ i : Fin n, y i)) =
      fun y ↦ ∏ i : Fin n, Real.exp (u * y i) := by
    ext y; rw [Finset.mul_sum, Real.exp_sum]
  rw [h_eq]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_gaussianReal u

private lemma integral_pi_gaussianReal_exp_linear (n : ℕ) (u : ℝ) :
    (∫ y : Fin n → ℝ, Real.exp (u * ∑ i : Fin n, y i)
        ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) =
      Real.exp ((n : ℝ) * u ^ 2 / 2) := by
  have h_eq : (fun y : Fin n → ℝ ↦ Real.exp (u * ∑ i : Fin n, y i)) =
      fun y ↦ ∏ i : Fin n, Real.exp (u * y i) := by
    ext y; rw [Finset.mul_sum, Real.exp_sum]
  rw [h_eq, integral_fintype_prod_eq_pow (f := fun z : ℝ ↦ Real.exp (u * z)), Fintype.card_fin]
  have h_mgf : (∫ z : ℝ, Real.exp (u * z) ∂gaussianReal 0 1) = Real.exp (u ^ 2 / 2) := by
    have h := mgf_gaussianReal (μ := 0) (v := 1) (p := gaussianReal 0 1) (X := id) (by simp) u
    simpa [mgf] using h
  rw [h_mgf, ← Real.exp_nat_mul]
  congr 1; ring

private lemma integral_pi_gaussianReal_exp_affine (n : ℕ) (u c : ℝ) :
    (∫ y : Fin n → ℝ, Real.exp (u * (∑ i : Fin n, y i) + c)
        ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) =
      Real.exp ((n : ℝ) * u ^ 2 / 2 + c) := by
  have h_eq : (fun y : Fin n → ℝ ↦ Real.exp (u * (∑ i : Fin n, y i) + c)) =
      fun y ↦ Real.exp c * Real.exp (u * ∑ i : Fin n, y i) := by
    ext y; rw [← Real.exp_add]; ring_nf
  rw [h_eq, integral_const_mul, integral_pi_gaussianReal_exp_linear, ← Real.exp_add]
  congr 1; ring

private lemma integrable_pi_gaussianReal_exp_affine (n : ℕ) (u c : ℝ) :
    Integrable (fun y : Fin n → ℝ ↦ Real.exp (u * (∑ i : Fin n, y i) + c))
      (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) := by
  have h_eq : (fun y : Fin n → ℝ ↦ Real.exp (u * (∑ i : Fin n, y i) + c)) =
      fun y ↦ Real.exp c * Real.exp (u * ∑ i : Fin n, y i) := by
    ext y; rw [← Real.exp_add]; ring_nf
  rw [h_eq]
  exact (integrable_pi_gaussianReal_exp_linear n u).const_mul _

private lemma lintegral_pi_gaussianLocLikelihoodRatio_eq_one (n : ℕ) (θ : ℝ) :
    ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (gaussianLocLikelihoodRatio n θ y)
        ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) = 1 := by
  have h_eq : gaussianLocLikelihoodRatio n θ =
      fun y ↦ Real.exp (θ * (∑ i : Fin n, y i) + -((n : ℝ) * θ ^ 2 / 2)) := by
    ext y; simp [gaussianLocLikelihoodRatio, sub_eq_add_neg]
  rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal (integrable_pi_gaussianReal_exp_affine n θ _)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    integral_pi_gaussianReal_exp_affine]
  simp

private lemma gaussianLoc_mem_klVarianceNeighborhood (n : ℕ) (θ : ℝ) {δ : ℝ} (hθ : |θ| ≤ δ) :
    θ ∈ klVarianceNeighborhood (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))
      (gaussianLocLikelihoodRatio n) ((n : ℝ) * δ ^ 2 / 2) ((n : ℝ) * δ ^ 2) := by
  let μ := gaussianReal (0 : ℝ) 1
  let P₀ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ μ)
  have h_id_memLp : MemLp (fun z : ℝ ↦ z) 2 μ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).ae_eq (ae_of_all _ fun _ ↦ rfl)
  have h_neg_log : (fun y : Fin n → ℝ ↦ -Real.log (gaussianLocLikelihoodRatio n θ y)) =
      fun y ↦ (∑ i : Fin n, (-θ) * y i) + (n : ℝ) * θ ^ 2 / 2 := by
    ext y
    rw [gaussianLocLikelihoodRatio, Real.log_exp, Finset.mul_sum]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  have h_coord_memLp : ∀ i : Fin n, MemLp (fun y : Fin n → ℝ ↦ (-θ) * y i) 2 P₀ := fun i ↦
    (h_id_memLp.const_mul (-θ)).comp_measurePreserving (measurePreserving_eval (fun _ ↦ μ) i)
  have h_sum_memLp : MemLp (fun y : Fin n → ℝ ↦ ∑ i : Fin n, (-θ) * y i) 2 P₀ :=
    memLp_finsetSum Finset.univ fun i _ ↦ h_coord_memLp i
  have h_full_memLp : MemLp (fun y ↦ -Real.log (gaussianLocLikelihoodRatio n θ y)) 2 P₀ := by
    rw [h_neg_log]; exact h_sum_memLp.add (memLp_const _)
  have h_coord_int : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ ↦ (-θ) * y i) P₀ :=
    fun i ↦ (h_coord_memLp i).integrable one_le_two
  have h_coord_mean : ∀ i : Fin n, ∫ y : Fin n → ℝ, (-θ) * y i ∂P₀ = 0 := fun i ↦ by
    rw [integral_const_mul]
    have h_eval : ∫ y : Fin n → ℝ, y i ∂P₀ = ∫ z : ℝ, z ∂μ := by
      have h_map : (P₀.map fun y : Fin n → ℝ ↦ y i) = μ :=
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
      exact (integral_map (μ := P₀)
        (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) i).aemeasurable
        aestronglyMeasurable_id).symm.trans (by rw [h_map]; rfl)
    rw [h_eval, integral_id_gaussianReal, mul_zero]
  have h_mean : (∫ y, -Real.log (gaussianLocLikelihoodRatio n θ y) ∂P₀) = (n : ℝ) * θ ^ 2 / 2 := by
    rw [h_neg_log]
    rw [integral_add (integrable_finsetSum Finset.univ fun i _ ↦ h_coord_int i)
      (integrable_const _), integral_finsetSum _ fun i _ ↦ h_coord_int i]
    simp_rw [h_coord_mean, Finset.sum_const_zero, zero_add]
    simp
  have h_var : Var[fun y ↦ -Real.log (gaussianLocLikelihoodRatio n θ y); P₀] = (n : ℝ) * θ ^ 2 := by
    rw [h_neg_log, variance_add_const h_sum_memLp.aestronglyMeasurable]
    have h_pi := variance_sum_pi (ι := Fin n) (μ := fun _ : Fin n ↦ μ)
      (X := fun _ (z : ℝ) ↦ (-θ) * z) (fun _ ↦ h_id_memLp.const_mul (-θ))
    have h_sum_eq : (∑ i : Fin n, fun y : Fin n → ℝ ↦ (-θ) * y i) =
        fun y ↦ ∑ i : Fin n, (-θ) * y i := by ext y; simp
    rw [← h_sum_eq, h_pi]
    have h_v : Var[fun z : ℝ ↦ (-θ) * z; μ] = θ ^ 2 := by
      rw [variance_const_mul (-θ) (fun z : ℝ ↦ z) μ, variance_fun_id_gaussianReal]
      norm_num
    simp_rw [h_v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hθ2_le : θ ^ 2 ≤ δ ^ 2 := by nlinarith [abs_nonneg θ, abs_le.mp hθ]
  rw [mem_klVarianceNeighborhood_iff]
  refine ⟨gaussianLocLikelihoodRatio_pos n θ, h_full_memLp.integrable one_le_two,
    h_full_memLp.integrable_sq, ?_, ?_⟩
  · rw [h_mean]; nlinarith
  · rw [h_var]; nlinarith

private lemma gaussianLoc_test_bounds {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    let P₀ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
    let φ : (Fin n → ℝ) → ℝ := fun y ↦ if δ / 2 ≤ |∑ i : Fin n, y i| / (n : ℝ) then 1 else 0
    Measurable φ ∧ (∀ y, φ y ∈ Set.Icc 0 1) ∧
      (∫ y, φ y ∂P₀ ≤ 2 * Real.exp (-(n : ℝ) * δ ^ 2 / 8)) ∧
      (∀ θ : ℝ, δ ≤ |θ| →
        ∫⁻ y, ENNReal.ofReal ((1 - φ y) * gaussianLocLikelihoodRatio n θ y) ∂P₀ ≤
          ENNReal.ofReal (Real.exp (-(n : ℝ) * δ ^ 2 / 8))) := by
  intro P₀ φ
  have h_sum_meas : Measurable (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_le measurable_const
      ((continuous_abs.measurable.comp h_sum_meas).div_const _))
      measurable_const measurable_const
  have hφ_mem : ∀ y, φ y ∈ Set.Icc 0 1 := fun y ↦ by dsimp [φ]; split_ifs <;> norm_num
  have h_type1 : ∫ y, φ y ∂P₀ ≤ 2 * Real.exp (-(n : ℝ) * δ ^ 2 / 8) := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hφ0 : ∀ y, φ y = 0 := fun y ↦ by simp [φ]; linarith
      simp [hφ0]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h_pt : ∀ y : Fin n → ℝ,
          φ y ≤ Real.exp (δ / 2 * (∑ i : Fin n, y i) + -((n : ℝ) * δ ^ 2 / 4)) +
            Real.exp (-δ / 2 * (∑ i : Fin n, y i) + -((n : ℝ) * δ ^ 2 / 4)) := by
        intro y; dsimp [φ]; split_ifs with h
        · have h_abs : (n : ℝ) * (δ / 2) ≤ |∑ i : Fin n, y i| := by
            rwa [le_div_iff₀ hn_pos, mul_comm] at h
          rcases le_or_gt 0 (∑ i : Fin n, y i) with h_nn | h_neg
          · rw [abs_of_nonneg h_nn] at h_abs
            have h1 : 1 ≤ Real.exp (δ / 2 * (∑ i : Fin n, y i) + -((n : ℝ) * δ ^ 2 / 4)) :=
              Real.one_le_exp (by nlinarith)
            linarith [Real.exp_pos (-δ / 2 * (∑ i : Fin n, y i) + -((n : ℝ) * δ ^ 2 / 4))]
          · rw [abs_of_neg h_neg] at h_abs
            have h2 : 1 ≤ Real.exp (-δ / 2 * (∑ i : Fin n, y i) + -((n : ℝ) * δ ^ 2 / 4)) :=
              Real.one_le_exp (by nlinarith)
            linarith [Real.exp_pos (δ / 2 * (∑ i : Fin n, y i) + -((n : ℝ) * δ ^ 2 / 4))]
        · positivity
      have hφ_int : Integrable φ P₀ := Integrable.of_bound hφ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hφ_mem y).1]; exact (hφ_mem y).2)
      calc ∫ y, φ y ∂P₀
          ≤ ∫ y, Real.exp (δ / 2 * (∑ i : Fin n, y i) + -((n : ℝ) * δ ^ 2 / 4)) +
              Real.exp (-δ / 2 * (∑ i : Fin n, y i) + -((n : ℝ) * δ ^ 2 / 4)) ∂P₀ :=
            integral_mono hφ_int
              ((integrable_pi_gaussianReal_exp_affine n (δ / 2) _).add
                (integrable_pi_gaussianReal_exp_affine n (-δ / 2) _)) h_pt
        _ = Real.exp ((n : ℝ) * (δ / 2) ^ 2 / 2 + -((n : ℝ) * δ ^ 2 / 4)) +
              Real.exp ((n : ℝ) * (-δ / 2) ^ 2 / 2 + -((n : ℝ) * δ ^ 2 / 4)) := by
            rw [integral_add (integrable_pi_gaussianReal_exp_affine n (δ / 2) _)
                (integrable_pi_gaussianReal_exp_affine n (-δ / 2) _),
              integral_pi_gaussianReal_exp_affine, integral_pi_gaussianReal_exp_affine]
        _ = 2 * Real.exp (-(n : ℝ) * δ ^ 2 / 8) := by
            have h1 : (n : ℝ) * (δ / 2) ^ 2 / 2 + -((n : ℝ) * δ ^ 2 / 4) =
                -(n : ℝ) * δ ^ 2 / 8 := by ring
            have h2 : (n : ℝ) * (-δ / 2) ^ 2 / 2 + -((n : ℝ) * δ ^ 2 / 4) =
                -(n : ℝ) * δ ^ 2 / 8 := by ring
            rw [h1, h2]; ring
  have h_type2 : ∀ θ : ℝ, δ ≤ |θ| →
      ∫⁻ y, ENNReal.ofReal ((1 - φ y) * gaussianLocLikelihoodRatio n θ y) ∂P₀ ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * δ ^ 2 / 8)) := by
    intro θ hθ
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : ∀ y : Fin 0 → ℝ, (1 - φ y) * gaussianLocLikelihoodRatio 0 θ y = 1 := fun y ↦ by
        simp [φ, gaussianLocLikelihoodRatio, show ¬ δ / 2 ≤ 0 by linarith]
      simp [h0]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      let c := (n : ℝ) * (δ * |θ| - 2 * θ ^ 2) / 4
      have h_pt_bound : ∀ y : Fin n → ℝ,
          (1 - φ y) * gaussianLocLikelihoodRatio n θ y ≤
            Real.exp ((θ / 2) * (∑ i : Fin n, y i) + c) := by
        intro y; dsimp [φ]; split_ifs with h
        · rw [sub_self, zero_mul]; exact (Real.exp_pos _).le
        · rw [sub_zero, one_mul, gaussianLocLikelihoodRatio]
          apply Real.exp_le_exp.mpr
          push Not at h
          have h_abs : |∑ i : Fin n, y i| < (n : ℝ) * (δ / 2) :=
            ((div_lt_iff₀ hn_pos).mp h).trans_eq (mul_comm _ _)
          have h_inner : (θ / 2) * (∑ i : Fin n, y i) ≤ (n : ℝ) * (δ * |θ|) / 4 := by
            calc (θ / 2) * (∑ i : Fin n, y i)
                ≤ |(θ / 2) * (∑ i : Fin n, y i)| := le_abs_self _
              _ = (|θ| / 2) * |∑ i : Fin n, y i| := by
                  rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
              _ ≤ (|θ| / 2) * ((n : ℝ) * (δ / 2)) :=
                  mul_le_mul_of_nonneg_left h_abs.le (by positivity)
              _ = (n : ℝ) * (δ * |θ|) / 4 := by ring
          dsimp [c]; linarith
      have h_exp_le : (n : ℝ) * (θ / 2) ^ 2 / 2 + c ≤ -(n : ℝ) * δ ^ 2 / 8 := by
        have h_poly : 2 * δ * |θ| - 3 * θ ^ 2 ≤ -δ ^ 2 := by
          have h1 : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
          rw [h1]; nlinarith
        have hn_nn : 0 ≤ (n : ℝ) / 8 := by positivity
        calc (n : ℝ) * (θ / 2) ^ 2 / 2 + c
            = ((n : ℝ) / 8) * (2 * δ * |θ| - 3 * θ ^ 2) := by dsimp [c]; ring
          _ ≤ ((n : ℝ) / 8) * (-δ ^ 2) := mul_le_mul_of_nonneg_left h_poly hn_nn
          _ = -(n : ℝ) * δ ^ 2 / 8 := by ring
      calc ∫⁻ y, ENNReal.ofReal ((1 - φ y) * gaussianLocLikelihoodRatio n θ y) ∂P₀
          ≤ ∫⁻ y, ENNReal.ofReal (Real.exp ((θ / 2) * (∑ i : Fin n, y i) + c)) ∂P₀ :=
            lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (h_pt_bound y)
        _ = ENNReal.ofReal (Real.exp ((n : ℝ) * (θ / 2) ^ 2 / 2 + c)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal
                (integrable_pi_gaussianReal_exp_affine n (θ / 2) c)
                (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
              integral_pi_gaussianReal_exp_affine]
        _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * δ ^ 2 / 8)) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h_exp_le)
  exact ⟨hφ_meas, hφ_mem, h_type1, h_type2⟩

/-- **Nontrivial intended-domain witness on `ℝ`**: in the Gaussian location model with standard
normal prior $\Pi = \mathcal{N}(0, 1)$, true data-generating distribution
$P_{0, n} = \mathcal{N}(0, 1)^{\otimes n}$, and likelihood ratio
$r_n(\theta, y) = \exp(\theta \sum_{i=1}^n y_i - n\theta^2 / 2)$, for every fixed radius
$\delta > 0$ the expected posterior mass outside $[-\delta, \delta]$ converges to $0$:
$$\int_{\mathbb{R}^n} \Pi(\{\theta : |\theta| \ge \delta\} \mid y)\,
\mathrm{d}\mathcal{N}(0, 1)^{\otimes n}(y) \longrightarrow 0 \qquad (n \to \infty).$$ -/
theorem tendsto_integral_bayesPosteriorProb_gaussianReal {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
        ∫ y : Fin n → ℝ,
          bayesPosteriorProb (gaussianReal 0 1)
            (fun θ y ↦ Real.exp (θ * (∑ i : Fin n, y i) - (n : ℝ) * θ ^ 2 / 2))
            {θ : ℝ | δ ≤ |θ|} y
          ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))
      atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦
      ∫ y : Fin n → ℝ,
        bayesPosteriorProb (gaussianReal 0 1) (gaussianLocLikelihoodRatio n)
          {θ : ℝ | δ ≤ |θ|} y
        ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))
    atTop (𝓝 0)
  let π : Measure ℝ := gaussianReal 0 1
  let P₀ : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let A : Set ℝ := {θ : ℝ | δ ≤ |θ|}
  let ε : ℝ := δ / 4
  have hε_pos : 0 < ε := by positivity
  let B : Set ℝ := {θ : ℝ | |θ| ≤ ε}
  have hB_pos : 0 < π.real B := by
    have h_vol : (0 : ℝ≥0∞) < volume B := by
      refine lt_of_lt_of_le ?_ (measure_mono fun θ (hθ : θ ∈ Set.Icc (-ε) ε) ↦ abs_le.mpr hθ)
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hπB_pos : 0 < π B := by
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
      exact h_vol.ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
    rw [measureReal_def]; exact ENNReal.toReal_pos hπB_pos.ne' (measure_ne_top π B)
  let η₁ : ℕ → ℝ := fun n ↦ (n : ℝ) * ε ^ 2 / 2
  let η₂ : ℕ → ℝ := fun n ↦ (n : ℝ) * ε ^ 2
  let c : ℕ → ℝ := fun n ↦ (n : ℝ) * ε ^ 2 / 2
  let φ : ∀ n, (Fin n → ℝ) → ℝ := fun n y ↦
    if δ / 2 ≤ |∑ i : Fin n, y i| / (n : ℝ) then 1 else 0
  let β : ℕ → ℝ := fun n ↦ Real.exp (-(n : ℝ) * δ ^ 2 / 8)
  have h_test : ∀ n, Measurable (φ n) ∧ (∀ y, φ n y ∈ Set.Icc 0 1) ∧
      (∫ y, φ n y ∂(P₀ n) ≤ 2 * β n) ∧
      (∀ θ ∈ A, ∫⁻ y, ENNReal.ofReal ((1 - φ n y) * gaussianLocLikelihoodRatio n θ y) ∂(P₀ n) ≤
        ENNReal.ofReal (β n)) := fun n ↦ gaussianLoc_test_bounds hδ
  have h_exp_decay :
      ∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * r)) atTop (𝓝 0) :=
    fun r hr ↦ Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (neg_lt_zero.mpr hr)).congr
        fun n ↦ by ring)
  have h_β_lim : Tendsto β atTop (𝓝 0) :=
    (h_exp_decay (δ ^ 2 / 8) (by positivity)).congr fun n ↦ by dsimp [β]; congr 1; ring
  have h_lim_test : Tendsto (fun n ↦ ∫ y, φ n y ∂(P₀ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ integral_nonneg fun y ↦ ((h_test n).2.1 y).1)
      (fun n ↦ (h_test n).2.2.1) (by simpa using h_β_lim.const_mul 2)
  have h_lim_kl : Tendsto (fun n ↦ η₂ n / (c n) ^ 2) atTop (𝓝 0) := by
    have h_eq : ∀ᶠ n : ℕ in atTop, η₂ n / (c n) ^ 2 = (4 / ε ^ 2) * ((n : ℝ)⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [η₂, c]; field_simp; ring
    have h_lim : Tendsto (fun n : ℕ ↦ (4 / ε ^ 2) * ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h_t := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 / ε ^ 2)
      rw [mul_zero] at h_t
      exact h_t.congr fun n ↦ rfl
    exact Filter.Tendsto.congr' (Eventually.mono h_eq fun _ h ↦ h.symm) h_lim
  have h_lim_err :
      Tendsto (fun n ↦ (Real.exp (η₁ n + c n) / π.real B) * (β n * π.real (A ∩ Set.univ)))
        atTop (𝓝 0) := by
    have h_eq : (fun n : ℕ ↦ (Real.exp (η₁ n + c n) / π.real B) * (β n * π.real (A ∩ Set.univ))) =
        fun n : ℕ ↦ (π.real (A ∩ Set.univ) / π.real B) * Real.exp (-(n : ℝ) * (δ ^ 2 / 16)) := by
      ext n; dsimp [η₁, c, β]
      rw [show Real.exp (↑n * ε ^ 2 / 2 + ↑n * ε ^ 2 / 2) / π.real B *
          (Real.exp (-↑n * δ ^ 2 / 8) * π.real (A ∩ univ)) =
          (π.real (A ∩ univ) / π.real B) *
            (Real.exp (↑n * ε ^ 2 / 2 + ↑n * ε ^ 2 / 2) * Real.exp (-↑n * δ ^ 2 / 8)) by ring,
        ← Real.exp_add]
      congr 2; dsimp [ε]; ring
    rw [h_eq]
    simpa using (h_exp_decay (δ ^ 2 / 16) (by positivity)).const_mul _
  exact tendsto_integral_bayesPosteriorProb_zero_of_klVarianceNeighborhood
    (Θ := fun _ ↦ ℝ) (𝓨 := fun n ↦ Fin n → ℝ) (π := fun _ ↦ π) (P₀ := P₀)
    (r := gaussianLocLikelihoodRatio) (A := fun _ ↦ A) (F := fun _ ↦ Set.univ) (B := fun _ ↦ B)
    (φ := φ) (η₁ := η₁) (η₂ := η₂) (c := c) (β := β)
    (Eventually.of_forall measurable_uncurry_gaussianLocLikelihoodRatio)
    (Eventually.of_forall fun n θ y ↦ (gaussianLocLikelihoodRatio_pos n θ y).le)
    (Eventually.of_forall fun _ ↦ measurableSet_le measurable_const continuous_abs.measurable)
    (Eventually.of_forall fun _ ↦ MeasurableSet.univ)
    (Eventually.of_forall fun _ ↦ measurableSet_le continuous_abs.measurable measurable_const)
    (Eventually.of_forall fun _ ↦ hB_pos)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp [c]; positivity)
    (Eventually.of_forall fun n θ hθ ↦ gaussianLoc_mem_klVarianceNeighborhood n θ hθ)
    (Eventually.of_forall fun n θ _ ↦ (lintegral_pi_gaussianLocLikelihoodRatio_eq_one n θ).le)
    (Eventually.of_forall fun n ↦ (h_test n).1)
    (Eventually.of_forall fun n ↦ (h_test n).2.1)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Eventually.of_forall fun _ θ hθ ↦ False.elim (hθ.2 trivial))
    (Eventually.of_forall fun n θ hθ ↦ (h_test n).2.2.2 θ hθ.1)
    h_lim_test h_lim_kl (by simp) h_lim_err

/-- **Sharpness when the KL prior mass condition fails**: if a prior `π` is supported away from
a target parameter region (i.e. `π Aᶜ = 0` for a measurable set `A`) and the likelihood ratio
`r` is everywhere nonnegative and `π`-integrable with `0 < ∫ θ, r θ y ∂π`, then the posterior
assigns probability `1` to `A` for every `y`, so `∫ y, bayesPosteriorProb π r A y ∂P₀ = 1`. -/
theorem integral_bayesPosteriorProb_eq_one_of_compl_null
    {Θ 𝓨 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓨]
    {π : Measure Θ} {P₀ : Measure 𝓨} [IsProbabilityMeasure P₀]
    {r : Θ → 𝓨 → ℝ} {A : Set Θ} (hA : MeasurableSet A) (hπ_null : π Aᶜ = 0)
    (h_int : ∀ y, Integrable (fun θ ↦ r θ y) π) (h_nonneg : ∀ θ y, 0 ≤ r θ y)
    (h_pos : ∀ y, 0 < ∫ θ, r θ y ∂π) :
    (∫ y, bayesPosteriorProb π r A y ∂P₀) = 1 := by
  have h_post_one : ∀ y, bayesPosteriorProb π r A y = 1 := by
    intro y
    rw [bayesPosteriorProb_eq_integral_div π r A y (h_int y) (fun θ ↦ h_nonneg θ y) (h_pos y)]
    have h_eq : (∫ θ in A, r θ y ∂π) = ∫ θ, r θ y ∂π := by
      rw [← integral_add_compl hA (h_int y), Measure.restrict_eq_zero.mpr hπ_null,
        integral_zero_measure, add_zero]
    rw [h_eq, div_self (h_pos y).ne']
  simp [h_post_one]

/-- Concrete Gaussian location sharpness witness on `ℝ`: under the truncated prior
`π = (gaussianReal 0 1)[|{θ : ℝ | 1 ≤ |θ|}]` (which assigns mass `0` to every KL neighborhood
`{θ : ℝ | |θ| ≤ δ}` with `δ < 1` around the true location `0`), the posterior mass on
`{θ : ℝ | 1 ≤ |θ|}` is identically `1` in expectation for every sample size `n`, failing to
contract to `0`. -/
theorem integral_bayesPosteriorProb_gaussianReal_sharpness (n : ℕ) :
    let π : Measure ℝ := (gaussianReal 0 1)[|{θ : ℝ | 1 ≤ |θ|}]
    let P₀ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
    let A : Set ℝ := {θ : ℝ | 1 ≤ |θ|}
    (∀ δ : ℝ, δ < 1 → π {θ : ℝ | |θ| ≤ δ} = 0) ∧
      (∫ y, bayesPosteriorProb π
        (fun θ y ↦ Real.exp (θ * (∑ i : Fin n, y i) - (n : ℝ) * θ ^ 2 / 2)) A y ∂P₀) = 1 := by
  intro π P₀ A
  change (∀ δ : ℝ, δ < 1 → π {θ : ℝ | |θ| ≤ δ} = 0) ∧
    (∫ y, bayesPosteriorProb π (gaussianLocLikelihoodRatio n) A y ∂P₀) = 1
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  have hA_pos : (gaussianReal 0 1) A ≠ 0 := by
    have h_vol : (0 : ℝ≥0∞) < volume (Set.Icc (1 : ℝ) 2) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by norm_num)
    have h_sub : Set.Icc (1 : ℝ) 2 ⊆ A := fun θ hθ ↦ by
      rw [Set.mem_Icc] at hθ; change 1 ≤ |θ|; rw [abs_of_nonneg (by linarith)]; exact hθ.1
    intro h0
    exact h_vol.ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero (measure_mono_null h_sub h0))
  have hπ_prob : IsProbabilityMeasure π := cond_isProbabilityMeasure hA_pos
  have hπ_null : π Aᶜ = 0 := by rw [ProbabilityTheory.cond_apply hA]; simp
  refine ⟨fun δ hδ ↦ measure_mono_null (fun θ hθ ↦ by
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hθ ⊢; linarith) hπ_null, ?_⟩
  have h_int : ∀ y : Fin n → ℝ, Integrable (fun θ ↦ gaussianLocLikelihoodRatio n θ y) π := by
    intro y
    have h_gauss : Integrable (fun θ ↦ gaussianLocLikelihoodRatio n θ y) (gaussianReal 0 1) := by
      have h_eq : (fun θ : ℝ ↦ gaussianLocLikelihoodRatio n θ y) =
          fun θ ↦ Real.exp (-((n : ℝ) * θ ^ 2 / 2)) * Real.exp ((∑ i : Fin n, y i) * θ) := by
        ext θ; rw [gaussianLocLikelihoodRatio, ← Real.exp_add]; congr 1; ring
      rw [h_eq]
      refine (integrable_exp_mul_gaussianReal _).bdd_mul (c := 1)
        ((measurable_const.mul
          (measurable_id.pow_const 2)).div_const 2).neg.exp.aestronglyMeasurable
        (ae_of_all _ fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    simpa [π, ProbabilityTheory.cond] using
      (h_gauss.restrict (s := A)).smul_measure (ENNReal.inv_ne_top.mpr hA_pos)
  have h_pos : ∀ y : Fin n → ℝ, 0 < ∫ θ, gaussianLocLikelihoodRatio n θ y ∂π := by
    intro y; by_contra h_le
    have h_eq0 : ∫ θ, gaussianLocLikelihoodRatio n θ y ∂π = 0 :=
      le_antisymm (not_lt.mp h_le)
        (integral_nonneg fun θ ↦ (gaussianLocLikelihoodRatio_pos n θ y).le)
    rw [integral_eq_zero_iff_of_nonneg
      (fun θ ↦ (gaussianLocLikelihoodRatio_pos n θ y).le) (h_int y)] at h_eq0
    rcases (h_eq0.and (ae_of_all _ fun _ ↦ trivial)).exists with ⟨θ, h0, _⟩
    exact (gaussianLocLikelihoodRatio_pos n θ y).ne' h0
  exact integral_bayesPosteriorProb_eq_one_of_compl_null hA hπ_null h_int
    (fun θ y ↦ (gaussianLocLikelihoodRatio_pos n θ y).le) h_pos

end GaussianWitnessAndSharpness

end ProbabilityTheory
