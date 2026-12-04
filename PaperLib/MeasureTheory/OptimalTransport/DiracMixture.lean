/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Exact Wasserstein Transport Cost Between Finite Mixtures and Dirac Masses

This module establishes the exact additivity of the $p$-th power of the $p$-Wasserstein distance
between a finite probability mixture $\sum_{i} \lambda_i \mu_i$ and a Dirac point mass
$\delta_c$: because any coupling with $\delta_c$ is uniquely determined,
$$W_p\Bigl(\sum_{i} \lambda_i \mu_i, \delta_c\Bigr)^p
  = \sum_{i} \lambda_i \, W_p(\mu_i, \delta_c)^p$$
for every finite exponent $p \in (0, \infty)$ on arbitrary weak extended pseudometric spaces.
Specializing to $p = 2$ on real normed spaces expresses the squared 2-Wasserstein distance to
$\delta_c$ as the weighted sum of component second moments $\int \|x - c\|^2 \, d\mu_i(x)$, and
for finite multivariate Gaussian mixtures $\sum_{i} \lambda_i \mathcal{N}(m_i, \Sigma_i)$ with
positive semidefinite component covariances yields the closed-form formula
$\sum_{i} \lambda_i (\|m_i - c\|^2 + \mathrm{tr}(\Sigma_i))$.

## Main declarations

- **General $L^p$ finite mixture to Dirac identity**:
  `MeasureTheory.wassersteinEDist_finiteMixtureMeasure_dirac_rpow`,
  `MeasureTheory.wassersteinEDist_finiteMixtureMeasure_dirac`,
  `MeasureTheory.toReal_wassersteinEDist_finiteMixtureMeasure_dirac_rpow`.
- **Quadratic ($p = 2$) normed and multivariate Gaussian mixture formulas**:
  `MeasureTheory.toReal_wassersteinEDist_two_finiteMixtureMeasure_dirac_sq`,
  `MeasureTheory.toReal_wassersteinEDist_two_finiteMixtureMeasure_dirac_sq_eq_integral`,
  `MeasureTheory.toReal_wassersteinEDist_two_multivariateGaussianMixture_dirac_sq`,
  `MeasureTheory.toReal_wassersteinEDist_two_multivariateGaussianMixture_dirac_sq_trace`.
- **Non-vacuity and sharpness witnesses**:
  `MeasureTheory.wassersteinEDist_two_dirac_mixture_strict_gap_real`,
  `MeasureTheory.wassersteinEDist_two_multivariateGaussianMixture_dirac_rankOne_fin_two`.
-/

public section

noncomputable section

open Convexity ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section GeneralDiracMixture

variable {X : Type*} {κ : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [WeakPseudoEMetricSpace X] [Fintype κ]

/-- Exact $p$-th power additivity of the extended $p$-Wasserstein distance between a finite
mixture of probability measures and a Dirac point mass $\delta_c$:
$$W_p\Bigl(\sum_{i} \lambda_i \mu_i, \delta_c\Bigr)^p
  = \sum_{i} \lambda_i \, W_p(\mu_i, \delta_c)^p.$$ -/
theorem wassersteinEDist_finiteMixtureMeasure_dirac_rpow
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (lam : StdSimplex ℝ≥0 κ) (μ : κ → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (c : X) :
    TauCeti.wassersteinEDist p (TauCeti.Probability.finiteMixtureMeasure lam μ) (Measure.dirac c) ^
        p.toReal =
      ∑ i : κ, (lam.weights i : ℝ≥0∞) *
        TauCeti.wassersteinEDist p (μ i) (Measure.dirac c) ^ p.toReal := by
  have hmeas : Measurable fun x : X ↦ edist x c :=
    hd.comp (measurable_id.prodMk measurable_const)
  have hsum (s : Finset κ) (g : X → ℝ≥0∞) :
      ∫⁻ x, g x ∂(∑ i ∈ s, (lam.weights i : ℝ≥0∞) • μ i) =
        ∑ i ∈ s, (lam.weights i : ℝ≥0∞) * ∫⁻ x, g x ∂(μ i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure,
        lintegral_smul_measure, smul_eq_mul, ih]
  rw [TauCeti.wassersteinEDist_dirac_right hd,
    TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hmeas.aemeasurable,
    TauCeti.Probability.finiteMixtureMeasure_def, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.wassersteinEDist_dirac_right hd,
    TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hmeas.aemeasurable]

/-- Closed-form $p$-Wasserstein distance between a finite probability mixture and $\delta_c$:
$$W_p\Bigl(\sum_{i} \lambda_i \mu_i, \delta_c\Bigr)
  = \Bigl(\sum_{i} \lambda_i \, W_p(\mu_i, \delta_c)^p\Bigr)^{1/p}.$$ -/
theorem wassersteinEDist_finiteMixtureMeasure_dirac
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (lam : StdSimplex ℝ≥0 κ) (μ : κ → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (c : X) :
    TauCeti.wassersteinEDist p (TauCeti.Probability.finiteMixtureMeasure lam μ) (Measure.dirac c) =
      (∑ i : κ, (lam.weights i : ℝ≥0∞) *
          TauCeti.wassersteinEDist p (μ i) (Measure.dirac c) ^ p.toReal) ^
        (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← wassersteinEDist_finiteMixtureMeasure_dirac_rpow hd hp0 hp lam μ c,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Real-valued $p$-th power additivity of `W_p` between a finite probability mixture and $\delta_c$
when each positively weighted component has finite $p$-Wasserstein distance to $\delta_c$. -/
theorem toReal_wassersteinEDist_finiteMixtureMeasure_dirac_rpow
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (lam : StdSimplex ℝ≥0 κ) (μ : κ → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (c : X)
    (hfin : ∀ i, 0 < lam.weights i → TauCeti.wassersteinEDist p (μ i) (Measure.dirac c) ≠ ∞) :
    (TauCeti.wassersteinEDist p (TauCeti.Probability.finiteMixtureMeasure lam μ)
        (Measure.dirac c)).toReal ^ p.toReal =
      ∑ i : κ, (lam.weights i : ℝ) *
        (TauCeti.wassersteinEDist p (μ i) (Measure.dirac c)).toReal ^ p.toReal := by
  have hterm_ne_top : ∀ i ∈ (Finset.univ : Finset κ),
      (lam.weights i : ℝ≥0∞) *
        TauCeti.wassersteinEDist p (μ i) (Measure.dirac c) ^ p.toReal ≠ ∞ := by
    intro i _
    by_cases hw : lam.weights i = 0
    · simp [hw]
    · have hw_pos : 0 < lam.weights i := pos_iff_ne_zero.mpr hw
      have hpow_ne_top :
          TauCeti.wassersteinEDist p (μ i) (Measure.dirac c) ^ p.toReal ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hfin i hw_pos)
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top hpow_ne_top
  rw [ENNReal.toReal_rpow, wassersteinEDist_finiteMixtureMeasure_dirac_rpow hd hp0 hp lam μ c,
    ENNReal.toReal_sum hterm_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← ENNReal.toReal_rpow]

end GeneralDiracMixture

section NormedAndGaussianDiracMixture

/-- Exact squared 2-Wasserstein additivity for a finite probability mixture on a separable real
normed space when each positively weighted component has finite second moment. -/
theorem toReal_wassersteinEDist_two_finiteMixtureMeasure_dirac_sq
    {E : Type*} {κ : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Fintype κ]
    (lam : StdSimplex ℝ≥0 κ) (μ : κ → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (c : E)
    (hfin : ∀ i, 0 < lam.weights i → MemLp id 2 (μ i)) :
    (TauCeti.wassersteinEDist 2 (TauCeti.Probability.finiteMixtureMeasure lam μ)
        (Measure.dirac c)).toReal ^ 2 =
      ∑ i : κ, (lam.weights i : ℝ) *
        (TauCeti.wassersteinEDist 2 (μ i) (Measure.dirac c)).toReal ^ 2 := by
  have hW_fin : ∀ i, 0 < lam.weights i →
      TauCeti.wassersteinEDist 2 (μ i) (Measure.dirac c) ≠ ∞ := by
    intro i hi
    have hsub : MemLp (fun x : E ↦ x - c) 2 (μ i) := (hfin i hi).sub (memLp_const c)
    have hint : Integrable (fun x : E ↦ ‖x - c‖ ^ 2) (μ i) :=
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
    have hlin_ne_top : ∫⁻ x, edist c x ^ (2 : ℝ≥0∞).toReal ∂(μ i) ≠ ∞ := by
      have hcongr : ∫⁻ x, edist c x ^ (2 : ℝ) ∂(μ i) =
          ∫⁻ x, ENNReal.ofReal (‖x - c‖ ^ 2) ∂(μ i) := by
        refine lintegral_congr fun x ↦ ?_
        rw [edist_comm, edist_dist, dist_eq_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
      rw [ENNReal.toReal_ofNat, hcongr,
        ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_ne_top
    have hfm : TauCeti.HasFiniteMoment 2 (μ i) :=
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        two_ne_zero ENNReal.ofNat_ne_top c (μ i)).mpr hlin_ne_top
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top
      measurable_edist c (μ i)).mp hfm
  have h := toReal_wassersteinEDist_finiteMixtureMeasure_dirac_rpow
    measurable_edist two_ne_zero ENNReal.ofNat_ne_top lam μ c hW_fin
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private theorem toReal_wassersteinEDist_two_dirac_sq_eq_integral
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (ν : Measure E) [IsProbabilityMeasure ν] (c : E)
    (hν : MemLp id 2 ν) :
    (TauCeti.wassersteinEDist 2 ν (Measure.dirac c)).toReal ^ 2 = ∫ x, ‖x - c‖ ^ 2 ∂ν := by
  have hsub : MemLp (fun x : E ↦ x - c) 2 ν := hν.sub (memLp_const c)
  have hint : Integrable (fun x : E ↦ ‖x - c‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hmeas : Measurable fun x : E ↦ edist x c :=
    measurable_edist.comp (measurable_id.prodMk measurable_const)
  have hpow := TauCeti.eLpNorm_rpow_eq_lintegral (p := (2 : ℝ≥0∞)) (μ := ν)
    (f := fun x : E ↦ edist x c) two_ne_zero ENNReal.ofNat_ne_top hmeas.aemeasurable
  rw [ENNReal.toReal_ofNat] at hpow
  have hrpow : TauCeti.wassersteinEDist 2 ν (Measure.dirac c) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x, ‖x - c‖ ^ 2 ∂ν) := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist, hpow,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two]
  have hnonneg : 0 ≤ ∫ x, ‖x - c‖ ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.toReal_rpow, hrpow,
    ENNReal.toReal_ofReal hnonneg]

/-- Weighted second-moment integral representation for the squared 2-Wasserstein distance from a
finite mixture to $\delta_c$:
$$W_2^2\Bigl(\sum_i \lambda_i \mu_i, \delta_c\Bigr)
  = \sum_i \lambda_i \int \|x - c\|^2 \, d\mu_i(x).$$ -/
theorem toReal_wassersteinEDist_two_finiteMixtureMeasure_dirac_sq_eq_integral
    {E : Type*} {κ : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Fintype κ]
    (lam : StdSimplex ℝ≥0 κ) (μ : κ → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (c : E)
    (hfin : ∀ i, 0 < lam.weights i → MemLp id 2 (μ i)) :
    (TauCeti.wassersteinEDist 2 (TauCeti.Probability.finiteMixtureMeasure lam μ)
        (Measure.dirac c)).toReal ^ 2 =
      ∑ i : κ, (lam.weights i : ℝ) * ∫ x, ‖x - c‖ ^ 2 ∂(μ i) := by
  rw [toReal_wassersteinEDist_two_finiteMixtureMeasure_dirac_sq lam μ c hfin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hw : lam.weights i = 0
  · simp [hw]
  · have hi : 0 < lam.weights i := pos_iff_ne_zero.mpr hw
    rw [toReal_wassersteinEDist_two_dirac_sq_eq_integral (μ i) c (hfin i hi)]

/-- Closed-form squared 2-Wasserstein distance from a finite multivariate Gaussian mixture
$\sum_i \lambda_i \mathcal{N}(m_i, \Sigma_i)$ to a Dirac mass $\delta_c$, allowing arbitrary
positive semidefinite (possibly singular) component covariances $\Sigma_i \succeq 0$:
$$W_2^2\Bigl(\sum_i \lambda_i \mathcal{N}(m_i, \Sigma_i), \delta_c\Bigr)
  = \sum_i \lambda_i \bigl(\|m_i - c\|^2 + \mathrm{tr}(\Sigma_i)\bigr).$$ -/
theorem toReal_wassersteinEDist_two_multivariateGaussianMixture_dirac_sq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (lam : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    (hS : ∀ i, 0 < lam.weights i → (S i).PosSemidef) (c : EuclideanSpace ℝ ι) :
    (TauCeti.wassersteinEDist 2
        (TauCeti.Probability.multivariateGaussianMixtureMeasure lam m S)
        (Measure.dirac c)).toReal ^ 2 =
      ∑ i : κ, (lam.weights i : ℝ) * (‖m i - c‖ ^ 2 + (S i).trace) := by
  have hmix : TauCeti.Probability.multivariateGaussianMixtureMeasure lam m S =
      TauCeti.Probability.finiteMixtureMeasure lam fun i ↦ multivariateGaussian (m i) (S i) := by
    rw [TauCeti.Probability.multivariateGaussianMixtureMeasure_def,
      TauCeti.Probability.finiteMixtureMeasure_def]
  rw [hmix, toReal_wassersteinEDist_two_finiteMixtureMeasure_dirac_sq_eq_integral lam
    (fun i ↦ multivariateGaussian (m i) (S i)) c (fun _ _ ↦ IsGaussian.memLp_two_id)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hw : lam.weights i = 0
  · simp [hw]
  · have hi : 0 < lam.weights i := pos_iff_ne_zero.mpr hw
    rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        (multivariateGaussian (m i) (S i)) IsGaussian.memLp_two_id c,
      integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian (m i) (hS i hi)]

/-- Trace form of the squared 2-Wasserstein distance from a finite multivariate Gaussian mixture to
$\delta_c$:
$$W_2^2\Bigl(\sum_i \lambda_i \mathcal{N}(m_i, \Sigma_i), \delta_c\Bigr)
  = \sum_i \lambda_i \, \mathrm{tr}\bigl((m_i - c)(m_i - c)^{\mathsf{T}} + \Sigma_i\bigr).$$ -/
theorem toReal_wassersteinEDist_two_multivariateGaussianMixture_dirac_sq_trace
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (lam : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    (hS : ∀ i, 0 < lam.weights i → (S i).PosSemidef) (c : EuclideanSpace ℝ ι) :
    (TauCeti.wassersteinEDist 2
        (TauCeti.Probability.multivariateGaussianMixtureMeasure lam m S)
        (Measure.dirac c)).toReal ^ 2 =
      ∑ i : κ, (lam.weights i : ℝ) *
        (Matrix.vecMulVec (m i - c).ofLp (m i - c).ofLp + S i).trace := by
  rw [toReal_wassersteinEDist_two_multivariateGaussianMixture_dirac_sq lam m S hS c]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Matrix.trace_add]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs]
  simp only [sq]

end NormedAndGaussianDiracMixture

section SharpnessWitnesses

/-- Sharpness witness on $\mathbb{R}$: the exact additivity against a Dirac target fails strictly
for non-Dirac targets, where only Jensen's convexity inequality holds. Specifically, taking
$\mu_0 = \delta_{-1}$, $\mu_1 = \delta_1$, and $\mu = \nu = \tfrac{1}{2}\delta_{-1} +
\tfrac{1}{2}\delta_1$ yields $W_2^2(\mu, \nu) = 0 < 2 = \tfrac{1}{2} W_2^2(\mu_0, \nu) +
\tfrac{1}{2} W_2^2(\mu_1, \nu)$. -/
theorem wassersteinEDist_two_dirac_mixture_strict_gap_real :
    let lam : StdSimplex ℝ≥0 (Fin 2) :=
      StdSimplex.duple 0 1 (s := (1 / 2 : ℝ≥0)) (t := (1 / 2 : ℝ≥0))
        (by positivity) (by positivity) (by norm_num)
    let μ : Fin 2 → Measure ℝ := ![Measure.dirac (-1), Measure.dirac 1]
    let ν : Measure ℝ := TauCeti.Probability.finiteMixtureMeasure lam μ
    (TauCeti.wassersteinEDist 2 (TauCeti.Probability.finiteMixtureMeasure lam μ) ν).toReal ^ 2 =
        0 ∧
      ∑ i : Fin 2, (lam.weights i : ℝ) *
          (TauCeti.wassersteinEDist 2 (μ i) ν).toReal ^ 2 = 2 ∧
      (TauCeti.wassersteinEDist 2 (TauCeti.Probability.finiteMixtureMeasure lam μ) ν).toReal ^ 2 <
        ∑ i : Fin 2, (lam.weights i : ℝ) *
          (TauCeti.wassersteinEDist 2 (μ i) ν).toReal ^ 2 := by
  intro lam μ ν
  have hleft :
      (TauCeti.wassersteinEDist 2 (TauCeti.Probability.finiteMixtureMeasure lam μ) ν).toReal ^
          2 = 0 := by
    simp [ν]
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure (μ i) := fun i ↦ by
    fin_cases i <;> dsimp [μ] <;> infer_instance
  have hmem : ∀ i : Fin 2, 0 < lam.weights i → MemLp id 2 (μ i) := fun i _ ↦ by
    fin_cases i <;> exact memLp_dirac (by simp)
  have hW0 : (TauCeti.wassersteinEDist 2 (μ 0) ν).toReal ^ 2 = 2 := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist,
      show μ 0 = Measure.dirac (-1 : ℝ) by rfl,
      toReal_wassersteinEDist_two_finiteMixtureMeasure_dirac_sq_eq_integral lam μ (-1) hmem]
    simp [lam, StdSimplex.duple, μ, Fin.sum_univ_two]
    norm_num
  have hW1 : (TauCeti.wassersteinEDist 2 (μ 1) ν).toReal ^ 2 = 2 := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist,
      show μ 1 = Measure.dirac (1 : ℝ) by rfl,
      toReal_wassersteinEDist_two_finiteMixtureMeasure_dirac_sq_eq_integral lam μ 1 hmem]
    simp [lam, StdSimplex.duple, μ, Fin.sum_univ_two]
    norm_num
  have hright : ∑ i : Fin 2, (lam.weights i : ℝ) *
      (TauCeti.wassersteinEDist 2 (μ i) ν).toReal ^ 2 = 2 := by
    simp [lam, StdSimplex.duple, Fin.sum_univ_two, hW0, hW1]
    norm_num
  exact ⟨hleft, hright, by linarith⟩

/-- Concrete two-dimensional multivariate Gaussian mixture witness with a rank-one (singular)
non-diagonal covariance $\Sigma_0 = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ and
non-diagonal PD covariance $\Sigma_1 = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$
against a nonzero target $c = (1, -1)^{\mathsf{T}}$. -/
theorem wassersteinEDist_two_multivariateGaussianMixture_dirac_rankOne_fin_two :
    let lam : StdSimplex ℝ≥0 (Fin 2) :=
      StdSimplex.duple 0 1 (s := (1 / 3 : ℝ≥0)) (t := (2 / 3 : ℝ≥0))
        (by positivity) (by positivity) (by norm_num)
    let m : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]]
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 1], ![1, 1]], Matrix.of ![![2, -1], ![-1, 2]]]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    (∀ i, (S i).PosSemidef) ∧ ¬ (S 0).PosDef ∧
      (TauCeti.wassersteinEDist 2
        (TauCeti.Probability.multivariateGaussianMixtureMeasure lam m S)
        (Measure.dirac c)).toReal ^ 2 = (22 / 3 : ℝ) := by
  intro lam m S c
  have hS0 : (S 0).PosSemidef := by
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    have hL : S 0 = L * Lᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, L, Matrix.mul_apply]
    rw [hL]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  have hS1 : (S 1).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [S]) fun x ↦ ?_
    have hq : star x ⬝ᵥ S 1 *ᵥ x = (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
      simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]; positivity
  have hS : ∀ i, (S i).PosSemidef := fun i ↦ by fin_cases i <;> [exact hS0; exact hS1]
  have hnot : ¬ (S 0).PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![1, -1]) (fun h0 ↦ by
      have h := congrFun h0 0; simp at h)
    simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hpos
  have hval : (TauCeti.wassersteinEDist 2
      (TauCeti.Probability.multivariateGaussianMixtureMeasure lam m S)
      (Measure.dirac c)).toReal ^ 2 = (22 / 3 : ℝ) := by
    rw [toReal_wassersteinEDist_two_multivariateGaussianMixture_dirac_sq lam m S (fun i _ ↦ hS i) c]
    simp [lam, StdSimplex.duple, Fin.sum_univ_two, m, S, c, PiLp.norm_sq_eq_of_L2,
      Matrix.trace]
    norm_num
  exact ⟨hS, hnot, hval⟩

end SharpnessWitnesses

end MeasureTheory

end
