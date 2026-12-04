/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Bootstrap Multiplicity Weights, Resolvent Moments, and Large-Sample Concentration

This module formalizes the normalized Poisson bootstrap multiplicity weights $W = N / \mu$ for
$N \sim \mathrm{Poisson}(\mu)$, their first two moments and active-sample coverage probability,
and the first- and second-order resolvent functionals
$$
  F_1(\chi, \mu) = \mathbb{E}\!\left[\frac{W}{1 + W \chi}\right], \qquad
  F_2(\chi, \mu) = \mathbb{E}\!\left[\left(\frac{W}{1 + W \chi}\right)^2\right],
$$
together with their integrability, positivity, upper bounds, strict finite-sample Jensen gap
$F_1(\chi, \mu)^2 < F_2(\chi, \mu)$ for $\mu > 0$, non-asymptotic concentration rate
$|F_1(\chi, \mu) - (1 + \chi)^{-1}| \le \mu^{-1/2}$, and large-sample convergence as
$\mu \to \infty$. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `ProbabilityTheory.poissonNormalizedWeight`, `ProbabilityTheory.poissonNormalizedWeight_def`,
  `ProbabilityTheory.poissonNormalizedWeight_apply`: normalized Poisson bootstrap weight
  $W(n) = n / \mu$.
- `ProbabilityTheory.poissonResolventF1`, `ProbabilityTheory.poissonResolventF1_def`,
  `ProbabilityTheory.poissonResolventF2`, `ProbabilityTheory.poissonResolventF2_def`: first- and
  second-order resolvent expectations $F_1(\chi, \mu)$ and $F_2(\chi, \mu)$ under
  $\mathrm{Poisson}(\mu)$.

## Main results

- `ProbabilityTheory.integral_poissonNormalizedWeight`,
  `ProbabilityTheory.variance_poissonNormalizedWeight`,
  `ProbabilityTheory.integral_sq_sub_one_poissonNormalizedWeight`: mean $1$ and variance $\mu^{-1}$
  of the normalized Poisson bootstrap weight for $\mu > 0$.
- `ProbabilityTheory.poissonMeasure_real_pos_set`,
  `ProbabilityTheory.expected_unique_poisson_samples`: active-sample probability
  $\mathbb{P}(N > 0) = 1 - e^{-\mu}$ and expected unique sample fraction $\alpha(1 - e^{-\mu})$.
- `ProbabilityTheory.integrable_poissonResolventF1_integrand`,
  `ProbabilityTheory.integrable_poissonResolventF2_integrand`,
  `ProbabilityTheory.poissonResolventF1_pos`, `ProbabilityTheory.poissonResolventF2_pos`,
  `ProbabilityTheory.poissonResolventF1_le_one`,
  `ProbabilityTheory.sq_poissonResolventF1_le_poissonResolventF2`,
  `ProbabilityTheory.sq_poissonResolventF1_lt_poissonResolventF2`: integrability, positivity,
  unit upper bound, and non-strict/strict Jensen inequalities for $F_1$ and $F_2$.
- `ProbabilityTheory.abs_poissonResolventF1_sub_inv_le`,
  `ProbabilityTheory.tendsto_poissonResolventF1_atTop`,
  `ProbabilityTheory.tendsto_poissonResolventF2_atTop`,
  `ProbabilityTheory.tendsto_poissonResolvent_var_atTop`: quantitative concentration bound and
  large-sample limits $F_1(\chi, \mu) \to (1 + \chi)^{-1}$, $F_2(\chi, \mu) \to (1 + \chi)^{-2}$,
  and $F_2(\chi, \mu) - F_1(\chi, \mu)^2 \to 0$ as $\mu \to \infty$.

## References

- D. M. Mason and M. A. Newton, *A Rank Statistics Approach to the Consistency of a General
  Bootstrap*, Ann. Statist. 20 (1992), 1611–1624, doi:10.1214/aos/1176348787.
- J. Praestgaard and J. A. Wellner, *Exchangeably Weighted Bootstraps of the General Empirical
  Process*, Ann. Probab. 21 (1993), 2053–2086, doi:10.1214/aop/1176989011.
- A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer, 1996, doi:10.1007/978-1-4757-2545-2.
- J. Shao and D. Tu, *The Jackknife and Bootstrap*, Springer, 1995,
  doi:10.1007/978-1-4612-0795-5.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Normalized Poisson bootstrap weights and resolvent functionals -/

/-- The normalized Poisson bootstrap multiplicity weight $W(n) = n / \mu$ associated with a
count $n \in \mathbb{N}$ and rate parameter $\mu \in \mathbb{R}$. -/
@[expose] noncomputable def poissonNormalizedWeight (mu : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / mu

/-- Defining formula for `ProbabilityTheory.poissonNormalizedWeight`. -/
theorem poissonNormalizedWeight_def (mu : ℝ) (n : ℕ) :
    poissonNormalizedWeight mu n = (n : ℝ) / mu :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.poissonNormalizedWeight`. -/
@[simp]
theorem poissonNormalizedWeight_apply (mu : ℝ) (n : ℕ) :
    poissonNormalizedWeight mu n = (n : ℝ) / mu :=
  rfl

/-- The first-order Poisson bootstrap resolvent functional
$F_1(\chi, \mu) = \mathbb{E}[W / (1 + W \chi)]$ for $W(N) = N / \mu$ with
$N \sim \mathrm{Poisson}(\mu)$. -/
@[expose] noncomputable def poissonResolventF1 (chi mu : ℝ) : ℝ :=
  ∫ n : ℕ, ((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) ∂(poissonMeasure mu.toNNReal)

/-- Defining formula for `ProbabilityTheory.poissonResolventF1`. -/
theorem poissonResolventF1_def (chi mu : ℝ) :
    poissonResolventF1 chi mu =
      ∫ n : ℕ, ((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) ∂(poissonMeasure mu.toNNReal) :=
  rfl

/-- The second-order Poisson bootstrap resolvent functional
$F_2(\chi, \mu) = \mathbb{E}[(W / (1 + W \chi))^2]$ for $W(N) = N / \mu$ with
$N \sim \mathrm{Poisson}(\mu)$. -/
@[expose] noncomputable def poissonResolventF2 (chi mu : ℝ) : ℝ :=
  ∫ n : ℕ, (((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi)) ^ 2 ∂(poissonMeasure mu.toNNReal)

/-- Defining formula for `ProbabilityTheory.poissonResolventF2`. -/
theorem poissonResolventF2_def (chi mu : ℝ) :
    poissonResolventF2 chi mu =
      ∫ n : ℕ, (((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi)) ^ 2 ∂(poissonMeasure mu.toNNReal) :=
  rfl

/-! ### Private integrability and probability-measure helpers -/

private lemma integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
  simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one

private lemma integrable_sq_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure r) := by
  have h := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (by norm_num : (0 : ℝ) ≤ 2)
  simpa [Real.rpow_two] using h

private lemma integral_sq_natCast_poissonMeasure (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure r = (r : ℝ) ^ 2 + r := by
  have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure r
  rwa [integral_map (by fun_prop) (by fun_prop)] at h

private lemma integrable_poissonNormalizedWeight (mu : ℝ) :
    Integrable (poissonNormalizedWeight mu) (poissonMeasure mu.toNNReal) := by
  have h : poissonNormalizedWeight mu = fun n : ℕ ↦ (n : ℝ) * mu⁻¹ := by
    ext n
    simp [div_eq_mul_inv]
  rw [h]
  exact (integrable_natCast_poissonMeasure mu.toNNReal).mul_const mu⁻¹

private lemma integrable_sq_poissonNormalizedWeight (mu : ℝ) :
    Integrable (fun n : ℕ ↦ (poissonNormalizedWeight mu n) ^ 2) (poissonMeasure mu.toNNReal) := by
  have h : (fun n : ℕ ↦ (poissonNormalizedWeight mu n) ^ 2) =
      fun n : ℕ ↦ (n : ℝ) ^ 2 * (mu⁻¹) ^ 2 := by
    ext n
    simp [div_eq_mul_inv, mul_pow]
  rw [h]
  exact (integrable_sq_natCast_poissonMeasure mu.toNNReal).mul_const ((mu⁻¹) ^ 2)

private lemma singleton_mul_le_integral {g : ℕ → ℝ} (hg_nonneg : 0 ≤ g)
    {r : ℝ≥0} (hg_int : Integrable g (poissonMeasure r)) (k : ℕ) :
    g k * (poissonMeasure r).real {k} ≤ ∫ n : ℕ, g n ∂poissonMeasure r := by
  calc
    g k * (poissonMeasure r).real {k}
      = ((poissonMeasure r) {k}).toReal • g k := by
          simp [Measure.real, smul_eq_mul, mul_comm]
    _ = ∫ n in ({k} : Set ℕ), g n ∂poissonMeasure r := by
          rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac]
    _ ≤ ∫ n : ℕ, g n ∂poissonMeasure r :=
          setIntegral_le_integral hg_int (Eventually.of_forall hg_nonneg)

private lemma integrable_sq_sub_const {g : ℕ → ℝ} {r : ℝ≥0}
    (hg : Integrable g (poissonMeasure r))
    (hg2 : Integrable (fun n : ℕ ↦ g n ^ 2) (poissonMeasure r)) (c : ℝ) :
    Integrable (fun n : ℕ ↦ (g n - c) ^ 2) (poissonMeasure r) := by
  have hexp : (fun n : ℕ ↦ (g n - c) ^ 2) =
      fun n : ℕ ↦ (g n ^ 2 - 2 * c * g n) + c ^ 2 := by
    ext n
    ring
  rw [hexp]
  exact (hg2.sub (hg.const_mul (2 * c))).add (integrable_const (c ^ 2))

private lemma integral_sq_sub_const {g : ℕ → ℝ} {r : ℝ≥0}
    (hg : Integrable g (poissonMeasure r))
    (hg2 : Integrable (fun n : ℕ ↦ g n ^ 2) (poissonMeasure r)) (c : ℝ) :
    ∫ n : ℕ, (g n - c) ^ 2 ∂poissonMeasure r =
      (∫ n : ℕ, g n ^ 2 ∂poissonMeasure r) -
        2 * c * (∫ n : ℕ, g n ∂poissonMeasure r) + c ^ 2 := by
  have hexp : (fun n : ℕ ↦ (g n - c) ^ 2) =
      fun n : ℕ ↦ (g n ^ 2 - 2 * c * g n) + c ^ 2 := by
    ext n
    ring
  have hlin : Integrable (fun n : ℕ ↦ g n ^ 2 - 2 * c * g n) (poissonMeasure r) :=
    hg2.sub (hg.const_mul (2 * c))
  rw [hexp, integral_add hlin (integrable_const (c ^ 2)),
    integral_sub hg2 (hg.const_mul (2 * c)), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]

private lemma sq_integral_le_integral_sq {g : ℕ → ℝ} {r : ℝ≥0}
    (hg : Integrable g (poissonMeasure r))
    (hg2 : Integrable (fun n : ℕ ↦ g n ^ 2) (poissonMeasure r)) :
    (∫ n : ℕ, g n ∂poissonMeasure r) ^ 2 ≤ ∫ n : ℕ, g n ^ 2 ∂poissonMeasure r := by
  set m : ℝ := ∫ n : ℕ, g n ∂poissonMeasure r
  have hsub : 0 ≤ ∫ n : ℕ, (g n - m) ^ 2 ∂poissonMeasure r :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hlin := integral_sq_sub_const hg hg2 m
  linarith

/-! ### Moments and active-sample probability of normalized Poisson weights -/

/-- For any rate $\mu > 0$, the normalized Poisson bootstrap weight $W(n) = n / \mu$ has
expectation $1$ under $\mathrm{Poisson}(\mu)$. -/
theorem integral_poissonNormalizedWeight {mu : ℝ} (hmu : 0 < mu) :
    ∫ n : ℕ, poissonNormalizedWeight mu n ∂poissonMeasure mu.toNNReal = 1 := by
  have hfn : (fun n : ℕ ↦ poissonNormalizedWeight mu n) = fun n : ℕ ↦ (n : ℝ) * mu⁻¹ := by
    ext n
    simp [div_eq_mul_inv]
  rw [hfn, integral_mul_const, TauCeti.Probability.integral_natCast_poissonMeasure,
    Real.coe_toNNReal mu hmu.le, mul_inv_cancel₀ hmu.ne']

/-- For any rate $\mu > 0$, the normalized Poisson bootstrap weight $W(n) = n / \mu$ has
variance $\mu^{-1}$ under $\mathrm{Poisson}(\mu)$. -/
theorem variance_poissonNormalizedWeight {mu : ℝ} (hmu : 0 < mu) :
    Var[poissonNormalizedWeight mu; poissonMeasure mu.toNNReal] = mu⁻¹ := by
  have hfn : poissonNormalizedWeight mu = fun n : ℕ ↦ (n : ℝ) * mu⁻¹ := by
    ext n
    simp [div_eq_mul_inv]
  rw [hfn, variance_mul_const, TauCeti.Probability.variance_natCast_poissonMeasure,
    Real.coe_toNNReal mu hmu.le]
  field_simp [hmu.ne']

/-- For any rate $\mu > 0$, the second central moment $\mathbb{E}[(W - 1)^2]$ of the normalized
Poisson bootstrap weight equals $\mu^{-1}$. -/
theorem integral_sq_sub_one_poissonNormalizedWeight {mu : ℝ} (hmu : 0 < mu) :
    ∫ n : ℕ, (poissonNormalizedWeight mu n - 1) ^ 2 ∂poissonMeasure mu.toNNReal = mu⁻¹ := by
  have hW : Integrable (poissonNormalizedWeight mu) (poissonMeasure mu.toNNReal) :=
    integrable_poissonNormalizedWeight mu
  have hW2 : Integrable (fun n : ℕ ↦ (poissonNormalizedWeight mu n) ^ 2)
      (poissonMeasure mu.toNNReal) :=
    integrable_sq_poissonNormalizedWeight mu
  have hsq_int : ∫ n : ℕ, (poissonNormalizedWeight mu n) ^ 2 ∂poissonMeasure mu.toNNReal =
      1 + mu⁻¹ := by
    have hfn : (fun n : ℕ ↦ (poissonNormalizedWeight mu n) ^ 2) =
        fun n : ℕ ↦ (n : ℝ) ^ 2 * (mu⁻¹) ^ 2 := by
      ext n
      simp [div_eq_mul_inv, mul_pow]
    rw [hfn, integral_mul_const, integral_sq_natCast_poissonMeasure, Real.coe_toNNReal mu hmu.le]
    field_simp [hmu.ne']
  rw [integral_sq_sub_const hW hW2 1, integral_poissonNormalizedWeight hmu, hsq_int]
  ring

/-- For any rate $\mu \ge 0$, the probability that a $\mathrm{Poisson}(\mu)$ count is strictly
positive equals $1 - e^{-\mu}$. -/
theorem poissonMeasure_real_pos_set {mu : ℝ} (hmu : 0 ≤ mu) :
    (poissonMeasure mu.toNNReal).real {n : ℕ | 0 < n} = 1 - Real.exp (-mu) := by
  have hset : ({n : ℕ | 0 < n} : Set ℕ) = ({0} : Set ℕ)ᶜ := by
    ext n
    simp [Nat.pos_iff_ne_zero]
  rw [hset, Measure.real, prob_compl_eq_one_sub (measurableSet_singleton 0),
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  change 1 - (poissonMeasure mu.toNNReal).real {0} = 1 - Real.exp (-mu)
  rw [TauCeti.Probability.poissonMeasure_real_singleton_zero, Real.coe_toNNReal mu hmu]

/-- For any $\alpha \in \mathbb{R}$ and rate $\mu \ge 0$, multiplying $\alpha$ by the active
Poisson probability $\mathbb{P}(N > 0)$ yields $\alpha (1 - e^{-\mu})$. -/
theorem expected_unique_poisson_samples {alpha mu : ℝ} (hmu : 0 ≤ mu) :
    alpha * (poissonMeasure mu.toNNReal).real {n : ℕ | 0 < n} = alpha * (1 - Real.exp (-mu)) := by
  rw [poissonMeasure_real_pos_set hmu]

/-! ### Integrability, bounds, and Jensen inequalities for resolvent moments -/

private lemma resolventIntegrand_nonneg {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 ≤ mu) (n : ℕ) :
    0 ≤ ((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) := by
  have hw : 0 ≤ (n : ℝ) / mu := by positivity
  exact div_nonneg hw (by linarith [mul_nonneg hw hchi])

private lemma resolventIntegrand_le_weight {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 ≤ mu) (n : ℕ) :
    ((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) ≤ poissonNormalizedWeight mu n := by
  have hw : 0 ≤ (n : ℝ) / mu := by positivity
  have hden : 1 ≤ 1 + ((n : ℝ) / mu) * chi := by linarith [mul_nonneg hw hchi]
  rw [poissonNormalizedWeight_apply]
  exact div_le_self hw hden

/-- For $\chi \ge 0$ and $\mu > 0$, the first-order resolvent integrand
$n \mapsto (n / \mu) / (1 + (n / \mu)\chi)$ is integrable under $\mathrm{Poisson}(\mu)$. -/
theorem integrable_poissonResolventF1_integrand {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 < mu) :
    MeasureTheory.Integrable (fun n : ℕ ↦ ((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi))
      (poissonMeasure mu.toNNReal) := by
  refine (integrable_poissonNormalizedWeight mu).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · fun_prop
  · refine Eventually.of_forall fun n ↦ ?_
    rw [Real.norm_of_nonneg (resolventIntegrand_nonneg hchi hmu.le n)]
    exact resolventIntegrand_le_weight hchi hmu.le n

/-- For $\chi \ge 0$ and $\mu > 0$, the second-order resolvent integrand
$n \mapsto ((n / \mu) / (1 + (n / \mu)\chi))^2$ is integrable under $\mathrm{Poisson}(\mu)$. -/
theorem integrable_poissonResolventF2_integrand {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 < mu) :
    MeasureTheory.Integrable (fun n : ℕ ↦ (((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi)) ^ 2)
      (poissonMeasure mu.toNNReal) := by
  refine (integrable_sq_poissonNormalizedWeight mu).mono'
    (Measurable.aestronglyMeasurable ?_) ?_
  · fun_prop
  · refine Eventually.of_forall fun n ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (resolventIntegrand_nonneg hchi hmu.le n)
      (resolventIntegrand_le_weight hchi hmu.le n) 2

/-- For $\chi \ge 0$ and $\mu > 0$, the first-order Poisson resolvent expectation
$F_1(\chi, \mu)$ is strictly positive. -/
theorem poissonResolventF1_pos {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 < mu) :
    0 < poissonResolventF1 chi mu := by
  rw [poissonResolventF1_def]
  have h1 : 0 < (((1 : ℕ) : ℝ) / mu) / (1 + (((1 : ℕ) : ℝ) / mu) * chi) := by
    have hw1 : 0 < ((1 : ℕ) : ℝ) / mu := by positivity
    exact div_pos hw1 (by linarith [mul_nonneg hw1.le hchi])
  have hp1 : 0 < (poissonMeasure mu.toNNReal).real {1} :=
    poissonMeasure_real_singleton_pos 1 (Real.toNNReal_pos.mpr hmu)
  exact lt_of_lt_of_le (mul_pos h1 hp1)
    (singleton_mul_le_integral (resolventIntegrand_nonneg hchi hmu.le)
      (integrable_poissonResolventF1_integrand hchi hmu) 1)

/-- For $\chi \ge 0$ and $\mu > 0$, the first-order Poisson resolvent expectation satisfies
$F_1(\chi, \mu) \le 1$. -/
theorem poissonResolventF1_le_one {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 < mu) :
    poissonResolventF1 chi mu ≤ 1 := by
  rw [poissonResolventF1_def]
  calc
    ∫ n : ℕ, ((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) ∂poissonMeasure mu.toNNReal
      ≤ ∫ n : ℕ, poissonNormalizedWeight mu n ∂poissonMeasure mu.toNNReal :=
          integral_mono (integrable_poissonResolventF1_integrand hchi hmu)
            (integrable_poissonNormalizedWeight mu)
            (resolventIntegrand_le_weight hchi hmu.le)
    _ = 1 := integral_poissonNormalizedWeight hmu

/-- For $\chi \ge 0$ and $\mu > 0$, Jensen's inequality gives
$F_1(\chi, \mu)^2 \le F_2(\chi, \mu)$. -/
theorem sq_poissonResolventF1_le_poissonResolventF2 {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 < mu) :
    (poissonResolventF1 chi mu) ^ 2 ≤ poissonResolventF2 chi mu := by
  rw [poissonResolventF1_def, poissonResolventF2_def]
  exact sq_integral_le_integral_sq (integrable_poissonResolventF1_integrand hchi hmu)
    (integrable_poissonResolventF2_integrand hchi hmu)

/-- For $\chi \ge 0$ and $\mu > 0$, the second-order Poisson resolvent expectation
$F_2(\chi, \mu)$ is strictly positive. -/
theorem poissonResolventF2_pos {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 < mu) :
    0 < poissonResolventF2 chi mu :=
  lt_of_lt_of_le (sq_pos_of_pos (poissonResolventF1_pos hchi hmu))
    (sq_poissonResolventF1_le_poissonResolventF2 hchi hmu)

/-- For any finite rate $\mu > 0$ and $\chi \ge 0$, strict Jensen inequality holds:
$F_1(\chi, \mu)^2 < F_2(\chi, \mu)$. -/
theorem sq_poissonResolventF1_lt_poissonResolventF2 {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 < mu) :
    (poissonResolventF1 chi mu) ^ 2 < poissonResolventF2 chi mu := by
  set f : ℕ → ℝ := fun n ↦ ((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi)
  set m : ℝ := poissonResolventF1 chi mu
  have hf1 : Integrable f (poissonMeasure mu.toNNReal) :=
    integrable_poissonResolventF1_integrand hchi hmu
  have hf2 : Integrable (fun n : ℕ ↦ f n ^ 2) (poissonMeasure mu.toNNReal) :=
    integrable_poissonResolventF2_integrand hchi hmu
  set g : ℕ → ℝ := fun n ↦ (f n - m) ^ 2
  have hg_int : Integrable g (poissonMeasure mu.toNNReal) :=
    integrable_sq_sub_const hf1 hf2 m
  have hg_integral : ∫ n : ℕ, g n ∂poissonMeasure mu.toNNReal =
      poissonResolventF2 chi mu - m ^ 2 := by
    have hm : ∫ n : ℕ, f n ∂poissonMeasure mu.toNNReal = m := (poissonResolventF1_def chi mu).symm
    have hf2_eq : ∫ n : ℕ, f n ^ 2 ∂poissonMeasure mu.toNNReal = poissonResolventF2 chi mu :=
      (poissonResolventF2_def chi mu).symm
    rw [integral_sq_sub_const hf1 hf2 m, hm, hf2_eq]
    ring
  have hg0 : 0 < g 0 := by
    have hf0 : f 0 = 0 := by simp [f]
    simp only [g, hf0, zero_sub, neg_sq]
    exact sq_pos_of_pos (poissonResolventF1_pos hchi hmu)
  have hp0 : 0 < (poissonMeasure mu.toNNReal).real {0} :=
    poissonMeasure_real_singleton_pos 0 (Real.toNNReal_pos.mpr hmu)
  have hpos : 0 < ∫ n : ℕ, g n ∂poissonMeasure mu.toNNReal :=
    lt_of_lt_of_le (mul_pos hg0 hp0)
      (singleton_mul_le_integral (fun _ ↦ sq_nonneg _) hg_int 0)
  linarith

/-! ### Quantitative concentration bound and large-sample asymptotics -/

private lemma abs_resolvent_integrand_sub_inv_le {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 < mu)
    (n : ℕ) :
    |((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) - (1 + chi)⁻¹| ≤
      |poissonNormalizedWeight mu n - 1| := by
  set u : ℝ := (n : ℝ) / mu
  have hu : 0 ≤ u := by positivity
  have h1 : 1 ≤ 1 + u * chi := by linarith [mul_nonneg hu hchi]
  have h2 : 1 ≤ 1 + chi := by linarith
  have hden_ge : 1 ≤ (1 + u * chi) * (1 + chi) := one_le_mul_of_one_le_of_one_le h1 h2
  have hden_pos : 0 < (1 + u * chi) * (1 + chi) := by linarith
  have hdiff : u / (1 + u * chi) - (1 + chi)⁻¹ = (u - 1) / ((1 + u * chi) * (1 + chi)) := by
    field_simp [show 1 + u * chi ≠ 0 by linarith, show 1 + chi ≠ 0 by linarith]
    ring
  rw [poissonNormalizedWeight_apply, hdiff, abs_div, abs_of_pos hden_pos]
  exact div_le_self (abs_nonneg _) hden_ge

private lemma integral_resolvent_sub_sq_le {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 < mu) :
    ∫ n : ℕ, (((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) - (1 + chi)⁻¹) ^ 2
        ∂poissonMeasure mu.toNNReal ≤ mu⁻¹ := by
  have hf1 := integrable_poissonResolventF1_integrand hchi hmu
  have hf2 := integrable_poissonResolventF2_integrand hchi hmu
  have hlin_int := integrable_sq_sub_const hf1 hf2 (1 + chi)⁻¹
  have hW2_int := integrable_sq_sub_const (integrable_poissonNormalizedWeight mu)
    (integrable_sq_poissonNormalizedWeight mu) 1
  calc
    ∫ n : ℕ, (((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) - (1 + chi)⁻¹) ^ 2
        ∂poissonMeasure mu.toNNReal
      ≤ ∫ n : ℕ, (poissonNormalizedWeight mu n - 1) ^ 2 ∂poissonMeasure mu.toNNReal := by
          refine integral_mono hlin_int hW2_int fun n ↦ ?_
          have hsq := pow_le_pow_left₀ (abs_nonneg _)
            (abs_resolvent_integrand_sub_inv_le hchi hmu n) 2
          simpa only [sq_abs] using hsq
    _ = mu⁻¹ := integral_sq_sub_one_poissonNormalizedWeight hmu

/-- Non-asymptotic concentration inequality: for all $\chi \ge 0$ and $\mu > 0$,
$|F_1(\chi, \mu) - (1 + \chi)^{-1}| \le \sqrt{\mu^{-1}}$. -/
theorem abs_poissonResolventF1_sub_inv_le {chi mu : ℝ} (hchi : 0 ≤ chi) (hmu : 0 < mu) :
    |poissonResolventF1 chi mu - (1 + chi)⁻¹| ≤ Real.sqrt mu⁻¹ := by
  have hf1 := integrable_poissonResolventF1_integrand hchi hmu
  have hc : Integrable (fun _ : ℕ ↦ (1 + chi)⁻¹) (poissonMeasure mu.toNNReal) :=
    integrable_const _
  have hW_sub : Integrable (fun n : ℕ ↦ poissonNormalizedWeight mu n - 1)
      (poissonMeasure mu.toNNReal) :=
    (integrable_poissonNormalizedWeight mu).sub (integrable_const (1 : ℝ))
  -- Step 1: Bound `|F_1(chi, mu) - (1 + chi)⁻¹|` by `∫ |W - 1|`.
  have hsub_eq : poissonResolventF1 chi mu - (1 + chi)⁻¹ =
      ∫ n : ℕ, (((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) - (1 + chi)⁻¹)
        ∂poissonMeasure mu.toNNReal := by
    rw [poissonResolventF1_def, integral_sub hf1 hc, integral_const]
    simp
  have hstep1 : |poissonResolventF1 chi mu - (1 + chi)⁻¹| ≤
      ∫ n : ℕ, |poissonNormalizedWeight mu n - 1| ∂poissonMeasure mu.toNNReal := by
    rw [hsub_eq]
    calc
      |∫ n : ℕ, (((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) - (1 + chi)⁻¹)
          ∂poissonMeasure mu.toNNReal|
        ≤ ∫ n : ℕ, |((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) - (1 + chi)⁻¹|
            ∂poissonMeasure mu.toNNReal := abs_integral_le_integral_abs
      _ ≤ ∫ n : ℕ, |poissonNormalizedWeight mu n - 1| ∂poissonMeasure mu.toNNReal :=
            integral_mono (hf1.sub hc).norm hW_sub.norm
              (abs_resolvent_integrand_sub_inv_le hchi hmu)
  -- Step 2: Apply Jensen `(∫ |W - 1|) ^ 2 ≤ ∫ (W - 1) ^ 2 = mu⁻¹` and take square roots.
  have hsq_bound : (∫ n : ℕ, |poissonNormalizedWeight mu n - 1| ∂poissonMeasure mu.toNNReal) ^ 2 ≤
      mu⁻¹ := by
    have hsq_eq : (fun n : ℕ ↦ |poissonNormalizedWeight mu n - 1| ^ 2) =
        fun n : ℕ ↦ (poissonNormalizedWeight mu n - 1) ^ 2 := by
      ext n
      exact sq_abs _
    have hsq_int : Integrable (fun n : ℕ ↦ |poissonNormalizedWeight mu n - 1| ^ 2)
        (poissonMeasure mu.toNNReal) := by
      rw [hsq_eq]
      exact integrable_sq_sub_const (integrable_poissonNormalizedWeight mu)
        (integrable_sq_poissonNormalizedWeight mu) 1
    calc
      (∫ n : ℕ, |poissonNormalizedWeight mu n - 1| ∂poissonMeasure mu.toNNReal) ^ 2
        ≤ ∫ n : ℕ, |poissonNormalizedWeight mu n - 1| ^ 2 ∂poissonMeasure mu.toNNReal :=
            sq_integral_le_integral_sq hW_sub.norm hsq_int
      _ = ∫ n : ℕ, (poissonNormalizedWeight mu n - 1) ^ 2 ∂poissonMeasure mu.toNNReal := by
            rw [hsq_eq]
      _ = mu⁻¹ := integral_sq_sub_one_poissonNormalizedWeight hmu
  have hstep2 : ∫ n : ℕ, |poissonNormalizedWeight mu n - 1| ∂poissonMeasure mu.toNNReal ≤
      Real.sqrt mu⁻¹ := by
    have hnonneg : 0 ≤ ∫ n : ℕ, |poissonNormalizedWeight mu n - 1| ∂poissonMeasure mu.toNNReal :=
      integral_nonneg fun _ ↦ abs_nonneg _
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hsq_bound
  exact hstep1.trans hstep2

/-- As the Poisson rate $\mu \to \infty$, $F_1(\chi, \mu) \to (1 + \chi)^{-1}$ for every
$\chi \ge 0$. -/
theorem tendsto_poissonResolventF1_atTop {chi : ℝ} (hchi : 0 ≤ chi) :
    Filter.Tendsto (poissonResolventF1 chi) Filter.atTop (nhds ((1 + chi)⁻¹)) := by
  have hsqrt : Tendsto (fun mu : ℝ ↦ Real.sqrt mu⁻¹) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have habs : Tendsto (fun mu : ℝ ↦ |poissonResolventF1 chi mu - (1 + chi)⁻¹|) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hmu ↦
        abs_poissonResolventF1_sub_inv_le hchi hmu)
  have hdiff : Tendsto (fun mu : ℝ ↦ poissonResolventF1 chi mu - (1 + chi)⁻¹) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  simpa using hdiff.add_const ((1 + chi)⁻¹)

/-- As the Poisson rate $\mu \to \infty$, $F_2(\chi, \mu) \to (1 + \chi)^{-2}$ for every
$\chi \ge 0$. -/
theorem tendsto_poissonResolventF2_atTop {chi : ℝ} (hchi : 0 ≤ chi) :
    Filter.Tendsto (poissonResolventF2 chi) Filter.atTop (nhds (((1 + chi)⁻¹) ^ 2)) := by
  set c : ℝ := (1 + chi)⁻¹
  -- Step 1: Show the `L²` resolvent deviation vanishes at rate `≤ mu⁻¹`.
  have hsq_tendsto : Tendsto
      (fun mu : ℝ ↦ ∫ n : ℕ, (((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) - c) ^ 2
        ∂poissonMeasure mu.toNNReal) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hmu ↦
        integral_resolvent_sub_sq_le hchi hmu)
  -- Step 2: Combine with `2 * c * (F_1(chi, mu) - c) → 0` via the quadratic expansion.
  have hlin_tendsto : Tendsto (fun mu : ℝ ↦ 2 * c * (poissonResolventF1 chi mu - c))
      atTop (nhds 0) := by
    simpa [c] using ((tendsto_poissonResolventF1_atTop hchi).sub_const c).const_mul (2 * c)
  have hsum_tendsto : Tendsto (fun mu : ℝ ↦ poissonResolventF2 chi mu - c ^ 2) atTop (nhds 0) := by
    have heq : ∀ᶠ mu : ℝ in atTop,
        poissonResolventF2 chi mu - c ^ 2 =
          (∫ n : ℕ, (((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi) - c) ^ 2
            ∂poissonMeasure mu.toNNReal) +
          2 * c * (poissonResolventF1 chi mu - c) := by
      refine (eventually_gt_atTop (0 : ℝ)).mono fun mu hmu ↦ ?_
      have hf1 := integrable_poissonResolventF1_integrand hchi hmu
      have hf2 := integrable_poissonResolventF2_integrand hchi hmu
      have h1 : ∫ n : ℕ, ((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi)
          ∂poissonMeasure mu.toNNReal = poissonResolventF1 chi mu :=
        (poissonResolventF1_def chi mu).symm
      have h2 : ∫ n : ℕ, (((n : ℝ) / mu) / (1 + ((n : ℝ) / mu) * chi)) ^ 2
          ∂poissonMeasure mu.toNNReal = poissonResolventF2 chi mu :=
        (poissonResolventF2_def chi mu).symm
      rw [integral_sq_sub_const hf1 hf2 c, h1, h2]
      ring
    simpa only [add_zero] using (hsq_tendsto.add hlin_tendsto).congr' (heq.mono fun _ h ↦ h.symm)
  -- Step 3: Shift back by `c ^ 2`.
  have hfinal : (fun mu : ℝ ↦ poissonResolventF2 chi mu - c ^ 2 + c ^ 2) =
      poissonResolventF2 chi := by
    ext mu
    ring
  have hadd := hsum_tendsto.add_const (c ^ 2)
  rw [hfinal] at hadd
  simpa only [zero_add] using hadd

/-- As the Poisson rate $\mu \to \infty$, the resolvent variance
$F_2(\chi, \mu) - F_1(\chi, \mu)^2 \to 0$ for every $\chi \ge 0$. -/
theorem tendsto_poissonResolvent_var_atTop {chi : ℝ} (hchi : 0 ≤ chi) :
    Filter.Tendsto (fun mu ↦ poissonResolventF2 chi mu - (poissonResolventF1 chi mu) ^ 2)
      Filter.atTop (nhds 0) := by
  simpa using (tendsto_poissonResolventF2_atTop hchi).sub
    ((tendsto_poissonResolventF1_atTop hchi).pow 2)

end ProbabilityTheory
