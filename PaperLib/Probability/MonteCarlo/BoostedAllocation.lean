/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import PaperLib.Probability.MonteCarlo.RandomGridBoosting.Basic

import PaperLib.Probability.MonteCarlo.Multilevel.Allocation

/-!
# Sample Allocation and Reuse Optimality for Second-Order Boosted Monte Carlo Estimators

Given a second-order Alfonsi–Bally random-grid boosted semigroup approximation
$\widehat{\mathcal{P}}^{2, n}(Q) = Q_1^n + \sum_{k=0}^{n-1} Q_1^{n-1-k}(Q_2^n - Q_1) Q_1^k$, its
linear evaluation can be estimated either from independent coarse and fine-correction sample blocks
($\Theta_{\mathrm{I}}$) or by reusing coarse trajectories inside the coupled fine-correction block
($\Theta_{\mathrm{D}}$). This module develops both estimators, their exact Bochner expectations and
variances, closed-form Cauchy–Schwarz optimal sample allocations, and strict computational cost
dominance of sample reuse under nonpositive coarse–correction covariance, all proved under standard
Lean axioms:

1. **Independent and sample-reusing boosted estimators, variances, costs, and allocations**:
   empirical estimators `PaperLib.ProbabilityTheory.boostedIndepEstimator` and
   `PaperLib.ProbabilityTheory.boostedDepEstimator` built on `ProbabilityTheory.mcSampleMean`,
   theoretical variance and cost functionals (`PaperLib.ProbabilityTheory.boostedIndepVariance`,
   `PaperLib.ProbabilityTheory.boostedIndepCost`, `PaperLib.ProbabilityTheory.boostedDepVariance`,
   `PaperLib.ProbabilityTheory.boostedDepCost`), and continuous optimal sample allocations
   (`PaperLib.ProbabilityTheory.boostedIndepOptM1`, `PaperLib.ProbabilityTheory.boostedIndepOptM2`,
   `PaperLib.ProbabilityTheory.boostedDepOptM1`, `PaperLib.ProbabilityTheory.boostedDepOptM2`).
2. **Bochner expectations, random-grid bridges, and exact variance formulas**: expectation
   identities `PaperLib.ProbabilityTheory.integral_boostedIndepEstimator_eq` and
   `PaperLib.ProbabilityTheory.integral_boostedDepEstimator_eq`, unbiasedness bridges to
   `ProbabilityTheory.randomGridBoostedOp` via
   `ProbabilityTheory.eval_randomGridBoostedOp_two_eq_add_integral`, and exact probability-space
   variance formulas `PaperLib.ProbabilityTheory.variance_boostedIndepEstimator_eq` and
   `PaperLib.ProbabilityTheory.variance_boostedDepEstimator_eq`.
3. **Global sample-allocation optimality and strict cost dominance**: variance attainment, closed
   forms, and global Cauchy–Schwarz cost optimality for both regimes, together with strict cost
   dominance `PaperLib.ProbabilityTheory.boostedDepCost_opt_lt_boostedIndepCost_opt` when
   $\Gamma \le 0$ and a concrete probability-space existence theorem
   `PaperLib.ProbabilityTheory.exists_variance_boostedDepEstimator_lt_indep`.

## Main definitions

* `PaperLib.ProbabilityTheory.boostedIndepEstimator`,
  `PaperLib.ProbabilityTheory.boostedDepEstimator`: independent-block and sample-reusing
  second-order boosted Monte Carlo estimators.
* `PaperLib.ProbabilityTheory.boostedIndepVariance`, `PaperLib.ProbabilityTheory.boostedIndepCost`,
  `PaperLib.ProbabilityTheory.boostedDepVariance`, `PaperLib.ProbabilityTheory.boostedDepCost`:
  theoretical variance and computational cost functionals for both regimes.
* `PaperLib.ProbabilityTheory.boostedIndepOptM1`, `PaperLib.ProbabilityTheory.boostedIndepOptM2`,
  `PaperLib.ProbabilityTheory.boostedDepOptM1`, `PaperLib.ProbabilityTheory.boostedDepOptM2`:
  continuous Cauchy–Schwarz optimal sample allocations for target tolerance $\varepsilon$.

## Main results

* `PaperLib.ProbabilityTheory.integrable_boostedIndepEstimator`,
  `PaperLib.ProbabilityTheory.integrable_boostedDepEstimator`,
  `PaperLib.ProbabilityTheory.memLp_boostedIndepEstimator`,
  `PaperLib.ProbabilityTheory.memLp_boostedDepEstimator`: Bochner integrability and $L^p$ closure.
* `PaperLib.ProbabilityTheory.integral_boostedIndepEstimator_eq`,
  `PaperLib.ProbabilityTheory.integral_boostedDepEstimator_eq`,
  `PaperLib.ProbabilityTheory.integral_boostedIndepEstimator_eq_eval_randomGridBoostedOp_two`,
  `PaperLib.ProbabilityTheory.integral_boostedDepEstimator_eq_eval_randomGridBoostedOp_two`:
  Bochner expectation identities and unbiasedness bridges to `randomGridBoostedOp`.
* `PaperLib.ProbabilityTheory.variance_boostedIndepEstimator_eq`,
  `PaperLib.ProbabilityTheory.variance_boostedDepEstimator_eq`: exact probability-space variance
  formulas for independent-block and sample-reusing estimators.
* `PaperLib.ProbabilityTheory.boostedIndepVariance_opt_eq`,
  `PaperLib.ProbabilityTheory.boostedIndepCost_opt_eq`,
  `PaperLib.ProbabilityTheory.boostedIndepCost_opt_le`: exact variance attainment, closed-form
  cost, and global optimality in the independent-sample regime.
* `PaperLib.ProbabilityTheory.boostedDepOptM2_le_boostedDepOptM1`,
  `PaperLib.ProbabilityTheory.boostedDepVariance_opt_eq`,
  `PaperLib.ProbabilityTheory.boostedDepCost_opt_eq`,
  `PaperLib.ProbabilityTheory.boostedDepCost_opt_le`,
  `PaperLib.ProbabilityTheory.boostedDepCost_opt_lt_boostedIndepCost_opt`,
  `PaperLib.ProbabilityTheory.exists_variance_boostedDepEstimator_lt_indep`: feasibility ordering,
  variance attainment, global optimality, strict cost dominance of sample reuse, and a concrete
  finite probability space exhibiting strict variance reduction.

## References

* P. Glasserman, *Monte Carlo Methods in Financial Engineering* (2003), Springer,
  doi:10.1007/978-0-387-21617-1.
* S. Asmussen and P. W. Glynn, *Stochastic Simulation: Algorithms and Analysis* (2007), Springer,
  doi:10.1007/978-0-387-69033-9.
* D. Talay and L. Tubaro, *Expansion of the Global Error for Numerical Schemes Solving Stochastic
  Differential Equations*, Stochastic Analysis and Applications (1990),
  doi:10.1080/07362999008809220.
* M. B. Giles, *Multilevel Monte Carlo Path Simulation*, Operations Research (2008),
  doi:10.1287/opre.1070.0496.
* M. B. Giles, *Multilevel Monte Carlo Methods*, Acta Numerica (2015),
  doi:10.1017/S096249291500001X.

## Tags

Monte Carlo, multilevel Monte Carlo, sample allocation, variance reduction, trajectory reuse,
Cauchy–Schwarz optimality
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section EstimatorsAndAllocations

/-- The *independent-sample second-order boosted estimator*
$\Theta_{\mathrm{I}}(M_1, M_2, n; X_0, X_1) = \bar{X}_{0, M_1} +
M_2^{-1} \sum_{i=0}^{M_2-1} n (X_1(M_1 + i) - X_0(M_1 + i))$, using disjoint replica blocks
$\{0, \dots, M_1 - 1\}$ and $\{M_1, \dots, M_1 + M_2 - 1\}$. -/
noncomputable def boostedIndepEstimator (M₁ M₂ n : ℕ) (X₀ X₁ : ℕ → ℝ) : ℝ :=
  mcSampleMean M₁ X₀ + mcSampleMean M₂ (fun i ↦ (n : ℝ) * (X₁ (M₁ + i) - X₀ (M₁ + i)))

/-- Definitional evaluation formula for `PaperLib.ProbabilityTheory.boostedIndepEstimator`. -/
theorem boostedIndepEstimator_apply (M₁ M₂ n : ℕ) (X₀ X₁ : ℕ → ℝ) :
    boostedIndepEstimator M₁ M₂ n X₀ X₁ =
      mcSampleMean M₁ X₀ + mcSampleMean M₂ (fun i ↦ (n : ℝ) * (X₁ (M₁ + i) - X₀ (M₁ + i))) := by
  rfl

/-- With zero fine-correction samples, `PaperLib.ProbabilityTheory.boostedIndepEstimator` reduces
to the coarse sample mean. -/
@[simp]
theorem boostedIndepEstimator_zero_right (M₁ n : ℕ) (X₀ X₁ : ℕ → ℝ) :
    boostedIndepEstimator M₁ 0 n X₀ X₁ = mcSampleMean M₁ X₀ := by
  simp [boostedIndepEstimator_apply]

/-- The *sample-reusing second-order boosted estimator*
$\Theta_{\mathrm{D}}(M_1, M_2, n; X_0, X_1) = \bar{X}_{0, M_1} +
M_2^{-1} \sum_{i=0}^{M_2-1} n (X_1(i) - X_0(i))$, sharing replica indices
$0 \le i < \min(M_1, M_2)$ between coarse and fine-correction evaluations. -/
noncomputable def boostedDepEstimator (M₁ M₂ n : ℕ) (X₀ X₁ : ℕ → ℝ) : ℝ :=
  mcSampleMean M₁ X₀ + mcSampleMean M₂ (fun i ↦ (n : ℝ) * (X₁ i - X₀ i))

/-- Definitional evaluation formula for `PaperLib.ProbabilityTheory.boostedDepEstimator`. -/
theorem boostedDepEstimator_apply (M₁ M₂ n : ℕ) (X₀ X₁ : ℕ → ℝ) :
    boostedDepEstimator M₁ M₂ n X₀ X₁ =
      mcSampleMean M₁ X₀ + mcSampleMean M₂ (fun i ↦ (n : ℝ) * (X₁ i - X₀ i)) := by
  rfl

/-- With zero fine-correction samples, `PaperLib.ProbabilityTheory.boostedDepEstimator` reduces to
the coarse sample mean. -/
@[simp]
theorem boostedDepEstimator_zero_right (M₁ n : ℕ) (X₀ X₁ : ℕ → ℝ) :
    boostedDepEstimator M₁ 0 n X₀ X₁ = mcSampleMean M₁ X₀ := by
  simp [boostedDepEstimator_apply]

/-- Theoretical variance $V_{\mathrm{I}}(\sigma_2^2, \sigma_4^2; m_1, m_2) =
\sigma_2^2 / m_1 + \sigma_4^2 / m_2$ of the independent-sample boosted estimator. -/
noncomputable def boostedIndepVariance (σ₂Sq σ₄Sq m₁ m₂ : ℝ) : ℝ :=
  σ₂Sq / m₁ + σ₄Sq / m₂

/-- Definitional evaluation formula for `PaperLib.ProbabilityTheory.boostedIndepVariance`. -/
theorem boostedIndepVariance_apply (σ₂Sq σ₄Sq m₁ m₂ : ℝ) :
    boostedIndepVariance σ₂Sq σ₄Sq m₁ m₂ = σ₂Sq / m₁ + σ₄Sq / m₂ := by
  rfl

/-- Computational cost $g_{\mathrm{I}}(t_1, t_2; m_1, m_2) = m_1 t_1 + m_2 t_2$ of the
independent-sample boosted estimator. -/
def boostedIndepCost (t₁ t₂ m₁ m₂ : ℝ) : ℝ :=
  m₁ * t₁ + m₂ * t₂

/-- Definitional evaluation formula for `PaperLib.ProbabilityTheory.boostedIndepCost`. -/
theorem boostedIndepCost_apply (t₁ t₂ m₁ m₂ : ℝ) :
    boostedIndepCost t₁ t₂ m₁ m₂ = m₁ * t₁ + m₂ * t₂ := by
  rfl

/-- Theoretical variance $V_{\mathrm{D}}(\sigma_2^2, \sigma_4^2, \Gamma; m_1, m_2) =
\sigma_2^2 / m_1 + 2 \Gamma / \max(m_1, m_2) + \sigma_4^2 / m_2$ of the sample-reusing boosted
estimator with coarse–correction covariance $\Gamma \in \mathbb{R}$. -/
noncomputable def boostedDepVariance (σ₂Sq σ₄Sq Γ m₁ m₂ : ℝ) : ℝ :=
  σ₂Sq / m₁ + 2 * Γ / max m₁ m₂ + σ₄Sq / m₂

/-- Definitional evaluation formula for `PaperLib.ProbabilityTheory.boostedDepVariance`. -/
theorem boostedDepVariance_apply (σ₂Sq σ₄Sq Γ m₁ m₂ : ℝ) :
    boostedDepVariance σ₂Sq σ₄Sq Γ m₁ m₂ = σ₂Sq / m₁ + 2 * Γ / max m₁ m₂ + σ₄Sq / m₂ := by
  rfl

/-- At zero coarse–correction covariance ($\Gamma = 0$),
`PaperLib.ProbabilityTheory.boostedDepVariance` coincides with
`PaperLib.ProbabilityTheory.boostedIndepVariance`. -/
@[simp]
theorem boostedDepVariance_zero_cov (σ₂Sq σ₄Sq m₁ m₂ : ℝ) :
    boostedDepVariance σ₂Sq σ₄Sq 0 m₁ m₂ = boostedIndepVariance σ₂Sq σ₄Sq m₁ m₂ := by
  simp [boostedDepVariance_apply, boostedIndepVariance_apply]

/-- Monotonicity of `PaperLib.ProbabilityTheory.boostedDepVariance` in the coarse–correction
covariance $\Gamma$ when $\max(m_1, m_2) \ge 0$. -/
@[gcongr]
theorem boostedDepVariance_mono_cov {σ₂Sq σ₄Sq Γ₁ Γ₂ m₁ m₂ : ℝ} (hΓ : Γ₁ ≤ Γ₂)
    (hm : 0 ≤ max m₁ m₂) :
    boostedDepVariance σ₂Sq σ₄Sq Γ₁ m₁ m₂ ≤ boostedDepVariance σ₂Sq σ₄Sq Γ₂ m₁ m₂ := by
  rw [boostedDepVariance_apply, boostedDepVariance_apply]
  gcongr

/-- Computational cost $g_{\mathrm{D}}(t_1, t_2; m_1, m_2)$ of the sample-reusing boosted
estimator: $(m_1 - m_2) t_1 + m_2 t_2$ when $m_2 \le m_1$ and $m_2 t_2$ when $m_1 < m_2$. -/
noncomputable def boostedDepCost (t₁ t₂ m₁ m₂ : ℝ) : ℝ :=
  if m₂ ≤ m₁ then (m₁ - m₂) * t₁ + m₂ * t₂ else m₂ * t₂

/-- Definitional evaluation formula for `PaperLib.ProbabilityTheory.boostedDepCost`. -/
theorem boostedDepCost_apply (t₁ t₂ m₁ m₂ : ℝ) :
    boostedDepCost t₁ t₂ m₁ m₂ = if m₂ ≤ m₁ then (m₁ - m₂) * t₁ + m₂ * t₂ else m₂ * t₂ := by
  rfl

/-- When $m_2 \le m_1$, the sample-reusing boosted cost equals $(m_1 - m_2) t_1 + m_2 t_2$. -/
@[simp]
theorem boostedDepCost_of_le (t₁ t₂ : ℝ) {m₁ m₂ : ℝ} (hle : m₂ ≤ m₁) :
    boostedDepCost t₁ t₂ m₁ m₂ = (m₁ - m₂) * t₁ + m₂ * t₂ := by
  simp [boostedDepCost_apply, hle]

/-- When $m_1 < m_2$, the sample-reusing boosted cost equals $m_2 t_2$. -/
@[simp]
theorem boostedDepCost_of_lt (t₁ t₂ : ℝ) {m₁ m₂ : ℝ} (hlt : m₁ < m₂) :
    boostedDepCost t₁ t₂ m₁ m₂ = m₂ * t₂ := by
  simp [boostedDepCost_apply, not_le.mpr hlt]

/-- Equal stagewise sample sizes $m_1 = m_2 = m$ incur sample-reusing cost $m t_2$. -/
theorem boostedDepCost_self (t₁ t₂ m : ℝ) :
    boostedDepCost t₁ t₂ m m = m * t₂ := by
  simp

/-- Optimal Stage-1 (coarse) continuous sample allocation
$m_{1, \mathrm{I}}^* = (\sigma_2^2 + \sqrt{t_2 / t_1}\,\sigma_2 \sigma_4) / \varepsilon^2$ for the
independent-sample boosted estimator at target standard-deviation tolerance $\varepsilon$. -/
noncomputable def boostedIndepOptM1 (σ₂ σ₄ t₁ t₂ ε : ℝ) : ℝ :=
  (σ₂ ^ 2 + Real.sqrt (t₂ / t₁) * σ₂ * σ₄) / ε ^ 2

/-- Definitional evaluation formula for `PaperLib.ProbabilityTheory.boostedIndepOptM1`. -/
theorem boostedIndepOptM1_apply (σ₂ σ₄ t₁ t₂ ε : ℝ) :
    boostedIndepOptM1 σ₂ σ₄ t₁ t₂ ε = (σ₂ ^ 2 + Real.sqrt (t₂ / t₁) * σ₂ * σ₄) / ε ^ 2 := by
  rfl

/-- Optimal Stage-2 (fine-correction) continuous sample allocation
$m_{2, \mathrm{I}}^* = (\sigma_4^2 + \sigma_2 \sigma_4 / \sqrt{t_2 / t_1}) / \varepsilon^2$ for the
independent-sample boosted estimator at target standard-deviation tolerance $\varepsilon$. -/
noncomputable def boostedIndepOptM2 (σ₂ σ₄ t₁ t₂ ε : ℝ) : ℝ :=
  (σ₄ ^ 2 + σ₂ * σ₄ / Real.sqrt (t₂ / t₁)) / ε ^ 2

/-- Definitional evaluation formula for `PaperLib.ProbabilityTheory.boostedIndepOptM2`. -/
theorem boostedIndepOptM2_apply (σ₂ σ₄ t₁ t₂ ε : ℝ) :
    boostedIndepOptM2 σ₂ σ₄ t₁ t₂ ε = (σ₄ ^ 2 + σ₂ * σ₄ / Real.sqrt (t₂ / t₁)) / ε ^ 2 := by
  rfl

/-- Optimal Stage-1 (coarse) continuous sample allocation
$m_{1, \mathrm{D}}^* = (\sigma_2^2 + 2\Gamma +
\sqrt{(\sigma_2^2 + 2\Gamma) \sigma_4^2 (t_2 / t_1 - 1)}) / \varepsilon^2$ for the sample-reusing
boosted estimator. -/
noncomputable def boostedDepOptM1 (σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ) : ℝ :=
  (σ₂Sq + 2 * Γ + Real.sqrt ((σ₂Sq + 2 * Γ) * σ₄Sq * (t₂ / t₁ - 1))) / ε ^ 2

/-- Definitional evaluation formula for `PaperLib.ProbabilityTheory.boostedDepOptM1`. -/
theorem boostedDepOptM1_apply (σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ) :
    boostedDepOptM1 σ₂Sq σ₄Sq Γ t₁ t₂ ε =
      (σ₂Sq + 2 * Γ + Real.sqrt ((σ₂Sq + 2 * Γ) * σ₄Sq * (t₂ / t₁ - 1))) / ε ^ 2 := by
  rfl

/-- Optimal Stage-2 (fine-correction) continuous sample allocation
$m_{2, \mathrm{D}}^* = (\sigma_4^2 + \sqrt{(\sigma_2^2 + 2\Gamma) \sigma_4^2 / (t_2 / t_1 - 1)}) /
\varepsilon^2$ for the sample-reusing boosted estimator. -/
noncomputable def boostedDepOptM2 (σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ) : ℝ :=
  (σ₄Sq + Real.sqrt ((σ₂Sq + 2 * Γ) * σ₄Sq / (t₂ / t₁ - 1))) / ε ^ 2

/-- Definitional evaluation formula for `PaperLib.ProbabilityTheory.boostedDepOptM2`. -/
theorem boostedDepOptM2_apply (σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ) :
    boostedDepOptM2 σ₂Sq σ₄Sq Γ t₁ t₂ ε =
      (σ₄Sq + Real.sqrt ((σ₂Sq + 2 * Γ) * σ₄Sq / (t₂ / t₁ - 1))) / ε ^ 2 := by
  rfl

end EstimatorsAndAllocations

section MeanAndVariance

open Finset MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Bochner integrability of `PaperLib.ProbabilityTheory.boostedIndepEstimator` when the coarse
observations $X_0(j)$ ($j < M_1$) and shifted scaled differences
$n (X_1(M_1 + i) - X_0(M_1 + i))$ ($i < M_2$) are $\mu$-integrable. -/
theorem integrable_boostedIndepEstimator {M₁ M₂ n : ℕ} {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀ : ∀ j < M₁, Integrable (X₀ j) μ)
    (hΔ : ∀ i < M₂, Integrable (fun ω ↦ (n : ℝ) * (X₁ (M₁ + i) ω - X₀ (M₁ + i) ω)) μ) :
    Integrable (fun ω ↦ boostedIndepEstimator M₁ M₂ n (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) μ := by
  simp only [boostedIndepEstimator_apply]
  exact (integrable_mcSampleMean hX₀).add (integrable_mcSampleMean hΔ)

/-- Bochner integrability of `PaperLib.ProbabilityTheory.boostedDepEstimator` when the coarse
observations $X_0(j)$ ($j < M_1$) and coupled scaled differences $n (X_1(i) - X_0(i))$ ($i < M_2$)
are $\mu$-integrable. -/
theorem integrable_boostedDepEstimator {M₁ M₂ n : ℕ} {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀ : ∀ j < M₁, Integrable (X₀ j) μ)
    (hΔ : ∀ i < M₂, Integrable (fun ω ↦ (n : ℝ) * (X₁ i ω - X₀ i ω)) μ) :
    Integrable (fun ω ↦ boostedDepEstimator M₁ M₂ n (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) μ := by
  simp only [boostedDepEstimator_apply]
  exact (integrable_mcSampleMean hX₀).add (integrable_mcSampleMean hΔ)

/-- $L^p(\mu)$ closure of `PaperLib.ProbabilityTheory.boostedIndepEstimator`. -/
theorem memLp_boostedIndepEstimator {M₁ M₂ n : ℕ} {X₀ X₁ : ℕ → Ω → ℝ} {p : ℝ≥0∞}
    (hX₀ : ∀ j < M₁, MemLp (X₀ j) p μ)
    (hΔ : ∀ i < M₂, MemLp (fun ω ↦ (n : ℝ) * (X₁ (M₁ + i) ω - X₀ (M₁ + i) ω)) p μ) :
    MemLp (fun ω ↦ boostedIndepEstimator M₁ M₂ n (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) p μ := by
  simp only [boostedIndepEstimator_apply]
  exact (memLp_mcSampleMean hX₀).add (memLp_mcSampleMean hΔ)

/-- $L^p(\mu)$ closure of `PaperLib.ProbabilityTheory.boostedDepEstimator`. -/
theorem memLp_boostedDepEstimator {M₁ M₂ n : ℕ} {X₀ X₁ : ℕ → Ω → ℝ} {p : ℝ≥0∞}
    (hX₀ : ∀ j < M₁, MemLp (X₀ j) p μ)
    (hΔ : ∀ i < M₂, MemLp (fun ω ↦ (n : ℝ) * (X₁ i ω - X₀ i ω)) p μ) :
    MemLp (fun ω ↦ boostedDepEstimator M₁ M₂ n (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) p μ := by
  simp only [boostedDepEstimator_apply]
  exact (memLp_mcSampleMean hX₀).add (memLp_mcSampleMean hΔ)

/-- Bochner expectation of `PaperLib.ProbabilityTheory.boostedIndepEstimator` when $M_1, M_2 \ge 1$,
each coarse observation $X_0(j)$ ($j < M_1$) has integral $\mu_0$, and each shifted scaled
difference $n (X_1(M_1 + i) - X_0(M_1 + i))$ ($i < M_2$) has integral $\mu_\Delta$. -/
theorem integral_boostedIndepEstimator_eq {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {X₀ X₁ : ℕ → Ω → ℝ} {μ₀ μΔ : ℝ}
    (hX₀ : ∀ j < M₁, Integrable (X₀ j) μ)
    (hΔ : ∀ i < M₂, Integrable (fun ω ↦ (n : ℝ) * (X₁ (M₁ + i) ω - X₀ (M₁ + i) ω)) μ)
    (hmean₀ : ∀ j < M₁, ∫ ω, X₀ j ω ∂μ = μ₀)
    (hmeanΔ : ∀ i < M₂, ∫ ω, (n : ℝ) * (X₁ (M₁ + i) ω - X₀ (M₁ + i) ω) ∂μ = μΔ) :
    ∫ ω, boostedIndepEstimator M₁ M₂ n (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω) ∂μ = μ₀ + μΔ := by
  simp only [boostedIndepEstimator_apply]
  rw [integral_add (integrable_mcSampleMean hX₀) (integrable_mcSampleMean hΔ),
    integral_mcSampleMean_eq hM₁ hX₀ hmean₀, integral_mcSampleMean_eq hM₂ hΔ hmeanΔ]

/-- Bochner expectation of `PaperLib.ProbabilityTheory.boostedDepEstimator` when $M_1, M_2 \ge 1$,
each coarse observation $X_0(j)$ ($j < M_1$) has integral $\mu_0$, and each coupled scaled
difference $n (X_1(i) - X_0(i))$ ($i < M_2$) has integral $\mu_\Delta$. -/
theorem integral_boostedDepEstimator_eq {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {X₀ X₁ : ℕ → Ω → ℝ} {μ₀ μΔ : ℝ}
    (hX₀ : ∀ j < M₁, Integrable (X₀ j) μ)
    (hΔ : ∀ i < M₂, Integrable (fun ω ↦ (n : ℝ) * (X₁ i ω - X₀ i ω)) μ)
    (hmean₀ : ∀ j < M₁, ∫ ω, X₀ j ω ∂μ = μ₀)
    (hmeanΔ : ∀ i < M₂, ∫ ω, (n : ℝ) * (X₁ i ω - X₀ i ω) ∂μ = μΔ) :
    ∫ ω, boostedDepEstimator M₁ M₂ n (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω) ∂μ = μ₀ + μΔ := by
  simp only [boostedDepEstimator_apply]
  rw [integral_add (integrable_mcSampleMean hX₀) (integrable_mcSampleMean hΔ),
    integral_mcSampleMean_eq hM₁ hX₀ hmean₀, integral_mcSampleMean_eq hM₂ hΔ hmeanΔ]

/-- Unbiasedness bridge from `PaperLib.ProbabilityTheory.boostedIndepEstimator` to the second-order
Alfonsi–Bally random-grid operator `ProbabilityTheory.randomGridBoostedOp`: under a uniform random
grid index $\kappa : \Omega \to \{0, \dots, n - 1\}$, $\Theta_{\mathrm{I}}$ has expectation
$\mathrm{ev}(\widehat{\mathcal{P}}^{2, n}(Q) f)$. -/
theorem integral_boostedIndepEstimator_eq_eval_randomGridBoostedOp_two
    {F : Type*} [AddCommGroup F] [Module ℝ F] (Q : ℕ → Module.End ℝ F)
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hn : 1 ≤ n)
    (ev : F →ₗ[ℝ] ℝ) (f : F) {κ : Ω → ℕ} (hκ_meas : Measurable κ)
    (hκ_lt : ∀ᵐ ω ∂μ, κ ω < n) (hκ_unif : ∀ k < n, μ (κ ⁻¹' {k}) = (n : ℝ≥0∞)⁻¹)
    {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀ : ∀ j < M₁, Integrable (X₀ j) μ)
    (hΔ : ∀ i < M₂, Integrable (fun ω ↦ (n : ℝ) * (X₁ (M₁ + i) ω - X₀ (M₁ + i) ω)) μ)
    (hmean₀ : ∀ j < M₁, ∫ ω, X₀ j ω ∂μ = ev ((Q 1 ^ n) f))
    (hmeanΔ : ∀ i < M₂, ∫ ω, (X₁ (M₁ + i) ω - X₀ (M₁ + i) ω) ∂μ =
      ∫ ω, ev ((Q 1 ^ (n - 1 - κ ω) * (Q 2 ^ n - Q 1) * Q 1 ^ κ ω) f) ∂μ) :
    ∫ ω, boostedIndepEstimator M₁ M₂ n (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω) ∂μ =
      ev (randomGridBoostedOp Q n 2 f) := by
  rw [eval_randomGridBoostedOp_two_eq_add_integral Q hn ev f hκ_meas hκ_lt hκ_unif]
  refine integral_boostedIndepEstimator_eq hM₁ hM₂ hX₀ hΔ hmean₀ fun i hi ↦ ?_
  rw [integral_const_mul (n : ℝ) (fun ω ↦ X₁ (M₁ + i) ω - X₀ (M₁ + i) ω), hmeanΔ i hi]

/-- Unbiasedness bridge from `PaperLib.ProbabilityTheory.boostedDepEstimator` to the second-order
Alfonsi–Bally random-grid operator `ProbabilityTheory.randomGridBoostedOp`: under a uniform random
grid index $\kappa : \Omega \to \{0, \dots, n - 1\}$, $\Theta_{\mathrm{D}}$ has expectation
$\mathrm{ev}(\widehat{\mathcal{P}}^{2, n}(Q) f)$. -/
theorem integral_boostedDepEstimator_eq_eval_randomGridBoostedOp_two
    {F : Type*} [AddCommGroup F] [Module ℝ F] (Q : ℕ → Module.End ℝ F)
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hn : 1 ≤ n)
    (ev : F →ₗ[ℝ] ℝ) (f : F) {κ : Ω → ℕ} (hκ_meas : Measurable κ)
    (hκ_lt : ∀ᵐ ω ∂μ, κ ω < n) (hκ_unif : ∀ k < n, μ (κ ⁻¹' {k}) = (n : ℝ≥0∞)⁻¹)
    {X₀ X₁ : ℕ → Ω → ℝ}
    (hX₀ : ∀ j < M₁, Integrable (X₀ j) μ)
    (hΔ : ∀ i < M₂, Integrable (fun ω ↦ (n : ℝ) * (X₁ i ω - X₀ i ω)) μ)
    (hmean₀ : ∀ j < M₁, ∫ ω, X₀ j ω ∂μ = ev ((Q 1 ^ n) f))
    (hmeanΔ : ∀ i < M₂, ∫ ω, (X₁ i ω - X₀ i ω) ∂μ =
      ∫ ω, ev ((Q 1 ^ (n - 1 - κ ω) * (Q 2 ^ n - Q 1) * Q 1 ^ κ ω) f) ∂μ) :
    ∫ ω, boostedDepEstimator M₁ M₂ n (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω) ∂μ =
      ev (randomGridBoostedOp Q n 2 f) := by
  rw [eval_randomGridBoostedOp_two_eq_add_integral Q hn ev f hκ_meas hκ_lt hκ_unif]
  refine integral_boostedDepEstimator_eq hM₁ hM₂ hX₀ hΔ hmean₀ fun i hi ↦ ?_
  rw [integral_const_mul (n : ℝ) (fun ω ↦ X₁ i ω - X₀ i ω), hmeanΔ i hi]

/-- Variance of `PaperLib.ProbabilityTheory.boostedIndepEstimator` on a probability space: when
$M_1, M_2 \ge 1$, the coarse samples $X_0(j)$ ($j < M_1$) and shifted scaled differences
$\Delta_i = n (X_1(M_1 + i) - X_0(M_1 + i))$ ($i < M_2$) lie in $L^2(\mu)$ with variances
$\sigma_2^2$ and $\sigma_4^2$ and zero pairwise covariances within and across blocks, the variance
equals `PaperLib.ProbabilityTheory.boostedIndepVariance`. -/
theorem variance_boostedIndepEstimator_eq [IsProbabilityMeasure μ]
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {X₀ X₁ : ℕ → Ω → ℝ} {σ₂Sq σ₄Sq : ℝ}
    (hX₀ : ∀ j < M₁, MemLp (X₀ j) 2 μ)
    (hΔ : ∀ i < M₂, MemLp (fun ω ↦ (n : ℝ) * (X₁ (M₁ + i) ω - X₀ (M₁ + i) ω)) 2 μ)
    (hvar₀ : ∀ j < M₁, variance (X₀ j) μ = σ₂Sq)
    (hvarΔ : ∀ i < M₂,
      variance (fun ω ↦ (n : ℝ) * (X₁ (M₁ + i) ω - X₀ (M₁ + i) ω)) μ = σ₄Sq)
    (hcov₀ : ∀ j₁ < M₁, ∀ j₂ < M₁, j₁ ≠ j₂ → cov[X₀ j₁, X₀ j₂; μ] = 0)
    (hcovΔ : ∀ i₁ < M₂, ∀ i₂ < M₂, i₁ ≠ i₂ →
      cov[fun ω ↦ (n : ℝ) * (X₁ (M₁ + i₁) ω - X₀ (M₁ + i₁) ω),
          fun ω ↦ (n : ℝ) * (X₁ (M₁ + i₂) ω - X₀ (M₁ + i₂) ω); μ] = 0)
    (hcov_cross : ∀ j < M₁, ∀ i < M₂,
      cov[X₀ j, fun ω ↦ (n : ℝ) * (X₁ (M₁ + i) ω - X₀ (M₁ + i) ω); μ] = 0) :
    variance (fun ω ↦ boostedIndepEstimator M₁ M₂ n (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) μ =
      boostedIndepVariance σ₂Sq σ₄Sq M₁ M₂ := by
  let Δ : ℕ → Ω → ℝ := fun i ω ↦ (n : ℝ) * (X₁ (M₁ + i) ω - X₀ (M₁ + i) ω)
  have hA : MemLp (fun ω ↦ mcSampleMean M₁ (fun j ↦ X₀ j ω)) 2 μ := memLp_mcSampleMean hX₀
  have hB : MemLp (fun ω ↦ mcSampleMean M₂ (fun i ↦ Δ i ω)) 2 μ := memLp_mcSampleMean hΔ
  simp only [boostedIndepEstimator_apply, boostedIndepVariance_apply]
  change variance (fun ω ↦ mcSampleMean M₁ (fun j ↦ X₀ j ω) + mcSampleMean M₂ (fun i ↦ Δ i ω)) μ =
    σ₂Sq / (M₁ : ℝ) + σ₄Sq / (M₂ : ℝ)
  rw [variance_fun_add hA hB, variance_mcSampleMean_of_cov_eq_zero hM₁ hX₀ hvar₀ hcov₀,
    variance_mcSampleMean_of_cov_eq_zero hM₂ hΔ hvarΔ hcovΔ,
    covariance_mcSampleMean_mcSampleMean hX₀ hΔ]
  have hzero : ∑ j ∈ range M₁, ∑ i ∈ range M₂, cov[X₀ j, Δ i; μ] = 0 :=
    sum_eq_zero fun j hj ↦ sum_eq_zero fun i hi ↦ hcov_cross j (mem_range.mp hj) i (mem_range.mp hi)
  rw [hzero, mul_zero, mul_zero, add_zero]

/-- Variance of `PaperLib.ProbabilityTheory.boostedDepEstimator` on a probability space: when
$M_1, M_2 \ge 1$, the coarse samples $X_0(j)$ ($j < M_1$) and coupled scaled differences
$\widetilde{\Delta}_i = n (X_1(i) - X_0(i))$ ($i < M_2$) lie in $L^2(\mu)$ with variances
$\sigma_2^2$ and $\sigma_4^2$, zero covariances across distinct replica indices, and coupled
covariance $\mathrm{Cov}_\mu(X_0(k), \widetilde{\Delta}_k) = \Gamma$ for
$0 \le k < \min(M_1, M_2)$, the variance equals `PaperLib.ProbabilityTheory.boostedDepVariance`. -/
theorem variance_boostedDepEstimator_eq [IsProbabilityMeasure μ]
    {M₁ M₂ n : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {X₀ X₁ : ℕ → Ω → ℝ} {σ₂Sq σ₄Sq Γ : ℝ}
    (hX₀ : ∀ j < M₁, MemLp (X₀ j) 2 μ)
    (hΔ : ∀ i < M₂, MemLp (fun ω ↦ (n : ℝ) * (X₁ i ω - X₀ i ω)) 2 μ)
    (hvar₀ : ∀ j < M₁, variance (X₀ j) μ = σ₂Sq)
    (hvarΔ : ∀ i < M₂, variance (fun ω ↦ (n : ℝ) * (X₁ i ω - X₀ i ω)) μ = σ₄Sq)
    (hcov₀ : ∀ j₁ < M₁, ∀ j₂ < M₁, j₁ ≠ j₂ → cov[X₀ j₁, X₀ j₂; μ] = 0)
    (hcovΔ : ∀ i₁ < M₂, ∀ i₂ < M₂, i₁ ≠ i₂ →
      cov[fun ω ↦ (n : ℝ) * (X₁ i₁ ω - X₀ i₁ ω),
          fun ω ↦ (n : ℝ) * (X₁ i₂ ω - X₀ i₂ ω); μ] = 0)
    (hcov_diff : ∀ j < M₁, ∀ i < M₂, j ≠ i →
      cov[X₀ j, fun ω ↦ (n : ℝ) * (X₁ i ω - X₀ i ω); μ] = 0)
    (hcov_same : ∀ k < min M₁ M₂,
      cov[X₀ k, fun ω ↦ (n : ℝ) * (X₁ k ω - X₀ k ω); μ] = Γ) :
    variance (fun ω ↦ boostedDepEstimator M₁ M₂ n (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) μ =
      boostedDepVariance σ₂Sq σ₄Sq Γ M₁ M₂ := by
  -- Step 1: Decompose the estimator variance into block variances and cross-block covariance.
  let Δ : ℕ → Ω → ℝ := fun i ω ↦ (n : ℝ) * (X₁ i ω - X₀ i ω)
  have hA : MemLp (fun ω ↦ mcSampleMean M₁ (fun j ↦ X₀ j ω)) 2 μ := memLp_mcSampleMean hX₀
  have hB : MemLp (fun ω ↦ mcSampleMean M₂ (fun i ↦ Δ i ω)) 2 μ := memLp_mcSampleMean hΔ
  simp only [boostedDepEstimator_apply, boostedDepVariance_apply]
  change variance (fun ω ↦ mcSampleMean M₁ (fun j ↦ X₀ j ω) + mcSampleMean M₂ (fun i ↦ Δ i ω)) μ =
    σ₂Sq / (M₁ : ℝ) + 2 * Γ / max (M₁ : ℝ) (M₂ : ℝ) + σ₄Sq / (M₂ : ℝ)
  rw [variance_fun_add hA hB, variance_mcSampleMean_of_cov_eq_zero hM₁ hX₀ hvar₀ hcov₀,
    variance_mcSampleMean_of_cov_eq_zero hM₂ hΔ hvarΔ hcovΔ,
    covariance_mcSampleMean_mcSampleMean hX₀ hΔ]
  -- Step 2: Collapse the double covariance sum to the `min M₁ M₂` shared diagonal indices.
  have hsum_cov : ∑ j ∈ range M₁, ∑ i ∈ range M₂, cov[X₀ j, Δ i; μ] =
      (min M₁ M₂ : ℕ) * Γ := by
    have hinner : ∀ j ∈ range M₁, ∑ i ∈ range M₂, cov[X₀ j, Δ i; μ] =
        if j < M₂ then Γ else 0 := by
      intro j hj
      have hj₁ : j < M₁ := mem_range.mp hj
      split_ifs with hj₂
      · rw [sum_eq_single j]
        · exact hcov_same j (lt_min hj₁ hj₂)
        · exact fun i hi hij ↦ hcov_diff j hj₁ i (mem_range.mp hi) (Ne.symm hij)
        · exact fun hnot ↦ absurd (mem_range.mpr hj₂) hnot
      · refine sum_eq_zero fun i hi ↦ hcov_diff j hj₁ i (mem_range.mp hi) ?_
        have hi₂ : i < M₂ := mem_range.mp hi
        omega
    rw [sum_congr rfl hinner, ← sum_filter]
    have hfilt : (range M₁).filter (fun j ↦ j < M₂) = range (min M₁ M₂) := by
      ext j; simp [mem_filter, mem_range]
    rw [hfilt, sum_const, card_range, nsmul_eq_mul]
  -- Step 3: Simplify `min(M₁, M₂) / (M₁ * M₂) = 1 / max(M₁, M₂)`.
  rw [hsum_cov]
  have hM₁_ne : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM₂_ne : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratio : (M₁ : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ((min M₁ M₂ : ℕ) * Γ) = Γ / max (M₁ : ℝ) (M₂ : ℝ) := by
    rcases le_total M₁ M₂ with hle | hle
    · have hleR : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hle
      rw [min_eq_left hle, max_eq_right hleR]
      field_simp [hM₁_ne, hM₂_ne]
    · have hleR : (M₂ : ℝ) ≤ (M₁ : ℝ) := Nat.cast_le.mpr hle
      rw [min_eq_right hle, max_eq_left hleR]
      field_simp [hM₁_ne, hM₂_ne]
  rw [hratio]
  ring

end MeanAndVariance

section SampleAllocationOptimality

private lemma two_term_cauchy_schwarz {A B c₁ c₂ m₁ m₂ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (Real.sqrt (A * c₁) + Real.sqrt (B * c₂)) ^ 2 ≤
      (A / m₁ + B / m₂) * (m₁ * c₁ + m₂ * c₂) := by
  have h := sq_sum_sqrt_mul_le_mlmcTotalVariance_mul_mlmcTotalCost (L := 2)
    (V := fun k ↦ if k = 0 then A else B) (C := fun k ↦ if k = 0 then c₁ else c₂)
    (n := fun k ↦ if k = 0 then m₁ else m₂)
    (fun k _ ↦ by split_ifs <;> assumption)
    (fun k _ ↦ by split_ifs <;> assumption)
    (fun k _ ↦ by split_ifs <;> assumption)
  simpa [Finset.sum_range_succ] using h

/-- Strict positivity of the optimal Stage-1 sample size
`PaperLib.ProbabilityTheory.boostedIndepOptM1` whenever
$\sigma_2, \sigma_4, t_1, t_2, \varepsilon > 0$. -/
theorem boostedIndepOptM1_pos {σ₂ σ₄ t₁ t₂ ε : ℝ}
    (hσ₂ : 0 < σ₂) (hσ₄ : 0 < σ₄) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hε : 0 < ε) :
    0 < boostedIndepOptM1 σ₂ σ₄ t₁ t₂ ε := by
  rw [boostedIndepOptM1_apply]
  have hζ : 0 < Real.sqrt (t₂ / t₁) := Real.sqrt_pos.mpr (div_pos ht₂ ht₁)
  exact div_pos (add_pos (sq_pos_of_pos hσ₂) (mul_pos (mul_pos hζ hσ₂) hσ₄)) (sq_pos_of_pos hε)

/-- Strict positivity of the optimal Stage-2 sample size
`PaperLib.ProbabilityTheory.boostedIndepOptM2` whenever
$\sigma_2, \sigma_4, t_1, t_2, \varepsilon > 0$. -/
theorem boostedIndepOptM2_pos {σ₂ σ₄ t₁ t₂ ε : ℝ}
    (hσ₂ : 0 < σ₂) (hσ₄ : 0 < σ₄) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hε : 0 < ε) :
    0 < boostedIndepOptM2 σ₂ σ₄ t₁ t₂ ε := by
  rw [boostedIndepOptM2_apply]
  have hζ : 0 < Real.sqrt (t₂ / t₁) := Real.sqrt_pos.mpr (div_pos ht₂ ht₁)
  exact div_pos (add_pos (sq_pos_of_pos hσ₄) (div_pos (mul_pos hσ₂ hσ₄) hζ)) (sq_pos_of_pos hε)

/-- Exact variance attainment $V_{\mathrm{I}}(\sigma_2^2, \sigma_4^2; m_{1, \mathrm{I}}^*,
m_{2, \mathrm{I}}^*) = \varepsilon^2$ for the optimal independent-sample allocation. -/
theorem boostedIndepVariance_opt_eq {σ₂ σ₄ t₁ t₂ ε : ℝ}
    (hσ₂ : 0 < σ₂) (hσ₄ : 0 < σ₄) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hε : 0 < ε) :
    boostedIndepVariance (σ₂ ^ 2) (σ₄ ^ 2)
        (boostedIndepOptM1 σ₂ σ₄ t₁ t₂ ε) (boostedIndepOptM2 σ₂ σ₄ t₁ t₂ ε) = ε ^ 2 := by
  let s := Real.sqrt (t₂ / t₁)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos ht₂ ht₁)
  rw [boostedIndepVariance_apply, boostedIndepOptM1_apply, boostedIndepOptM2_apply]
  change σ₂ ^ 2 / ((σ₂ ^ 2 + s * σ₂ * σ₄) / ε ^ 2) +
    σ₄ ^ 2 / ((σ₄ ^ 2 + σ₂ * σ₄ / s) / ε ^ 2) = ε ^ 2
  have hn1 : σ₂ ^ 2 + s * σ₂ * σ₄ ≠ 0 := by positivity
  have hn2 : σ₄ ^ 2 + σ₂ * σ₄ / s ≠ 0 := by positivity
  field_simp [hs.ne', hε.ne', hn1, hn2]
  ring

/-- Closed-form optimal computational cost
$g_{\mathrm{I}}(t_1, t_2; m_{1, \mathrm{I}}^*, m_{2, \mathrm{I}}^*) =
(\sigma_2 \sqrt{t_1} + \sigma_4 \sqrt{t_2})^2 / \varepsilon^2$ of the independent-sample boosted
allocation. -/
theorem boostedIndepCost_opt_eq {σ₂ σ₄ t₁ t₂ ε : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    boostedIndepCost t₁ t₂
        (boostedIndepOptM1 σ₂ σ₄ t₁ t₂ ε) (boostedIndepOptM2 σ₂ σ₄ t₁ t₂ ε) =
      (σ₂ * Real.sqrt t₁ + σ₄ * Real.sqrt t₂) ^ 2 / ε ^ 2 := by
  let r₁ := Real.sqrt t₁
  let r₂ := Real.sqrt t₂
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr ht₁
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr ht₂
  have hdiv : Real.sqrt (t₂ / t₁) = r₂ / r₁ := Real.sqrt_div ht₂.le t₁
  have hsq₁ : t₁ = r₁ ^ 2 := (Real.sq_sqrt ht₁.le).symm
  have hsq₂ : t₂ = r₂ ^ 2 := (Real.sq_sqrt ht₂.le).symm
  rw [boostedIndepCost_apply, boostedIndepOptM1_apply, boostedIndepOptM2_apply, hdiv]
  change (σ₂ ^ 2 + r₂ / r₁ * σ₂ * σ₄) / ε ^ 2 * t₁ +
    (σ₄ ^ 2 + σ₂ * σ₄ / (r₂ / r₁)) / ε ^ 2 * t₂ = (σ₂ * r₁ + σ₄ * r₂) ^ 2 / ε ^ 2
  rw [hsq₁, hsq₂]
  have halg : (σ₂ ^ 2 + r₂ / r₁ * σ₂ * σ₄) * r₁ ^ 2 +
      (σ₄ ^ 2 + σ₂ * σ₄ / (r₂ / r₁)) * r₂ ^ 2 = (σ₂ * r₁ + σ₄ * r₂) ^ 2 := by
    field_simp [hr₁.ne', hr₂.ne']
    ring
  calc (σ₂ ^ 2 + r₂ / r₁ * σ₂ * σ₄) / ε ^ 2 * r₁ ^ 2 +
        (σ₄ ^ 2 + σ₂ * σ₄ / (r₂ / r₁)) / ε ^ 2 * r₂ ^ 2
      = ((σ₂ ^ 2 + r₂ / r₁ * σ₂ * σ₄) * r₁ ^ 2 +
          (σ₄ ^ 2 + σ₂ * σ₄ / (r₂ / r₁)) * r₂ ^ 2) / ε ^ 2 := by ring
    _ = (σ₂ * r₁ + σ₄ * r₂) ^ 2 / ε ^ 2 := by rw [halg]

/-- Global computational cost optimality of `(boostedIndepOptM1, boostedIndepOptM2)` among all
positive sample pairs $(m_1, m_2)$ achieving $V_{\mathrm{I}}(\sigma_2^2, \sigma_4^2; m_1, m_2) \le
\varepsilon^2$. -/
theorem boostedIndepCost_opt_le {σ₂ σ₄ t₁ t₂ ε m₁ m₂ : ℝ}
    (hσ₂ : 0 < σ₂) (hσ₄ : 0 < σ₄) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hε : 0 < ε)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hvar : boostedIndepVariance (σ₂ ^ 2) (σ₄ ^ 2) m₁ m₂ ≤ ε ^ 2) :
    boostedIndepCost t₁ t₂
        (boostedIndepOptM1 σ₂ σ₄ t₁ t₂ ε) (boostedIndepOptM2 σ₂ σ₄ t₁ t₂ ε) ≤
      boostedIndepCost t₁ t₂ m₁ m₂ := by
  rw [boostedIndepCost_opt_eq ht₁ ht₂, boostedIndepCost_apply]
  rw [boostedIndepVariance_apply] at hvar
  have hcs := two_term_cauchy_schwarz (sq_nonneg σ₂) (sq_nonneg σ₄) ht₁.le ht₂.le hm₁ hm₂
  have hs1 : Real.sqrt (σ₂ ^ 2 * t₁) = σ₂ * Real.sqrt t₁ := by
    rw [Real.sqrt_mul (sq_nonneg σ₂), Real.sqrt_sq hσ₂.le]
  have hs2 : Real.sqrt (σ₄ ^ 2 * t₂) = σ₄ * Real.sqrt t₂ := by
    rw [Real.sqrt_mul (sq_nonneg σ₄), Real.sqrt_sq hσ₄.le]
  rw [hs1, hs2] at hcs
  have hcost_pos : 0 ≤ m₁ * t₁ + m₂ * t₂ := by positivity
  have hbound : (σ₂ * Real.sqrt t₁ + σ₄ * Real.sqrt t₂) ^ 2 ≤
      ε ^ 2 * (m₁ * t₁ + m₂ * t₂) :=
    hcs.trans (mul_le_mul_of_nonneg_right hvar hcost_pos)
  exact (div_le_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)

/-- Strict positivity of `PaperLib.ProbabilityTheory.boostedDepOptM2` when $0 < t_1 < t_2$,
$\sigma_2^2 + 2\Gamma > 0$, $\sigma_4^2 > 0$, and $\varepsilon > 0$. -/
theorem boostedDepOptM2_pos {σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hA : 0 < σ₂Sq + 2 * Γ) (hB : 0 < σ₄Sq) (hε : 0 < ε) :
    0 < boostedDepOptM2 σ₂Sq σ₄Sq Γ t₁ t₂ ε := by
  rw [boostedDepOptM2_apply]
  have hζ1 : 0 < t₂ / t₁ - 1 := sub_pos.mpr ((one_lt_div ht₁).mpr ht₁₂)
  have hrad : 0 < Real.sqrt ((σ₂Sq + 2 * Γ) * σ₄Sq / (t₂ / t₁ - 1)) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos hA hB) hζ1)
  exact div_pos (by linarith) (sq_pos_of_pos hε)

private lemma boostedDepOptM1_eq_sqrt_form {σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ}
    (hA : 0 ≤ σ₂Sq + 2 * Γ) (hB : 0 ≤ σ₄Sq) :
    boostedDepOptM1 σ₂Sq σ₄Sq Γ t₁ t₂ ε =
      (Real.sqrt (σ₂Sq + 2 * Γ) ^ 2 +
        Real.sqrt (σ₂Sq + 2 * Γ) * Real.sqrt σ₄Sq * Real.sqrt (t₂ / t₁ - 1)) / ε ^ 2 := by
  rw [boostedDepOptM1_apply, Real.sq_sqrt hA,
    Real.sqrt_mul (mul_nonneg hA hB), Real.sqrt_mul hA]

private lemma boostedDepOptM2_eq_sqrt_form {σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ}
    (hA : 0 ≤ σ₂Sq + 2 * Γ) (hB : 0 ≤ σ₄Sq) :
    boostedDepOptM2 σ₂Sq σ₄Sq Γ t₁ t₂ ε =
      (Real.sqrt σ₄Sq ^ 2 +
        Real.sqrt (σ₂Sq + 2 * Γ) * Real.sqrt σ₄Sq / Real.sqrt (t₂ / t₁ - 1)) / ε ^ 2 := by
  rw [boostedDepOptM2_apply, Real.sq_sqrt hB,
    Real.sqrt_div (mul_nonneg hA hB), Real.sqrt_mul hA]

private lemma sq_add_div_le_sq_add_mul {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hle : b ≤ c * a) :
    b ^ 2 + a * b / c ≤ a ^ 2 + a * b * c := by
  have hdiff : a ^ 2 + a * b * c - (b ^ 2 + a * b / c) =
      (a + b * c) * (c * a - b) / c := by
    field_simp [hc.ne']
    ring
  have hnn : 0 ≤ (a + b * c) * (c * a - b) / c :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle)) hc.le
  linarith

/-- Feasibility ordering $m_{2, \mathrm{D}}^* \le m_{1, \mathrm{D}}^*$ under the sample-reuse
regime condition $\sigma_4^2 \le (t_2 / t_1 - 1) (\sigma_2^2 + 2\Gamma)$. -/
theorem boostedDepOptM2_le_boostedDepOptM1 {σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hA : 0 < σ₂Sq + 2 * Γ) (hB : 0 < σ₄Sq)
    (hreg : σ₄Sq ≤ (t₂ / t₁ - 1) * (σ₂Sq + 2 * Γ)) :
    boostedDepOptM2 σ₂Sq σ₄Sq Γ t₁ t₂ ε ≤ boostedDepOptM1 σ₂Sq σ₄Sq Γ t₁ t₂ ε := by
  rw [boostedDepOptM2_eq_sqrt_form hA.le hB.le, boostedDepOptM1_eq_sqrt_form hA.le hB.le]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
  have hz : 0 < t₂ / t₁ - 1 := sub_pos.mpr ((one_lt_div ht₁).mpr ht₁₂)
  have h_le : Real.sqrt σ₄Sq ≤ Real.sqrt (t₂ / t₁ - 1) * Real.sqrt (σ₂Sq + 2 * Γ) := by
    rw [← Real.sqrt_mul hz.le]
    exact Real.sqrt_le_sqrt hreg
  exact sq_add_div_le_sq_add_mul (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB)
    (Real.sqrt_pos.mpr hz) h_le

/-- Strict positivity of `PaperLib.ProbabilityTheory.boostedDepOptM1` whenever
$\sigma_2^2 + 2\Gamma > 0$ and $\varepsilon > 0$. -/
theorem boostedDepOptM1_pos {σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ}
    (hA : 0 < σ₂Sq + 2 * Γ) (hε : 0 < ε) :
    0 < boostedDepOptM1 σ₂Sq σ₄Sq Γ t₁ t₂ ε := by
  rw [boostedDepOptM1_apply]
  have hrad : 0 ≤ Real.sqrt ((σ₂Sq + 2 * Γ) * σ₄Sq * (t₂ / t₁ - 1)) := Real.sqrt_nonneg _
  exact div_pos (by linarith) (sq_pos_of_pos hε)

private lemma dep_variance_algebra {a b c ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hε : 0 < ε) :
    a ^ 2 / ((a ^ 2 + a * b * c) / ε ^ 2) + b ^ 2 / ((b ^ 2 + a * b / c) / ε ^ 2) = ε ^ 2 := by
  have hn1 : a ^ 2 + a * b * c ≠ 0 := by positivity
  have hn2 : b ^ 2 + a * b / c ≠ 0 := by positivity
  field_simp [hc.ne', hε.ne', hn1, hn2]
  ring

/-- Exact variance attainment $V_{\mathrm{D}}(\sigma_2^2, \sigma_4^2, \Gamma; m_{1, \mathrm{D}}^*,
m_{2, \mathrm{D}}^*) = \varepsilon^2$ under the sample-reuse regime condition
$\sigma_4^2 \le (t_2 / t_1 - 1) (\sigma_2^2 + 2\Gamma)$. -/
theorem boostedDepVariance_opt_eq {σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hA : 0 < σ₂Sq + 2 * Γ) (hB : 0 < σ₄Sq) (hε : 0 < ε)
    (hreg : σ₄Sq ≤ (t₂ / t₁ - 1) * (σ₂Sq + 2 * Γ)) :
    boostedDepVariance σ₂Sq σ₄Sq Γ
        (boostedDepOptM1 σ₂Sq σ₄Sq Γ t₁ t₂ ε) (boostedDepOptM2 σ₂Sq σ₄Sq Γ t₁ t₂ ε) = ε ^ 2 := by
  have hle := boostedDepOptM2_le_boostedDepOptM1 (ε := ε) ht₁ ht₁₂ hA hB hreg
  rw [boostedDepVariance_apply, max_eq_left hle, ← add_div,
    boostedDepOptM1_eq_sqrt_form hA.le hB.le, boostedDepOptM2_eq_sqrt_form hA.le hB.le]
  have hz : 0 < t₂ / t₁ - 1 := sub_pos.mpr ((one_lt_div ht₁).mpr ht₁₂)
  simpa [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le] using
    dep_variance_algebra (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB) (Real.sqrt_pos.mpr hz) hε

/-- Closed-form optimal computational cost
$g_{\mathrm{D}}(t_1, t_2; m_{1, \mathrm{D}}^*, m_{2, \mathrm{D}}^*) =
(\sqrt{(\sigma_2^2 + 2\Gamma) t_1} + \sqrt{\sigma_4^2 (t_2 - t_1)})^2 / \varepsilon^2$ under the
sample-reuse regime condition $\sigma_4^2 \le (t_2 / t_1 - 1) (\sigma_2^2 + 2\Gamma)$. -/
theorem boostedDepCost_opt_eq {σ₂Sq σ₄Sq Γ t₁ t₂ ε : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hA : 0 < σ₂Sq + 2 * Γ) (hB : 0 < σ₄Sq)
    (hreg : σ₄Sq ≤ (t₂ / t₁ - 1) * (σ₂Sq + 2 * Γ)) :
    boostedDepCost t₁ t₂
        (boostedDepOptM1 σ₂Sq σ₄Sq Γ t₁ t₂ ε) (boostedDepOptM2 σ₂Sq σ₄Sq Γ t₁ t₂ ε) =
      (Real.sqrt ((σ₂Sq + 2 * Γ) * t₁) + Real.sqrt (σ₄Sq * (t₂ - t₁))) ^ 2 / ε ^ 2 := by
  -- Step 1: Rewrite the cost on the active branch `m₂ ≤ m₁` as `m₁ * t₁ + m₂ * (t₂ - t₁)`.
  have hle := boostedDepOptM2_le_boostedDepOptM1 (ε := ε) ht₁ ht₁₂ hA hB hreg
  rw [boostedDepCost_of_le t₁ t₂ hle]
  have hrearr : (boostedDepOptM1 σ₂Sq σ₄Sq Γ t₁ t₂ ε - boostedDepOptM2 σ₂Sq σ₄Sq Γ t₁ t₂ ε) * t₁ +
      boostedDepOptM2 σ₂Sq σ₄Sq Γ t₁ t₂ ε * t₂ =
      boostedDepOptM1 σ₂Sq σ₄Sq Γ t₁ t₂ ε * t₁ +
        boostedDepOptM2 σ₂Sq σ₄Sq Γ t₁ t₂ ε * (t₂ - t₁) := by ring
  rw [hrearr, boostedDepOptM1_apply, boostedDepOptM2_apply]
  -- Step 2: Identify both cross-terms with `u * v`, where `u = √(A * t₁)` and
  -- `v = √(B * (t₂ - t₁))`.
  let A := σ₂Sq + 2 * Γ
  let B := σ₄Sq
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  have hz_eq : t₂ / t₁ - 1 = (t₂ - t₁) / t₁ := by field_simp [ht₁.ne']
  let u := Real.sqrt (A * t₁)
  let v := Real.sqrt (B * (t₂ - t₁))
  have hr1 : Real.sqrt (A * B * (t₂ / t₁ - 1)) * t₁ = u * v := by
    have hp : A * B * (t₂ / t₁ - 1) * t₁ ^ 2 = (A * t₁) * (B * (t₂ - t₁)) := by
      rw [hz_eq]; field_simp [ht₁.ne']
    calc Real.sqrt (A * B * (t₂ / t₁ - 1)) * t₁
        = Real.sqrt (A * B * (t₂ / t₁ - 1)) * Real.sqrt (t₁ ^ 2) := by rw [Real.sqrt_sq ht₁.le]
      _ = Real.sqrt (A * B * (t₂ / t₁ - 1) * t₁ ^ 2) := by
          rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hA.le hB.le)
            (by rw [hz_eq]; exact div_nonneg hdt.le ht₁.le))]
      _ = Real.sqrt ((A * t₁) * (B * (t₂ - t₁))) := by rw [hp]
      _ = u * v := Real.sqrt_mul (mul_nonneg hA.le ht₁.le) _
  have hr2 : Real.sqrt (A * B / (t₂ / t₁ - 1)) * (t₂ - t₁) = u * v := by
    have hp : A * B / (t₂ / t₁ - 1) * (t₂ - t₁) ^ 2 = (A * t₁) * (B * (t₂ - t₁)) := by
      rw [hz_eq]; field_simp [ht₁.ne', hdt.ne']
    calc Real.sqrt (A * B / (t₂ / t₁ - 1)) * (t₂ - t₁)
        = Real.sqrt (A * B / (t₂ / t₁ - 1)) * Real.sqrt ((t₂ - t₁) ^ 2) := by
          rw [Real.sqrt_sq hdt.le]
      _ = Real.sqrt (A * B / (t₂ / t₁ - 1) * (t₂ - t₁) ^ 2) := by
          rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hA.le hB.le)
            (by rw [hz_eq]; exact div_nonneg hdt.le ht₁.le))]
      _ = Real.sqrt ((A * t₁) * (B * (t₂ - t₁))) := by rw [hp]
      _ = u * v := Real.sqrt_mul (mul_nonneg hA.le ht₁.le) _
  -- Step 3: Collect terms into `(u + v) ^ 2 / ε ^ 2`.
  have hu2 : u ^ 2 = A * t₁ := Real.sq_sqrt (mul_nonneg hA.le ht₁.le)
  have hv2 : v ^ 2 = B * (t₂ - t₁) := Real.sq_sqrt (mul_nonneg hB.le hdt.le)
  change (A + Real.sqrt (A * B * (t₂ / t₁ - 1))) / ε ^ 2 * t₁ +
    (B + Real.sqrt (A * B / (t₂ / t₁ - 1))) / ε ^ 2 * (t₂ - t₁) = (u + v) ^ 2 / ε ^ 2
  calc (A + Real.sqrt (A * B * (t₂ / t₁ - 1))) / ε ^ 2 * t₁ +
        (B + Real.sqrt (A * B / (t₂ / t₁ - 1))) / ε ^ 2 * (t₂ - t₁)
      = (A * t₁ + Real.sqrt (A * B * (t₂ / t₁ - 1)) * t₁ +
          B * (t₂ - t₁) + Real.sqrt (A * B / (t₂ / t₁ - 1)) * (t₂ - t₁)) / ε ^ 2 := by ring
    _ = (u ^ 2 + u * v + v ^ 2 + u * v) / ε ^ 2 := by rw [hr1, hr2, ← hu2, ← hv2]
    _ = (u + v) ^ 2 / ε ^ 2 := by ring

/-- Global computational cost optimality of `(boostedDepOptM1, boostedDepOptM2)` across all
sample-reusing allocations $0 < m_2 \le m_1$ satisfying
$V_{\mathrm{D}}(\sigma_2^2, \sigma_4^2, \Gamma; m_1, m_2) \le \varepsilon^2$. -/
theorem boostedDepCost_opt_le {σ₂Sq σ₄Sq Γ t₁ t₂ ε m₁ m₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hA : 0 < σ₂Sq + 2 * Γ) (hB : 0 < σ₄Sq) (hε : 0 < ε)
    (hreg : σ₄Sq ≤ (t₂ / t₁ - 1) * (σ₂Sq + 2 * Γ))
    (hm₂ : 0 < m₂) (hm₂₁ : m₂ ≤ m₁)
    (hvar : boostedDepVariance σ₂Sq σ₄Sq Γ m₁ m₂ ≤ ε ^ 2) :
    boostedDepCost t₁ t₂
        (boostedDepOptM1 σ₂Sq σ₄Sq Γ t₁ t₂ ε) (boostedDepOptM2 σ₂Sq σ₄Sq Γ t₁ t₂ ε) ≤
      boostedDepCost t₁ t₂ m₁ m₂ := by
  have hm₁ : 0 < m₁ := lt_of_lt_of_le hm₂ hm₂₁
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  rw [boostedDepCost_opt_eq ht₁ ht₁₂ hA hB hreg, boostedDepCost_of_le t₁ t₂ hm₂₁]
  have hcost_eq : (m₁ - m₂) * t₁ + m₂ * t₂ = m₁ * t₁ + m₂ * (t₂ - t₁) := by ring
  rw [hcost_eq]
  rw [boostedDepVariance_apply, max_eq_left hm₂₁] at hvar
  have hvar' : (σ₂Sq + 2 * Γ) / m₁ + σ₄Sq / m₂ ≤ ε ^ 2 := by rw [add_div]; exact hvar
  have hcs := two_term_cauchy_schwarz hA.le hB.le ht₁.le hdt.le hm₁ hm₂
  have hcost_nonneg : 0 ≤ m₁ * t₁ + m₂ * (t₂ - t₁) := by positivity
  have hbound : (Real.sqrt ((σ₂Sq + 2 * Γ) * t₁) + Real.sqrt (σ₄Sq * (t₂ - t₁))) ^ 2 ≤
      ε ^ 2 * (m₁ * t₁ + m₂ * (t₂ - t₁)) :=
    hcs.trans (mul_le_mul_of_nonneg_right hvar' hcost_nonneg)
  exact (div_le_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)

/-- Strict computational cost dominance of sample reuse over independent sampling: whenever
$0 < t_1 < t_2$, $\sigma_2, \sigma_4 > 0$, $\Gamma \le 0$, $\sigma_2^2 + 2\Gamma > 0$,
$\sigma_4^2 \le (t_2 / t_1 - 1) (\sigma_2^2 + 2\Gamma)$, and $\varepsilon > 0$, the optimal
sample-reusing cost is strictly smaller than the optimal independent-sample cost. -/
theorem boostedDepCost_opt_lt_boostedIndepCost_opt {σ₂ σ₄ Γ t₁ t₂ ε : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (hσ₂ : 0 < σ₂) (hσ₄ : 0 < σ₄)
    (hΓ : Γ ≤ 0) (hA : 0 < σ₂ ^ 2 + 2 * Γ)
    (hreg : σ₄ ^ 2 ≤ (t₂ / t₁ - 1) * (σ₂ ^ 2 + 2 * Γ)) (hε : 0 < ε) :
    boostedDepCost t₁ t₂
        (boostedDepOptM1 (σ₂ ^ 2) (σ₄ ^ 2) Γ t₁ t₂ ε)
        (boostedDepOptM2 (σ₂ ^ 2) (σ₄ ^ 2) Γ t₁ t₂ ε) <
      boostedIndepCost t₁ t₂
        (boostedIndepOptM1 σ₂ σ₄ t₁ t₂ ε)
        (boostedIndepOptM2 σ₂ σ₄ t₁ t₂ ε) := by
  have ht₂ : 0 < t₂ := lt_trans ht₁ ht₁₂
  have hB : 0 < σ₄ ^ 2 := sq_pos_of_pos hσ₄
  rw [boostedDepCost_opt_eq ht₁ ht₁₂ hA hB hreg, boostedIndepCost_opt_eq ht₁ ht₂]
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hε)
  have h1 : Real.sqrt ((σ₂ ^ 2 + 2 * Γ) * t₁) ≤ σ₂ * Real.sqrt t₁ := by
    have hle : (σ₂ ^ 2 + 2 * Γ) * t₁ ≤ σ₂ ^ 2 * t₁ :=
      mul_le_mul_of_nonneg_right (by linarith) ht₁.le
    calc Real.sqrt ((σ₂ ^ 2 + 2 * Γ) * t₁)
        ≤ Real.sqrt (σ₂ ^ 2 * t₁) := Real.sqrt_le_sqrt hle
      _ = σ₂ * Real.sqrt t₁ := by rw [Real.sqrt_mul (sq_nonneg σ₂), Real.sqrt_sq hσ₂.le]
  have h2 : Real.sqrt (σ₄ ^ 2 * (t₂ - t₁)) < σ₄ * Real.sqrt t₂ := by
    have hlt : σ₄ ^ 2 * (t₂ - t₁) < σ₄ ^ 2 * t₂ :=
      mul_lt_mul_of_pos_left (by linarith) hB
    have hnn : 0 ≤ σ₄ ^ 2 * (t₂ - t₁) := mul_nonneg hB.le (sub_nonneg.mpr ht₁₂.le)
    calc Real.sqrt (σ₄ ^ 2 * (t₂ - t₁))
        < Real.sqrt (σ₄ ^ 2 * t₂) := Real.sqrt_lt_sqrt hnn hlt
      _ = σ₄ * Real.sqrt t₂ := by rw [Real.sqrt_mul (sq_nonneg σ₄), Real.sqrt_sq hσ₄.le]
  have hsum_lt : Real.sqrt ((σ₂ ^ 2 + 2 * Γ) * t₁) + Real.sqrt (σ₄ ^ 2 * (t₂ - t₁)) <
      σ₂ * Real.sqrt t₁ + σ₄ * Real.sqrt t₂ := add_lt_add_of_le_of_lt h1 h2
  have hnn_lhs : 0 ≤ Real.sqrt ((σ₂ ^ 2 + 2 * Γ) * t₁) + Real.sqrt (σ₄ ^ 2 * (t₂ - t₁)) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact pow_lt_pow_left₀ hsum_lt hnn_lhs two_ne_zero

private theorem boostedDepCost_lt_boostedIndepCost_witness :
    0 < boostedDepOptM2 ((2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) (-1 / 2) 1 2 1 ∧
      boostedDepOptM2 ((2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) (-1 / 2) 1 2 1 ≤
        boostedDepOptM1 ((2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) (-1 / 2) 1 2 1 ∧
      boostedDepVariance ((2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) (-1 / 2)
          (boostedDepOptM1 ((2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) (-1 / 2) 1 2 1)
          (boostedDepOptM2 ((2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) (-1 / 2) 1 2 1) = 1 ∧
      boostedDepCost 1 2
          (boostedDepOptM1 ((2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) (-1 / 2) 1 2 1)
          (boostedDepOptM2 ((2 : ℝ) ^ 2) ((1 : ℝ) ^ 2) (-1 / 2) 1 2 1) <
        boostedIndepCost 1 2 (boostedIndepOptM1 2 1 1 2 1) (boostedIndepOptM2 2 1 1 2 1) := by
  have ht₁ : (0 : ℝ) < 1 := by norm_num
  have ht₁₂ : (1 : ℝ) < 2 := by norm_num
  have hA : (0 : ℝ) < (2 : ℝ) ^ 2 + 2 * (-1 / 2) := by norm_num
  have hB : (0 : ℝ) < (1 : ℝ) ^ 2 := by norm_num
  have hreg : (1 : ℝ) ^ 2 ≤ ((2 : ℝ) / 1 - 1) * ((2 : ℝ) ^ 2 + 2 * (-1 / 2)) := by norm_num
  refine ⟨boostedDepOptM2_pos ht₁ ht₁₂ hA hB zero_lt_one,
    boostedDepOptM2_le_boostedDepOptM1 ht₁ ht₁₂ hA hB hreg,
    ?_,
    boostedDepCost_opt_lt_boostedIndepCost_opt ht₁ ht₁₂ zero_lt_two zero_lt_one (by norm_num) hA
      hreg zero_lt_one⟩
  simpa using boostedDepVariance_opt_eq ht₁ ht₁₂ hA hB zero_lt_one hreg

end SampleAllocationOptimality

section ProbabilitySpaceWitness

open Finset MeasureTheory
open scoped ENNReal

private noncomputable def rademacherUniform8 : Measure (Fin 8) :=
  (8 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_rademacherUniform8 :
    IsProbabilityMeasure rademacherUniform8 := by
  refine ⟨?_⟩
  rw [rademacherUniform8, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_rademacherUniform8 (f : Fin 8 → ℝ) :
    ∫ ω, f ω ∂rademacherUniform8 = (1 / 8 : ℝ) * ∑ ω : Fin 8, f ω := by
  have := isProbabilityMeasure_rademacherUniform8
  rw [integral_fintype (.of_finite)]
  simp [rademacherUniform8, Measure.real, ← Finset.mul_sum]

private lemma covariance_rademacherUniform8 {f g : Fin 8 → ℝ}
    (hf : ∑ ω : Fin 8, f ω = 0) (hg : ∑ ω : Fin 8, g ω = 0) :
    cov[f, g; rademacherUniform8] = (1 / 8 : ℝ) * ∑ ω : Fin 8, f ω * g ω := by
  dsimp only [covariance]
  have hif : ∫ ω, f ω ∂rademacherUniform8 = 0 := by
    rw [integral_rademacherUniform8, hf, mul_zero]
  have hig : ∫ ω, g ω ∂rademacherUniform8 = 0 := by
    rw [integral_rademacherUniform8, hg, mul_zero]
  simp only [hif, hig, sub_zero]
  exact integral_rademacherUniform8 (fun ω ↦ f ω * g ω)

private def rad8Vec0 : Fin 8 → ℝ := ![1, 1, 1, 1, -1, -1, -1, -1]

private def rad8Vec1 : Fin 8 → ℝ := ![1, 1, -1, -1, 1, 1, -1, -1]

private def rad8Vec2 : Fin 8 → ℝ := ![1, -1, 1, -1, 1, -1, 1, -1]

private def rad8Vec3 : Fin 8 → ℝ := ![1, -1, -1, 1, -1, 1, 1, -1]

private def witnessCoarseSample : ℕ → Fin 8 → ℝ
  | 0 => fun ω ↦ 10 * rad8Vec0 ω
  | 1 => fun ω ↦ 10 * rad8Vec1 ω
  | 2 => fun ω ↦ 10 * rad8Vec2 ω
  | _ + 3 => 0

private def witnessFineSample : ℕ → Fin 8 → ℝ
  | 0 => fun ω ↦ 7 * rad8Vec0 ω + 4 * rad8Vec2 ω
  | 2 => fun ω ↦ 7 * rad8Vec2 ω + 4 * rad8Vec3 ω
  | _ => 0

/-- Concrete probability-space realization on `Fin 8` demonstrating that the hypotheses of
`PaperLib.ProbabilityTheory.variance_boostedDepEstimator_eq` and
`PaperLib.ProbabilityTheory.variance_boostedIndepEstimator_eq` are jointly satisfiable with positive
variances $\sigma_2^2 = 100$, $\sigma_4^2 = 25$, strictly negative coupled covariance
$\Gamma = -30 < 0$ satisfying $\sigma_2^2 + 2\Gamma = 40 > 0$, and strict variance reduction
$\mathrm{Var}_\mu(\Theta_{\mathrm{D}}) < \mathrm{Var}_\mu(\Theta_{\mathrm{I}})$. -/
theorem exists_variance_boostedDepEstimator_lt_indep :
    ∃ (μ : Measure (Fin 8)) (X₀ X₁ : ℕ → Fin 8 → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ j < 2, MemLp (X₀ j) 2 μ) ∧
      (∀ i < 1, MemLp (fun ω ↦ ((1 : ℕ) : ℝ) * (X₁ i ω - X₀ i ω)) 2 μ) ∧
      (∀ i < 1, MemLp (fun ω ↦ ((1 : ℕ) : ℝ) * (X₁ (2 + i) ω - X₀ (2 + i) ω)) 2 μ) ∧
      (∀ j < 2, variance (X₀ j) μ = 100) ∧
      (∀ i < 1, variance (fun ω ↦ ((1 : ℕ) : ℝ) * (X₁ i ω - X₀ i ω)) μ = 25) ∧
      (∀ i < 1, variance (fun ω ↦ ((1 : ℕ) : ℝ) * (X₁ (2 + i) ω - X₀ (2 + i) ω)) μ = 25) ∧
      (∀ j₁ < 2, ∀ j₂ < 2, j₁ ≠ j₂ → cov[X₀ j₁, X₀ j₂; μ] = 0) ∧
      (∀ j < 2, ∀ i < 1, j ≠ i →
        cov[X₀ j, fun ω ↦ ((1 : ℕ) : ℝ) * (X₁ i ω - X₀ i ω); μ] = 0) ∧
      (∀ k < min 2 1,
        cov[X₀ k, fun ω ↦ ((1 : ℕ) : ℝ) * (X₁ k ω - X₀ k ω); μ] = -30) ∧
      (∀ j < 2, ∀ i < 1,
        cov[X₀ j, fun ω ↦ ((1 : ℕ) : ℝ) * (X₁ (2 + i) ω - X₀ (2 + i) ω); μ] = 0) ∧
      variance (fun ω ↦ boostedDepEstimator 2 1 1 (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) μ = 45 ∧
      variance (fun ω ↦ boostedIndepEstimator 2 1 1 (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) μ = 75 ∧
      variance (fun ω ↦ boostedDepEstimator 2 1 1 (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) μ <
        variance (fun ω ↦ boostedIndepEstimator 2 1 1 (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) μ := by
  -- Step 1: Set up the uniform measure on `Fin 8` and centered Rademacher sample blocks.
  let μ := rademacherUniform8
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_rademacherUniform8
  let X₀ := witnessCoarseSample
  let X₁ := witnessFineSample
  let Δd : ℕ → Fin 8 → ℝ := fun i ω ↦ ((1 : ℕ) : ℝ) * (X₁ i ω - X₀ i ω)
  let Δi : ℕ → Fin 8 → ℝ := fun i ω ↦ ((1 : ℕ) : ℝ) * (X₁ (2 + i) ω - X₀ (2 + i) ω)
  have hmem₀ : ∀ j < 2, MemLp (X₀ j) 2 μ := fun _ _ ↦ MemLp.of_discrete
  have hmemΔd : ∀ i < 1, MemLp (Δd i) 2 μ := fun _ _ ↦ MemLp.of_discrete
  have hmemΔi : ∀ i < 1, MemLp (Δi i) 2 μ := fun _ _ ↦ MemLp.of_discrete
  have hs0 : ∑ ω : Fin 8, X₀ 0 ω = 0 := by
    rw [Fin.sum_univ_eight]; norm_num [X₀, witnessCoarseSample, rad8Vec0]
  have hs1 : ∑ ω : Fin 8, X₀ 1 ω = 0 := by
    rw [Fin.sum_univ_eight]; norm_num [X₀, witnessCoarseSample, rad8Vec1]
  have hsd : ∑ ω : Fin 8, Δd 0 ω = 0 := by
    rw [Fin.sum_univ_eight]
    norm_num [Δd, X₀, X₁, witnessCoarseSample, witnessFineSample, rad8Vec0, rad8Vec2]
  have hsi : ∑ ω : Fin 8, Δi 0 ω = 0 := by
    rw [Fin.sum_univ_eight]
    norm_num [Δi, X₀, X₁, witnessCoarseSample, witnessFineSample, rad8Vec2, rad8Vec3]
  -- Step 2: Verify exact variances and pairwise covariances across both sample blocks.
  have hvar₀ : ∀ j < 2, variance (X₀ j) μ = 100 := by
    intro j hj
    rw [← covariance_self (Measurable.of_discrete.aemeasurable)]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [covariance_rademacherUniform8 hs0 hs0, Fin.sum_univ_eight]
      norm_num [X₀, witnessCoarseSample, rad8Vec0]
    · rw [covariance_rademacherUniform8 hs1 hs1, Fin.sum_univ_eight]
      norm_num [X₀, witnessCoarseSample, rad8Vec1]
  have hvarΔd : ∀ i < 1, variance (Δd i) μ = 25 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [← covariance_self (Measurable.of_discrete.aemeasurable),
      covariance_rademacherUniform8 hsd hsd, Fin.sum_univ_eight]
    norm_num [Δd, X₀, X₁, witnessCoarseSample, witnessFineSample, rad8Vec0, rad8Vec2]
  have hvarΔi : ∀ i < 1, variance (Δi i) μ = 25 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [← covariance_self (Measurable.of_discrete.aemeasurable),
      covariance_rademacherUniform8 hsi hsi, Fin.sum_univ_eight]
    norm_num [Δi, X₀, X₁, witnessCoarseSample, witnessFineSample, rad8Vec2, rad8Vec3]
  have hcov₀ : ∀ j₁ < 2, ∀ j₂ < 2, j₁ ≠ j₂ → cov[X₀ j₁, X₀ j₂; μ] = 0 := by
    intro j₁ hj₁ j₂ hj₂ hne
    rcases (by omega : (j₁ = 0 ∧ j₂ = 1) ∨ (j₁ = 1 ∧ j₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [covariance_rademacherUniform8 hs0 hs1, Fin.sum_univ_eight]
      norm_num [X₀, witnessCoarseSample, rad8Vec0, rad8Vec1]
    · rw [covariance_rademacherUniform8 hs1 hs0, Fin.sum_univ_eight]
      norm_num [X₀, witnessCoarseSample, rad8Vec0, rad8Vec1]
  have hcov_diff : ∀ j < 2, ∀ i < 1, j ≠ i → cov[X₀ j, Δd i; μ] = 0 := by
    intro j hj i hi hne
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0 hj1
    rw [covariance_rademacherUniform8 hs1 hsd, Fin.sum_univ_eight]
    norm_num [Δd, X₀, X₁, witnessCoarseSample, witnessFineSample, rad8Vec0, rad8Vec1, rad8Vec2]
  have hcov_same : ∀ k < min 2 1, cov[X₀ k, Δd k; μ] = -30 := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [covariance_rademacherUniform8 hs0 hsd, Fin.sum_univ_eight]
    norm_num [Δd, X₀, X₁, witnessCoarseSample, witnessFineSample, rad8Vec0, rad8Vec2]
  have hcov_cross : ∀ j < 2, ∀ i < 1, cov[X₀ j, Δi i; μ] = 0 := by
    intro j hj i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [covariance_rademacherUniform8 hs0 hsi, Fin.sum_univ_eight]
      norm_num [Δi, X₀, X₁, witnessCoarseSample, witnessFineSample, rad8Vec0, rad8Vec2, rad8Vec3]
    · rw [covariance_rademacherUniform8 hs1 hsi, Fin.sum_univ_eight]
      norm_num [Δi, X₀, X₁, witnessCoarseSample, witnessFineSample, rad8Vec1, rad8Vec2, rad8Vec3]
  -- Step 3: Evaluate both estimator variances via the exact variance formulas.
  have hdep_eq :
      variance (fun ω ↦ boostedDepEstimator 2 1 1 (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) μ = 45 := by
    rw [variance_boostedDepEstimator_eq (by omega) (by omega) hmem₀ hmemΔd hvar₀ hvarΔd hcov₀
      (fun i₁ hi₁ i₂ hi₂ hne ↦ absurd (by omega) hne) hcov_diff hcov_same,
      boostedDepVariance_apply]
    norm_num
  have hindep_eq :
      variance (fun ω ↦ boostedIndepEstimator 2 1 1 (fun k ↦ X₀ k ω) (fun k ↦ X₁ k ω)) μ = 75 := by
    rw [variance_boostedIndepEstimator_eq (by omega) (by omega) hmem₀ hmemΔi hvar₀ hvarΔi hcov₀
      (fun i₁ hi₁ i₂ hi₂ hne ↦ absurd (by omega) hne) hcov_cross,
      boostedIndepVariance_apply]
    norm_num
  refine ⟨μ, X₀, X₁, hprob, hmem₀, hmemΔd, hmemΔi, hvar₀, hvarΔd, hvarΔi, hcov₀,
    hcov_diff, hcov_same, hcov_cross, hdep_eq, hindep_eq, ?_⟩
  linarith

end ProbabilitySpaceWitness

end PaperLib.ProbabilityTheory
