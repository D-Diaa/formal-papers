/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.InformationTheory.Renyi.Divergence

import PaperLib.InformationTheory.KullbackLeibler.Gaussian

/-!
# Fractional (Tempered) Posteriors, KL-Variance Balls, and Rényi Contraction

This module develops general fractional ($\rho$-tempered) Bayesian posteriors on arbitrary
measurable parameter and sample spaces under standard Lean axioms without assuming a single
dominating reference measure, together with Kullback–Leibler variance neighborhoods and the
Bhattacharya–Pati–Yang / Zhang non-asymptotic and asymptotic Rényi divergence contraction theorem.

## Main definitions

* `PaperLib.ProbabilityTheory.temperedPosteriorPartition`: unnormalized tempered posterior
  partition function $Z_\rho(x) = \int_\Theta r(\theta, x)^\rho \, \mathrm{d}\pi_0(\theta)$.
* `PaperLib.ProbabilityTheory.temperedPosterior`: $\rho$-tempered posterior probability measure
  $\pi_\rho(\cdot \mid x) \propto r(\theta, x)^\rho \, \mathrm{d}\pi_0(\theta)$, defaulting to
  the prior $\pi_0$ on the normalization degeneracy $\{Z_\rho(x) \in \{0, \infty\}\}$ so that
  `IsProbabilityMeasure (temperedPosterior prior r ρ x)` holds everywhere.
* `PaperLib.ProbabilityTheory.temperedPosteriorOfDensity`: specialization to likelihood ratios
  $p_\theta(x) / p_{\theta_0}(x)$ of positive densities with respect to a $\sigma$-finite measure.
* `PaperLib.ProbabilityTheory.klVarianceBall`: Kullback–Leibler and centered
  log-likelihood-ratio variance neighborhood
  $\{\theta \mid \mathrm{KL}(P_{\theta_0} \Vert P_\theta) \le \eta,\;
  \mathrm{Var}_{P_{\theta_0}}(\mathrm{llr}(P_{\theta_0}, P_\theta)) \le \eta\}$.

## Main results

* `PaperLib.ProbabilityTheory.isProbabilityMeasure_temperedPosterior`,
  `PaperLib.ProbabilityTheory.measurable_temperedPosteriorPartition`,
  `PaperLib.ProbabilityTheory.measurable_temperedPosterior_apply`,
  `PaperLib.ProbabilityTheory.rnDeriv_withDensity_div_ae_eq`,
  `PaperLib.ProbabilityTheory.mem_klVarianceBall_of_integral_sq_le`: normalization, measurability,
  density-ratio consistency, and second-moment criterion for KL-variance balls.
* `PaperLib.ProbabilityTheory.integral_temperedPosterior_renyiDiv_gt_le`,
  `PaperLib.ProbabilityTheory.le_integral_temperedPosterior_renyiDiv_le`,
  `PaperLib.ProbabilityTheory.tendsto_integral_temperedPosterior_renyiDiv_le`: non-asymptotic and
  asymptotic Rényi divergence contraction bounds for $\rho$-tempered posteriors ($0 < \rho < 1$).
* `PaperLib.ProbabilityTheory.mem_klVarianceBall_gaussianReal_unit`,
  `PaperLib.ProbabilityTheory.exists_diracPrior_temperedPosterior_not_contracting`: univariate
  Gaussian location KL-variance bound and prior-mass sharpness counterexample.

## References

* A. Bhattacharya, D. Pati, and Y. Yang, "Bayesian fractional posteriors",
  *Ann. Statist.* **47** (2019), no. 1, 39–66, `doi:10.1214/18-aos1712`.
* T. Zhang, "From $\epsilon$-entropy to KL-entropy: analysis of minimum information complexity
  density estimation", *Ann. Statist.* **34** (2006), no. 5, 2180–2210,
  `doi:10.1214/009053606000000704`.
* S. Ghosal and A. van der Vaart, *Fundamentals of Nonparametric Bayesian Inference*,
  Cambridge University Press, 2017, `doi:10.1017/9781139029834`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib

namespace ProbabilityTheory

/-! ### Tempered Posterior Partition and Measure -/

section TemperedPosterior

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- Unnormalized partition function
$Z_\rho(x) = \int_\Theta r(\theta, x)^\rho \, \mathrm{d}\pi_0(\theta)$ of a $\rho$-tempered
posterior for a prior $\pi_0$ and likelihood-ratio kernel $r$. -/
@[expose] noncomputable def temperedPosteriorPartition (prior : Measure Θ) (r : Θ → 𝓧 → ℝ≥0∞)
    (ρ : ℝ) (x : 𝓧) : ℝ≥0∞ :=
  ∫⁻ θ, r θ x ^ ρ ∂prior

omit [MeasurableSpace 𝓧] in
/-- Unfolding equation for `PaperLib.ProbabilityTheory.temperedPosteriorPartition`. -/
lemma temperedPosteriorPartition_def (prior : Measure Θ) (r : Θ → 𝓧 → ℝ≥0∞) (ρ : ℝ)
    (x : 𝓧) :
    temperedPosteriorPartition prior r ρ x = ∫⁻ θ, r θ x ^ ρ ∂prior := rfl

/-- When the likelihood-ratio kernel $r$ is jointly measurable and the prior is $s$-finite, the
partition function $x \mapsto Z_\rho(x)$ is measurable. -/
@[fun_prop]
theorem measurable_temperedPosteriorPartition (prior : Measure Θ) [SFinite prior]
    {r : Θ → 𝓧 → ℝ≥0∞} (hr : Measurable (Function.uncurry r)) (ρ : ℝ) :
    Measurable (temperedPosteriorPartition prior r ρ) := by
  have hpow : Measurable (fun p : Θ × 𝓧 ↦ r p.1 p.2 ^ ρ) :=
    hr.pow_const ρ
  exact hpow.lintegral_prod_left'

/-- The **$\rho$-tempered (fractional) posterior** $\pi_\rho(\cdot \mid x)$ associated to a prior
`prior` and likelihood-ratio kernel
$r(\theta, x) \approx \frac{\mathrm{d}P_\theta}{\mathrm{d}P_{\theta_0}}(x)$, normalized on
$\{0 < Z_\rho(x) < \infty\}$ and defaulting to `prior` on $\{Z_\rho(x) \in \{0, \infty\}\}$ so
that `temperedPosterior prior r ρ x` is always a probability measure whenever `prior` is. -/
@[expose] noncomputable def temperedPosterior (prior : Measure Θ) (r : Θ → 𝓧 → ℝ≥0∞)
    (ρ : ℝ) (x : 𝓧) : Measure Θ :=
  let Z := temperedPosteriorPartition prior r ρ x
  if Z = 0 ∨ Z = ∞ then prior else Z⁻¹ • prior.withDensity (fun θ ↦ r θ x ^ ρ)

omit [MeasurableSpace 𝓧] in
/-- Unfolding equation for `PaperLib.ProbabilityTheory.temperedPosterior`. -/
lemma temperedPosterior_def (prior : Measure Θ) (r : Θ → 𝓧 → ℝ≥0∞) (ρ : ℝ) (x : 𝓧) :
    temperedPosterior prior r ρ x =
      if temperedPosteriorPartition prior r ρ x = 0 ∨
          temperedPosteriorPartition prior r ρ x = ∞
      then prior
      else (temperedPosteriorPartition prior r ρ x)⁻¹ •
        prior.withDensity (fun θ ↦ r θ x ^ ρ) := rfl

omit [MeasurableSpace 𝓧] in
/-- On $\{Z_\rho(x) = 0\}$, `temperedPosterior` falls back to `prior`. -/
theorem temperedPosterior_eq_prior_of_partition_eq_zero {prior : Measure Θ}
    {r : Θ → 𝓧 → ℝ≥0∞} {ρ : ℝ} {x : 𝓧}
    (hZ0 : temperedPosteriorPartition prior r ρ x = 0) :
    temperedPosterior prior r ρ x = prior := by
  simp [temperedPosterior_def, hZ0]

omit [MeasurableSpace 𝓧] in
/-- On $\{Z_\rho(x) = \infty\}$, `temperedPosterior` falls back to `prior`. -/
theorem temperedPosterior_eq_prior_of_partition_eq_top {prior : Measure Θ}
    {r : Θ → 𝓧 → ℝ≥0∞} {ρ : ℝ} {x : 𝓧}
    (hZtop : temperedPosteriorPartition prior r ρ x = ∞) :
    temperedPosterior prior r ρ x = prior := by
  simp [temperedPosterior_def, hZtop]

omit [MeasurableSpace 𝓧] in
/-- On $\{0 < Z_\rho(x) < \infty\}$, `temperedPosterior` equals the renormalized tilted measure
$Z_\rho(x)^{-1} \cdot (r(\cdot, x)^\rho \, \mathrm{d}\pi_0)$. -/
theorem temperedPosterior_eq_smul_withDensity {prior : Measure Θ} {r : Θ → 𝓧 → ℝ≥0∞}
    {ρ : ℝ} {x : 𝓧} (hZ0 : temperedPosteriorPartition prior r ρ x ≠ 0)
    (hZtop : temperedPosteriorPartition prior r ρ x ≠ ∞) :
    temperedPosterior prior r ρ x =
      (temperedPosteriorPartition prior r ρ x)⁻¹ • prior.withDensity (fun θ ↦ r θ x ^ ρ) := by
  rw [temperedPosterior_def, ite_eq_right (not_or.mpr ⟨hZ0, hZtop⟩)]

/-- For any prior probability measure, likelihood-ratio kernel $r$, exponent $\rho$, and
observation $x$, `temperedPosterior prior r ρ x` is a probability measure. -/
instance isProbabilityMeasure_temperedPosterior (prior : Measure Θ) [IsProbabilityMeasure prior]
    (r : Θ → 𝓧 → ℝ≥0∞) (ρ : ℝ) (x : 𝓧) :
    IsProbabilityMeasure (temperedPosterior prior r ρ x) := by
  refine ⟨?_⟩
  rw [temperedPosterior_def]
  split_ifs with h
  · exact measure_univ
  · push Not at h
    rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel h.1 h.2

omit [MeasurableSpace 𝓧] in
/-- Any set has tempered posterior mass at most $1$ under a probability prior. -/
theorem temperedPosterior_apply_le_one (prior : Measure Θ) [IsProbabilityMeasure prior]
    (r : Θ → 𝓧 → ℝ≥0∞) (ρ : ℝ) (x : 𝓧) (S : Set Θ) :
    temperedPosterior prior r ρ x S ≤ 1 :=
  prob_le_one

omit [MeasurableSpace 𝓧] in
/-- When the partition function satisfies $c \le Z_\rho(x) < \infty$ with $0 < c$, the tempered
posterior mass of a measurable set $S$ is bounded above by
$c^{-1} \int_S r(\theta, x)^\rho \, \mathrm{d}\pi_0(\theta)$. -/
theorem temperedPosterior_apply_le_div {prior : Measure Θ} {r : Θ → 𝓧 → ℝ≥0∞}
    {ρ : ℝ} {x : 𝓧} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc_le : c ≤ temperedPosteriorPartition prior r ρ x)
    (hZtop : temperedPosteriorPartition prior r ρ x ≠ ∞) {S : Set Θ} (hS : MeasurableSet S) :
    temperedPosterior prior r ρ x S ≤ c⁻¹ * ∫⁻ θ in S, r θ x ^ ρ ∂prior := by
  have hZ0 : temperedPosteriorPartition prior r ρ x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hc0) hc_le)
  rw [temperedPosterior_eq_smul_withDensity hZ0 hZtop, smul_apply, smul_eq_mul,
    withDensity_apply _ hS]
  gcongr

/-- When $r$ is jointly measurable and `prior` is $s$-finite, the tempered posterior mass
$x \mapsto \pi_\rho(S \mid x)$ is measurable for every measurable set $S \subseteq \Theta$. -/
@[fun_prop]
theorem measurable_temperedPosterior_apply (prior : Measure Θ) [SFinite prior]
    {r : Θ → 𝓧 → ℝ≥0∞} (hr : Measurable (Function.uncurry r)) (ρ : ℝ)
    {S : Set Θ} (hS : MeasurableSet S) :
    Measurable (fun x ↦ temperedPosterior prior r ρ x S) := by
  have hZ : Measurable (temperedPosteriorPartition prior r ρ) :=
    measurable_temperedPosteriorPartition prior hr ρ
  have hnum : Measurable (fun x ↦ ∫⁻ θ in S, r θ x ^ ρ ∂prior) := by
    have hpow : Measurable (fun p : Θ × 𝓧 ↦ r p.1 p.2 ^ ρ) := hr.pow_const ρ
    exact hpow.lintegral_prod_left' (μ := prior.restrict S)
  have hset : MeasurableSet {x | temperedPosteriorPartition prior r ρ x = 0 ∨
      temperedPosteriorPartition prior r ρ x = ∞} :=
    (hZ (measurableSet_singleton 0)).union (hZ (measurableSet_singleton ∞))
  have heq : (fun x ↦ temperedPosterior prior r ρ x S) =
      fun x ↦ if temperedPosteriorPartition prior r ρ x = 0 ∨
          temperedPosteriorPartition prior r ρ x = ∞
        then prior S
        else (temperedPosteriorPartition prior r ρ x)⁻¹ * ∫⁻ θ in S, r θ x ^ ρ ∂prior := by
    ext x
    rw [temperedPosterior_def]
    split_ifs with h
    · rfl
    · rw [smul_apply, smul_eq_mul, withDensity_apply _ hS]
  rw [heq]
  exact Measurable.ite hset measurable_const ((hZ.inv).mul hnum)

/-- Convenience specialization of `PaperLib.ProbabilityTheory.temperedPosterior` when the model is
given by densities $p_\theta(x)$ with respect to a reference measure, setting
$r(\theta, x) = \mathrm{ofReal}(p_\theta(x) / p_{\theta_0}(x))$. -/
@[expose] noncomputable def temperedPosteriorOfDensity (prior : Measure Θ) (p : Θ → 𝓧 → ℝ)
    (θ₀ : Θ) (ρ : ℝ) (x : 𝓧) : Measure Θ :=
  temperedPosterior prior (fun θ y ↦ ENNReal.ofReal (p θ y / p θ₀ y)) ρ x

omit [MeasurableSpace 𝓧] in
/-- Unfolding equation for `PaperLib.ProbabilityTheory.temperedPosteriorOfDensity`. -/
lemma temperedPosteriorOfDensity_def (prior : Measure Θ) (p : Θ → 𝓧 → ℝ)
    (θ₀ : Θ) (ρ : ℝ) (x : 𝓧) :
    temperedPosteriorOfDensity prior p θ₀ ρ x =
      temperedPosterior prior (fun θ y ↦ ENNReal.ofReal (p θ y / p θ₀ y)) ρ x := rfl

omit [MeasurableSpace Θ] in
/-- When probability measures $P_\theta = p_\theta \cdot \nu$ have measurable positive densities
with respect to a $\sigma$-finite measure $\nu$, the ratio
$\mathrm{ofReal}(p_\theta / p_{\theta_0})$ agrees $P_{\theta_0}$-almost everywhere with
$\frac{\mathrm{d}P_\theta}{\mathrm{d}P_{\theta_0}}$. -/
theorem rnDeriv_withDensity_div_ae_eq {ν : Measure 𝓧} [SigmaFinite ν]
    {p : Θ → 𝓧 → ℝ} (hp_meas : ∀ θ, Measurable (p θ))
    (hp_pos : ∀ θ x, 0 < p θ x)
    (θ₀ θ : Θ) :
    (fun x ↦ ENNReal.ofReal (p θ x / p θ₀ x)) =ᵐ[ν.withDensity (fun x ↦ ENNReal.ofReal (p θ₀ x))]
      (ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x))).rnDeriv
        (ν.withDensity (fun x ↦ ENNReal.ofReal (p θ₀ x))) := by
  let fθ : 𝓧 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (p θ x)
  let f₀ : 𝓧 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (p θ₀ x)
  have hfθ_meas : Measurable fθ := (hp_meas θ).ennreal_ofReal
  have hf₀_meas : Measurable f₀ := (hp_meas θ₀).ennreal_ofReal
  have h1 := Measure.rnDeriv_withDensity_right (ν.withDensity fθ) ν hf₀_meas.aemeasurable
    (ae_of_all ν fun x ↦ (ENNReal.ofReal_pos.mpr (hp_pos θ₀ x)).ne')
    (ae_of_all ν fun _ ↦ ENNReal.ofReal_ne_top)
  have h2 := Measure.rnDeriv_withDensity ν hfθ_meas
  have h_ae : (fun x ↦ ENNReal.ofReal (p θ x / p θ₀ x)) =ᵐ[ν]
      (ν.withDensity fθ).rnDeriv (ν.withDensity f₀) := by
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
    dsimp [fθ, f₀]
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (hp_pos θ₀ x)]
  exact (withDensity_absolutelyContinuous ν f₀).ae_le h_ae

end TemperedPosterior

/-! ### Kullback–Leibler and Centered Log-Likelihood Variance Neighborhoods -/

section KLVarianceBall

variable {Θ 𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The **Kullback–Leibler and centered variance neighborhood** of radius $\eta$ around $\theta_0$:
\[
  B_{\mathrm{KL}, V}(\theta_0, \eta) := \bigl\{\theta \in \Theta \;\big|\;
    \mathrm{KL}(P_{\theta_0} \Vert P_\theta) \le \eta,\;
    \mathrm{Var}_{P_{\theta_0}}\bigl(\mathrm{llr}(P_{\theta_0}, P_\theta)\bigr) \le \eta\bigr\},
\]
guarded with integrability of the centered squared log-likelihood ratio so that totalized
Bochner integrals cannot hold vacuously. -/
@[expose] def klVarianceBall (P : Θ → Measure 𝓧) (θ₀ : Θ) (η : ℝ) : Set Θ :=
  {θ | klDiv (P θ₀) (P θ) ≤ ENNReal.ofReal η ∧
    Integrable (fun x ↦ (llr (P θ₀) (P θ) x - (klDiv (P θ₀) (P θ)).toReal) ^ 2) (P θ₀) ∧
    ∫ x, (llr (P θ₀) (P θ) x - (klDiv (P θ₀) (P θ)).toReal) ^ 2 ∂(P θ₀) ≤ η}

/-- Unfolding equation for `PaperLib.ProbabilityTheory.klVarianceBall`. -/
lemma klVarianceBall_def (P : Θ → Measure 𝓧) (θ₀ : Θ) (η : ℝ) :
    klVarianceBall P θ₀ η =
      {θ | klDiv (P θ₀) (P θ) ≤ ENNReal.ofReal η ∧
        Integrable (fun x ↦ (llr (P θ₀) (P θ) x - (klDiv (P θ₀) (P θ)).toReal) ^ 2) (P θ₀) ∧
        ∫ x, (llr (P θ₀) (P θ) x - (klDiv (P θ₀) (P θ)).toReal) ^ 2 ∂(P θ₀) ≤ η} := rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.klVarianceBall`. -/
lemma mem_klVarianceBall_iff (P : Θ → Measure 𝓧) (θ₀ θ : Θ) (η : ℝ) :
    θ ∈ klVarianceBall P θ₀ η ↔
      klDiv (P θ₀) (P θ) ≤ ENNReal.ofReal η ∧
        Integrable (fun x ↦ (llr (P θ₀) (P θ) x - (klDiv (P θ₀) (P θ)).toReal) ^ 2) (P θ₀) ∧
        ∫ x, (llr (P θ₀) (P θ) x - (klDiv (P θ₀) (P θ)).toReal) ^ 2 ∂(P θ₀) ≤ η := Iff.rfl

/-- Projection of the KL bound from membership in `klVarianceBall`. -/
theorem klDiv_le_of_mem_klVarianceBall {P : Θ → Measure 𝓧} {θ₀ θ : Θ} {η : ℝ}
    (hθ : θ ∈ klVarianceBall P θ₀ η) :
    klDiv (P θ₀) (P θ) ≤ ENNReal.ofReal η :=
  hθ.1

/-- Projection of the centered squared-LLR integrability from membership in `klVarianceBall`. -/
theorem integrable_llr_sub_sq_of_mem_klVarianceBall {P : Θ → Measure 𝓧} {θ₀ θ : Θ} {η : ℝ}
    (hθ : θ ∈ klVarianceBall P θ₀ η) :
    Integrable (fun x ↦ (llr (P θ₀) (P θ) x - (klDiv (P θ₀) (P θ)).toReal) ^ 2) (P θ₀) :=
  hθ.2.1

/-- Projection of the centered variance bound from membership in `klVarianceBall`. -/
theorem integral_llr_sub_sq_le_of_mem_klVarianceBall {P : Θ → Measure 𝓧} {θ₀ θ : Θ} {η : ℝ}
    (hθ : θ ∈ klVarianceBall P θ₀ η) :
    ∫ x, (llr (P θ₀) (P θ) x - (klDiv (P θ₀) (P θ)).toReal) ^ 2 ∂(P θ₀) ≤ η :=
  hθ.2.2

/-- Monotonicity of `klVarianceBall` in the radius $\eta$. -/
@[gcongr]
theorem klVarianceBall_mono (P : Θ → Measure 𝓧) (θ₀ : Θ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    klVarianceBall P θ₀ η₁ ⊆ klVarianceBall P θ₀ η₂ := by
  intro θ ⟨hkl, hint, hvar⟩
  exact ⟨hkl.trans (ENNReal.ofReal_le_ofReal hη), hint, hvar.trans hη⟩

/-- For any $\sigma$-finite measure $P_{\theta_0}$ and $\eta \ge 0$, the true parameter $\theta_0$
belongs to `klVarianceBall P θ₀ η`. -/
theorem self_mem_klVarianceBall (P : Θ → Measure 𝓧) (θ₀ : Θ) [SigmaFinite (P θ₀)]
    {η : ℝ} (hη : 0 ≤ η) :
    θ₀ ∈ klVarianceBall P θ₀ η := by
  have hae : (fun x ↦ (llr (P θ₀) (P θ₀) x - (klDiv (P θ₀) (P θ₀)).toReal) ^ 2) =ᵐ[P θ₀]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [llr_self (P θ₀)] with x hx
    simp [hx]
  refine ⟨by simp, (integrable_congr hae).mpr (integrable_zero _ _ _), ?_⟩
  rw [integral_congr_ae hae, integral_zero]
  exact hη

/-- An uncentered second-moment bound $\int \mathrm{llr}(P_{\theta_0}, P_\theta)^2 \,
\mathrm{d}P_{\theta_0} \le \eta$ together with $\mathrm{KL}(P_{\theta_0} \Vert P_\theta) \le \eta$
implies membership in `klVarianceBall P θ₀ η`. -/
theorem mem_klVarianceBall_of_integral_sq_le {P : Θ → Measure 𝓧} {θ₀ θ : Θ}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ)] {η : ℝ}
    (hkl : klDiv (P θ₀) (P θ) ≤ ENNReal.ofReal η)
    (hsq_int : Integrable (fun x ↦ llr (P θ₀) (P θ) x ^ 2) (P θ₀))
    (hsq_le : ∫ x, llr (P θ₀) (P θ) x ^ 2 ∂(P θ₀) ≤ η) :
    θ ∈ klVarianceBall P θ₀ η := by
  have hne : klDiv (P θ₀) (P θ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have h1 : Integrable (llr (P θ₀) (P θ)) (P θ₀) := (klDiv_ne_top_iff.mp hne).2
  set μ := (klDiv (P θ₀) (P θ)).toReal
  have hint_sq : Integrable (fun x ↦ (llr (P θ₀) (P θ) x - μ) ^ 2) (P θ₀) := by
    have hfun : (fun x ↦ (llr (P θ₀) (P θ) x - μ) ^ 2) =
        fun x ↦ llr (P θ₀) (P θ) x ^ 2 - 2 * μ * llr (P θ₀) (P θ) x + μ ^ 2 := by
      ext x; ring
    rw [hfun]
    exact (hsq_int.sub (h1.const_mul (2 * μ))).add (integrable_const (μ ^ 2))
  refine ⟨hkl, hint_sq, ?_⟩
  have hμ : μ = ∫ x, llr (P θ₀) (P θ) x ∂(P θ₀) := by
    dsimp [μ]
    exact toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.mp hne).1
      (by rw [measure_univ, measure_univ])
  have hexp : (fun x ↦ (llr (P θ₀) (P θ) x - μ) ^ 2) =
      fun x ↦ (llr (P θ₀) (P θ) x ^ 2 - 2 * μ * llr (P θ₀) (P θ) x) + μ ^ 2 := by
    ext x; ring
  have hvar_eq : ∫ x, (llr (P θ₀) (P θ) x - μ) ^ 2 ∂(P θ₀) =
      ∫ x, llr (P θ₀) (P θ) x ^ 2 ∂(P θ₀) - μ ^ 2 := by
    rw [hexp, integral_add (f := fun x ↦ llr (P θ₀) (P θ) x ^ 2 - 2 * μ * llr (P θ₀) (P θ) x)
      (g := fun _ ↦ μ ^ 2) (hsq_int.sub (h1.const_mul (2 * μ))) (integrable_const (μ ^ 2)),
      integral_sub hsq_int (h1.const_mul (2 * μ)), integral_const_mul, ← hμ,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [hvar_eq]
  linarith [sq_nonneg μ]

end KLVarianceBall

/-! ### Rényi Contraction for Tempered Posteriors -/

section RenyiContraction

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- When a jointly measurable kernel $r(\theta, x)$ agrees $P_{\theta_0}$-almost everywhere with
$\frac{\mathrm{d}P_\theta}{\mathrm{d}P_{\theta_0}}$ for each $\theta$, the map
$\theta \mapsto D_\rho(P_\theta \Vert P_{\theta_0})$ is measurable for every
$0 < \rho < 1$. -/
@[fun_prop]
theorem measurable_renyiDiv_of_rnDeriv_ae {P : Θ → Measure 𝓧} {θ₀ : Θ}
    [IsProbabilityMeasure (P θ₀)]
    {r : Θ → 𝓧 → ℝ≥0∞} (hr_meas : Measurable (Function.uncurry r))
    (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    Measurable (fun θ ↦ renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀)) := by
  have hH_eq : (fun θ ↦ hellingerIntegral ρ (P θ) (P θ₀)) =
      fun θ ↦ ∫⁻ x, r θ x ^ ρ ∂(P θ₀) := by
    ext θ
    rw [hellingerIntegral_of_pos_of_le_one hρ₀ hρ₁.le]
    exact (lintegral_congr_ae ((hr_ae θ).mono fun x hx ↦ by rw [hx])).symm
  have hH_meas : Measurable (fun θ ↦ hellingerIntegral ρ (P θ) (P θ₀)) := by
    rw [hH_eq]
    exact (hr_meas.pow_const ρ).lintegral_prod_right'
  have hren_eq : (fun θ ↦ renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀)) =
      fun θ ↦ (((ρ - 1)⁻¹ : ℝ) * ENNReal.log (hellingerIntegral ρ (P θ) (P θ₀))).toENNReal := by
    ext θ
    exact renyiDiv_ofReal hρ₀ hρ₁.ne (P θ) (P θ₀)
  rw [hren_eq]
  exact ((measurable_const.mul (ENNReal.measurable_log.comp hH_meas)).ereal_toENNReal)

/-- Auxiliary log-likelihood ratio computed from the jointly measurable kernel $r$. -/
private noncomputable def kernelLLR (r : Θ → 𝓧 → ℝ≥0∞) (θ : Θ) (x : 𝓧) : ℝ :=
  -Real.log (r θ x).toReal

private lemma measurable_kernelLLR {r : Θ → 𝓧 → ℝ≥0∞}
    (hr_meas : Measurable (Function.uncurry r)) :
    Measurable (Function.uncurry (kernelLLR r)) :=
  (hr_meas.ennreal_toReal.log).neg

omit [MeasurableSpace Θ] in
private lemma kernelLLR_ae_eq_llr {P : Θ → Measure 𝓧} [∀ θ, IsProbabilityMeasure (P θ)]
    {θ₀ : Θ} {r : Θ → 𝓧 → ℝ≥0∞} (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {θ : Θ} (hac : P θ₀ ≪ P θ) :
    kernelLLR r θ =ᵐ[P θ₀] llr (P θ₀) (P θ) := by
  have hinv : ((P θ₀).rnDeriv (P θ))⁻¹ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀) :=
    Measure.inv_rnDeriv hac
  filter_upwards [hr_ae θ, hinv] with x hx_r hx_inv
  dsimp [kernelLLR, llr]
  rw [hx_r, ← hx_inv, Pi.inv_apply, ENNReal.toReal_inv, Real.log_inv, neg_neg]

omit [MeasurableSpace Θ] in
private lemma rpow_kernel_eq_ofReal_exp {P : Θ → Measure 𝓧} [∀ θ, IsProbabilityMeasure (P θ)]
    {θ₀ : Θ} {r : Θ → 𝓧 → ℝ≥0∞} (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {θ : Θ} (hac : P θ₀ ≪ P θ) (ρ : ℝ) :
    ∀ᵐ x ∂(P θ₀), r θ x ^ ρ = ENNReal.ofReal (Real.exp (-ρ * kernelLLR r θ x)) := by
  have hinv : ((P θ₀).rnDeriv (P θ))⁻¹ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀) :=
    Measure.inv_rnDeriv hac
  have hpos : ∀ᵐ x ∂(P θ₀), 0 < (P θ₀).rnDeriv (P θ) x := Measure.rnDeriv_pos hac
  have htop : ∀ᵐ x ∂(P θ₀), (P θ₀).rnDeriv (P θ) x < ∞ :=
    hac.ae_le (Measure.rnDeriv_lt_top (P θ₀) (P θ))
  filter_upwards [hr_ae θ, hinv, hpos, htop] with x hx_r hx_inv hx_pos hx_top
  have h0 : r θ x ≠ 0 := by
    rw [hx_r, ← hx_inv, Pi.inv_apply]
    exact ENNReal.inv_ne_zero.mpr hx_top.ne
  have hinf : r θ x ≠ ∞ := by
    rw [hx_r, ← hx_inv, Pi.inv_apply]
    exact ENNReal.inv_ne_top.mpr hx_pos.ne'
  have htoReal_pos : 0 < (r θ x).toReal := ENNReal.toReal_pos h0 hinf
  nth_rw 1 [← ENNReal.ofReal_toReal hinf]
  rw [ENNReal.ofReal_rpow_of_pos htoReal_pos]
  congr 1
  dsimp [kernelLLR]
  rw [Real.rpow_def_of_pos htoReal_pos]
  ring_nf

private lemma prod_ae_rpow_eq_ofReal_exp {P : Θ → Measure 𝓧} [∀ θ, IsProbabilityMeasure (P θ)]
    {θ₀ : Θ} {r : Θ → 𝓧 → ℝ≥0∞} (hr_meas : Measurable (Function.uncurry r))
    (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {priorB : Measure Θ} [IsProbabilityMeasure priorB]
    (hB_ac : ∀ᵐ θ ∂priorB, P θ₀ ≪ P θ) (ρ : ℝ) :
    ∀ᵐ x ∂(P θ₀), ∀ᵐ θ ∂priorB,
      r θ x ^ ρ = ENNReal.ofReal (Real.exp (-ρ * kernelLLR r θ x)) := by
  let S : Set (Θ × 𝓧) :=
    {p | r p.1 p.2 ^ ρ ≠ ENNReal.ofReal (Real.exp (-ρ * kernelLLR r p.1 p.2))}
  have hS_meas : MeasurableSet S := by
    have h1 : Measurable (fun p : Θ × 𝓧 ↦ r p.1 p.2 ^ ρ) := hr_meas.pow_const ρ
    have h2 : Measurable (fun p : Θ × 𝓧 ↦
        ENNReal.ofReal (Real.exp (-ρ * kernelLLR r p.1 p.2))) :=
      ((measurable_const.mul (measurable_kernelLLR hr_meas)).exp).ennreal_ofReal
    exact (h1.prodMk h2) isClosed_diagonal.isOpen_compl.measurableSet
  have hprod_zero : (priorB.prod (P θ₀)) S = 0 := by
    rw [Measure.prod_apply hS_meas]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS_meas).aemeasurable).mpr ?_
    filter_upwards [hB_ac] with θ hθ_ac
    exact ae_iff.mp (rpow_kernel_eq_ofReal_exp hr_ae hθ_ac ρ)
  have hswap_zero : ((P θ₀).prod priorB) (Prod.swap ⁻¹' S) = 0 := by
    rw [← Measure.prod_swap (μ := priorB) (ν := P θ₀),
      Measure.map_apply measurable_swap (hS_meas.preimage measurable_swap)]
    simpa [Set.preimage_preimage] using hprod_zero
  have hae_swap : ∀ᵐ p ∂((P θ₀).prod priorB),
      r p.2 p.1 ^ ρ = ENNReal.ofReal (Real.exp (-ρ * kernelLLR r p.2 p.1)) := by
    rw [ae_iff]
    convert hswap_zero using 2
    ext ⟨x, θ⟩
    simp [S]
  exact Measure.ae_ae_of_ae_prod hae_swap

private lemma integrable_sq_kernelLLR_prod {P : Θ → Measure 𝓧}
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₀ : Θ} {r : Θ → 𝓧 → ℝ≥0∞}
    (hr_meas : Measurable (Function.uncurry r))
    (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {B : Set Θ} {η : ℝ} (hη : 0 ≤ η) (hB_sub : B ⊆ klVarianceBall P θ₀ η)
    {priorB : Measure Θ} [IsProbabilityMeasure priorB] (hpriorB_ae : ∀ᵐ θ ∂priorB, θ ∈ B) :
    Integrable (fun p : Θ × 𝓧 ↦ kernelLLR r p.1 p.2 ^ 2) (priorB.prod (P θ₀)) := by
  have hk_meas : Measurable (Function.uncurry (kernelLLR r)) := measurable_kernelLLR hr_meas
  refine ⟨(hk_meas.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h_eq : (fun p : Θ × 𝓧 ↦ ‖kernelLLR r p.1 p.2 ^ 2‖ₑ) =
      fun p ↦ ENNReal.ofReal (kernelLLR r p.1 p.2 ^ 2) := by
    ext p
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  rw [h_eq, lintegral_prod (fun p : Θ × 𝓧 ↦ ENNReal.ofReal (kernelLLR r p.1 p.2 ^ 2))
    ((hk_meas.pow_const 2).ennreal_ofReal.aemeasurable)]
  have hslice : ∀ᵐ θ ∂priorB,
      ∫⁻ x, ENNReal.ofReal (kernelLLR r θ x ^ 2) ∂(P θ₀) ≤ ENNReal.ofReal (η + η ^ 2) := by
    filter_upwards [hpriorB_ae] with θ hθB
    obtain ⟨hkl, hint_var, hvar_le⟩ := hB_sub hθB
    have hne : klDiv (P θ₀) (P θ) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
    have hac : P θ₀ ≪ P θ := (klDiv_ne_top_iff.mp hne).1
    have h1 : Integrable (llr (P θ₀) (P θ)) (P θ₀) := (klDiv_ne_top_iff.mp hne).2
    set μ := (klDiv (P θ₀) (P θ)).toReal
    have hμ_nonneg : 0 ≤ μ := ENNReal.toReal_nonneg
    have hμ_le : μ ≤ η := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
      rwa [ENNReal.toReal_ofReal hη] at this
    have hμ_int : μ = ∫ x, llr (P θ₀) (P θ) x ∂(P θ₀) :=
      toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ])
    have hsq_llr_eq : (fun x ↦ llr (P θ₀) (P θ) x ^ 2) =
        fun x ↦ (llr (P θ₀) (P θ) x - μ) ^ 2 + 2 * μ * (llr (P θ₀) (P θ) x - μ) + μ ^ 2 := by
      ext x; ring
    have hsq_llr_int : Integrable (fun x ↦ llr (P θ₀) (P θ) x ^ 2) (P θ₀) := by
      rw [hsq_llr_eq]
      exact (hint_var.add ((h1.sub (integrable_const μ)).const_mul (2 * μ))).add
        (integrable_const (μ ^ 2))
    have hae_sq : (fun x ↦ kernelLLR r θ x ^ 2) =ᵐ[P θ₀] fun x ↦ llr (P θ₀) (P θ) x ^ 2 :=
      (kernelLLR_ae_eq_llr hr_ae hac).mono fun x hx ↦ by dsimp; rw [hx]
    have hsq_k_int : Integrable (fun x ↦ kernelLLR r θ x ^ 2) (P θ₀) :=
      (integrable_congr hae_sq).mpr hsq_llr_int
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_k_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      integral_congr_ae hae_sq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hzero_mean : ∫ x, (llr (P θ₀) (P θ) x - μ) ∂(P θ₀) = 0 := by
      rw [integral_sub h1 (integrable_const μ), integral_const, probReal_univ, smul_eq_mul,
        one_mul, ← hμ_int, sub_self]
    have hcross : ∫ x, (llr (P θ₀) (P θ) x - μ) ^ 2 + 2 * μ * (llr (P θ₀) (P θ) x - μ) +
        μ ^ 2 ∂(P θ₀) =
        ∫ x, (llr (P θ₀) (P θ) x - μ) ^ 2 ∂(P θ₀) + μ ^ 2 := by
      rw [integral_add
          (f := fun x ↦ (llr (P θ₀) (P θ) x - μ) ^ 2 + 2 * μ * (llr (P θ₀) (P θ) x - μ))
          (g := fun _ ↦ μ ^ 2)
          (hint_var.add ((h1.sub (integrable_const μ)).const_mul (2 * μ)))
          (integrable_const (μ ^ 2)),
        integral_add (f := fun x ↦ (llr (P θ₀) (P θ) x - μ) ^ 2)
          (g := fun x ↦ 2 * μ * (llr (P θ₀) (P θ) x - μ)) hint_var
          ((h1.sub (integrable_const μ)).const_mul (2 * μ)),
        integral_const_mul, hzero_mean,
        mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hsq_llr_eq, hcross]
    nlinarith [sq_nonneg μ]
  calc
    ∫⁻ θ, ∫⁻ x, ENNReal.ofReal (kernelLLR r θ x ^ 2) ∂(P θ₀) ∂priorB
        ≤ ∫⁻ _ : Θ, ENNReal.ofReal (η + η ^ 2) ∂priorB := lintegral_mono_ae hslice
    _ = ENNReal.ofReal (η + η ^ 2) := by simp
    _ < ∞ := ENNReal.ofReal_lt_top

private lemma integrable_kernelLLR_prod {P : Θ → Measure 𝓧}
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₀ : Θ} {r : Θ → 𝓧 → ℝ≥0∞}
    (hr_meas : Measurable (Function.uncurry r))
    (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {B : Set Θ} {η : ℝ} (hη : 0 ≤ η) (hB_sub : B ⊆ klVarianceBall P θ₀ η)
    {priorB : Measure Θ} [IsProbabilityMeasure priorB] (hpriorB_ae : ∀ᵐ θ ∂priorB, θ ∈ B) :
    Integrable (Function.uncurry (kernelLLR r)) (priorB.prod (P θ₀)) := by
  have hsq := integrable_sq_kernelLLR_prod hr_meas hr_ae hη hB_sub hpriorB_ae
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hsq)
    (measurable_kernelLLR hr_meas).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair, Pi.add_apply]
  nlinarith [sq_abs (kernelLLR r p.1 p.2), abs_nonneg (kernelLLR r p.1 p.2)]

private lemma mean_meanKernelLLR_le {P : Θ → Measure 𝓧}
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₀ : Θ} {r : Θ → 𝓧 → ℝ≥0∞}
    (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {B : Set Θ} {η : ℝ} (hη : 0 ≤ η) (hB_sub : B ⊆ klVarianceBall P θ₀ η)
    {priorB : Measure Θ} [IsProbabilityMeasure priorB] (hpriorB_ae : ∀ᵐ θ ∂priorB, θ ∈ B)
    (hk_prod_int : Integrable (Function.uncurry (kernelLLR r)) (priorB.prod (P θ₀))) :
    ∫ x, (∫ θ, kernelLLR r θ x ∂priorB) ∂(P θ₀) ≤ η := by
  rw [← integral_integral_swap hk_prod_int]
  have hslice_le : ∀ᵐ θ ∂priorB, ∫ x, kernelLLR r θ x ∂(P θ₀) ≤ η := by
    filter_upwards [hpriorB_ae] with θ hθB
    obtain ⟨hkl, _, _⟩ := hB_sub hθB
    have hne : klDiv (P θ₀) (P θ) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
    have hac : P θ₀ ≪ P θ := (klDiv_ne_top_iff.mp hne).1
    rw [integral_congr_ae (kernelLLR_ae_eq_llr hr_ae hac),
      ← toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ])]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal hη] at this
  calc
    ∫ θ, ∫ x, kernelLLR r θ x ∂(P θ₀) ∂priorB ≤ ∫ _ : Θ, η ∂priorB :=
      integral_mono_ae hk_prod_int.integral_prod_left (integrable_const η) hslice_le
    _ = η := by simp

private lemma variance_meanKernelLLR_le {P : Θ → Measure 𝓧}
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₀ : Θ} {r : Θ → 𝓧 → ℝ≥0∞}
    (hr_meas : Measurable (Function.uncurry r))
    (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {B : Set Θ} {η : ℝ} (hB_sub : B ⊆ klVarianceBall P θ₀ η)
    {priorB : Measure Θ} [IsProbabilityMeasure priorB] (hpriorB_ae : ∀ᵐ θ ∂priorB, θ ∈ B)
    (hk_prod_int : Integrable (Function.uncurry (kernelLLR r)) (priorB.prod (P θ₀)))
    (hk_sq_prod_int :
      Integrable (fun p : Θ × 𝓧 ↦ kernelLLR r p.1 p.2 ^ 2) (priorB.prod (P θ₀))) :
    let LB : 𝓧 → ℝ := fun x ↦ ∫ θ, kernelLLR r θ x ∂priorB
    let μB : ℝ := ∫ x, LB x ∂(P θ₀)
    Integrable (fun x ↦ (LB x - μB) ^ 2) (P θ₀) ∧ ∫ x, (LB x - μB) ^ 2 ∂(P θ₀) ≤ η := by
  intro LB μB
  have hLB_int : Integrable LB (P θ₀) := hk_prod_int.integral_prod_right
  have hμB_eq : μB = ∫ θ, ∫ x, kernelLLR r θ x ∂(P θ₀) ∂priorB :=
    (integral_integral_swap hk_prod_int).symm
  let mθ : Θ → ℝ := fun θ ↦ ∫ x, kernelLLR r θ x ∂(P θ₀)
  have hmθ_int : Integrable mθ priorB := hk_prod_int.integral_prod_left
  let Δ : Θ → 𝓧 → ℝ := fun θ x ↦ kernelLLR r θ x - mθ θ
  have hΔ_int : Integrable (Function.uncurry Δ) (priorB.prod (P θ₀)) :=
    hk_prod_int.sub (hmθ_int.comp_fst (P θ₀))
  have hΔ_sq_int : Integrable (fun p : Θ × 𝓧 ↦ Δ p.1 p.2 ^ 2) (priorB.prod (P θ₀)) := by
    have hmθ_sq_int : Integrable (fun θ ↦ mθ θ ^ 2) priorB := by
      refine Integrable.mono' (hk_sq_prod_int.integral_prod_left)
        (hmθ_int.aestronglyMeasurable.pow 2) ?_
      filter_upwards [hk_sq_prod_int.prod_right_ae, hk_prod_int.prod_right_ae] with θ hsq1 h1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (even_two.convexOn_pow).map_integral_le (continuousOn_pow 2) isClosed_univ
        (ae_of_all _ fun _ ↦ mem_univ _) h1 hsq1
    have hexp : (fun p : Θ × 𝓧 ↦ Δ p.1 p.2 ^ 2) =
        fun p ↦ kernelLLR r p.1 p.2 ^ 2 - 2 * (kernelLLR r p.1 p.2 * mθ p.1) + mθ p.1 ^ 2 := by
      ext p; dsimp [Δ]; ring
    rw [hexp]
    have hcross : Integrable (fun p : Θ × 𝓧 ↦ kernelLLR r p.1 p.2 * mθ p.1)
        (priorB.prod (P θ₀)) := by
      refine Integrable.mono' (hk_sq_prod_int.add (hmθ_sq_int.comp_fst (P θ₀)))
        ((measurable_kernelLLR hr_meas).aestronglyMeasurable.mul
          hmθ_int.aestronglyMeasurable.comp_fst) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
      nlinarith [sq_abs (kernelLLR r p.1 p.2), sq_abs (mθ p.1),
        sq_nonneg (|kernelLLR r p.1 p.2| - |mθ p.1|)]
    exact (hk_sq_prod_int.sub (hcross.const_mul 2)).add (hmθ_sq_int.comp_fst (P θ₀))
  have hae_jensen : ∀ᵐ x ∂(P θ₀), (LB x - μB) ^ 2 ≤ ∫ θ, Δ θ x ^ 2 ∂priorB := by
    filter_upwards [hΔ_int.prod_left_ae, hΔ_sq_int.prod_left_ae, hk_prod_int.prod_left_ae]
      with x hΔx hΔsqx hkx
    have hsub : LB x - μB = ∫ θ, Δ θ x ∂priorB := by
      dsimp [LB, Δ]
      rw [hμB_eq]
      exact (integral_sub hkx hmθ_int).symm
    rw [hsub]
    exact (even_two.convexOn_pow).map_integral_le (continuousOn_pow 2) isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hΔx hΔsqx
  have hLB_sub_sq_int : Integrable (fun x ↦ (LB x - μB) ^ 2) (P θ₀) := by
    refine Integrable.mono' (hΔ_sq_int.integral_prod_right)
      ((hLB_int.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2) ?_
    filter_upwards [hae_jensen] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hLB_sub_sq_int, ?_⟩
  have h1 : ∫ x, (LB x - μB) ^ 2 ∂(P θ₀) ≤ ∫ x, ∫ θ, Δ θ x ^ 2 ∂priorB ∂(P θ₀) :=
    integral_mono_ae hLB_sub_sq_int hΔ_sq_int.integral_prod_right hae_jensen
  have h2 : ∫ x, ∫ θ, Δ θ x ^ 2 ∂priorB ∂(P θ₀) = ∫ θ, ∫ x, Δ θ x ^ 2 ∂(P θ₀) ∂priorB :=
    (integral_integral_swap hΔ_sq_int).symm
  have h3 : ∫ θ, ∫ x, Δ θ x ^ 2 ∂(P θ₀) ∂priorB ≤ η := by
    have hslice_var : ∀ᵐ θ ∂priorB, ∫ x, Δ θ x ^ 2 ∂(P θ₀) ≤ η := by
      filter_upwards [hpriorB_ae] with θ hθB
      obtain ⟨hkl, _, hvar_le⟩ := hB_sub hθB
      have hne : klDiv (P θ₀) (P θ) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
      have hac : P θ₀ ≪ P θ := (klDiv_ne_top_iff.mp hne).1
      have hae_k := kernelLLR_ae_eq_llr hr_ae hac
      have hm_eq : mθ θ = (klDiv (P θ₀) (P θ)).toReal := by
        dsimp [mθ]
        rw [integral_congr_ae hae_k,
          ← toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ])]
      have hae_Δ : (fun x ↦ Δ θ x ^ 2) =ᵐ[P θ₀]
          fun x ↦ (llr (P θ₀) (P θ) x - (klDiv (P θ₀) (P θ)).toReal) ^ 2 :=
        hae_k.mono fun x hx ↦ by dsimp [Δ]; rw [hx, hm_eq]
      rw [integral_congr_ae hae_Δ]
      exact hvar_le
    calc
      ∫ θ, ∫ x, Δ θ x ^ 2 ∂(P θ₀) ∂priorB ≤ ∫ _ : Θ, η ∂priorB :=
        integral_mono_ae hΔ_sq_int.integral_prod_left (integrable_const η) hslice_var
      _ = η := by simp
  exact h1.trans (h2 ▸ h3)

private lemma partition_ge_of_notMem_badSet {P : Θ → Measure 𝓧}
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₀ : Θ}
    {prior : Measure Θ} [IsProbabilityMeasure prior]
    {r : Θ → 𝓧 → ℝ≥0∞} (hr_meas : Measurable (Function.uncurry r))
    (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {ρ : ℝ} (hρ₀ : 0 < ρ) {B : Set Θ} {η C : ℝ}
    (hpriorB : ENNReal.ofReal (Real.exp (-(C * η))) ≤ prior B)
    (hB_ac : ∀ᵐ θ ∂((prior B)⁻¹ • prior.restrict B), P θ₀ ≪ P θ)
    (hk_prod_int : Integrable (Function.uncurry (kernelLLR r))
      (((prior B)⁻¹ • prior.restrict B).prod (P θ₀)))
    (hμB_le : ∫ x, (∫ θ, kernelLLR r θ x ∂((prior B)⁻¹ • prior.restrict B)) ∂(P θ₀) ≤ η)
    (hZ_lt_top : ∀ᵐ x ∂(P θ₀), temperedPosteriorPartition prior r ρ x ≠ ∞) :
    let priorB := (prior B)⁻¹ • prior.restrict B
    let LB : 𝓧 → ℝ := fun x ↦ ∫ θ, kernelLLR r θ x ∂priorB
    let μB : ℝ := ∫ x, LB x ∂(P θ₀)
    ∀ᵐ x ∂(P θ₀), x ∈ {x | η < LB x - μB}ᶜ →
      ENNReal.ofReal (Real.exp (-((C + 2 * ρ) * η))) ≤ temperedPosteriorPartition prior r ρ x := by
  intro priorB LB μB
  have hpriorB_pos : 0 < prior B :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hpriorB
  have hpriorB_ne0 : prior B ≠ 0 := hpriorB_pos.ne'
  have hpriorB_ne_top : prior B ≠ ∞ := measure_ne_top prior B
  have : IsProbabilityMeasure priorB := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.inv_mul_cancel hpriorB_ne0 hpriorB_ne_top
  have hprod_ae := prod_ae_rpow_eq_ofReal_exp hr_meas hr_ae hB_ac ρ
  filter_upwards [hprod_ae, hk_prod_int.prod_left_ae, hZ_lt_top] with x hx_rpow hkx hZx_top hxAc
  have hx_le : LB x ≤ 2 * η := by
    have hnot : ¬ η < LB x - μB := hxAc
    linarith [not_lt.mp hnot, hμB_le]
  have hexp_int : Integrable (fun θ ↦ Real.exp (-ρ * kernelLLR r θ x)) priorB := by
    have hmeas_exp : Measurable (fun θ ↦ Real.exp (-ρ * kernelLLR r θ x)) :=
      (measurable_const.mul ((measurable_kernelLLR hr_meas).comp
        (measurable_id.prodMk measurable_const))).exp
    refine ⟨hmeas_exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h_eq : (fun θ ↦ ‖Real.exp (-ρ * kernelLLR r θ x)‖ₑ) =ᵐ[priorB] fun θ ↦ r θ x ^ ρ := by
      filter_upwards [hx_rpow] with θ hθ
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_pos _).le, ← hθ]
    rw [lintegral_congr_ae h_eq]
    have hle_Z :
        ∫⁻ θ, r θ x ^ ρ ∂priorB ≤ (prior B)⁻¹ * temperedPosteriorPartition prior r ρ x := by
      rw [lintegral_smul_measure, smul_eq_mul]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    exact lt_of_le_of_lt hle_Z (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpriorB_pos)
      (lt_top_iff_ne_top.mpr hZx_top))
  have hjensen : Real.exp (-ρ * LB x) ≤ ∫ θ, Real.exp (-ρ * kernelLLR r θ x) ∂priorB := by
    have hconv : ConvexOn ℝ univ (fun t : ℝ ↦ Real.exp (-ρ * t)) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      have hlin : -ρ * (a * u + b * v) = a * (-ρ * u) + b * (-ρ * v) := by ring
      simpa [smul_eq_mul, hlin] using
        convexOn_exp.2 (mem_univ (-ρ * u)) (mem_univ (-ρ * v)) ha hb hab
    have hkx' : Integrable (fun θ ↦ kernelLLR r θ x) priorB := hkx
    simpa [Function.comp_def, LB] using hconv.map_integral_le
      (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hkx' hexp_int
  have hZ_B : prior B * ENNReal.ofReal (Real.exp (-ρ * LB x)) ≤
      temperedPosteriorPartition prior r ρ x := by
    calc
      prior B * ENNReal.ofReal (Real.exp (-ρ * LB x))
          ≤ prior B * ENNReal.ofReal (∫ θ, Real.exp (-ρ * kernelLLR r θ x) ∂priorB) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hjensen) _
      _ = prior B * ∫⁻ θ, ENNReal.ofReal (Real.exp (-ρ * kernelLLR r θ x)) ∂priorB := by
        rw [ofReal_integral_eq_lintegral_ofReal hexp_int
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      _ = prior B * ∫⁻ θ, r θ x ^ ρ ∂priorB := by
        congr 1
        exact lintegral_congr_ae (hx_rpow.mono fun θ hθ ↦ hθ.symm)
      _ = ∫⁻ θ in B, r θ x ^ ρ ∂prior := by
        rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel hpriorB_ne0 hpriorB_ne_top, one_mul]
      _ ≤ temperedPosteriorPartition prior r ρ x := setLIntegral_le_lintegral _ _
  have hexp_mon : Real.exp (-(2 * ρ * η)) ≤ Real.exp (-ρ * LB x) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hρ₀]
  calc
    ENNReal.ofReal (Real.exp (-((C + 2 * ρ) * η)))
        = ENNReal.ofReal (Real.exp (-(C * η))) * ENNReal.ofReal (Real.exp (-(2 * ρ * η))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    _ ≤ prior B * ENNReal.ofReal (Real.exp (-ρ * LB x)) :=
      mul_le_mul hpriorB (ENNReal.ofReal_le_ofReal hexp_mon) (by positivity) (by positivity)
    _ ≤ temperedPosteriorPartition prior r ρ x := hZ_B

private lemma lintegral_renyiDiv_gt_le {P : Θ → Measure 𝓧}
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₀ : Θ}
    {prior : Measure Θ} [IsProbabilityMeasure prior]
    {r : Θ → 𝓧 → ℝ≥0∞} (hr_meas : Measurable (Function.uncurry r))
    (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (η M : ℝ) :
    ∫⁻ x, ∫⁻ θ in {θ | ENNReal.ofReal (M * η) < renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀)},
      r θ x ^ ρ ∂prior ∂(P θ₀) ≤ ENNReal.ofReal (Real.exp (-((1 - ρ) * M * η))) := by
  let U : Set Θ := {θ | ENNReal.ofReal (M * η) < renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀)}
  calc
    ∫⁻ x, ∫⁻ θ in U, r θ x ^ ρ ∂prior ∂(P θ₀)
        = ∫⁻ x, ∫⁻ θ, r θ x ^ ρ ∂(prior.restrict U) ∂(P θ₀) := rfl
    _ = ∫⁻ θ, ∫⁻ x, r θ x ^ ρ ∂(P θ₀) ∂(prior.restrict U) := by
      rw [lintegral_lintegral_swap]
      exact (hr_meas.pow_const ρ).aemeasurable.prod_swap
    _ = ∫⁻ θ in U, hellingerIntegral ρ (P θ) (P θ₀) ∂prior := by
      refine lintegral_congr fun θ ↦ ?_
      rw [hellingerIntegral_of_pos_of_le_one hρ₀ hρ₁.le]
      exact (lintegral_congr_ae ((hr_ae θ).mono fun x hx ↦ by rw [hx])).symm
    _ ≤ ∫⁻ _ in U, ENNReal.ofReal (Real.exp (-((1 - ρ) * M * η))) ∂prior := by
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun θ hθU ↦ ?_)
      have hlt : ENNReal.ofReal (M * η) < renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀) := hθU
      have h_exp := exp_mul_renyiDiv (μ := P θ) (ν := P θ₀)
        (ENNReal.ofReal_pos.mpr hρ₀).ne'
        (fun h ↦ hρ₁.ne (by simpa [hρ₀.le] using congrArg ENNReal.toReal h))
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hρ₀.le] at h_exp
      rw [← h_exp]
      have hsub_neg : ((ρ - 1 : ℝ) : EReal) = -(((1 - ρ : ℝ) : EReal)) := by
        norm_cast; ring
      have hle_ereal : ((M * η : ℝ) : EReal) ≤
          (renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀) : EReal) := by
        refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlt.le)
        rcases le_total (M * η) 0 with hm | hm
        · rw [ENNReal.ofReal_of_nonpos hm, ENNReal.toEReal_zero]
          exact EReal.coe_nonpos.mpr hm
        · rw [EReal.coe_ennreal_ofReal, max_eq_left hm]
      have hneg_le :
          (((ρ - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀) : EReal)) ≤
          ((-((1 - ρ) * M * η) : ℝ) : EReal) := by
        rw [hsub_neg, neg_mul]
        have h1ρ : (0 : EReal) ≤ ((1 - ρ : ℝ) : EReal) :=
          EReal.coe_nonneg.mpr (sub_pos.mpr hρ₁).le
        have hneg := EReal.neg_le_neg_iff.mpr (mul_le_mul_of_nonneg_left hle_ereal h1ρ)
        refine hneg.trans_eq ?_
        norm_cast
        ring
      calc
        EReal.exp
            (((ρ - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀) : EReal))
            ≤ EReal.exp ((-((1 - ρ) * M * η) : ℝ) : EReal) := EReal.exp_monotone hneg_le
        _ = ENNReal.ofReal (Real.exp (-((1 - ρ) * M * η))) := by rw [EReal.exp_coe]
    _ ≤ ENNReal.ofReal (Real.exp (-((1 - ρ) * M * η))) := by
      rw [setLIntegral_const]
      exact mul_le_of_le_one_right' prob_le_one

/-- **Non-asymptotic Rényi divergence contraction bound for $\rho$-tempered posteriors**
(Bhattacharya–Pati–Yang / Zhang): for $0 < \rho < 1$, if a measurable subset $B \subseteq
B_{\mathrm{KL}, V}(\theta_0, \eta)$ has prior mass $\pi_0(B) \ge e^{-C \eta}$ ($C \in \mathbb{R}$,
$\eta > 0$), then for every $M \in \mathbb{R}$,
\[
  \int_{\mathcal{X}} \pi_\rho\bigl(\{\theta \mid D_\rho(P_\theta \Vert P_{\theta_0}) > M \eta\}
    \;\big|\; x\bigr) \, \mathrm{d}P_{\theta_0}(x)
  \le \frac{1}{\eta} + \exp\bigl(-((1 - \rho) M - C - 2\rho) \eta\bigr).
\] -/
theorem integral_temperedPosterior_renyiDiv_gt_le {P : Θ → Measure 𝓧}
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₀ : Θ}
    {prior : Measure Θ} [IsProbabilityMeasure prior]
    {r : Θ → 𝓧 → ℝ≥0∞} (hr_meas : Measurable (Function.uncurry r))
    (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {B : Set Θ} (hB_meas : MeasurableSet B)
    {η C : ℝ} (hη : 0 < η) (hB_sub : B ⊆ klVarianceBall P θ₀ η)
    (hpriorB : ENNReal.ofReal (Real.exp (-(C * η))) ≤ prior B)
    (M : ℝ) :
    ∫ x, (temperedPosterior prior r ρ x
      {θ | ENNReal.ofReal (M * η) < renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀)}).toReal
        ∂(P θ₀) ≤
      η⁻¹ + Real.exp (-(((1 - ρ) * M - (C + 2 * ρ)) * η)) := by
  -- Step 1: Set up the tail set U and localized probability measure priorB on B
  let U : Set Θ := {θ | ENNReal.ofReal (M * η) < renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀)}
  have hU_meas : MeasurableSet U :=
    (measurable_renyiDiv_of_rnDeriv_ae hr_meas hr_ae hρ₀ hρ₁) measurableSet_Ioi
  have hpost_meas : Measurable (fun x ↦ (temperedPosterior prior r ρ x U).toReal) :=
    (measurable_temperedPosterior_apply prior hr_meas ρ hU_meas).ennreal_toReal
  have hpost_int : Integrable (fun x ↦ (temperedPosterior prior r ρ x U).toReal) (P θ₀) :=
    Integrable.of_bound hpost_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (temperedPosterior_apply_le_one prior r ρ x U))
  have hpriorB_pos : 0 < prior B :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hpriorB
  let priorB : Measure Θ := (prior B)⁻¹ • prior.restrict B
  have : IsProbabilityMeasure priorB := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.inv_mul_cancel hpriorB_pos.ne' (measure_ne_top prior B)
  have hpriorB_ae : ∀ᵐ θ ∂priorB, θ ∈ B := by
    rw [ae_iff, smul_apply, smul_eq_mul, Measure.restrict_apply' hB_meas]
    have h_empty : {a | a ∉ B} ∩ B = ∅ := by ext a; simp
    rw [h_empty, measure_empty, mul_zero]
  have hB_ac : ∀ᵐ θ ∂priorB, P θ₀ ≪ P θ := by
    filter_upwards [hpriorB_ae] with θ hθB
    have hne : klDiv (P θ₀) (P θ) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB_sub hθB).1
    exact (klDiv_ne_top_iff.mp hne).1
  -- Step 2: Bound mean/variance of LB(x) = ∫ kernelLLR r θ x ∂priorB and control bad event A
  have hk_prod_int : Integrable (Function.uncurry (kernelLLR r)) (priorB.prod (P θ₀)) :=
    integrable_kernelLLR_prod hr_meas hr_ae hη.le hB_sub hpriorB_ae
  have hk_sq_prod_int :
      Integrable (fun p : Θ × 𝓧 ↦ kernelLLR r p.1 p.2 ^ 2) (priorB.prod (P θ₀)) :=
    integrable_sq_kernelLLR_prod hr_meas hr_ae hη.le hB_sub hpriorB_ae
  let LB : 𝓧 → ℝ := fun x ↦ ∫ θ, kernelLLR r θ x ∂priorB
  have hLB_meas : Measurable LB :=
    ((measurable_kernelLLR hr_meas).stronglyMeasurable.integral_prod_left').measurable
  let μB : ℝ := ∫ x, LB x ∂(P θ₀)
  have hμB_le : μB ≤ η := mean_meanKernelLLR_le hr_ae hη.le hB_sub hpriorB_ae hk_prod_int
  obtain ⟨hLB_sub_sq_int, hvar_LB_le⟩ :=
    variance_meanKernelLLR_le hr_meas hr_ae hB_sub hpriorB_ae hk_prod_int hk_sq_prod_int
  let A : Set 𝓧 := {x | η < LB x - μB}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (hLB_meas.sub measurable_const)
  have hA_prob : (P θ₀ A).toReal ≤ η⁻¹ := by
    have hmarkov : η ^ 2 * (P θ₀ {x | η ^ 2 ≤ (LB x - μB) ^ 2}).toReal ≤
        ∫ x, (LB x - μB) ^ 2 ∂(P θ₀) :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hLB_sub_sq_int (η ^ 2)
    have hsub : A ⊆ {x | η ^ 2 ≤ (LB x - μB) ^ 2} := fun x hx ↦
      pow_le_pow_left₀ hη.le (le_of_lt hx) 2
    have hle_prob : (P θ₀ A).toReal ≤ (P θ₀ {x | η ^ 2 ≤ (LB x - μB) ^ 2}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
    calc
      (P θ₀ A).toReal ≤ (P θ₀ {x | η ^ 2 ≤ (LB x - μB) ^ 2}).toReal := hle_prob
      _ ≤ (∫ x, (LB x - μB) ^ 2 ∂(P θ₀)) / η ^ 2 := (le_div_iff₀' hη2).mpr hmarkov
      _ ≤ η / η ^ 2 := div_le_div_of_nonneg_right hvar_LB_le hη2.le
      _ = η⁻¹ := by rw [sq, div_mul_eq_div_div, div_self hη.ne', one_div]
  -- Step 3: Show Z(x) < ∞ a.e. and establish the Jensen lower bound on Z(x) over Aᶜ
  let Z : 𝓧 → ℝ≥0∞ := temperedPosteriorPartition prior r ρ
  have hZ_lintegral : ∫⁻ x, Z x ∂(P θ₀) ≤ 1 := by
    calc
      ∫⁻ x, Z x ∂(P θ₀) = ∫⁻ x, ∫⁻ θ, r θ x ^ ρ ∂prior ∂(P θ₀) := rfl
      _ = ∫⁻ θ, ∫⁻ x, r θ x ^ ρ ∂(P θ₀) ∂prior := by
        rw [lintegral_lintegral_swap]
        exact (hr_meas.pow_const ρ).aemeasurable.prod_swap
      _ = ∫⁻ θ, hellingerIntegral ρ (P θ) (P θ₀) ∂prior := by
        refine lintegral_congr fun θ ↦ ?_
        rw [hellingerIntegral_of_pos_of_le_one hρ₀ hρ₁.le]
        exact (lintegral_congr_ae ((hr_ae θ).mono fun x hx ↦ by rw [hx])).symm
      _ ≤ ∫⁻ _ : Θ, (1 : ℝ≥0∞) ∂prior :=
        lintegral_mono fun θ ↦ hellingerIntegral_le_one hρ₁.le
      _ = 1 := by simp
  have hZ_lt_top : ∀ᵐ x ∂(P θ₀), Z x ≠ ∞ := by
    have h := ae_lt_top (measurable_temperedPosteriorPartition prior hr_meas ρ)
      (ne_of_lt (lt_of_le_of_lt hZ_lintegral ENNReal.one_lt_top))
    exact h.mono fun _ hx ↦ hx.ne
  have hZ_lower : ∀ᵐ x ∂(P θ₀), x ∈ Aᶜ →
      ENNReal.ofReal (Real.exp (-((C + 2 * ρ) * η))) ≤ Z x :=
    partition_ge_of_notMem_badSet hr_meas hr_ae hρ₀ hpriorB hB_ac hk_prod_int hμB_le hZ_lt_top
  -- Step 4: Split posterior mass on U across A and Aᶜ and bound numerator via Rényi divergence
  let c : ℝ := Real.exp (-((C + 2 * ρ) * η))
  have hc_pos : 0 < c := Real.exp_pos _
  have hnum_split : ∀ᵐ x ∂(P θ₀),
      (temperedPosterior prior r ρ x U).toReal ≤
        A.indicator (fun _ ↦ (1 : ℝ)) x + c⁻¹ * (∫⁻ θ in U, r θ x ^ ρ ∂prior).toReal := by
    filter_upwards [hZ_lower, hZ_lt_top] with x hx_low hZx_top
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      have h1 : (temperedPosterior prior r ρ x U).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (temperedPosterior_apply_le_one prior r ρ x U)
      have h2 : 0 ≤ c⁻¹ * (∫⁻ θ in U, r θ x ^ ρ ∂prior).toReal :=
        mul_nonneg (inv_nonneg.mpr hc_pos.le) ENNReal.toReal_nonneg
      linarith
    · rw [indicator_of_notMem hxA, zero_add]
      have hpost_le := temperedPosterior_apply_le_div (ENNReal.ofReal_pos.mpr hc_pos).ne'
        (hx_low hxA) hZx_top hU_meas
      have hnum_ne_top : ∫⁻ θ in U, r θ x ^ ρ ∂prior ≠ ∞ :=
        ne_top_of_le_ne_top hZx_top (setLIntegral_le_lintegral _ _)
      have htoReal_le := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc_pos).ne')
          hnum_ne_top) hpost_le
      rwa [ENNReal.toReal_mul, ← ENNReal.ofReal_inv_of_pos hc_pos,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le)] at htoReal_le
  have hnum_meas : Measurable (fun x ↦ ∫⁻ θ in U, r θ x ^ ρ ∂prior) :=
    (hr_meas.pow_const ρ).lintegral_prod_left' (μ := prior.restrict U)
  have hnum_lintegral : ∫⁻ x, ∫⁻ θ in U, r θ x ^ ρ ∂prior ∂(P θ₀) ≤
      ENNReal.ofReal (Real.exp (-((1 - ρ) * M * η))) :=
    lintegral_renyiDiv_gt_le hr_meas hr_ae hρ₀ hρ₁ η M
  have hnum_int : Integrable (fun x ↦ (∫⁻ θ in U, r θ x ^ ρ ∂prior).toReal) (P θ₀) := by
    refine ⟨hnum_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h_eq : ∀ x, ‖(∫⁻ θ in U, r θ x ^ ρ ∂prior).toReal‖ₑ ≤
        ∫⁻ θ in U, r θ x ^ ρ ∂prior := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    exact lt_of_le_of_lt (lintegral_mono h_eq)
      (lt_of_le_of_lt hnum_lintegral ENNReal.ofReal_lt_top)
  have hnum_real_le : ∫ x, (∫⁻ θ in U, r θ x ^ ρ ∂prior).toReal ∂(P θ₀) ≤
      Real.exp (-((1 - ρ) * M * η)) := by
    have htoReal : ∫ x, (∫⁻ θ in U, r θ x ^ ρ ∂prior).toReal ∂(P θ₀) =
        (∫⁻ x, ∫⁻ θ in U, r θ x ^ ρ ∂prior ∂(P θ₀)).toReal := by
      rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
        ofReal_integral_eq_lintegral_ofReal hnum_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hZ_lt_top] with x hx
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hx (setLIntegral_le_lintegral _ _))
    rw [htoReal]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnum_lintegral
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle
  -- Step 5: Combine the A and Aᶜ integral bounds
  have hind_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) (P θ₀) :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  calc
    ∫ x, (temperedPosterior prior r ρ x U).toReal ∂(P θ₀)
        ≤ ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x +
            c⁻¹ * (∫⁻ θ in U, r θ x ^ ρ ∂prior).toReal ∂(P θ₀) :=
      integral_mono_ae hpost_int (hind_int.add (hnum_int.const_mul c⁻¹)) hnum_split
    _ = (P θ₀ A).toReal + c⁻¹ * ∫ x, (∫⁻ θ in U, r θ x ^ ρ ∂prior).toReal ∂(P θ₀) := by
      rw [integral_add hind_int (hnum_int.const_mul c⁻¹), integral_indicator hA_meas,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def, integral_const_mul]
    _ ≤ η⁻¹ + c⁻¹ * Real.exp (-((1 - ρ) * M * η)) :=
      add_le_add hA_prob (mul_le_mul_of_nonneg_left hnum_real_le (inv_nonneg.mpr hc_pos.le))
    _ = η⁻¹ + Real.exp (-(((1 - ρ) * M - (C + 2 * ρ)) * η)) := by
      congr 1
      dsimp [c]
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring

/-- Complement form of `ProbabilityTheory.integral_temperedPosterior_renyiDiv_gt_le`:
for $0 < \rho < 1$ and $\eta > 0$,
\[
  1 - \Bigl(\frac{1}{\eta} + \exp\bigl(-((1 - \rho) M - C - 2\rho) \eta\bigr)\Bigr)
  \le \int_{\mathcal{X}} \pi_\rho\bigl(\{\theta \mid D_\rho(P_\theta \Vert P_{\theta_0}) \le
    M \eta\} \;\big|\; x\bigr) \, \mathrm{d}P_{\theta_0}(x).
\] -/
theorem le_integral_temperedPosterior_renyiDiv_le {P : Θ → Measure 𝓧}
    [∀ θ, IsProbabilityMeasure (P θ)] {θ₀ : Θ}
    {prior : Measure Θ} [IsProbabilityMeasure prior]
    {r : Θ → 𝓧 → ℝ≥0∞} (hr_meas : Measurable (Function.uncurry r))
    (hr_ae : ∀ θ, r θ =ᵐ[P θ₀] (P θ).rnDeriv (P θ₀))
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {B : Set Θ} (hB_meas : MeasurableSet B)
    {η C : ℝ} (hη : 0 < η) (hB_sub : B ⊆ klVarianceBall P θ₀ η)
    (hpriorB : ENNReal.ofReal (Real.exp (-(C * η))) ≤ prior B)
    (M : ℝ) :
    1 - (η⁻¹ + Real.exp (-(((1 - ρ) * M - (C + 2 * ρ)) * η))) ≤
      ∫ x, (temperedPosterior prior r ρ x
        {θ | renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀) ≤ ENNReal.ofReal (M * η)}).toReal
          ∂(P θ₀) := by
  let S : Set Θ := {θ | renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀) ≤ ENNReal.ofReal (M * η)}
  have hS_meas : MeasurableSet S :=
    (measurable_renyiDiv_of_rnDeriv_ae hr_meas hr_ae hρ₀ hρ₁) measurableSet_Iic
  have hcomp : Sᶜ = {θ | ENNReal.ofReal (M * η) < renyiDiv (ENNReal.ofReal ρ) (P θ) (P θ₀)} := by
    ext θ; simp [S]
  have hpt : ∀ x, (temperedPosterior prior r ρ x S).toReal =
      1 - (temperedPosterior prior r ρ x Sᶜ).toReal := fun x ↦ by
    have hprob := prob_compl_eq_one_sub (μ := temperedPosterior prior r ρ x) hS_meas
    rw [hprob, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    exact (sub_sub_cancel 1 _).symm
  have hint_comp : Integrable (fun x ↦ (temperedPosterior prior r ρ x Sᶜ).toReal) (P θ₀) := by
    have hm := measurable_temperedPosterior_apply prior hr_meas ρ hS_meas.compl
    refine Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (temperedPosterior_apply_le_one prior r ρ x Sᶜ)
  have heq : ∫ x, (temperedPosterior prior r ρ x S).toReal ∂(P θ₀) =
      1 - ∫ x, (temperedPosterior prior r ρ x Sᶜ).toReal ∂(P θ₀) := by
    simp_rw [hpt]
    rw [integral_sub (integrable_const 1) hint_comp, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [heq, hcomp]
  linarith [integral_temperedPosterior_renyiDiv_gt_le hr_meas hr_ae hρ₀ hρ₁ hB_meas hη
    hB_sub hpriorB M]

/-- **Asymptotic Rényi contraction theorem for $\rho$-tempered posteriors** (Bhattacharya–Pati–Yang
2019, Theorem 4.1): along any filter `l` (such as `atTop` on `ℕ`), if $\eta_i \to \infty$ and
for eventually all $i$ there exists a measurable subset $B_i \subseteq
B_{\mathrm{KL}, V}(\theta_{0, i}, \eta_i)$ with $\pi_{0, i}(B_i) \ge e^{-C \eta_i}$
($C \in \mathbb{R}$),
then for every $0 < \rho < 1$ and $M > (C + 2\rho)/(1 - \rho)$, the expected $\rho$-posterior
mass on $\{D_\rho(P_{i, \theta} \Vert P_{i, \theta_{0, i}}) \le M \eta_i\}$ tends to $1$. -/
theorem tendsto_integral_temperedPosterior_renyiDiv_le {ι : Type*} {l : Filter ι}
    {Θ 𝓧 : ι → Type*} [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (𝓧 i)]
    {P : ∀ i, Θ i → Measure (𝓧 i)} [∀ i θ, IsProbabilityMeasure (P i θ)]
    {θ₀ : ∀ i, Θ i} {prior : ∀ i, Measure (Θ i)} [∀ i, IsProbabilityMeasure (prior i)]
    {r : ∀ i, Θ i → 𝓧 i → ℝ≥0∞} (hr_meas : ∀ i, Measurable (Function.uncurry (r i)))
    (hr_ae : ∀ i θ, r i θ =ᵐ[P i (θ₀ i)] (P i θ).rnDeriv (P i (θ₀ i)))
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {η : ι → ℝ} (hη : Tendsto η l atTop)
    {C : ℝ}
    (hB : ∀ᶠ i in l, ∃ B : Set (Θ i), MeasurableSet B ∧ B ⊆ klVarianceBall (P i) (θ₀ i) (η i) ∧
      ENNReal.ofReal (Real.exp (-(C * η i))) ≤ prior i B)
    {M : ℝ} (hM : (C + 2 * ρ) / (1 - ρ) < M) :
    Tendsto (fun i ↦ ∫ x, (temperedPosterior (prior i) (r i) ρ x
      {θ | renyiDiv (ENNReal.ofReal ρ) (P i θ) (P i (θ₀ i)) ≤
        ENNReal.ofReal (M * η i)}).toReal ∂(P i (θ₀ i))) l (nhds 1) := by
  have hc_pos : 0 < (1 - ρ) * M - (C + 2 * ρ) := by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
    nlinarith [(div_lt_iff₀ h1ρ).mp hM]
  have hupper_tendsto : Tendsto (fun i ↦
      1 - ((η i)⁻¹ + Real.exp (-(((1 - ρ) * M - (C + 2 * ρ)) * η i)))) l (nhds 1) := by
    have h1 : Tendsto (fun i ↦ (η i)⁻¹) l (nhds 0) := tendsto_inv_atTop_zero.comp hη
    have h2 : Tendsto (fun i ↦ Real.exp (-(((1 - ρ) * M - (C + 2 * ρ)) * η i))) l (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_neg_atBot_iff.mpr ((tendsto_const_mul_atTop_of_pos hc_pos).mpr hη)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.add h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hupper_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [hB, hη.eventually_gt_atTop 0] with i ⟨B, hB_meas, hB_sub, hpriorB⟩ hηi
    exact le_integral_temperedPosterior_renyiDiv_le (hr_meas i) (hr_ae i) hρ₀ hρ₁
      hB_meas hηi hB_sub hpriorB M
  · filter_upwards with i
    calc
      ∫ x, (temperedPosterior (prior i) (r i) ρ x
          {θ | renyiDiv (ENNReal.ofReal ρ) (P i θ) (P i (θ₀ i)) ≤
            ENNReal.ofReal (M * η i)}).toReal ∂(P i (θ₀ i))
          ≤ ∫ _ : 𝓧 i, (1 : ℝ) ∂(P i (θ₀ i)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
          (integrable_const 1) (ae_of_all _ fun x ↦ ?_)
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (temperedPosterior_apply_le_one _ _ _ _ _)
      _ = 1 := by simp

end RenyiContraction

/-! ### Domain-Authentic Gaussian Location Witness and Sharpness Counterexample -/

section Witnesses

/-- For the univariate Gaussian location family $P_\theta = \mathcal{N}(\theta, 1)$ around
$\theta_0 = 0$, every parameter $\theta$ with $\theta^2 \le \eta$ ($\eta \ge 0$) belongs to
`klVarianceBall P 0 η`. -/
theorem mem_klVarianceBall_gaussianReal_unit (θ : ℝ) {η : ℝ} (hθ : θ ^ 2 ≤ η) :
    θ ∈ klVarianceBall (fun m ↦ gaussianReal m 1) 0 η := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hkl : klDiv (gaussianReal 0 1) (gaussianReal θ 1) = ENNReal.ofReal (θ ^ 2 / 2) := by
    rw [klDiv_gaussianReal_same_var 0 θ h1]
    simp
  have hkl_le : klDiv (gaussianReal 0 1) (gaussianReal θ 1) ≤ ENNReal.ofReal η := by
    rw [hkl]
    exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg θ])
  have hae : llr (gaussianReal 0 1) (gaussianReal θ 1) =ᵐ[gaussianReal 0 1]
      fun x ↦ -θ * x + θ ^ 2 / 2 := by
    filter_upwards [llr_gaussianReal_ae 0 θ h1 h1] with x hx
    rw [hx]
    push_cast
    simp only [div_self one_ne_zero, Real.log_one, mul_zero, zero_sub, sub_zero]
    ring
  have hmem : MemLp id 2 (gaussianReal (0 : ℝ) 1) := memLp_id_gaussianReal 2
  have hid2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := hmem.integrable_sq
  have hint1 : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have hint2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
    simp only [Pi.pow_apply, id_eq] at hv
    rw [hint1] at hv
    simpa using hv
  have hkl_real : (klDiv (gaussianReal 0 1) (gaussianReal θ 1)).toReal = θ ^ 2 / 2 := by
    rw [hkl, ENNReal.toReal_ofReal (by positivity)]
  have hae_cent : (fun x ↦ (llr (gaussianReal 0 1) (gaussianReal θ 1) x -
      (klDiv (gaussianReal 0 1) (gaussianReal θ 1)).toReal) ^ 2) =ᵐ[gaussianReal 0 1]
      fun x ↦ θ ^ 2 * x ^ 2 := by
    filter_upwards [hae] with x hx
    rw [hx, hkl_real]
    ring
  refine ⟨hkl_le, (integrable_congr hae_cent).mpr (hid2.const_mul _), ?_⟩
  rw [integral_congr_ae hae_cent, integral_const_mul, hint2, mul_one]
  exact hθ

private lemma rnDeriv_gaussianReal_unit (θ : ℝ) :
    (gaussianReal θ 1).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x ↦ ENNReal.ofReal (Real.exp (θ * x - θ ^ 2 / 2)) := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hdiv : (gaussianReal θ 1).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x ↦ (gaussianReal θ 1).rnDeriv volume x / (gaussianReal 0 1).rnDeriv volume x :=
    Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous θ h1)
      (gaussianReal_absolutelyContinuous 0 h1)
  filter_upwards [hdiv, (gaussianReal_absolutelyContinuous 0 h1).ae_le (rnDeriv_gaussianReal θ 1),
    (gaussianReal_absolutelyContinuous 0 h1).ae_le (rnDeriv_gaussianReal 0 1)]
    with x hx hθ h0
  rw [hx, hθ, h0, gaussianPDF_def, gaussianPDF_def,
    ← ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos 0 1 x h1)]
  congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hden : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  rw [mul_div_mul_left _ _ hden.ne', ← Real.exp_sub]
  congr 1
  ring

private theorem gaussianLocationTemperedPosterior_witness :
    let P : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ 1
    let r : ℝ → ℝ → ℝ≥0∞ := fun θ x ↦ ENNReal.ofReal (Real.exp (θ * x - θ ^ 2 / 2))
    let B : Set ℝ := Set.Icc (-1) 1
    Measurable (Function.uncurry r) ∧
      (∀ θ, r θ =ᵐ[P 0] (P θ).rnDeriv (P 0)) ∧
      B ⊆ klVarianceBall P 0 2 ∧
      0 < (gaussianReal 0 1) B := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro θ
    exact (rnDeriv_gaussianReal_unit θ).symm
  · intro θ hθ
    exact mem_klVarianceBall_gaussianReal_unit θ (by
      have h1 : |θ| ≤ 1 := abs_le.mpr hθ
      have h2 : θ ^ 2 ≤ 1 := by nlinarith [sq_abs θ, abs_nonneg θ]
      linarith)
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
    have hlow : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (gaussianPDFReal 0 1 1) ≤ ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 : |x| ≤ 1 := abs_le.mpr hx
      have h2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
      linarith
    have hvol : ENNReal.ofReal (gaussianPDFReal 0 1 1) * volume (Set.Icc (-1 : ℝ) 1) ≤
        ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
      calc
        ENNReal.ofReal (gaussianPDFReal 0 1 1) * volume (Set.Icc (-1 : ℝ) 1)
            = ∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (gaussianPDFReal 0 1 1) := by
          rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (gaussianPDFReal 0 1 x) :=
          setLIntegral_mono' measurableSet_Icc hlow
    refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (gaussianPDFReal_pos 0 1 1 one_ne_zero)).ne' ?_) hvol
    rw [Real.volume_Icc]
    norm_num

/-- **Sharpness counterexample**: without the prior-mass lower bound on
`klVarianceBall P θ₀ η`, `temperedPosterior` need not contract around $\theta_0$. Specifically,
with $P_\theta = \mathcal{N}(\theta, 1)$, $\theta_0 = 0$, and point-mass prior
$\pi_0 = \delta_2$, we have $\pi_0(B_{\mathrm{KL}, V}(0, 1)) = 0$ and the expected posterior mass
on $\{D_{1/2}(P_\theta \Vert P_0) > 1 / 4\}$ equals $1$. -/
theorem exists_diracPrior_temperedPosterior_not_contracting :
    let P : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ 1
    let prior : Measure ℝ := Measure.dirac 2
    let r : ℝ → ℝ → ℝ≥0∞ := fun θ x ↦ ENNReal.ofReal (Real.exp (θ * x - θ ^ 2 / 2))
    prior (klVarianceBall P 0 1) = 0 ∧
      ∫ x, (temperedPosterior prior r (1 / 2) x
        {θ | ENNReal.ofReal (1 / 4) < renyiDiv (ENNReal.ofReal (1 / 2)) (P θ) (P 0)}).toReal
          ∂(P 0) = 1 := by
  intro P prior r
  refine ⟨?_, ?_⟩
  · have hnot : (2 : ℝ) ∉ klVarianceBall P 0 1 := by
      intro hmem
      have hkl := hmem.1
      dsimp [P] at hkl
      rw [klDiv_gaussianReal_same_var (0 : ℝ) 2 one_ne_zero] at hkl
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
      norm_num at hle
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnot]
  · have h2 : ENNReal.ofReal (1 / 4) < renyiDiv (ENNReal.ofReal (1 / 2)) (P 2) (P 0) := by
      have hhalf_eq : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [hhalf_eq, renyiDiv_half, ehellingerAffinity_def,
        hellingerIntegral_of_pos_of_le_one (by norm_num) (by norm_num)]
      have hae_rn : (fun x ↦ (P 2).rnDeriv (P 0) x ^ (1 / 2 : ℝ)) =ᵐ[P 0]
          fun x ↦ ENNReal.ofReal (Real.exp (x - 1)) := by
        filter_upwards [rnDeriv_gaussianReal_unit 2] with x hx
        dsimp [P]
        rw [hx, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2; ring
      have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (x - 1)) (P 0) := by
        have hmgf : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (gaussianReal 0 1) :=
          integrable_exp_mul_gaussianReal 1
        have hfun : (fun x : ℝ ↦ Real.exp (x - 1)) =
            fun x ↦ Real.exp (-1) * Real.exp (1 * x) := by
          ext x; rw [← Real.exp_add]; congr 1; ring
        rw [hfun]
        exact hmgf.const_mul _
      have hH_val : ∫⁻ x, (P 2).rnDeriv (P 0) x ^ (1 / 2 : ℝ) ∂(P 0) =
          ENNReal.ofReal (Real.exp (-1 / 2)) := by
        rw [lintegral_congr_ae hae_rn,
          ← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        congr 1
        have hfun : (fun x : ℝ ↦ Real.exp (x - 1)) =
            fun x ↦ Real.exp (-1) * Real.exp (1 * x) := by
          ext x; rw [← Real.exp_add]; congr 1; ring
        have hmgf_val : ∫ x : ℝ, Real.exp (1 * x) ∂(gaussianReal 0 1) = Real.exp (1 / 2) := by
          have hm := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) 1
          rw [mgf] at hm
          simpa using hm
        change ∫ x, Real.exp (x - 1) ∂(gaussianReal 0 1) = Real.exp (-1 / 2)
        rw [hfun, integral_const_mul, hmgf_val, ← Real.exp_add]
        congr 1; norm_num
      rw [hH_val, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
      have hneg : (-((-1 / 2 : ℝ) : EReal)).toENNReal = ENNReal.ofReal (1 / 2) := by
        rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
        norm_num
      rw [hneg, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mp
        (by simp; norm_num)
    have hpost_dirac : ∀ x, temperedPosterior prior r (1 / 2) x = prior := fun x ↦ by
      classical
      rw [temperedPosterior_def]
      have hZ_eq : temperedPosteriorPartition prior r (1 / 2) x = r 2 x ^ (1 / 2 : ℝ) := by
        dsimp [temperedPosteriorPartition]
        rw [lintegral_dirac]
      have hZ0 : temperedPosteriorPartition prior r (1 / 2) x ≠ 0 := by
        rw [hZ_eq]
        exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) ENNReal.ofReal_ne_top).ne'
      have hZtop : temperedPosteriorPartition prior r (1 / 2) x ≠ ∞ := by
        rw [hZ_eq]
        exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
      rw [ite_eq_right (not_or.mpr ⟨hZ0, hZtop⟩)]
      ext s hs
      rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, setLIntegral_dirac _ s]
      by_cases hmem : (2 : ℝ) ∈ s
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), ← hZ_eq, ENNReal.inv_mul_cancel hZ0 hZtop,
          Measure.dirac_apply, indicator_of_mem hmem, Pi.one_apply]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), mul_zero,
          Measure.dirac_apply, indicator_of_notMem hmem]
    have hval : ∀ x, (temperedPosterior prior r (1 / 2) x
        {θ | ENNReal.ofReal (1 / 4) < renyiDiv (ENNReal.ofReal (1 / 2)) (P θ) (P 0)}).toReal =
        1 := fun x ↦ by
      rw [hpost_dirac x, Measure.dirac_apply, indicator_of_mem h2, Pi.one_apply, ENNReal.toReal_one]
    simp_rw [hval]
    simp [P]

end Witnesses

end ProbabilityTheory

end PaperLib
