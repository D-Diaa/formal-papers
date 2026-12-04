/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Phase-Difference Fokker–Planck Theory

Periodic autocorrelation and averaged common/independent noise covariance for phase oscillators,
the mean-difference coordinate equivalence and second-order two-body Fokker–Planck decoupling
for factored two-phase densities, and the Nakao–Arai–Kawamura stationary phase-difference
distribution with its pure-common-noise synchronization divergence and an explicit sinusoidal
example.

## Main definitions

* `ProbabilityTheory.periodicAutocorrelation`: the $2\pi$-phase average
  $\gamma(\psi) = (2\pi)^{-1}\int_0^{2\pi} \Gamma(\theta)\Gamma(\psi + \theta)\,\mathrm{d}\theta$.
* `ProbabilityTheory.commonIndepPhaseCovariance`: instantaneous phase-diffusion covariance matrix
  under common noise $\Gamma_1$ and independent noise $\Gamma_2$.
* `ProbabilityTheory.avgCommonIndepPhaseCovariance`: period-averaged phase-diffusion covariance
  matrix expressed via `periodicAutocorrelation`.
* `ProbabilityTheory.meanDiffCoordEquiv`: linear coordinate equivalence
  $(\psi_1, \psi_2) \mapsto \bigl(\frac{\psi_1 + \psi_2}{2}, \psi_1 - \psi_2\bigr)$.
* `ProbabilityTheory.factoredTwoPhaseDensity`: two-phase density
  $R(\psi_1, \psi_2) = Q\bigl(\frac{\psi_1 + \psi_2}{2}\bigr) P(\psi_1 - \psi_2)$ factored in mean
  and difference coordinates.
* `ProbabilityTheory.phaseDiffDiffusionCoeff`: effective phase-difference diffusion coefficient
  $D(\delta\phi) = \gamma_1(0) - \gamma_1(\delta\phi) + \gamma_2(0)$.
* `ProbabilityTheory.stationaryPhaseDiffDist`: Nakao–Arai–Kawamura stationary phase-difference
  distribution $P^*(\delta\phi) = p_0 / D(\delta\phi)$.

## Main results

* `ProbabilityTheory.periodicAutocorrelation_zero_nonneg`,
  `ProbabilityTheory.periodicAutocorrelation_periodic`,
  `ProbabilityTheory.periodicAutocorrelation_neg`,
  `ProbabilityTheory.periodicAutocorrelation_le_zero`,
  `ProbabilityTheory.abs_periodicAutocorrelation_le_zero`,
  `ProbabilityTheory.periodAverage_commonIndepPhaseCovariance_eq_avg`: nonnegativity at $0$,
  $2\pi$-periodicity, evenness, Cauchy–Schwarz bound $|\gamma(\psi)| \le \gamma(0)$, and
  period-averaging covariance reduction.
* `ProbabilityTheory.hasDerivAt_factoredTwoPhaseDensity_left`,
  `ProbabilityTheory.hasDerivAt_factoredTwoPhaseDensity_right`,
  `ProbabilityTheory.hasDerivAt_second_factoredTwoPhaseDensity_left`,
  `ProbabilityTheory.hasDerivAt_second_factoredTwoPhaseDensity_right`,
  `ProbabilityTheory.hasDerivAt_mixed_factoredTwoPhaseDensity`,
  `ProbabilityTheory.hasDerivAt_mixed_mul_factoredTwoPhaseDensity`,
  `ProbabilityTheory.twoBodyFokkerPlanck_factoredTwoPhaseDensity_decoupling`: first- and
  second-order partial derivatives of factored densities and exact two-body Fokker–Planck
  decoupling.
* `ProbabilityTheory.phaseDiffDiffusionCoeff_pos`, `ProbabilityTheory.stationaryPhaseDiffDist_pos`,
  `ProbabilityTheory.hasDerivAt_phaseDiffDiffusionCoeff_mul_stationaryPhaseDiffDist`,
  `ProbabilityTheory.hasDerivAt_second_phaseDiffDiffusionCoeff_mul_stationaryPhaseDiffDist`,
  `ProbabilityTheory.periodic_stationaryPhaseDiffDist`,
  `ProbabilityTheory.stationaryPhaseDiffDist_neg`,
  `ProbabilityTheory.stationaryPhaseDiffDist_le_zero`,
  `ProbabilityTheory.tendsto_stationaryPhaseDiffDist_zero_atTop`,
  `ProbabilityTheory.twoBodyFokkerPlanck_factoredTwoPhaseDensity_stationary`: zero-flux and
  second-derivative stationarity, periodicity, evenness, global maximum at $\delta\phi = 0$, and
  divergence as $\gamma_2(0) \to 0^+$.
* `ProbabilityTheory.periodicAutocorrelation_sin`,
  `ProbabilityTheory.periodicAutocorrelation_sin_zero`,
  `ProbabilityTheory.phaseDiffDiffusionCoeff_sin`,
  `ProbabilityTheory.phaseDiffDiffusionCoeff_sin_pos`,
  `ProbabilityTheory.stationaryPhaseDiffDist_sin_pi_lt_zero`: explicit sinusoidal example
  $\Gamma_1(\theta) = \sin\theta$ establishing strict non-constancy $P^*(\pi) < P^*(0)$.

## References

* H. Risken, *The Fokker–Planck Equation: Methods of Solution and Applications*, Springer,
  doi:10.1007/978-3-642-61544-3.
* H. Nakao, K. Arai, and Y. Kawamura, *Noise-Induced Synchronization and Clustering in Ensembles
  of Uncoupled Limit-Cycle Oscillators*, Phys. Rev. Lett. 98, 184101 (2007).
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace ProbabilityTheory

/-! ### Periodic autocorrelation and common/independent noise phase covariance -/

/-- The periodic autocorrelation
$\gamma(\psi) = (2\pi)^{-1} \int_0^{2\pi} \Gamma(\theta)\Gamma(\psi + \theta)\,\mathrm{d}\theta$
of a real-valued phase sensitivity function $\Gamma : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def periodicAutocorrelation (Γ : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  Dynamics.phaseAverage (fun θ ↦ Γ θ * Γ (ψ + θ))

/-- Definitional unfolding of `periodicAutocorrelation`. -/
theorem periodicAutocorrelation_def (Γ : ℝ → ℝ) (ψ : ℝ) :
    periodicAutocorrelation Γ ψ = Dynamics.phaseAverage (fun θ ↦ Γ θ * Γ (ψ + θ)) := rfl

/-- At lag $\psi = 0$, the periodic autocorrelation equals the phase average of $\Gamma^2$. -/
theorem periodicAutocorrelation_zero_eq_phaseAverage_sq (Γ : ℝ → ℝ) :
    periodicAutocorrelation Γ 0 = Dynamics.phaseAverage (fun θ ↦ Γ θ ^ 2) := by
  simp only [periodicAutocorrelation_def, zero_add, sq]

/-- At lag $\psi = 0$, the periodic autocorrelation is nonnegative for every
$\Gamma : \mathbb{R} \to \mathbb{R}$. -/
theorem periodicAutocorrelation_zero_nonneg (Γ : ℝ → ℝ) :
    0 ≤ periodicAutocorrelation Γ 0 := by
  rw [periodicAutocorrelation_zero_eq_phaseAverage_sq]
  exact Dynamics.phaseAverage_nonneg fun θ _ ↦ sq_nonneg (Γ θ)

/-- If $\Gamma$ is $2\pi$-periodic, then its periodic autocorrelation is $2\pi$-periodic. -/
theorem periodicAutocorrelation_periodic {Γ : ℝ → ℝ} (hΓ : Function.Periodic Γ (2 * Real.pi)) :
    Function.Periodic (periodicAutocorrelation Γ) (2 * Real.pi) := by
  intro ψ
  rw [periodicAutocorrelation_def, periodicAutocorrelation_def]
  congr 1
  funext θ
  rw [add_right_comm ψ (2 * Real.pi) θ, hΓ]

/-- If $\Gamma$ is $2\pi$-periodic, then its periodic autocorrelation is an even function:
$\gamma(-\psi) = \gamma(\psi)$. -/
theorem periodicAutocorrelation_neg {Γ : ℝ → ℝ} (hΓ : Function.Periodic Γ (2 * Real.pi)) (ψ : ℝ) :
    periodicAutocorrelation Γ (-ψ) = periodicAutocorrelation Γ ψ := by
  let h : ℝ → ℝ := fun θ ↦ Γ θ * Γ (ψ + θ)
  have hh : Function.Periodic h (2 * Real.pi) := by
    intro θ
    change Γ (θ + 2 * Real.pi) * Γ (ψ + (θ + 2 * Real.pi)) = Γ θ * Γ (ψ + θ)
    rw [← add_assoc, hΓ, hΓ]
  have hfun : (fun θ ↦ Γ θ * Γ (-ψ + θ)) = fun θ ↦ h (-ψ + θ) := by
    funext θ
    change Γ θ * Γ (-ψ + θ) = Γ (-ψ + θ) * Γ (ψ + (-ψ + θ))
    rw [add_neg_cancel_left, mul_comm]
  rw [periodicAutocorrelation_def, hfun, hh.phaseAverage_add_left (-ψ), periodicAutocorrelation_def]

private theorem periodic_sq {Γ : ℝ → ℝ} {T : ℝ} (hΓ : Function.Periodic Γ T) :
    Function.Periodic (fun θ ↦ Γ θ ^ 2) T := by
  intro θ
  dsimp only
  rw [hΓ]

private theorem intervalIntegrable_sq_add_left {Γ : ℝ → ℝ}
    (hΓ : Function.Periodic Γ (2 * Real.pi))
    (hΓ_sq : IntervalIntegrable (fun θ ↦ Γ θ ^ 2) volume 0 (2 * Real.pi)) (ψ : ℝ) :
    IntervalIntegrable (fun θ ↦ Γ (ψ + θ) ^ 2) volume 0 (2 * Real.pi) := by
  have hΓ_sq' : IntervalIntegrable (fun θ ↦ Γ θ ^ 2) volume 0 (0 + 2 * Real.pi) := by
    simpa only [zero_add] using hΓ_sq
  have hper : IntervalIntegrable (fun θ ↦ Γ θ ^ 2) volume ψ (ψ + 2 * Real.pi) :=
    (periodic_sq hΓ).intervalIntegrable Real.two_pi_pos.ne' hΓ_sq' ψ (ψ + 2 * Real.pi)
  simpa only [sub_self, add_sub_cancel_left] using hper.comp_add_left ψ

private theorem periodicAutocorrelation_sq_combo_nonneg {Γ : ℝ → ℝ}
    (hΓ : Function.Periodic Γ (2 * Real.pi))
    (hΓ_sq : IntervalIntegrable (fun θ ↦ Γ θ ^ 2) volume 0 (2 * Real.pi))
    {ψ : ℝ}
    (hΓ_prod : IntervalIntegrable (fun θ ↦ Γ θ * Γ (ψ + θ)) volume 0 (2 * Real.pi))
    (s : ℝ) :
    0 ≤ (1 + s ^ 2) * periodicAutocorrelation Γ 0 + 2 * s * periodicAutocorrelation Γ ψ := by
  have hshift_int := intervalIntegrable_sq_add_left hΓ hΓ_sq ψ
  have hnonneg : 0 ≤ Dynamics.phaseAverage (fun θ ↦ (Γ θ + s * Γ (ψ + θ)) ^ 2) :=
    Dynamics.phaseAverage_nonneg fun θ _ ↦ sq_nonneg _
  have hexpand :
      (fun θ ↦ (Γ θ + s * Γ (ψ + θ)) ^ 2) =
        fun θ ↦ (Γ θ ^ 2 + s ^ 2 * Γ (ψ + θ) ^ 2) + 2 * s * (Γ θ * Γ (ψ + θ)) := by
    funext θ
    ring
  rw [hexpand,
    Dynamics.phaseAverage_add (hΓ_sq.add (hshift_int.const_mul (s ^ 2)))
      (hΓ_prod.const_mul (2 * s)),
    Dynamics.phaseAverage_add hΓ_sq (hshift_int.const_mul (s ^ 2)),
    Dynamics.phaseAverage_smul, Dynamics.phaseAverage_smul,
    (periodic_sq hΓ).phaseAverage_add_left ψ,
    ← periodicAutocorrelation_zero_eq_phaseAverage_sq,
    ← periodicAutocorrelation_def] at hnonneg
  linarith

/-- Cauchy–Schwarz upper bound for periodic autocorrelation: if $\Gamma$ is $2\pi$-periodic with
$\Gamma^2$ and $\theta \mapsto \Gamma(\theta)\Gamma(\psi + \theta)$ integrable over $[0, 2\pi]$,
then $\gamma(\psi) \le \gamma(0)$. -/
theorem periodicAutocorrelation_le_zero {Γ : ℝ → ℝ}
    (hΓ : Function.Periodic Γ (2 * Real.pi))
    (hΓ_sq : IntervalIntegrable (fun θ ↦ Γ θ ^ 2) volume 0 (2 * Real.pi))
    {ψ : ℝ}
    (hΓ_prod : IntervalIntegrable (fun θ ↦ Γ θ * Γ (ψ + θ)) volume 0 (2 * Real.pi)) :
    periodicAutocorrelation Γ ψ ≤ periodicAutocorrelation Γ 0 := by
  have h := periodicAutocorrelation_sq_combo_nonneg hΓ hΓ_sq hΓ_prod (-1)
  linarith

/-- Cauchy–Schwarz upper bound $\gamma(\psi) \le \gamma(0)$ for continuous $2\pi$-periodic
$\Gamma$. -/
theorem periodicAutocorrelation_le_zero_of_continuous {Γ : ℝ → ℝ}
    (hΓ : Function.Periodic Γ (2 * Real.pi)) (hΓ_cont : Continuous Γ) (ψ : ℝ) :
    periodicAutocorrelation Γ ψ ≤ periodicAutocorrelation Γ 0 := by
  refine periodicAutocorrelation_le_zero hΓ ?_ ?_
  · exact (hΓ_cont.pow 2).intervalIntegrable 0 (2 * Real.pi)
  · exact (hΓ_cont.mul (hΓ_cont.comp (continuous_const.add continuous_id))).intervalIntegrable
      0 (2 * Real.pi)

/-- Full Cauchy–Schwarz bound $|\gamma(\psi)| \le \gamma(0)$ for $2\pi$-periodic $\Gamma$ with
$\Gamma^2$ and $\theta \mapsto \Gamma(\theta)\Gamma(\psi + \theta)$ integrable over $[0, 2\pi]$. -/
theorem abs_periodicAutocorrelation_le_zero {Γ : ℝ → ℝ}
    (hΓ : Function.Periodic Γ (2 * Real.pi))
    (hΓ_sq : IntervalIntegrable (fun θ ↦ Γ θ ^ 2) volume 0 (2 * Real.pi))
    {ψ : ℝ}
    (hΓ_prod : IntervalIntegrable (fun θ ↦ Γ θ * Γ (ψ + θ)) volume 0 (2 * Real.pi)) :
    |periodicAutocorrelation Γ ψ| ≤ periodicAutocorrelation Γ 0 := by
  refine abs_le.mpr ⟨?_, periodicAutocorrelation_le_zero hΓ hΓ_sq hΓ_prod⟩
  have h := periodicAutocorrelation_sq_combo_nonneg hΓ hΓ_sq hΓ_prod 1
  linarith

/-- Instantaneous phase-diffusion covariance matrix entry for $N$ oscillators driven by a common
noise channel with sensitivity $\Gamma_1$ and independent noise channels with sensitivity
$\Gamma_2$. -/
@[expose] def commonIndepPhaseCovariance (Γ₁ Γ₂ : ℝ → ℝ) {N : ℕ} (ϕ : Fin N → ℝ)
    (i j : Fin N) : ℝ :=
  Γ₁ (ϕ i) * Γ₁ (ϕ j) + if i = j then Γ₂ (ϕ i) * Γ₂ (ϕ j) else 0

/-- Period-averaged phase-diffusion covariance matrix entry for $N$ oscillators with slow phase
vector $\psi$ under common noise sensitivity $\Gamma_1$ and independent noise sensitivity
$\Gamma_2$. -/
@[expose] noncomputable def avgCommonIndepPhaseCovariance (Γ₁ Γ₂ : ℝ → ℝ) {N : ℕ}
    (ψ : Fin N → ℝ) (i j : Fin N) : ℝ :=
  periodicAutocorrelation Γ₁ (ψ j - ψ i) +
    if i = j then periodicAutocorrelation Γ₂ (ψ j - ψ i) else 0

/-- Definitional unfolding of `commonIndepPhaseCovariance`. -/
theorem commonIndepPhaseCovariance_def (Γ₁ Γ₂ : ℝ → ℝ) {N : ℕ} (ϕ : Fin N → ℝ) (i j : Fin N) :
    commonIndepPhaseCovariance Γ₁ Γ₂ ϕ i j =
      Γ₁ (ϕ i) * Γ₁ (ϕ j) + if i = j then Γ₂ (ϕ i) * Γ₂ (ϕ j) else 0 := rfl

/-- Definitional unfolding of `avgCommonIndepPhaseCovariance`. -/
theorem avgCommonIndepPhaseCovariance_def (Γ₁ Γ₂ : ℝ → ℝ) {N : ℕ} (ψ : Fin N → ℝ) (i j : Fin N) :
    avgCommonIndepPhaseCovariance Γ₁ Γ₂ ψ i j =
      periodicAutocorrelation Γ₁ (ψ j - ψ i) +
        if i = j then periodicAutocorrelation Γ₂ (ψ j - ψ i) else 0 := rfl

/-- Diagonal entry of the instantaneous phase-diffusion covariance matrix. -/
@[simp]
theorem commonIndepPhaseCovariance_diag (Γ₁ Γ₂ : ℝ → ℝ) {N : ℕ} (ϕ : Fin N → ℝ) (i : Fin N) :
    commonIndepPhaseCovariance Γ₁ Γ₂ ϕ i i = Γ₁ (ϕ i) ^ 2 + Γ₂ (ϕ i) ^ 2 := by
  simp [commonIndepPhaseCovariance, sq]

/-- Off-diagonal entry of the instantaneous phase-diffusion covariance matrix. -/
theorem commonIndepPhaseCovariance_of_ne (Γ₁ Γ₂ : ℝ → ℝ) {N : ℕ} (ϕ : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    commonIndepPhaseCovariance Γ₁ Γ₂ ϕ i j = Γ₁ (ϕ i) * Γ₁ (ϕ j) := by
  simp [commonIndepPhaseCovariance, hij]

/-- Symmetry of the instantaneous phase-diffusion covariance matrix. -/
theorem commonIndepPhaseCovariance_comm (Γ₁ Γ₂ : ℝ → ℝ) {N : ℕ} (ϕ : Fin N → ℝ) (i j : Fin N) :
    commonIndepPhaseCovariance Γ₁ Γ₂ ϕ i j = commonIndepPhaseCovariance Γ₁ Γ₂ ϕ j i := by
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [commonIndepPhaseCovariance_of_ne _ _ _ hij,
      commonIndepPhaseCovariance_of_ne _ _ _ (Ne.symm hij), mul_comm]

/-- Diagonal entry of the period-averaged phase-diffusion covariance matrix. -/
@[simp]
theorem avgCommonIndepPhaseCovariance_diag (Γ₁ Γ₂ : ℝ → ℝ) {N : ℕ} (ψ : Fin N → ℝ) (i : Fin N) :
    avgCommonIndepPhaseCovariance Γ₁ Γ₂ ψ i i =
      periodicAutocorrelation Γ₁ 0 + periodicAutocorrelation Γ₂ 0 := by
  simp [avgCommonIndepPhaseCovariance]

/-- Off-diagonal entry of the period-averaged phase-diffusion covariance matrix. -/
theorem avgCommonIndepPhaseCovariance_of_ne (Γ₁ Γ₂ : ℝ → ℝ) {N : ℕ} (ψ : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    avgCommonIndepPhaseCovariance Γ₁ Γ₂ ψ i j = periodicAutocorrelation Γ₁ (ψ j - ψ i) := by
  simp [avgCommonIndepPhaseCovariance, hij]

/-- Symmetry of the period-averaged phase-diffusion covariance matrix when $\Gamma_1$ is
$2\pi$-periodic. -/
theorem avgCommonIndepPhaseCovariance_comm {Γ₁ Γ₂ : ℝ → ℝ}
    (hΓ₁ : Function.Periodic Γ₁ (2 * Real.pi)) {N : ℕ} (ψ : Fin N → ℝ) (i j : Fin N) :
    avgCommonIndepPhaseCovariance Γ₁ Γ₂ ψ i j = avgCommonIndepPhaseCovariance Γ₁ Γ₂ ψ j i := by
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [avgCommonIndepPhaseCovariance_of_ne _ _ _ hij,
      avgCommonIndepPhaseCovariance_of_ne _ _ _ (Ne.symm hij),
      ← neg_sub (ψ i) (ψ j), periodicAutocorrelation_neg hΓ₁]

private theorem periodAverage_mul_comp_add_mul_eq_periodicAutocorrelation
    {Γ : ℝ → ℝ} (hΓ : Function.Periodic Γ (2 * Real.pi))
    {T wEff : ℝ} (hwEff : 0 < wEff) (hT : T = 2 * Real.pi / wEff) (ψ₁ ψ₂ : ℝ) :
    Dynamics.periodAverage T (fun t ↦ Γ (ψ₁ + wEff * t) * Γ (ψ₂ + wEff * t)) =
      periodicAutocorrelation Γ (ψ₂ - ψ₁) := by
  rw [Dynamics.periodAverage_comp_mul_eq_phaseAverage hwEff hT
    (fun θ ↦ Γ (ψ₁ + θ) * Γ (ψ₂ + θ))]
  have hcomm :
      (fun θ ↦ Γ (ψ₁ + θ) * Γ (ψ₂ + θ)) = fun θ ↦ Γ (θ + ψ₁) * Γ (θ + ψ₂) := by
    funext θ
    rw [add_comm ψ₁ θ, add_comm ψ₂ θ]
  rw [hcomm, Dynamics.phaseAverage_bivariate_shift_eq (g := fun θ₁ θ₂ ↦ Γ θ₁ * Γ θ₂)
    (fun θ₁ θ₂ ↦ by rw [hΓ, hΓ])]
  rw [periodicAutocorrelation_def]
  congr 1
  funext θ
  rw [add_comm θ (ψ₂ - ψ₁)]

private theorem intervalIntegrable_sq_comp_add_mul {Γ : ℝ → ℝ}
    (hΓ : Function.Periodic Γ (2 * Real.pi))
    (hΓ_sq : IntervalIntegrable (fun θ ↦ Γ θ ^ 2) volume 0 (2 * Real.pi))
    {T wEff : ℝ} (hT : T = 2 * Real.pi / wEff) (ψ : ℝ) :
    IntervalIntegrable (fun t ↦ Γ (ψ + wEff * t) * Γ (ψ + wEff * t)) volume 0 T := by
  have hshift := intervalIntegrable_sq_add_left hΓ hΓ_sq ψ
  have hmul : IntervalIntegrable (fun t ↦ Γ (ψ + wEff * t) ^ 2) volume 0 T := by
    have hcomp := IntervalIntegrable.comp_mul_left (c := wEff) hshift
    have h0 : (0 : ℝ) / wEff = 0 := zero_div wEff
    simpa only [h0, ← hT] using hcomp
  simpa only [sq] using hmul

/-- Averaging the instantaneous common/independent noise covariance over one oscillation period
$T = 2\pi / \omega_{\mathrm{eff}}$ along uniformly rotating phases
$\phi_k(t) = \psi_k + \omega_{\mathrm{eff}} t$ yields the autocorrelation-based averaged covariance
matrix. -/
theorem periodAverage_commonIndepPhaseCovariance_eq_avg {Γ₁ Γ₂ : ℝ → ℝ}
    (hΓ₁ : Function.Periodic Γ₁ (2 * Real.pi))
    (hΓ₂ : Function.Periodic Γ₂ (2 * Real.pi))
    (hΓ₁_sq : IntervalIntegrable (fun θ ↦ Γ₁ θ ^ 2) volume 0 (2 * Real.pi))
    (hΓ₂_sq : IntervalIntegrable (fun θ ↦ Γ₂ θ ^ 2) volume 0 (2 * Real.pi))
    {T wEff : ℝ} (hwEff : 0 < wEff) (hT : T = 2 * Real.pi / wEff)
    {N : ℕ} (ψ : Fin N → ℝ) (i j : Fin N) :
    Dynamics.periodAverage T
        (fun t ↦ commonIndepPhaseCovariance Γ₁ Γ₂ (fun k ↦ ψ k + wEff * t) i j) =
      avgCommonIndepPhaseCovariance Γ₁ Γ₂ ψ i j := by
  by_cases hij : i = j
  · subst hij
    have hfun :
        (fun t ↦ commonIndepPhaseCovariance Γ₁ Γ₂ (fun k ↦ ψ k + wEff * t) i i) =
          fun t ↦
            Γ₁ (ψ i + wEff * t) * Γ₁ (ψ i + wEff * t) +
              Γ₂ (ψ i + wEff * t) * Γ₂ (ψ i + wEff * t) := by
      funext t
      simp [commonIndepPhaseCovariance]
    rw [hfun,
      Dynamics.periodAverage_add
        (intervalIntegrable_sq_comp_add_mul hΓ₁ hΓ₁_sq hT (ψ i))
        (intervalIntegrable_sq_comp_add_mul hΓ₂ hΓ₂_sq hT (ψ i)),
      periodAverage_mul_comp_add_mul_eq_periodicAutocorrelation hΓ₁ hwEff hT (ψ i) (ψ i),
      periodAverage_mul_comp_add_mul_eq_periodicAutocorrelation hΓ₂ hwEff hT (ψ i) (ψ i),
      avgCommonIndepPhaseCovariance_def]
    simp
  · have hfun :
        (fun t ↦ commonIndepPhaseCovariance Γ₁ Γ₂ (fun k ↦ ψ k + wEff * t) i j) =
          fun t ↦ Γ₁ (ψ i + wEff * t) * Γ₁ (ψ j + wEff * t) := by
      funext t
      exact commonIndepPhaseCovariance_of_ne Γ₁ Γ₂ (fun k ↦ ψ k + wEff * t) hij
    rw [hfun,
      periodAverage_mul_comp_add_mul_eq_periodicAutocorrelation hΓ₁ hwEff hT (ψ i) (ψ j),
      avgCommonIndepPhaseCovariance_of_ne Γ₁ Γ₂ ψ hij]

/-! ### Mean-difference coordinate equivalence and two-body Fokker–Planck decoupling -/

/-- The continuous linear coordinate equivalence
$(\psi_1, \psi_2) \mapsto \bigl(\frac{\psi_1 + \psi_2}{2}, \psi_1 - \psi_2\bigr)$ on
$\mathbb{R} \times \mathbb{R}$ passing from individual phases to mean phase and phase
difference, with explicit inverse
$(\psi, \delta\phi) \mapsto \bigl(\psi + \frac{\delta\phi}{2}, \psi - \frac{\delta\phi}{2}\bigr)$.
-/
@[expose] noncomputable def meanDiffCoordEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := ((p.1 + p.2) / 2, p.1 - p.2)
  invFun p := (p.1 + p.2 / 2, p.1 - p.2 / 2)
  map_add' p q := by
    ext <;> dsimp <;> ring
  map_smul' c p := by
    ext <;> dsimp <;> ring
  left_inv p := by
    ext <;> dsimp <;> ring
  right_inv p := by
    ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Evaluation of the mean-difference coordinate equivalence. -/
@[simp]
theorem meanDiffCoordEquiv_apply (p : ℝ × ℝ) :
    meanDiffCoordEquiv p = ((p.1 + p.2) / 2, p.1 - p.2) := rfl

/-- Evaluation of the inverse mean-difference coordinate equivalence. -/
@[simp]
theorem meanDiffCoordEquiv_symm_apply (p : ℝ × ℝ) :
    meanDiffCoordEquiv.symm p = (p.1 + p.2 / 2, p.1 - p.2 / 2) := rfl

/-- A two-phase density factored in mean and difference coordinates:
$R(\psi_1, \psi_2) = Q\bigl(\frac{\psi_1 + \psi_2}{2}\bigr) P(\psi_1 - \psi_2)$. -/
@[expose] noncomputable def factoredTwoPhaseDensity (Q P : ℝ → ℝ) (ψ₁ ψ₂ : ℝ) : ℝ :=
  Q ((ψ₁ + ψ₂) / 2) * P (ψ₁ - ψ₂)

/-- Definitional unfolding of `factoredTwoPhaseDensity`. -/
theorem factoredTwoPhaseDensity_def (Q P : ℝ → ℝ) (ψ₁ ψ₂ : ℝ) :
    factoredTwoPhaseDensity Q P ψ₁ ψ₂ = Q ((ψ₁ + ψ₂) / 2) * P (ψ₁ - ψ₂) := rfl

/-- Evaluating `factoredTwoPhaseDensity` along the inverse mean-difference equivalence recovers
$Q(\psi) P(\delta\phi)$. -/
theorem factoredTwoPhaseDensity_apply_meanDiffCoordEquiv_symm (Q P : ℝ → ℝ) (p : ℝ × ℝ) :
    factoredTwoPhaseDensity Q P (meanDiffCoordEquiv.symm p).1 (meanDiffCoordEquiv.symm p).2 =
      Q p.1 * P p.2 := by
  simp only [factoredTwoPhaseDensity_def, meanDiffCoordEquiv_symm_apply]
  congr 1 <;> congr 1 <;> ring

private theorem hasDerivAt_mean_left (ψ₁ ψ₂ : ℝ) :
    HasDerivAt (fun x ↦ (x + ψ₂) / 2) (1 / 2) ψ₁ := by
  simpa using ((hasDerivAt_id ψ₁).add_const ψ₂).div_const (2 : ℝ)

private theorem hasDerivAt_mean_right (ψ₁ ψ₂ : ℝ) :
    HasDerivAt (fun y ↦ (ψ₁ + y) / 2) (1 / 2) ψ₂ := by
  simpa using ((hasDerivAt_id ψ₂).const_add ψ₁).div_const (2 : ℝ)

private theorem hasDerivAt_diff_left (ψ₁ ψ₂ : ℝ) :
    HasDerivAt (fun x ↦ x - ψ₂) 1 ψ₁ :=
  (hasDerivAt_id ψ₁).sub_const ψ₂

private theorem hasDerivAt_diff_right (ψ₁ ψ₂ : ℝ) :
    HasDerivAt (fun y ↦ ψ₁ - y) (-1) ψ₂ :=
  (hasDerivAt_id ψ₂).const_sub ψ₁

/-- First partial derivative with respect to $\psi_1$ of a factored two-phase density
$R(\psi_1, \psi_2) = Q\bigl(\frac{\psi_1 + \psi_2}{2}\bigr) P(\psi_1 - \psi_2)$. -/
theorem hasDerivAt_factoredTwoPhaseDensity_left {Q P : ℝ → ℝ} {ψ₁ ψ₂ Q' P' : ℝ}
    (hQ : HasDerivAt Q Q' ((ψ₁ + ψ₂) / 2)) (hP : HasDerivAt P P' (ψ₁ - ψ₂)) :
    HasDerivAt (fun x ↦ factoredTwoPhaseDensity Q P x ψ₂)
      ((1 / 2) * Q' * P (ψ₁ - ψ₂) + Q ((ψ₁ + ψ₂) / 2) * P') ψ₁ := by
  have h1 : HasDerivAt (fun x ↦ Q ((x + ψ₂) / 2)) (Q' * (1 / 2)) ψ₁ :=
    hQ.comp ψ₁ (hasDerivAt_mean_left ψ₁ ψ₂)
  have h2 : HasDerivAt (fun x ↦ P (x - ψ₂)) (P' * 1) ψ₁ :=
    hP.comp ψ₁ (hasDerivAt_diff_left ψ₁ ψ₂)
  change HasDerivAt (fun x ↦ Q ((x + ψ₂) / 2) * P (x - ψ₂)) _ ψ₁
  convert h1.mul h2 using 1
  ring

/-- First partial derivative with respect to $\psi_2$ of a factored two-phase density
$R(\psi_1, \psi_2) = Q\bigl(\frac{\psi_1 + \psi_2}{2}\bigr) P(\psi_1 - \psi_2)$. -/
theorem hasDerivAt_factoredTwoPhaseDensity_right {Q P : ℝ → ℝ} {ψ₁ ψ₂ Q' P' : ℝ}
    (hQ : HasDerivAt Q Q' ((ψ₁ + ψ₂) / 2)) (hP : HasDerivAt P P' (ψ₁ - ψ₂)) :
    HasDerivAt (fun y ↦ factoredTwoPhaseDensity Q P ψ₁ y)
      ((1 / 2) * Q' * P (ψ₁ - ψ₂) - Q ((ψ₁ + ψ₂) / 2) * P') ψ₂ := by
  have h1 : HasDerivAt (fun y ↦ Q ((ψ₁ + y) / 2)) (Q' * (1 / 2)) ψ₂ :=
    hQ.comp ψ₂ (hasDerivAt_mean_right ψ₁ ψ₂)
  have h2 : HasDerivAt (fun y ↦ P (ψ₁ - y)) (P' * (-1)) ψ₂ :=
    hP.comp ψ₂ (hasDerivAt_diff_right ψ₁ ψ₂)
  change HasDerivAt (fun y ↦ Q ((ψ₁ + y) / 2) * P (ψ₁ - y)) _ ψ₂
  convert h1.mul h2 using 1
  ring

private theorem hasDerivAt_factoredPartial_combo
    {Q Q' P P' m d : ℝ → ℝ} {t dm dd Q'' P'' s : ℝ}
    (hm : HasDerivAt m dm t) (hd : HasDerivAt d dd t)
    (hQ : HasDerivAt Q (Q' (m t)) (m t)) (hQ' : HasDerivAt Q' Q'' (m t))
    (hP : HasDerivAt P (P' (d t)) (d t)) (hP' : HasDerivAt P' P'' (d t)) :
    HasDerivAt (fun x ↦ (1 / 2) * Q' (m x) * P (d x) + s * (Q (m x) * P' (d x)))
      ((1 / 2) * (Q'' * dm) * P (d t) + (1 / 2) * Q' (m t) * (P' (d t) * dd) +
        s * ((Q' (m t) * dm) * P' (d t) + Q (m t) * (P'' * dd))) t := by
  have hA : HasDerivAt (fun x ↦ (1 / 2) * Q' (m x)) ((1 / 2) * (Q'' * dm)) t :=
    (hQ'.comp t hm).const_mul (1 / 2)
  have hB : HasDerivAt (fun x ↦ P (d x)) (P' (d t) * dd) t := hP.comp t hd
  have hC : HasDerivAt (fun x ↦ Q (m x)) (Q' (m t) * dm) t := hQ.comp t hm
  have hD : HasDerivAt (fun x ↦ P' (d x)) (P'' * dd) t := hP'.comp t hd
  exact (hA.mul hB).add ((hC.mul hD).const_mul s)

/-- Second partial derivative $\partial_{\psi_1}^2$ of a factored two-phase density. -/
theorem hasDerivAt_second_factoredTwoPhaseDensity_left
    {Q Q' P P' : ℝ → ℝ} {ψ₁ ψ₂ Q'' P'' : ℝ}
    (hQ : ∀ x, HasDerivAt Q (Q' x) x) (hQ' : HasDerivAt Q' Q'' ((ψ₁ + ψ₂) / 2))
    (hP : ∀ x, HasDerivAt P (P' x) x) (hP' : HasDerivAt P' P'' (ψ₁ - ψ₂)) :
    HasDerivAt (fun x ↦ deriv (fun u ↦ factoredTwoPhaseDensity Q P u ψ₂) x)
      ((1 / 4) * Q'' * P (ψ₁ - ψ₂) +
        Q' ((ψ₁ + ψ₂) / 2) * P' (ψ₁ - ψ₂) + Q ((ψ₁ + ψ₂) / 2) * P'') ψ₁ := by
  have hderiv :
      (fun x ↦ deriv (fun u ↦ factoredTwoPhaseDensity Q P u ψ₂) x) =
        fun x ↦
          (1 / 2) * Q' ((x + ψ₂) / 2) * P (x - ψ₂) +
            1 * (Q ((x + ψ₂) / 2) * P' (x - ψ₂)) := by
    funext x
    rw [one_mul]
    exact (hasDerivAt_factoredTwoPhaseDensity_left (hQ ((x + ψ₂) / 2)) (hP (x - ψ₂))).deriv
  rw [hderiv]
  convert hasDerivAt_factoredPartial_combo (s := 1) (hasDerivAt_mean_left ψ₁ ψ₂)
    (hasDerivAt_diff_left ψ₁ ψ₂) (hQ ((ψ₁ + ψ₂) / 2)) hQ' (hP (ψ₁ - ψ₂)) hP' using 1
  ring

/-- Second partial derivative $\partial_{\psi_2}^2$ of a factored two-phase density. -/
theorem hasDerivAt_second_factoredTwoPhaseDensity_right
    {Q Q' P P' : ℝ → ℝ} {ψ₁ ψ₂ Q'' P'' : ℝ}
    (hQ : ∀ x, HasDerivAt Q (Q' x) x) (hQ' : HasDerivAt Q' Q'' ((ψ₁ + ψ₂) / 2))
    (hP : ∀ x, HasDerivAt P (P' x) x) (hP' : HasDerivAt P' P'' (ψ₁ - ψ₂)) :
    HasDerivAt (fun y ↦ deriv (fun v ↦ factoredTwoPhaseDensity Q P ψ₁ v) y)
      ((1 / 4) * Q'' * P (ψ₁ - ψ₂) -
        Q' ((ψ₁ + ψ₂) / 2) * P' (ψ₁ - ψ₂) + Q ((ψ₁ + ψ₂) / 2) * P'') ψ₂ := by
  have hderiv :
      (fun y ↦ deriv (fun v ↦ factoredTwoPhaseDensity Q P ψ₁ v) y) =
        fun y ↦
          (1 / 2) * Q' ((ψ₁ + y) / 2) * P (ψ₁ - y) +
            (-1) * (Q ((ψ₁ + y) / 2) * P' (ψ₁ - y)) := by
    funext y
    rw [neg_one_mul, ← sub_eq_add_neg]
    exact (hasDerivAt_factoredTwoPhaseDensity_right (hQ ((ψ₁ + y) / 2)) (hP (ψ₁ - y))).deriv
  rw [hderiv]
  convert hasDerivAt_factoredPartial_combo (s := -1) (hasDerivAt_mean_right ψ₁ ψ₂)
    (hasDerivAt_diff_right ψ₁ ψ₂) (hQ ((ψ₁ + ψ₂) / 2)) hQ' (hP (ψ₁ - ψ₂)) hP' using 1
  ring

/-- Mixed partial derivative $\partial_{\psi_1} \partial_{\psi_2}$ of a factored two-phase density:
the cross term $Q' P'$ cancels identically, leaving
$\frac{1}{4} Q''(\psi) P(\delta\phi) - Q(\psi) P''(\delta\phi)$. -/
theorem hasDerivAt_mixed_factoredTwoPhaseDensity
    {Q Q' P P' : ℝ → ℝ} {ψ₁ ψ₂ Q'' P'' : ℝ}
    (hQ : ∀ x, HasDerivAt Q (Q' x) x) (hQ' : HasDerivAt Q' Q'' ((ψ₁ + ψ₂) / 2))
    (hP : ∀ x, HasDerivAt P (P' x) x) (hP' : HasDerivAt P' P'' (ψ₁ - ψ₂)) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ factoredTwoPhaseDensity Q P x y) ψ₂)
      ((1 / 4) * Q'' * P (ψ₁ - ψ₂) - Q ((ψ₁ + ψ₂) / 2) * P'') ψ₁ := by
  have hderiv :
      (fun x ↦ deriv (fun y ↦ factoredTwoPhaseDensity Q P x y) ψ₂) =
        fun x ↦
          (1 / 2) * Q' ((x + ψ₂) / 2) * P (x - ψ₂) +
            (-1) * (Q ((x + ψ₂) / 2) * P' (x - ψ₂)) := by
    funext x
    rw [neg_one_mul, ← sub_eq_add_neg]
    exact (hasDerivAt_factoredTwoPhaseDensity_right (hQ ((x + ψ₂) / 2)) (hP (x - ψ₂))).deriv
  rw [hderiv]
  convert hasDerivAt_factoredPartial_combo (s := -1) (hasDerivAt_mean_left ψ₁ ψ₂)
    (hasDerivAt_diff_left ψ₁ ψ₂) (hQ ((ψ₁ + ψ₂) / 2)) hQ' (hP (ψ₁ - ψ₂)) hP' using 1
  ring

/-- Mixed partial derivative
$\partial_{\psi_1} \partial_{\psi_2} \bigl(\gamma_1(\psi_1 - \psi_2) R(\psi_1, \psi_2)\bigr)$
for a factored two-phase density $R(\psi_1, \psi_2) = Q(\psi) P(\delta\phi)$. -/
theorem hasDerivAt_mixed_mul_factoredTwoPhaseDensity
    {Q Q' P P' γ₁ γ₁' : ℝ → ℝ} {ψ₁ ψ₂ Q'' P'' γ₁'' : ℝ}
    (hQ : ∀ x, HasDerivAt Q (Q' x) x) (hQ' : HasDerivAt Q' Q'' ((ψ₁ + ψ₂) / 2))
    (hP : ∀ x, HasDerivAt P (P' x) x) (hP' : HasDerivAt P' P'' (ψ₁ - ψ₂))
    (hγ₁ : ∀ x, HasDerivAt γ₁ (γ₁' x) x) (hγ₁' : HasDerivAt γ₁' γ₁'' (ψ₁ - ψ₂)) :
    HasDerivAt
      (fun x ↦ deriv (fun y ↦ γ₁ (x - y) * factoredTwoPhaseDensity Q P x y) ψ₂)
      ((1 / 4) * Q'' * (γ₁ (ψ₁ - ψ₂) * P (ψ₁ - ψ₂)) -
        Q ((ψ₁ + ψ₂) / 2) *
          (γ₁'' * P (ψ₁ - ψ₂) + 2 * γ₁' (ψ₁ - ψ₂) * P' (ψ₁ - ψ₂) +
            γ₁ (ψ₁ - ψ₂) * P'')) ψ₁ := by
  have hfun :
      (fun x ↦ deriv (fun y ↦ γ₁ (x - y) * factoredTwoPhaseDensity Q P x y) ψ₂) =
        fun x ↦ deriv (fun y ↦ factoredTwoPhaseDensity Q (fun u ↦ γ₁ u * P u) x y) ψ₂ := by
    funext x
    congr 1
    funext y
    simp only [factoredTwoPhaseDensity_def]
    ring
  rw [hfun]
  have hF : ∀ u, HasDerivAt (fun v ↦ γ₁ v * P v) (γ₁' u * P u + γ₁ u * P' u) u :=
    fun u ↦ (hγ₁ u).mul (hP u)
  have hF' :
      HasDerivAt (fun u ↦ γ₁' u * P u + γ₁ u * P' u)
        (γ₁'' * P (ψ₁ - ψ₂) + 2 * γ₁' (ψ₁ - ψ₂) * P' (ψ₁ - ψ₂) + γ₁ (ψ₁ - ψ₂) * P'')
        (ψ₁ - ψ₂) := by
    convert (hγ₁'.mul (hP (ψ₁ - ψ₂))).add ((hγ₁ (ψ₁ - ψ₂)).mul hP') using 1
    ring
  exact hasDerivAt_mixed_factoredTwoPhaseDensity hQ hQ' hF hF'

/-- Exact second-order two-body Fokker–Planck decoupling identity in mean and difference
coordinates $\psi = (\psi_1 + \psi_2)/2$, $\delta\phi = \psi_1 - \psi_2$ for a factored density
$R(\psi_1, \psi_2) = Q(\psi) P(\delta\phi)$. -/
theorem twoBodyFokkerPlanck_factoredTwoPhaseDensity_decoupling
    {Q Q' P P' γ₁ γ₁' : ℝ → ℝ} (γ₂ : ℝ → ℝ) {ψ₁ ψ₂ Q'' P'' γ₁'' : ℝ}
    (hQ : ∀ x, HasDerivAt Q (Q' x) x) (hQ' : HasDerivAt Q' Q'' ((ψ₁ + ψ₂) / 2))
    (hP : ∀ x, HasDerivAt P (P' x) x) (hP' : HasDerivAt P' P'' (ψ₁ - ψ₂))
    (hγ₁ : ∀ x, HasDerivAt γ₁ (γ₁' x) x) (hγ₁' : HasDerivAt γ₁' γ₁'' (ψ₁ - ψ₂)) :
    ((γ₁ 0 + γ₂ 0) / 2) *
        deriv (fun x ↦ deriv (fun u ↦ factoredTwoPhaseDensity Q P u ψ₂) x) ψ₁ +
      ((γ₁ 0 + γ₂ 0) / 2) *
        deriv (fun y ↦ deriv (fun v ↦ factoredTwoPhaseDensity Q P ψ₁ v) y) ψ₂ +
      deriv (fun x ↦ deriv (fun y ↦ γ₁ (x - y) * factoredTwoPhaseDensity Q P x y) ψ₂) ψ₁ =
    (1 / 4) * (γ₁ 0 + γ₁ (ψ₁ - ψ₂) + γ₂ 0) * P (ψ₁ - ψ₂) * Q'' +
      Q ((ψ₁ + ψ₂) / 2) *
        deriv (fun u ↦ deriv (fun v ↦ (γ₁ 0 - γ₁ v + γ₂ 0) * P v) u) (ψ₁ - ψ₂) := by
  have h11 := (hasDerivAt_second_factoredTwoPhaseDensity_left hQ hQ' hP hP').deriv
  have h22 := (hasDerivAt_second_factoredTwoPhaseDensity_right hQ hQ' hP hP').deriv
  have h12 := (hasDerivAt_mixed_mul_factoredTwoPhaseDensity hQ hQ' hP hP' hγ₁ hγ₁').deriv
  have hD1 :
      ∀ u, HasDerivAt (fun v ↦ (γ₁ 0 - γ₁ v + γ₂ 0) * P v)
        ((-γ₁' u) * P u + (γ₁ 0 - γ₁ u + γ₂ 0) * P' u) u := fun u ↦ by
    have hcoeff : HasDerivAt (fun v ↦ γ₁ 0 - γ₁ v + γ₂ 0) (-γ₁' u) u := by
      simpa using ((hγ₁ u).const_sub (γ₁ 0)).add_const (γ₂ 0)
    exact hcoeff.mul (hP u)
  have hD2 :
      HasDerivAt (fun u ↦ deriv (fun v ↦ (γ₁ 0 - γ₁ v + γ₂ 0) * P v) u)
        ((-γ₁'') * P (ψ₁ - ψ₂) - 2 * γ₁' (ψ₁ - ψ₂) * P' (ψ₁ - ψ₂) +
          (γ₁ 0 - γ₁ (ψ₁ - ψ₂) + γ₂ 0) * P'') (ψ₁ - ψ₂) := by
    have hderiv_eq :
        (fun u ↦ deriv (fun v ↦ (γ₁ 0 - γ₁ v + γ₂ 0) * P v) u) =
          fun u ↦ (-γ₁' u) * P u + (γ₁ 0 - γ₁ u + γ₂ 0) * P' u := by
      funext u
      exact (hD1 u).deriv
    rw [hderiv_eq]
    have hneg : HasDerivAt (fun u ↦ -γ₁' u) (-γ₁'') (ψ₁ - ψ₂) := hγ₁'.neg
    have hcoeff :
        HasDerivAt (fun u ↦ γ₁ 0 - γ₁ u + γ₂ 0) (-γ₁' (ψ₁ - ψ₂)) (ψ₁ - ψ₂) := by
      simpa using ((hγ₁ (ψ₁ - ψ₂)).const_sub (γ₁ 0)).add_const (γ₂ 0)
    convert (hneg.mul (hP (ψ₁ - ψ₂))).add (hcoeff.mul hP') using 1
    ring
  rw [h11, h22, h12, hD2.deriv]
  ring

/-! ### Nakao–Arai–Kawamura stationary phase-difference distribution -/

/-- The effective diffusion coefficient
$D(\delta\phi) = \gamma_1(0) - \gamma_1(\delta\phi) + \gamma_2(0)$ governing the phase-difference
Fokker–Planck equation. -/
@[expose] noncomputable def phaseDiffDiffusionCoeff (γ₁ γ₂ : ℝ → ℝ) (δϕ : ℝ) : ℝ :=
  γ₁ 0 - γ₁ δϕ + γ₂ 0

/-- The Nakao–Arai–Kawamura stationary phase-difference distribution
$P^*(\delta\phi) = p_0 / D(\delta\phi) = p_0 / (\gamma_1(0) - \gamma_1(\delta\phi) + \gamma_2(0))$
with normalization constant $p_0$. -/
@[expose] noncomputable def stationaryPhaseDiffDist (γ₁ γ₂ : ℝ → ℝ) (p₀ δϕ : ℝ) : ℝ :=
  p₀ / phaseDiffDiffusionCoeff γ₁ γ₂ δϕ

/-- Definitional unfolding of `phaseDiffDiffusionCoeff`. -/
theorem phaseDiffDiffusionCoeff_def (γ₁ γ₂ : ℝ → ℝ) (δϕ : ℝ) :
    phaseDiffDiffusionCoeff γ₁ γ₂ δϕ = γ₁ 0 - γ₁ δϕ + γ₂ 0 := rfl

/-- Definitional unfolding of `stationaryPhaseDiffDist`. -/
theorem stationaryPhaseDiffDist_def (γ₁ γ₂ : ℝ → ℝ) (p₀ δϕ : ℝ) :
    stationaryPhaseDiffDist γ₁ γ₂ p₀ δϕ = p₀ / phaseDiffDiffusionCoeff γ₁ γ₂ δϕ := rfl

/-- At zero phase difference $\delta\phi = 0$, the effective diffusion coefficient reduces to the
independent-noise intensity $\gamma_2(0)$. -/
@[simp]
theorem phaseDiffDiffusionCoeff_zero (γ₁ γ₂ : ℝ → ℝ) :
    phaseDiffDiffusionCoeff γ₁ γ₂ 0 = γ₂ 0 := by
  simp [phaseDiffDiffusionCoeff]

/-- The effective phase-difference diffusion coefficient is strictly positive whenever
$\gamma_1(\delta\phi) \le \gamma_1(0)$ and $\gamma_2(0) > 0$. -/
theorem phaseDiffDiffusionCoeff_pos {γ₁ γ₂ : ℝ → ℝ} {δϕ : ℝ}
    (hγ₁ : γ₁ δϕ ≤ γ₁ 0) (hγ₂ : 0 < γ₂ 0) :
    0 < phaseDiffDiffusionCoeff γ₁ γ₂ δϕ := by
  rw [phaseDiffDiffusionCoeff_def]
  linarith

/-- Periodicity of $\gamma_1$ transfers directly to the phase-difference diffusion coefficient. -/
theorem phaseDiffDiffusionCoeff_periodic {γ₁ γ₂ : ℝ → ℝ} {T : ℝ}
    (hγ₁ : Function.Periodic γ₁ T) :
    Function.Periodic (phaseDiffDiffusionCoeff γ₁ γ₂) T := by
  intro δϕ
  rw [phaseDiffDiffusionCoeff_def, phaseDiffDiffusionCoeff_def, hγ₁ δϕ]

/-- Evenness of $\gamma_1$ at $\delta\phi$ transfers directly to the phase-difference diffusion
coefficient. -/
theorem phaseDiffDiffusionCoeff_neg {γ₁ γ₂ : ℝ → ℝ} {δϕ : ℝ} (hγ₁ : γ₁ (-δϕ) = γ₁ δϕ) :
    phaseDiffDiffusionCoeff γ₁ γ₂ (-δϕ) = phaseDiffDiffusionCoeff γ₁ γ₂ δϕ := by
  rw [phaseDiffDiffusionCoeff_def, phaseDiffDiffusionCoeff_def, hγ₁]

/-- The stationary phase-difference density is strictly positive whenever $p_0 > 0$,
$\gamma_1(\delta\phi) \le \gamma_1(0)$, and $\gamma_2(0) > 0$. -/
theorem stationaryPhaseDiffDist_pos {γ₁ γ₂ : ℝ → ℝ} {p₀ δϕ : ℝ}
    (hp₀ : 0 < p₀) (hγ₁ : γ₁ δϕ ≤ γ₁ 0) (hγ₂ : 0 < γ₂ 0) :
    0 < stationaryPhaseDiffDist γ₁ γ₂ p₀ δϕ :=
  div_pos hp₀ (phaseDiffDiffusionCoeff_pos hγ₁ hγ₂)

/-- Fundamental algebraic cancellation $D(\delta\phi) P^*(\delta\phi) = p_0$ whenever
$D(\delta\phi) \ne 0$. -/
theorem phaseDiffDiffusionCoeff_mul_stationaryPhaseDiffDist {γ₁ γ₂ : ℝ → ℝ} {p₀ δϕ : ℝ}
    (hD : phaseDiffDiffusionCoeff γ₁ γ₂ δϕ ≠ 0) :
    phaseDiffDiffusionCoeff γ₁ γ₂ δϕ * stationaryPhaseDiffDist γ₁ γ₂ p₀ δϕ = p₀ := by
  rw [stationaryPhaseDiffDist_def, mul_div_cancel₀ _ hD]

/-- Zero-flux identity: whenever $D(u) \ne 0$ on a neighborhood of $\delta\phi$, the product
$u \mapsto D(u) P^*(u)$ has derivative $0$ at $\delta\phi$. -/
theorem hasDerivAt_phaseDiffDiffusionCoeff_mul_stationaryPhaseDiffDist
    {γ₁ γ₂ : ℝ → ℝ} {p₀ δϕ : ℝ}
    (hD : ∀ᶠ u in 𝓝 δϕ, phaseDiffDiffusionCoeff γ₁ γ₂ u ≠ 0) :
    HasDerivAt (fun u ↦ phaseDiffDiffusionCoeff γ₁ γ₂ u * stationaryPhaseDiffDist γ₁ γ₂ p₀ u)
      0 δϕ := by
  refine (hasDerivAt_const δϕ p₀).congr_of_eventuallyEq ?_
  filter_upwards [hD] with u hu
  exact phaseDiffDiffusionCoeff_mul_stationaryPhaseDiffDist hu

/-- Exact Fokker–Planck stationarity
$\partial_{\delta\phi}^2 \bigl(D(\delta\phi) P^*(\delta\phi)\bigr) = 0$ whenever $D(u) \ne 0$ on
a neighborhood of $\delta\phi$. -/
theorem hasDerivAt_second_phaseDiffDiffusionCoeff_mul_stationaryPhaseDiffDist
    {γ₁ γ₂ : ℝ → ℝ} {p₀ δϕ : ℝ}
    (hD : ∀ᶠ u in 𝓝 δϕ, phaseDiffDiffusionCoeff γ₁ γ₂ u ≠ 0) :
    HasDerivAt
      (fun u ↦
        deriv (fun v ↦ phaseDiffDiffusionCoeff γ₁ γ₂ v * stationaryPhaseDiffDist γ₁ γ₂ p₀ v) u)
      0 δϕ := by
  refine (hasDerivAt_const δϕ (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hD.eventually_nhds] with u hu
  exact (hasDerivAt_phaseDiffDiffusionCoeff_mul_stationaryPhaseDiffDist hu).deriv

/-- If $\gamma_1$ is $T$-periodic, then the stationary phase-difference distribution is
$T$-periodic. -/
theorem periodic_stationaryPhaseDiffDist {γ₁ γ₂ : ℝ → ℝ} {T : ℝ}
    (hγ₁ : Function.Periodic γ₁ T) (p₀ : ℝ) :
    Function.Periodic (stationaryPhaseDiffDist γ₁ γ₂ p₀) T := by
  intro δϕ
  rw [stationaryPhaseDiffDist_def, stationaryPhaseDiffDist_def,
    phaseDiffDiffusionCoeff_periodic hγ₁ δϕ]

/-- If $\gamma_1(-\delta\phi) = \gamma_1(\delta\phi)$, then the stationary phase-difference
distribution is even at $\delta\phi$. -/
theorem stationaryPhaseDiffDist_neg {γ₁ γ₂ : ℝ → ℝ} {p₀ δϕ : ℝ} (hγ₁ : γ₁ (-δϕ) = γ₁ δϕ) :
    stationaryPhaseDiffDist γ₁ γ₂ p₀ (-δϕ) = stationaryPhaseDiffDist γ₁ γ₂ p₀ δϕ := by
  rw [stationaryPhaseDiffDist_def, stationaryPhaseDiffDist_def, phaseDiffDiffusionCoeff_neg hγ₁]

/-- At zero phase difference $\delta\phi = 0$, the stationary distribution evaluates to
$p_0 / \gamma_2(0)$. -/
@[simp]
theorem stationaryPhaseDiffDist_zero (γ₁ γ₂ : ℝ → ℝ) (p₀ : ℝ) :
    stationaryPhaseDiffDist γ₁ γ₂ p₀ 0 = p₀ / γ₂ 0 := by
  simp [stationaryPhaseDiffDist]

/-- Global maximum at in-phase synchronization $\delta\phi = 0$: whenever $p_0 \ge 0$,
$\gamma_1(\delta\phi) \le \gamma_1(0)$, and $\gamma_2(0) > 0$, one has
$P^*(\delta\phi) \le P^*(0)$. -/
theorem stationaryPhaseDiffDist_le_zero {γ₁ γ₂ : ℝ → ℝ} {p₀ δϕ : ℝ}
    (hp₀ : 0 ≤ p₀) (hγ₁ : γ₁ δϕ ≤ γ₁ 0) (hγ₂ : 0 < γ₂ 0) :
    stationaryPhaseDiffDist γ₁ γ₂ p₀ δϕ ≤ stationaryPhaseDiffDist γ₁ γ₂ p₀ 0 := by
  rw [stationaryPhaseDiffDist_def, stationaryPhaseDiffDist_zero]
  exact div_le_div_of_nonneg_left hp₀ hγ₂ (by rw [phaseDiffDiffusionCoeff_def]; linarith)

/-- Strict maximum at $\delta\phi = 0$ whenever $p_0 > 0$, $\gamma_1(\delta\phi) < \gamma_1(0)$,
and $\gamma_2(0) > 0$. -/
theorem stationaryPhaseDiffDist_lt_zero {γ₁ γ₂ : ℝ → ℝ} {p₀ δϕ : ℝ}
    (hp₀ : 0 < p₀) (hγ₁ : γ₁ δϕ < γ₁ 0) (hγ₂ : 0 < γ₂ 0) :
    stationaryPhaseDiffDist γ₁ γ₂ p₀ δϕ < stationaryPhaseDiffDist γ₁ γ₂ p₀ 0 := by
  rw [stationaryPhaseDiffDist_def, stationaryPhaseDiffDist_zero]
  exact div_lt_div_of_pos_left hp₀ hγ₂ (by rw [phaseDiffDiffusionCoeff_def]; linarith)

/-- Pure common-noise synchronization divergence: for any $p_0 > 0$, as the independent-noise
intensity $\gamma_2(0) \to 0^+$, the peak density $P^*(0) = p_0 / \gamma_2(0)$ diverges to
$+\infty$. -/
theorem tendsto_stationaryPhaseDiffDist_zero_atTop {ι : Type*} {l : Filter ι}
    (γ₁ : ℝ → ℝ) (γ₂ : ι → ℝ → ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hγ₂ : Tendsto (fun a ↦ γ₂ a 0) l (𝓝[>] (0 : ℝ))) :
    Tendsto (fun a ↦ stationaryPhaseDiffDist γ₁ (γ₂ a) p₀ 0) l atTop := by
  simp only [stationaryPhaseDiffDist_zero, div_eq_mul_inv]
  exact Tendsto.const_mul_atTop hp₀ (tendsto_inv_nhdsGT_zero.comp hγ₂)

/-- Substituting the Nakao–Arai–Kawamura stationary phase-difference density $P^*$ into the
two-body Fokker–Planck operator annihilates the phase-difference diffusion term, leaving only the
mean-phase diffusion term. -/
theorem twoBodyFokkerPlanck_factoredTwoPhaseDensity_stationary
    {Q Q' γ₁ γ₁' : ℝ → ℝ} (γ₂ : ℝ → ℝ) {p₀ ψ₁ ψ₂ Q'' γ₁'' : ℝ}
    (hQ : ∀ x, HasDerivAt Q (Q' x) x) (hQ' : HasDerivAt Q' Q'' ((ψ₁ + ψ₂) / 2))
    (hγ₁ : ∀ x, HasDerivAt γ₁ (γ₁' x) x) (hγ₁' : HasDerivAt γ₁' γ₁'' (ψ₁ - ψ₂))
    (hD : ∀ u, phaseDiffDiffusionCoeff γ₁ γ₂ u ≠ 0) :
    ((γ₁ 0 + γ₂ 0) / 2) *
        deriv (fun x ↦
          deriv (fun u ↦ factoredTwoPhaseDensity Q (stationaryPhaseDiffDist γ₁ γ₂ p₀) u ψ₂) x)
          ψ₁ +
      ((γ₁ 0 + γ₂ 0) / 2) *
        deriv (fun y ↦
          deriv (fun v ↦ factoredTwoPhaseDensity Q (stationaryPhaseDiffDist γ₁ γ₂ p₀) ψ₁ v) y)
          ψ₂ +
      deriv (fun x ↦
        deriv (fun y ↦
          γ₁ (x - y) * factoredTwoPhaseDensity Q (stationaryPhaseDiffDist γ₁ γ₂ p₀) x y) ψ₂)
        ψ₁ =
    (1 / 4) * (γ₁ 0 + γ₁ (ψ₁ - ψ₂) + γ₂ 0) *
      stationaryPhaseDiffDist γ₁ γ₂ p₀ (ψ₁ - ψ₂) * Q'' := by
  let D := phaseDiffDiffusionCoeff γ₁ γ₂
  let P := stationaryPhaseDiffDist γ₁ γ₂ p₀
  let P' : ℝ → ℝ := fun u ↦ p₀ * γ₁' u / D u ^ 2
  have hD_deriv : ∀ u, HasDerivAt D (-γ₁' u) u := fun u ↦ by
    change HasDerivAt (fun x ↦ γ₁ 0 - γ₁ x + γ₂ 0) (-γ₁' u) u
    simpa using ((hγ₁ u).const_sub (γ₁ 0)).add_const (γ₂ 0)
  have hP : ∀ u, HasDerivAt P (P' u) u := fun u ↦ by
    have hdiv : HasDerivAt (fun x ↦ p₀ / D x)
        ((0 * D u - p₀ * (-γ₁' u)) / D u ^ 2) u :=
      (hasDerivAt_const u p₀).div (hD_deriv u) (hD u)
    change HasDerivAt (fun x ↦ p₀ / D x) (p₀ * γ₁' u / D u ^ 2) u
    convert hdiv using 1
    ring
  have hP'_deriv :
      HasDerivAt P'
        ((p₀ * γ₁'' * D (ψ₁ - ψ₂) ^ 2 -
            p₀ * γ₁' (ψ₁ - ψ₂) * (2 * D (ψ₁ - ψ₂) * (-γ₁' (ψ₁ - ψ₂)))) /
          (D (ψ₁ - ψ₂) ^ 2) ^ 2)
        (ψ₁ - ψ₂) := by
    have hnum : HasDerivAt (fun u ↦ p₀ * γ₁' u) (p₀ * γ₁'') (ψ₁ - ψ₂) :=
      hγ₁'.const_mul p₀
    have hden : HasDerivAt (fun u ↦ D u ^ 2) (2 * D (ψ₁ - ψ₂) * (-γ₁' (ψ₁ - ψ₂))) (ψ₁ - ψ₂) := by
      convert (hD_deriv (ψ₁ - ψ₂)).pow 2 using 1
      ring
    exact hnum.div hden (pow_ne_zero 2 (hD (ψ₁ - ψ₂)))
  have hdec :=
    twoBodyFokkerPlanck_factoredTwoPhaseDensity_decoupling γ₂ hQ hQ' hP hP'_deriv hγ₁ hγ₁'
  have hzero :
      deriv (fun u ↦ deriv (fun v ↦ (γ₁ 0 - γ₁ v + γ₂ 0) * P v) u) (ψ₁ - ψ₂) = 0 := by
    simpa only [phaseDiffDiffusionCoeff_def] using
      (hasDerivAt_second_phaseDiffDiffusionCoeff_mul_stationaryPhaseDiffDist
        (γ₁ := γ₁) (γ₂ := γ₂) (p₀ := p₀) (Eventually.of_forall hD)).deriv
  rw [hdec, hzero, mul_zero, add_zero]

/-! ### Concrete sinusoidal example -/

private theorem phaseAverage_sin_mul_cos :
    Dynamics.phaseAverage (fun θ ↦ Real.sin θ * Real.cos θ) = 0 := by
  rw [Dynamics.phaseAverage_def]
  have hderiv :
      ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x ↦ (1 / 2) * Real.sin x ^ 2) (Real.sin θ * Real.cos θ) θ := by
    intro θ _
    have hsq : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin θ ^ (2 - 1) * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).pow 2
    convert hsq.const_mul (1 / 2) using 1
    ring
  have hint : IntervalIntegrable (fun θ ↦ Real.sin θ * Real.cos θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Explicit sinusoidal periodic autocorrelation:
$\gamma_{\sin}(\psi) = (2\pi)^{-1}\int_0^{2\pi} \sin\theta \sin(\psi + \theta)\,\mathrm{d}\theta
= \frac{1}{2}\cos\psi$. -/
theorem periodicAutocorrelation_sin (ψ : ℝ) :
    periodicAutocorrelation Real.sin ψ = (1 / 2) * Real.cos ψ := by
  rw [periodicAutocorrelation_def]
  have hexpand :
      (fun θ ↦ Real.sin θ * Real.sin (ψ + θ)) =
        fun θ ↦ Real.sin ψ * (Real.sin θ * Real.cos θ) + Real.cos ψ * Real.sin θ ^ 2 := by
    funext θ
    rw [Real.sin_add]
    ring
  have h1 :
      IntervalIntegrable (fun θ ↦ Real.sin ψ * (Real.sin θ * Real.cos θ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable
      0 (2 * Real.pi)
  have h2 :
      IntervalIntegrable (fun θ ↦ Real.cos ψ * Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  rw [hexpand, Dynamics.phaseAverage_add h1 h2, Dynamics.phaseAverage_smul,
    Dynamics.phaseAverage_smul, phaseAverage_sin_mul_cos, Dynamics.phaseAverage_sq_sin]
  ring

/-- At lag $\psi = 0$, the sinusoidal periodic autocorrelation equals $1/2$. -/
@[simp]
theorem periodicAutocorrelation_sin_zero :
    periodicAutocorrelation Real.sin 0 = 1 / 2 := by
  simp [periodicAutocorrelation_sin]

/-- Explicit effective phase-difference diffusion coefficient for sinusoidal common noise
$\Gamma_1 = \sin$ and constant independent noise intensity $c$. -/
theorem phaseDiffDiffusionCoeff_sin (c δϕ : ℝ) :
    phaseDiffDiffusionCoeff (periodicAutocorrelation Real.sin) (fun _ ↦ c) δϕ =
      (1 / 2) * (1 - Real.cos δϕ) + c := by
  rw [phaseDiffDiffusionCoeff_def, periodicAutocorrelation_sin_zero, periodicAutocorrelation_sin]
  ring

/-- For sinusoidal common noise $\Gamma_1 = \sin$ and any $c > 0$, the effective diffusion
coefficient is strictly positive everywhere. -/
theorem phaseDiffDiffusionCoeff_sin_pos {c : ℝ} (hc : 0 < c) (δϕ : ℝ) :
    0 < phaseDiffDiffusionCoeff (periodicAutocorrelation Real.sin) (fun _ ↦ c) δϕ := by
  rw [phaseDiffDiffusionCoeff_sin]
  have hcos : Real.cos δϕ ≤ 1 := Real.cos_le_one δϕ
  linarith

/-- Non-constancy on $\mathbb{R}$: for sinusoidal common noise $\Gamma_1 = \sin$, $p_0 > 0$,
and $c > 0$, the Nakao–Arai–Kawamura stationary density is strictly smaller at antiphase
$\delta\phi = \pi$ than at in-phase synchronization $\delta\phi = 0$. -/
theorem stationaryPhaseDiffDist_sin_pi_lt_zero {p₀ c : ℝ} (hp₀ : 0 < p₀) (hc : 0 < c) :
    stationaryPhaseDiffDist (periodicAutocorrelation Real.sin) (fun _ ↦ c) p₀ Real.pi <
      stationaryPhaseDiffDist (periodicAutocorrelation Real.sin) (fun _ ↦ c) p₀ 0 := by
  refine stationaryPhaseDiffDist_lt_zero hp₀ ?_ hc
  rw [periodicAutocorrelation_sin, periodicAutocorrelation_sin_zero, Real.cos_pi]
  norm_num

end ProbabilityTheory
