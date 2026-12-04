/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-!
# Linearized 3D Radial Acoustic Waves, Radiation Fields, and Dispersive Riccati Models

This module develops the closed-form solution theory of the $(1 + 1)$-dimensional flat radial
acoustic characteristic system
\[
  (\partial_t + \partial_r)\phi_+ = \frac{1}{r}(\phi_- - \phi_+),
  \qquad
  (\partial_t - \partial_r)\phi_- = \frac{1}{r}(\phi_- - \phi_+),
\]
on $\mathbb{R} \times (0, \infty)$ for general odd profile seeds $\psi : \mathbb{R} \to
\mathbb{R}$, together with the arctan tail profile and the 1D versus 3D dispersive Riccati
ordinary differential comparison models:

1. **General odd-seed radial acoustic wave**: closed-form D'Alembert radial characteristic fields
   `radialWavePlus` and `radialWaveMinus` associated to $(\psi, \Theta)$ with $\Theta'(z) =
   z\psi'(z)$, time-reflection symmetry $\phi_-(t, r) = \phi_+(-t, r)$, exact satisfaction of the
   radial characteristic transport system for $r \ne 0$, initial data $\phi_\pm(0, r) =
   -\alpha \psi(r) / r$, initial time derivatives $\pm \alpha \partial_r(\psi(r) / r)$, and exact
   outgoing/ingoing radiation-field identities
   $r(\partial_t - \partial_r)\phi_+ - 2\phi_+ = 2\alpha\psi'(t - r)$ and
   $r(\partial_t + \partial_r)\phi_- + 2\phi_- = -2\alpha\psi'(t + r)$.
2. **Arctan asymptotically flat tail profile**: explicit antiderivative
   $\Theta_{\arctan}(z) = \frac{1}{2}\ln(1 + z^2)$, global strict sign of the future and past
   radiation fields $\pm \frac{2\alpha}{1 + (t \mp r)^2}$, and global $3D$ dispersive wave decay
   $|\phi_+(t, r)| + |\phi_-(t, r)| \le \frac{108|\alpha|}{1 + |t| + r}$ for all $t \in \mathbb{R}$
   and $r > 0$.
3. **Standard and 3D dispersive Riccati ODE models**: exact solution of $\dot{y} = y^2$ blowing up
   at $t = 1 / y_0$, and exact solution $y(t) = \frac{y_0}{1 - y_0\ln(1 + t)}$ of
   $\dot{y} = \frac{y^2}{1 + t}$ exhibiting finite-time blowup at $T = \exp(1 / y_0) - 1$ for
   compressive data $y_0 > 0$ versus global existence and logarithmic decay on $[0, \infty)$ for
   rarefactive data $y_0 < 0$.

## Main declarations

* `CompressibleEuler.flatTimeDeriv`, `CompressibleEuler.flatRadDeriv`,
  `CompressibleEuler.flatOutgoingDeriv`, `CompressibleEuler.flatIngoingDeriv`
* `CompressibleEuler.radialWavePlus`, `CompressibleEuler.radialWaveMinus`,
  `CompressibleEuler.radialWaveMinus_eq_radialWavePlus_neg`
* `CompressibleEuler.flatOutgoingDeriv_radialWavePlus`,
  `CompressibleEuler.flatIngoingDeriv_radialWaveMinus`,
  `CompressibleEuler.radiationFieldPlus_radialWavePlus`,
  `CompressibleEuler.radiationFieldMinus_radialWaveMinus`
* `CompressibleEuler.arctanSeedAntideriv`, `CompressibleEuler.arctanWavePlus`,
  `CompressibleEuler.arctanWaveMinus`, `CompressibleEuler.abs_arctanWave_sum_le`
* `CompressibleEuler.riccatiSol`, `CompressibleEuler.dispersiveRiccatiSol`,
  `CompressibleEuler.hasDerivAt_dispersiveRiccatiSol`,
  `CompressibleEuler.tendsto_dispersiveRiccatiSol_blowup`,
  `CompressibleEuler.dispersiveRiccatiSol_global_decay`
-/

public section

noncomputable section

namespace CompressibleEuler

open Filter Set Topology

/-! ### 1. Flat Partial and Null Derivatives on $\mathbb{R} \times \mathbb{R}$ -/

section FlatDerivatives

/-- Partial time derivative $\partial_t f(t, r)$ on $\mathbb{R} \times \mathbb{R}$. -/
def flatTimeDeriv (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ f (t, q.2)) q.1

/-- Unfolding lemma for `CompressibleEuler.flatTimeDeriv`. -/
theorem flatTimeDeriv_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    flatTimeDeriv f q = deriv (fun t ↦ f (t, q.2)) q.1 := by
  rfl

/-- Partial radial derivative $\partial_r f(t, r)$ on $\mathbb{R} \times \mathbb{R}$. -/
def flatRadDeriv (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun r ↦ f (q.1, r)) q.2

/-- Unfolding lemma for `CompressibleEuler.flatRadDeriv`. -/
theorem flatRadDeriv_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    flatRadDeriv f q = deriv (fun r ↦ f (q.1, r)) q.2 := by
  rfl

/-- Flat outgoing null derivative $L_{\mathrm{flat}} f = (\partial_t + \partial_r) f$. -/
def flatOutgoingDeriv (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  flatTimeDeriv f q + flatRadDeriv f q

/-- Unfolding lemma for `CompressibleEuler.flatOutgoingDeriv`. -/
theorem flatOutgoingDeriv_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    flatOutgoingDeriv f q = flatTimeDeriv f q + flatRadDeriv f q := by
  rfl

/-- Flat ingoing null derivative $\underline{L}_{\mathrm{flat}} f = (\partial_t - \partial_r) f$. -/
def flatIngoingDeriv (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  flatTimeDeriv f q - flatRadDeriv f q

/-- Unfolding lemma for `CompressibleEuler.flatIngoingDeriv`. -/
theorem flatIngoingDeriv_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    flatIngoingDeriv f q = flatTimeDeriv f q - flatRadDeriv f q := by
  rfl

/-- Evaluation of `flatOutgoingDeriv` from coordinate `HasDerivAt` witnesses. -/
theorem flatOutgoingDeriv_of_hasDerivAt {f : ℝ × ℝ → ℝ} {t r ft fr : ℝ}
    (ht : HasDerivAt (fun s ↦ f (s, r)) ft t)
    (hr : HasDerivAt (fun s ↦ f (t, s)) fr r) :
    flatOutgoingDeriv f (t, r) = ft + fr := by
  rw [flatOutgoingDeriv_def, flatTimeDeriv_def, flatRadDeriv_def, ht.deriv, hr.deriv]

/-- Evaluation of `flatIngoingDeriv` from coordinate `HasDerivAt` witnesses. -/
theorem flatIngoingDeriv_of_hasDerivAt {f : ℝ × ℝ → ℝ} {t r ft fr : ℝ}
    (ht : HasDerivAt (fun s ↦ f (s, r)) ft t)
    (hr : HasDerivAt (fun s ↦ f (t, s)) fr r) :
    flatIngoingDeriv f (t, r) = ft - fr := by
  rw [flatIngoingDeriv_def, flatTimeDeriv_def, flatRadDeriv_def, ht.deriv, hr.deriv]

end FlatDerivatives

/-! ### 2. General Seed-Profile D'Alembert Radial Acoustic Waves -/

section SeedProfileWave

private lemma hasDerivAt_const_sub_var (t s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ t - x) (-1) s := by
  convert (hasDerivAt_const s t).sub (hasDerivAt_id s) using 1
  · ext x; simp
  · ring

private lemma hasDerivAt_const_add_var (t s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ t + x) 1 s := by
  convert (hasDerivAt_const s t).add (hasDerivAt_id s) using 1
  · ext x; simp
  · ring

private lemma hasDerivAt_const_mul_sq (c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * x ^ 2) (2 * c * s) s :=
  ((hasDerivAt_pow 2 s).const_mul c).congr_deriv (by ring)

/-- Outgoing closed-form radial linear acoustic wave associated to amplitude $\alpha$, profile seed
$\psi$, and modified antiderivative $\Theta$:
\[
  \phi_+(t, r) = \frac{\alpha}{2 r^2}\bigl((t + r)\psi(t - r) - (t + r)\psi(t + r) +
    \Theta(t + r) - \Theta(t - r)\bigr).
\] -/
def radialWavePlus (α : ℝ) (ψ Θ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (α / (2 * q.2 ^ 2)) *
    ((q.1 + q.2) * ψ (q.1 - q.2) - (q.1 + q.2) * ψ (q.1 + q.2) +
      Θ (q.1 + q.2) - Θ (q.1 - q.2))

/-- Unfolding lemma for `CompressibleEuler.radialWavePlus`. -/
theorem radialWavePlus_def (α : ℝ) (ψ Θ : ℝ → ℝ) (q : ℝ × ℝ) :
    radialWavePlus α ψ Θ q =
      (α / (2 * q.2 ^ 2)) *
        ((q.1 + q.2) * ψ (q.1 - q.2) - (q.1 + q.2) * ψ (q.1 + q.2) +
          Θ (q.1 + q.2) - Θ (q.1 - q.2)) := by
  rfl

/-- Ingoing closed-form radial linear acoustic wave associated to amplitude $\alpha$, profile seed
$\psi$, and modified antiderivative $\Theta$:
\[
  \phi_-(t, r) = \frac{\alpha}{2 r^2}\bigl((t - r)\psi(t + r) - (t - r)\psi(t - r) +
    \Theta(t - r) - \Theta(t + r)\bigr).
\] -/
def radialWaveMinus (α : ℝ) (ψ Θ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (α / (2 * q.2 ^ 2)) *
    ((q.1 - q.2) * ψ (q.1 + q.2) - (q.1 - q.2) * ψ (q.1 - q.2) +
      Θ (q.1 - q.2) - Θ (q.1 + q.2))

/-- Unfolding lemma for `CompressibleEuler.radialWaveMinus`. -/
theorem radialWaveMinus_def (α : ℝ) (ψ Θ : ℝ → ℝ) (q : ℝ × ℝ) :
    radialWaveMinus α ψ Θ q =
      (α / (2 * q.2 ^ 2)) *
        ((q.1 - q.2) * ψ (q.1 + q.2) - (q.1 - q.2) * ψ (q.1 - q.2) +
          Θ (q.1 - q.2) - Θ (q.1 + q.2)) := by
  rfl

/-- Exact time-reflection symmetry $\phi_-(t, r) = \phi_+(-t, r)$ when $\psi$ is odd and $\Theta$
is even. -/
theorem radialWaveMinus_eq_radialWavePlus_neg (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, ψ (-z) = -ψ z) (hΘ : ∀ z, Θ (-z) = Θ z) (t r : ℝ) :
    radialWaveMinus α ψ Θ (t, r) = radialWavePlus α ψ Θ (-t, r) := by
  rw [radialWaveMinus_def, radialWavePlus_def]
  have h1 : -t - r = -(t + r) := by ring
  have h2 : -t + r = -(t - r) := by ring
  rw [h1, h2, hψ (t + r), hψ (t - r), hΘ (t + r), hΘ (t - r)]
  ring

/-- Initial data identity $\phi_+(0, r) = -\alpha \psi(r) / r$ for $r \ne 0$ when $\psi$ is odd and
$\Theta$ is even. -/
theorem radialWavePlus_zero_time (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, ψ (-z) = -ψ z) (hΘ : ∀ z, Θ (-z) = Θ z) {r : ℝ} (hr : r ≠ 0) :
    radialWavePlus α ψ Θ (0, r) = -α * ψ r / r := by
  rw [radialWavePlus_def]
  simp only [zero_add, zero_sub, hψ r, hΘ r]
  field_simp [hr]
  ring

/-- Initial data identity $\phi_-(0, r) = -\alpha \psi(r) / r$ for $r \ne 0$ when $\psi$ is odd and
$\Theta$ is even. -/
theorem radialWaveMinus_zero_time (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, ψ (-z) = -ψ z) (hΘ : ∀ z, Θ (-z) = Θ z) {r : ℝ} (hr : r ≠ 0) :
    radialWaveMinus α ψ Θ (0, r) = -α * ψ r / r := by
  rw [radialWaveMinus_eq_radialWavePlus_neg α hψ hΘ, neg_zero]
  exact radialWavePlus_zero_time α hψ hΘ hr

private lemma hasDerivAt_radialWavePlus_time (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hΘ : ∀ z, HasDerivAt Θ (z * deriv ψ z) z) (t r : ℝ) :
    HasDerivAt (fun s ↦ radialWavePlus α ψ Θ (s, r))
      ((α / (2 * r ^ 2)) * (ψ (t - r) - ψ (t + r) + 2 * r * deriv ψ (t - r))) t := by
  have hu : HasDerivAt (fun s ↦ s - r) 1 t := (hasDerivAt_id t).sub_const r
  have hv : HasDerivAt (fun s ↦ s + r) 1 t := (hasDerivAt_id t).add_const r
  have hψu : HasDerivAt (fun s ↦ ψ (s - r)) (deriv ψ (t - r) * 1) t :=
    (hψ (t - r)).hasDerivAt.comp t hu
  have hψv : HasDerivAt (fun s ↦ ψ (s + r)) (deriv ψ (t + r) * 1) t :=
    (hψ (t + r)).hasDerivAt.comp t hv
  have hΘv : HasDerivAt (fun s ↦ Θ (s + r)) (((t + r) * deriv ψ (t + r)) * 1) t :=
    (hΘ (t + r)).comp t hv
  have hΘu : HasDerivAt (fun s ↦ Θ (s - r)) (((t - r) * deriv ψ (t - r)) * 1) t :=
    (hΘ (t - r)).comp t hu
  have hnum := (((hv.mul hψu).sub (hv.mul hψv)).add hΘv).sub hΘu
  have hmul := hnum.const_mul (α / (2 * r ^ 2))
  convert hmul using 1
  · ext s; rfl
  · ring

private lemma hasDerivAt_radialWavePlus_rad (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hΘ : ∀ z, HasDerivAt Θ (z * deriv ψ z) z) (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s ↦ radialWavePlus α ψ Θ (t, s))
      (-(2 / r) * radialWavePlus α ψ Θ (t, r) +
        (α / (2 * r ^ 2)) * (ψ (t - r) - ψ (t + r) - 2 * r * deriv ψ (t - r))) r := by
  have hu := hasDerivAt_const_sub_var t r
  have hv := hasDerivAt_const_add_var t r
  have hψu : HasDerivAt (fun s ↦ ψ (t - s)) (deriv ψ (t - r) * (-1)) r :=
    (hψ (t - r)).hasDerivAt.comp r hu
  have hψv : HasDerivAt (fun s ↦ ψ (t + s)) (deriv ψ (t + r) * 1) r :=
    (hψ (t + r)).hasDerivAt.comp r hv
  have hΘv : HasDerivAt (fun s ↦ Θ (t + s)) (((t + r) * deriv ψ (t + r)) * 1) r :=
    (hΘ (t + r)).comp r hv
  have hΘu : HasDerivAt (fun s ↦ Θ (t - s)) (((t - r) * deriv ψ (t - r)) * (-1)) r :=
    (hΘ (t - r)).comp r hu
  have hnum := (((hv.mul hψu).sub (hv.mul hψv)).add hΘv).sub hΘu
  have hcoef : HasDerivAt (fun s ↦ α / (2 * s ^ 2)) (-α / r ^ 3) r := by
    have hsq := hasDerivAt_const_mul_sq 2 r
    have hne : 2 * r ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hr)
    exact ((hasDerivAt_const r α).div hsq hne).congr_deriv (by field_simp [hr]; ring)
  convert hcoef.mul hnum using 1
  · ext s; rfl
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, radialWavePlus_def]
    field_simp [hr]
    ring

private lemma hasDerivAt_radialWaveMinus_time (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hΘ : ∀ z, HasDerivAt Θ (z * deriv ψ z) z) (t r : ℝ) :
    HasDerivAt (fun s ↦ radialWaveMinus α ψ Θ (s, r))
      ((α / (2 * r ^ 2)) * (ψ (t + r) - ψ (t - r) - 2 * r * deriv ψ (t + r))) t := by
  have hu : HasDerivAt (fun s ↦ s - r) 1 t := (hasDerivAt_id t).sub_const r
  have hv : HasDerivAt (fun s ↦ s + r) 1 t := (hasDerivAt_id t).add_const r
  have hψu : HasDerivAt (fun s ↦ ψ (s - r)) (deriv ψ (t - r) * 1) t :=
    (hψ (t - r)).hasDerivAt.comp t hu
  have hψv : HasDerivAt (fun s ↦ ψ (s + r)) (deriv ψ (t + r) * 1) t :=
    (hψ (t + r)).hasDerivAt.comp t hv
  have hΘv : HasDerivAt (fun s ↦ Θ (s + r)) (((t + r) * deriv ψ (t + r)) * 1) t :=
    (hΘ (t + r)).comp t hv
  have hΘu : HasDerivAt (fun s ↦ Θ (s - r)) (((t - r) * deriv ψ (t - r)) * 1) t :=
    (hΘ (t - r)).comp t hu
  have hnum := (((hu.mul hψv).sub (hu.mul hψu)).add hΘu).sub hΘv
  have hmul := hnum.const_mul (α / (2 * r ^ 2))
  convert hmul using 1
  · ext s; rfl
  · ring

private lemma hasDerivAt_radialWaveMinus_rad (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hΘ : ∀ z, HasDerivAt Θ (z * deriv ψ z) z) (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s ↦ radialWaveMinus α ψ Θ (t, s))
      (-(2 / r) * radialWaveMinus α ψ Θ (t, r) +
        (α / (2 * r ^ 2)) * (ψ (t - r) - ψ (t + r) - 2 * r * deriv ψ (t + r))) r := by
  have hu := hasDerivAt_const_sub_var t r
  have hv := hasDerivAt_const_add_var t r
  have hψu : HasDerivAt (fun s ↦ ψ (t - s)) (deriv ψ (t - r) * (-1)) r :=
    (hψ (t - r)).hasDerivAt.comp r hu
  have hψv : HasDerivAt (fun s ↦ ψ (t + s)) (deriv ψ (t + r) * 1) r :=
    (hψ (t + r)).hasDerivAt.comp r hv
  have hΘv : HasDerivAt (fun s ↦ Θ (t + s)) (((t + r) * deriv ψ (t + r)) * 1) r :=
    (hΘ (t + r)).comp r hv
  have hΘu : HasDerivAt (fun s ↦ Θ (t - s)) (((t - r) * deriv ψ (t - r)) * (-1)) r :=
    (hΘ (t - r)).comp r hu
  have hnum := (((hu.mul hψv).sub (hu.mul hψu)).add hΘu).sub hΘv
  have hcoef : HasDerivAt (fun s ↦ α / (2 * s ^ 2)) (-α / r ^ 3) r := by
    have hsq := hasDerivAt_const_mul_sq 2 r
    have hne : 2 * r ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hr)
    exact ((hasDerivAt_const r α).div hsq hne).congr_deriv (by field_simp [hr]; ring)
  convert hcoef.mul hnum using 1
  · ext s; rfl
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, radialWaveMinus_def]
    field_simp [hr]
    ring

/-- Outgoing characteristic wave equation
$L_{\mathrm{flat}} \phi_+ = \frac{1}{r}(\phi_- - \phi_+)$ for $r \ne 0$. -/
theorem flatOutgoingDeriv_radialWavePlus (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hΘ : ∀ z, HasDerivAt Θ (z * deriv ψ z) z) (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    flatOutgoingDeriv (radialWavePlus α ψ Θ) (t, r) =
      (radialWaveMinus α ψ Θ (t, r) - radialWavePlus α ψ Θ (t, r)) / r := by
  rw [flatOutgoingDeriv_of_hasDerivAt (hasDerivAt_radialWavePlus_time α hψ hΘ t r)
    (hasDerivAt_radialWavePlus_rad α hψ hΘ t hr), radialWavePlus_def, radialWaveMinus_def]
  field_simp [hr]
  ring

/-- Ingoing characteristic wave equation
$\underline{L}_{\mathrm{flat}} \phi_- = \frac{1}{r}(\phi_- - \phi_+)$ for $r \ne 0$. -/
theorem flatIngoingDeriv_radialWaveMinus (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hΘ : ∀ z, HasDerivAt Θ (z * deriv ψ z) z) (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    flatIngoingDeriv (radialWaveMinus α ψ Θ) (t, r) =
      (radialWaveMinus α ψ Θ (t, r) - radialWavePlus α ψ Θ (t, r)) / r := by
  rw [flatIngoingDeriv_of_hasDerivAt (hasDerivAt_radialWaveMinus_time α hψ hΘ t r)
    (hasDerivAt_radialWaveMinus_rad α hψ hΘ t hr), radialWavePlus_def, radialWaveMinus_def]
  field_simp [hr]
  ring

/-- Exact future radiation-field identity
$r \underline{L}_{\mathrm{flat}} \phi_+(t, r) - 2 \phi_+(t, r) = 2\alpha\psi'(t - r)$
for $r \ne 0$. -/
theorem radiationFieldPlus_radialWavePlus (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hΘ : ∀ z, HasDerivAt Θ (z * deriv ψ z) z) (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * flatIngoingDeriv (radialWavePlus α ψ Θ) (t, r) - 2 * radialWavePlus α ψ Θ (t, r) =
      2 * α * deriv ψ (t - r) := by
  rw [flatIngoingDeriv_of_hasDerivAt (hasDerivAt_radialWavePlus_time α hψ hΘ t r)
    (hasDerivAt_radialWavePlus_rad α hψ hΘ t hr)]
  field_simp [hr]
  ring

/-- Exact past radiation-field identity
$r L_{\mathrm{flat}} \phi_-(t, r) + 2 \phi_-(t, r) = -2\alpha\psi'(t + r)$ for $r \ne 0$. -/
theorem radiationFieldMinus_radialWaveMinus (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hΘ : ∀ z, HasDerivAt Θ (z * deriv ψ z) z) (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * flatOutgoingDeriv (radialWaveMinus α ψ Θ) (t, r) + 2 * radialWaveMinus α ψ Θ (t, r) =
      -2 * α * deriv ψ (t + r) := by
  rw [flatOutgoingDeriv_of_hasDerivAt (hasDerivAt_radialWaveMinus_time α hψ hΘ t r)
    (hasDerivAt_radialWaveMinus_rad α hψ hΘ t hr)]
  field_simp [hr]
  ring

/-- Initial time derivatives at $t = 0$ ($r \ne 0$) for an odd differentiable seed $\psi$:
$\partial_t \phi_+(0, r) = -\partial_t \phi_-(0, r) = \alpha \partial_r(\psi(r) / r)$. -/
theorem flatTimeDeriv_radialWave_zero_time (α : ℝ) {ψ Θ : ℝ → ℝ}
    (hodd : ∀ z, ψ (-z) = -ψ z)
    (hψ : ∀ z, DifferentiableAt ℝ ψ z)
    (hΘ : ∀ z, HasDerivAt Θ (z * deriv ψ z) z) {r : ℝ} (hr : r ≠ 0) :
    flatTimeDeriv (radialWavePlus α ψ Θ) (0, r) = α * deriv (fun s ↦ ψ s / s) r ∧
      flatTimeDeriv (radialWaveMinus α ψ Θ) (0, r) = -α * deriv (fun s ↦ ψ s / s) r := by
  have heven_deriv : deriv ψ (-r) = deriv ψ r := by
    have hcomp : HasDerivAt (fun z ↦ ψ (-z)) (deriv ψ (-r) * (-1)) r :=
      (hψ (-r)).hasDerivAt.comp r (hasDerivAt_id r).neg
    have hneg : HasDerivAt (fun z ↦ -ψ z) (-deriv ψ r) r := (hψ r).hasDerivAt.neg
    have heq : (fun z ↦ ψ (-z)) = (fun z ↦ -ψ z) := funext hodd
    rw [heq] at hcomp
    have hd := hcomp.unique hneg
    linarith
  have hquot : deriv (fun s ↦ ψ s / s) r = (deriv ψ r * r - ψ r) / r ^ 2 := by
    have hdiv : HasDerivAt (fun s ↦ ψ s / s) ((deriv ψ r * r - ψ r) / r ^ 2) r :=
      ((hψ r).hasDerivAt.div (hasDerivAt_id' r) hr).congr_deriv (by ring)
    exact hdiv.deriv
  rw [flatTimeDeriv_def, flatTimeDeriv_def,
    (hasDerivAt_radialWavePlus_time α hψ hΘ 0 r).deriv,
    (hasDerivAt_radialWaveMinus_time α hψ hΘ 0 r).deriv, hquot]
  simp only [zero_sub, zero_add, hodd r, heven_deriv]
  constructor <;> { field_simp [hr]; ring }

end SeedProfileWave

/-! ### 3. Arctan Asymptotically Flat Profile Specialization and Global Wave Decay -/

section ArctanProfile

/-- Modified antiderivative $\Theta_{\arctan}(z) = \frac{1}{2}\ln(1 + z^2)$ for the seed
$\psi(z) = \arctan(z)$. -/
def arctanSeedAntideriv (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + z ^ 2)

/-- Unfolding lemma for `CompressibleEuler.arctanSeedAntideriv`. -/
theorem arctanSeedAntideriv_def (z : ℝ) :
    arctanSeedAntideriv z = (1 / 2 : ℝ) * Real.log (1 + z ^ 2) := by
  rfl

@[simp, grind =]
theorem arctanSeedAntideriv_zero : arctanSeedAntideriv 0 = 0 := by
  simp [arctanSeedAntideriv_def]

@[simp, grind =]
theorem arctanSeedAntideriv_neg (z : ℝ) :
    arctanSeedAntideriv (-z) = arctanSeedAntideriv z := by
  simp [arctanSeedAntideriv_def]

/-- Derivative identity $\Theta_{\arctan}'(z) = z \arctan'(z) = \frac{z}{1 + z^2}$. -/
theorem hasDerivAt_arctanSeedAntideriv (z : ℝ) :
    HasDerivAt arctanSeedAntideriv (z * deriv Real.arctan z) z := by
  have hpos : 1 + z ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z := by
    convert (hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_const_mul_sq 1 z) using 1
    · ext x; simp
    · ring
  have hlog := (Real.hasDerivAt_log hpos).comp z hinner
  have hmul := hlog.const_mul (1 / 2 : ℝ)
  convert hmul using 1
  · ext x; rfl
  · rw [(Real.hasDerivAt_arctan z).deriv]
    field_simp [hpos]

/-- Outgoing linearized radial wave for the arctan profile seed. -/
def arctanWavePlus (α : ℝ) (q : ℝ × ℝ) : ℝ :=
  radialWavePlus α Real.arctan arctanSeedAntideriv q

/-- Unfolding lemma for `CompressibleEuler.arctanWavePlus`. -/
theorem arctanWavePlus_def (α : ℝ) (q : ℝ × ℝ) :
    arctanWavePlus α q = radialWavePlus α Real.arctan arctanSeedAntideriv q := by
  rfl

/-- Ingoing linearized radial wave for the arctan profile seed. -/
def arctanWaveMinus (α : ℝ) (q : ℝ × ℝ) : ℝ :=
  radialWaveMinus α Real.arctan arctanSeedAntideriv q

/-- Unfolding lemma for `CompressibleEuler.arctanWaveMinus`. -/
theorem arctanWaveMinus_def (α : ℝ) (q : ℝ × ℝ) :
    arctanWaveMinus α q = radialWaveMinus α Real.arctan arctanSeedAntideriv q := by
  rfl

/-- Log-quotient closed form of `arctanWavePlus` matching
$\Theta_{\arctan}(t + r) - \Theta_{\arctan}(t - r) = -\frac{1}{2}\ln\frac{1 + (t - r)^2}{1 +
(t + r)^2}$. -/
theorem arctanWavePlus_eq_log_div (α t r : ℝ) :
    arctanWavePlus α (t, r) =
      (α / (2 * r ^ 2)) *
        ((t + r) * Real.arctan (t - r) - (t + r) * Real.arctan (t + r) -
          (1 / 2 : ℝ) * Real.log ((1 + (t - r) ^ 2) / (1 + (t + r) ^ 2))) := by
  rw [arctanWavePlus_def, radialWavePlus_def, arctanSeedAntideriv_def, arctanSeedAntideriv_def,
    Real.log_div (by positivity) (by positivity)]
  ring

/-- Log-quotient closed form of `arctanWaveMinus`. -/
theorem arctanWaveMinus_eq_log_div (α t r : ℝ) :
    arctanWaveMinus α (t, r) =
      (α / (2 * r ^ 2)) *
        ((t - r) * Real.arctan (t + r) - (t - r) * Real.arctan (t - r) -
          (1 / 2 : ℝ) * Real.log ((1 + (t + r) ^ 2) / (1 + (t - r) ^ 2))) := by
  rw [arctanWaveMinus_def, radialWaveMinus_def, arctanSeedAntideriv_def, arctanSeedAntideriv_def,
    Real.log_div (by positivity) (by positivity)]
  ring

/-- Exact PDE and radiation-field identities for the arctan linearized radial acoustic wave. -/
theorem arctanWave_system_and_radiation (α t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    flatOutgoingDeriv (arctanWavePlus α) (t, r) =
        (arctanWaveMinus α (t, r) - arctanWavePlus α (t, r)) / r ∧
      flatIngoingDeriv (arctanWaveMinus α) (t, r) =
        (arctanWaveMinus α (t, r) - arctanWavePlus α (t, r)) / r ∧
      r * flatIngoingDeriv (arctanWavePlus α) (t, r) - 2 * arctanWavePlus α (t, r) =
        (2 * α) / (1 + (t - r) ^ 2) ∧
      r * flatOutgoingDeriv (arctanWaveMinus α) (t, r) + 2 * arctanWaveMinus α (t, r) =
        -(2 * α) / (1 + (t + r) ^ 2) := by
  have hdiff : ∀ z, DifferentiableAt ℝ Real.arctan z := fun z ↦
    (Real.hasDerivAt_arctan z).differentiableAt
  have hp : arctanWavePlus α = radialWavePlus α Real.arctan arctanSeedAntideriv :=
    funext (arctanWavePlus_def α)
  have hm : arctanWaveMinus α = radialWaveMinus α Real.arctan arctanSeedAntideriv :=
    funext (arctanWaveMinus_def α)
  rw [hp, hm]
  refine ⟨flatOutgoingDeriv_radialWavePlus α hdiff hasDerivAt_arctanSeedAntideriv t hr,
    flatIngoingDeriv_radialWaveMinus α hdiff hasDerivAt_arctanSeedAntideriv t hr, ?_, ?_⟩
  · rw [radiationFieldPlus_radialWavePlus α hdiff hasDerivAt_arctanSeedAntideriv t hr,
      (Real.hasDerivAt_arctan (t - r)).deriv]
    ring
  · rw [radiationFieldMinus_radialWaveMinus α hdiff hasDerivAt_arctanSeedAntideriv t hr,
      (Real.hasDerivAt_arctan (t + r)).deriv]
    ring

private lemma abs_arctanSeedAntideriv_sub_le (u v : ℝ) :
    |arctanSeedAntideriv v - arctanSeedAntideriv u| ≤ (1 / 2 : ℝ) * |v - u| := by
  have hd : ∀ x ∈ univ, HasDerivWithinAt arctanSeedAntideriv
      (x * deriv Real.arctan x) univ x := fun x _ ↦
    (hasDerivAt_arctanSeedAntideriv x).hasDerivWithinAt
  have hbound : ∀ x ∈ univ, ‖x * deriv Real.arctan x‖ ≤ (1 / 2 : ℝ) := by
    intro x _
    rw [(Real.hasDerivAt_arctan x).deriv, Real.norm_eq_abs]
    have hsq : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have hpos : 0 < 1 + x ^ 2 := by positivity
    rw [show |x * (1 / (1 + x ^ 2))| = |x| / (1 + x ^ 2) by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hpos)]; ring]
    rw [div_le_div_iff₀ hpos two_pos]
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound convex_univ
    (mem_univ u) (mem_univ v)
  simpa [Real.norm_eq_abs] using hmvt

private lemma abs_arctan_numerator_small_r (t : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrsmall : r ≤ (1 + |t|) / 4) :
    |(t + r) * Real.arctan (t - r) - (t + r) * Real.arctan (t + r) +
        arctanSeedAntideriv (t + r) - arctanSeedAntideriv (t - r)| ≤
      16 * r ^ 2 / (1 + |t|) ^ 2 := by
  set g : ℝ → ℝ := fun s ↦
    (t + s) * Real.arctan (t - s) - (t + s) * Real.arctan (t + s) +
      arctanSeedAntideriv (t + s) - arctanSeedAntideriv (t - s)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv : ∀ s, HasDerivAt g
      (Real.arctan (t - s) - Real.arctan (t + s) - 2 * s / (1 + (t - s) ^ 2)) s := by
    intro s
    have hu := hasDerivAt_const_sub_var t s
    have hv := hasDerivAt_const_add_var t s
    have h1 := hv.mul ((Real.hasDerivAt_arctan (t - s)).comp s hu)
    have h2 := hv.mul ((Real.hasDerivAt_arctan (t + s)).comp s hv)
    have h3 := (hasDerivAt_arctanSeedAntideriv (t + s)).comp s hv
    have h4 := (hasDerivAt_arctanSeedAntideriv (t - s)).comp s hu
    have hsum := ((h1.sub h2).add h3).sub h4
    convert hsum using 1
    · ext x; rfl
    · simp only [Function.comp_apply]
      rw [(Real.hasDerivAt_arctan (t + s)).deriv, (Real.hasDerivAt_arctan (t - s)).deriv]
      have hp1 : 1 + (t - s) ^ 2 ≠ 0 := by positivity
      have hp2 : 1 + (t + s) ^ 2 ≠ 0 := by positivity
      field_simp [hp1, hp2]
      ring
  have hquad_denom : ∀ s ∈ Icc 0 r, ∀ ξ ∈ Icc (t - s) (t + s),
      (1 + |t|) ^ 2 / 8 ≤ 1 + ξ ^ 2 := by
    intro s hs ξ hξ
    by_cases ht1 : 1 ≤ |t|
    · have hs_half : s ≤ |t| / 2 := by linarith [hs.2]
      have hξ_abs : |t| / 2 ≤ |ξ| := by
        rcases le_or_gt 0 t with htnonneg | htneg
        · rw [abs_of_nonneg htnonneg] at hs_half ⊢
          have hposξ : 0 ≤ ξ := by linarith [hξ.1, hs.1]
          rw [abs_of_nonneg hposξ]
          linarith [hξ.1]
        · rw [abs_of_neg htneg] at hs_half ⊢
          have hnegξ : ξ ≤ 0 := by linarith [hξ.2, hs.1]
          rw [abs_of_nonpos hnegξ]
          linarith [hξ.2]
      have hsq : (|t| / 2) ^ 2 ≤ ξ ^ 2 := by
        nlinarith [sq_abs ξ, hξ_abs, abs_nonneg t]
      nlinarith [ht1]
    · push Not at ht1
      nlinarith [sq_nonneg ξ, abs_nonneg t]
  have hg'_bound : ∀ s ∈ Icc 0 r,
      |Real.arctan (t - s) - Real.arctan (t + s) - 2 * s / (1 + (t - s) ^ 2)| ≤
        32 * s / (1 + |t|) ^ 2 := by
    intro s hs
    have hpos_t : 0 < (1 + |t|) ^ 2 := by positivity
    have harc : |Real.arctan (t + s) - Real.arctan (t - s)| ≤ 16 * s / (1 + |t|) ^ 2 := by
      have hd : ∀ ξ ∈ Icc (t - s) (t + s),
          HasDerivWithinAt Real.arctan (1 / (1 + ξ ^ 2)) (Icc (t - s) (t + s)) ξ :=
        fun ξ _ ↦ (Real.hasDerivAt_arctan ξ).hasDerivWithinAt
      have hb : ∀ ξ ∈ Icc (t - s) (t + s), ‖1 / (1 + ξ ^ 2)‖ ≤ 8 / (1 + |t|) ^ 2 := by
        intro ξ hξ
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hq := hquad_denom s hs ξ hξ
        rw [div_le_div_iff₀ (by positivity) hpos_t]
        linarith
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
        (convex_Icc _ _) (left_mem_Icc.mpr (by linarith [hs.1]))
        (right_mem_Icc.mpr (by linarith [hs.1]))
      simp only [Real.norm_eq_abs, (by ring : (t + s) - (t - s) = 2 * s),
        abs_of_nonneg (by linarith [hs.1] : 0 ≤ 2 * s)] at hmvt
      have h16 : 8 / (1 + |t|) ^ 2 * (2 * s) = 16 * s / (1 + |t|) ^ 2 := by ring
      linarith
    have hterm2 : |2 * s / (1 + (t - s) ^ 2)| ≤ 16 * s / (1 + |t|) ^ 2 := by
      rw [abs_of_nonneg (div_nonneg (by linarith [hs.1]) (by positivity))]
      have hq := hquad_denom s hs (t - s) ⟨le_rfl, by linarith [hs.1]⟩
      rw [div_le_div_iff₀ (by positivity) hpos_t]
      nlinarith [hs.1]
    have htri : |Real.arctan (t - s) - Real.arctan (t + s) - 2 * s / (1 + (t - s) ^ 2)| ≤
        |Real.arctan (t + s) - Real.arctan (t - s)| + |2 * s / (1 + (t - s) ^ 2)| := by
      rw [abs_sub_comm (Real.arctan (t + s))]
      exact abs_sub _ _
    have hadd32 : 16 * s / (1 + |t|) ^ 2 + 16 * s / (1 + |t|) ^ 2 =
        32 * s / (1 + |t|) ^ 2 := by ring
    linarith
  have hsq_deriv : ∀ s, HasDerivAt (fun x : ℝ ↦ 16 * x ^ 2 / (1 + |t|) ^ 2)
      (32 * s / (1 + |t|) ^ 2) s := by
    intro s
    convert hasDerivAt_const_mul_sq (16 / (1 + |t|) ^ 2) s using 1
    · ext x; ring
    · ring
  have hupper : g r ≤ 16 * r ^ 2 / (1 + |t|) ^ 2 := by
    set φ : ℝ → ℝ := fun s ↦ g s - 16 * s ^ 2 / (1 + |t|) ^ 2
    have hφd : ∀ s, HasDerivAt φ
        ((Real.arctan (t - s) - Real.arctan (t + s) - 2 * s / (1 + (t - s) ^ 2)) -
          32 * s / (1 + |t|) ^ 2) s := fun s ↦ by
      convert (hg_deriv s).sub (hsq_deriv s) using 1
    have hanti : AntitoneOn φ (Icc 0 r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) ?_ ?_ ?_
      · exact fun s _ ↦ (hφd s).continuousAt.continuousWithinAt
      · exact fun s _ ↦ (hφd s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hφd s).deriv]
        linarith [(abs_le.mp (hg'_bound s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).2]
    have hle := hanti ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
    simp only [φ, hg0, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero] at hle
    linarith
  have hlower : -(16 * r ^ 2 / (1 + |t|) ^ 2) ≤ g r := by
    set ψf : ℝ → ℝ := fun s ↦ g s + 16 * s ^ 2 / (1 + |t|) ^ 2
    have hψd : ∀ s, HasDerivAt ψf
        ((Real.arctan (t - s) - Real.arctan (t + s) - 2 * s / (1 + (t - s) ^ 2)) +
          32 * s / (1 + |t|) ^ 2) s := fun s ↦ by
      convert (hg_deriv s).add (hsq_deriv s) using 1
    have hmono : MonotoneOn ψf (Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
      · exact fun s _ ↦ (hψd s).continuousAt.continuousWithinAt
      · exact fun s _ ↦ (hψd s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hψd s).deriv]
        linarith [(abs_le.mp (hg'_bound s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).1]
    have hle := hmono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
    simp only [ψf, hg0, zero_pow two_ne_zero, mul_zero, zero_div, add_zero] at hle
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Pointwise $3D$ linear-wave decay bound for `arctanWavePlus`:
$|\phi_+(t, r)| \le \frac{54|\alpha|}{1 + |t| + r}$ for all $t \in \mathbb{R}$ and $r > 0$. -/
theorem abs_arctanWavePlus_le (α t : ℝ) {r : ℝ} (hr : 0 < r) :
    |arctanWavePlus α (t, r)| ≤ 54 * |α| / (1 + |t| + r) := by
  have hwpos : 0 < 1 + |t| + r := by linarith [abs_nonneg t]
  by_cases hsmall : r ≤ (1 + |t|) / 4
  · have hnum := abs_arctan_numerator_small_r t hr.le hsmall
    rw [arctanWavePlus_def, radialWavePlus_def, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 2 * r ^ 2)]
    have h1 : |α| / (2 * r ^ 2) *
        |(t + r) * Real.arctan (t - r) - (t + r) * Real.arctan (t + r) +
          arctanSeedAntideriv (t + r) - arctanSeedAntideriv (t - r)| ≤
        |α| / (2 * r ^ 2) * (16 * r ^ 2 / (1 + |t|) ^ 2) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    have h2 : |α| / (2 * r ^ 2) * (16 * r ^ 2 / (1 + |t|) ^ 2) =
        8 * |α| / (1 + |t|) ^ 2 := by field_simp [hr.ne']; ring
    have h3 : 8 * |α| / (1 + |t|) ^ 2 ≤ 54 * |α| / (1 + |t| + r) := by
      rw [div_le_div_iff₀ (by positivity) hwpos]
      have ht_ge : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      have hquad : 8 * (1 + |t| + r) ≤ 54 * (1 + |t|) ^ 2 := by nlinarith [hsmall, ht_ge]
      calc 8 * |α| * (1 + |t| + r) = |α| * (8 * (1 + |t| + r)) := by ring
        _ ≤ |α| * (54 * (1 + |t|) ^ 2) := mul_le_mul_of_nonneg_left hquad (abs_nonneg α)
        _ = 54 * |α| * (1 + |t|) ^ 2 := by ring
    linarith
  · push Not at hsmall
    have ht_lt : 1 + |t| < 4 * r := by linarith
    have hw_lt : 1 + |t| + r < 5 * r := by linarith
    have harctan_diff : |Real.arctan (t - r) - Real.arctan (t + r)| ≤ Real.pi := by
      have h1 := Real.arctan_lt_pi_div_two (t - r)
      have h2 := Real.neg_pi_div_two_lt_arctan (t - r)
      have h3 := Real.arctan_lt_pi_div_two (t + r)
      have h4 := Real.neg_pi_div_two_lt_arctan (t + r)
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have htr_le : |t + r| ≤ 5 * r := by
      have htri : |t + r| ≤ |t| + |r| := abs_add_le t r
      rw [abs_of_pos hr] at htri
      linarith
    have hlog_diff : |arctanSeedAntideriv (t + r) - arctanSeedAntideriv (t - r)| ≤ r := by
      have h := abs_arctanSeedAntideriv_sub_le (t - r) (t + r)
      simpa [(by ring : (t + r) - (t - r) = 2 * r), abs_of_pos hr,
        (by ring : (1 / 2 : ℝ) * (2 * r) = r)] using h
    have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
    have hnum_large : |(t + r) * Real.arctan (t - r) - (t + r) * Real.arctan (t + r) +
        arctanSeedAntideriv (t + r) - arctanSeedAntideriv (t - r)| ≤ 21 * r := by
      have hsplit : (t + r) * Real.arctan (t - r) - (t + r) * Real.arctan (t + r) +
          arctanSeedAntideriv (t + r) - arctanSeedAntideriv (t - r) =
          (t + r) * (Real.arctan (t - r) - Real.arctan (t + r)) +
            (arctanSeedAntideriv (t + r) - arctanSeedAntideriv (t - r)) := by ring
      rw [hsplit]
      have hmul_le : |(t + r) * (Real.arctan (t - r) - Real.arctan (t + r))| ≤ 20 * r := by
        rw [abs_mul]
        calc |t + r| * |Real.arctan (t - r) - Real.arctan (t + r)|
            ≤ (5 * r) * Real.pi := mul_le_mul htr_le harctan_diff (abs_nonneg _) (by positivity)
          _ ≤ (5 * r) * 4 := mul_le_mul_of_nonneg_left hpi_le (by positivity)
          _ = 20 * r := by ring
      linarith [abs_add_le ((t + r) * (Real.arctan (t - r) - Real.arctan (t + r)))
        (arctanSeedAntideriv (t + r) - arctanSeedAntideriv (t - r))]
    rw [arctanWavePlus_def, radialWavePlus_def, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 2 * r ^ 2)]
    calc |α| / (2 * r ^ 2) *
          |(t + r) * Real.arctan (t - r) - (t + r) * Real.arctan (t + r) +
            arctanSeedAntideriv (t + r) - arctanSeedAntideriv (t - r)|
        ≤ |α| / (2 * r ^ 2) * (21 * r) := mul_le_mul_of_nonneg_left hnum_large (by positivity)
      _ = (21 / 2) * |α| / r := by field_simp [hr.ne']
      _ ≤ 54 * |α| / (1 + |t| + r) := by
          rw [div_le_div_iff₀ hr hwpos]
          have hlin : (21 / 2 : ℝ) * (1 + |t| + r) ≤ 54 * r := by linarith [hw_lt]
          calc (21 / 2 : ℝ) * |α| * (1 + |t| + r) =
                |α| * ((21 / 2 : ℝ) * (1 + |t| + r)) := by ring
            _ ≤ |α| * (54 * r) := mul_le_mul_of_nonneg_left hlin (abs_nonneg α)
            _ = 54 * |α| * r := by ring

/-- Pointwise $3D$ linear-wave decay bound for `arctanWaveMinus`:
$|\phi_-(t, r)| \le \frac{54|\alpha|}{1 + |t| + r}$ for all $t \in \mathbb{R}$ and $r > 0$. -/
theorem abs_arctanWaveMinus_le (α t : ℝ) {r : ℝ} (hr : 0 < r) :
    |arctanWaveMinus α (t, r)| ≤ 54 * |α| / (1 + |t| + r) := by
  rw [arctanWaveMinus_def, radialWaveMinus_eq_radialWavePlus_neg α Real.arctan_neg
    arctanSeedAntideriv_neg, ← arctanWavePlus_def]
  simpa [abs_neg] using abs_arctanWavePlus_le α (-t) hr

/-- Combined $3D$ linear-wave decay bound
$|\phi_+(t, r)| + |\phi_-(t, r)| \le \frac{108|\alpha|}{1 + |t| + r}$ for $r > 0$. -/
theorem abs_arctanWave_sum_le (α t : ℝ) {r : ℝ} (hr : 0 < r) :
    |arctanWavePlus α (t, r)| + |arctanWaveMinus α (t, r)| ≤ 108 * |α| / (1 + |t| + r) := by
  have h1 := abs_arctanWavePlus_le α t hr
  have h2 := abs_arctanWaveMinus_le α t hr
  have hadd : 54 * |α| / (1 + |t| + r) + 54 * |α| / (1 + |t| + r) =
      108 * |α| / (1 + |t| + r) := by ring
  linarith

end ArctanProfile

/-! ### 4. Standard and 3D Dispersive Riccati Comparison ODE Models -/

section DispersiveRiccati

/-- Closed-form solution $y(t) = \frac{y_0}{1 - t y_0}$ of the model Riccati equation
$\dot{y} = y^2$. -/
def riccatiSol (y₀ t : ℝ) : ℝ :=
  y₀ / (1 - t * y₀)

/-- Unfolding lemma for `CompressibleEuler.riccatiSol`. -/
theorem riccatiSol_def (y₀ t : ℝ) :
    riccatiSol y₀ t = y₀ / (1 - t * y₀) := by
  rfl

@[simp, grind =]
theorem riccatiSol_zero (y₀ : ℝ) : riccatiSol y₀ 0 = y₀ := by
  simp [riccatiSol_def]

/-- Exact Riccati ODE $\dot{y}(t) = y(t)^2$ away from the singular time $1 - t y_0 = 0$. -/
theorem hasDerivAt_riccatiSol (y₀ : ℝ) {t : ℝ} (hne : 1 - t * y₀ ≠ 0) :
    HasDerivAt (riccatiSol y₀) (riccatiSol y₀ t ^ 2) t := by
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - s * y₀) (-y₀) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const y₀) using 1
    · ext s; simp
    · ring
  convert (hasDerivAt_const t y₀).div hden hne using 1
  · ext s; rfl
  · rw [riccatiSol_def]
    field_simp [hne]
    ring

/-- Closed-form solution $y(t) = \frac{y_0}{1 - y_0 \ln(1 + t)}$ of the $3D$ dispersive Riccati
model $\dot{y} = \frac{y^2}{1 + t}$ for $t > -1$. -/
def dispersiveRiccatiSol (y₀ t : ℝ) : ℝ :=
  y₀ / (1 - y₀ * Real.log (1 + t))

/-- Unfolding lemma for `CompressibleEuler.dispersiveRiccatiSol`. -/
theorem dispersiveRiccatiSol_def (y₀ t : ℝ) :
    dispersiveRiccatiSol y₀ t = y₀ / (1 - y₀ * Real.log (1 + t)) := by
  rfl

@[simp, grind =]
theorem dispersiveRiccatiSol_zero (y₀ : ℝ) : dispersiveRiccatiSol y₀ 0 = y₀ := by
  simp [dispersiveRiccatiSol_def]

/-- Exact $3D$ dispersive Riccati ODE $\dot{y}(t) = \frac{y(t)^2}{1 + t}$ whenever $1 + t > 0$ and
$1 - y_0 \ln(1 + t) \ne 0$. -/
theorem hasDerivAt_dispersiveRiccatiSol (y₀ : ℝ) {t : ℝ}
    (ht : 0 < 1 + t) (hne : 1 - y₀ * Real.log (1 + t) ≠ 0) :
    HasDerivAt (dispersiveRiccatiSol y₀) (dispersiveRiccatiSol y₀ t ^ 2 / (1 + t)) t := by
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
    convert (Real.hasDerivAt_log ht.ne').comp t (hasDerivAt_const_add_var 1 t) using 1
    · ext s; rfl
    · ring
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - y₀ * Real.log (1 + s)) (-(y₀ * (1 + t)⁻¹)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hlog.const_mul y₀)).congr_deriv (by ring)
  convert (hasDerivAt_const t y₀).div hden hne using 1
  · ext s; rfl
  · rw [dispersiveRiccatiSol_def]
    field_simp [hne, ht.ne']
    ring

/-- For compressive initial data $y_0 > 0$, `dispersiveRiccatiSol y₀` is smooth and positive on
$[0, \exp(1 / y_0) - 1)$, while its denominator vanishes at $T = \exp(1 / y_0) - 1$. -/
theorem tendsto_dispersiveRiccatiSol_blowup {y₀ : ℝ} (hy₀ : 0 < y₀) :
    let T := Real.exp (1 / y₀) - 1
    0 < T ∧ (∀ t ∈ Ico 0 T, 0 < dispersiveRiccatiSol y₀ t) ∧
      1 - y₀ * Real.log (1 + T) = 0 := by
  intro T
  have hTpos : 0 < T := sub_pos.mpr (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hy₀))
  refine ⟨hTpos, ?_, ?_⟩
  · intro t ht
    rw [dispersiveRiccatiSol_def]
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hlt : 1 + t < Real.exp (1 / y₀) := by linarith [ht.2]
    have hlog_lt : Real.log (1 + t) < 1 / y₀ := (Real.log_lt_iff_lt_exp ht1).mpr hlt
    have hden_pos : 0 < 1 - y₀ * Real.log (1 + t) := by
      have hmul : y₀ * Real.log (1 + t) < 1 := by
        calc y₀ * Real.log (1 + t) < y₀ * (1 / y₀) := mul_lt_mul_of_pos_left hlog_lt hy₀
          _ = 1 := mul_one_div_cancel hy₀.ne'
      linarith
    exact div_pos hy₀ hden_pos
  · have h1T : 1 + T = Real.exp (1 / y₀) := by dsimp [T]; ring
    rw [h1T, Real.log_exp]
    field_simp [hy₀.ne']
    ring

/-- For rarefactive initial data $y_0 < 0$, `dispersiveRiccatiSol y₀` exists globally on
$[0, \infty)$ with nonvanishing positive denominator, negative sign, and logarithmic decay bound
$|y(t)| \le \frac{1}{\ln(1 + t)}$ for all $t > 0$. -/
theorem dispersiveRiccatiSol_global_decay {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (∀ t ≥ 0, 1 ≤ 1 - y₀ * Real.log (1 + t) ∧ dispersiveRiccatiSol y₀ t < 0) ∧
      ∀ t > 0, |dispersiveRiccatiSol y₀ t| ≤ 1 / Real.log (1 + t) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    have hlog_nonneg : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hden : 1 ≤ 1 - y₀ * Real.log (1 + t) := by nlinarith
    refine ⟨hden, ?_⟩
    rw [dispersiveRiccatiSol_def]
    exact div_neg_of_neg_of_pos hy₀ (lt_of_lt_of_le one_pos hden)
  · intro t ht
    have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    have hden_pos : 0 < 1 - y₀ * Real.log (1 + t) := by nlinarith
    rw [dispersiveRiccatiSol_def, abs_div, abs_of_neg hy₀, abs_of_pos hden_pos,
      div_le_div_iff₀ hden_pos hlog_pos]
    nlinarith

end DispersiveRiccati

end CompressibleEuler
