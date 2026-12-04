/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P3.CauchyIntegral
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P3.Cotangent
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P3.PoissonMellin

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Local Euler-Factor Partial Fractions, Vertical Integrals, and Mellin–Poisson Summation

This module assembles the analytic complements for local Euler factors, cotangent partial
fractions, vertical-line Cauchy integral formulas, and Mellin–Poisson summation on geometric
progressions. In addition to re-exporting the foundational modules
`Cotangent`, `CauchyIntegral`, and `PoissonMellin`, it establishes the partial-fraction expansion
and vertical-line Cauchy integral evaluation for the logarithmic derivative of a local degree-one
Euler factor $L_{\theta,\omega}(s) = (1 - \omega \theta^{-s})^{-1}$
($\theta > 1$, $\|\omega\| = 1$).

## Main declarations

* `TauCeti.LFunctions.localEulerFactor`, `TauCeti.LFunctions.localEulerLogDeriv`,
  `TauCeti.LFunctions.localEulerPole`: canonical local degree-one Euler factor
  $(1 - \omega \theta^{-s})^{-1}$, its logarithmic derivative
  $(\log \theta) / (1 - \omega^{-1} \theta^s)$, and its pole lattice
  $(\log \omega + 2\pi i m) / \log \theta$ ($m \in \mathbb{Z}$).
* `TauCeti.LFunctions.localEulerFactor_logDeriv_eq`: logarithmic derivative identity
  $L'_{\theta,\omega}(s) / L_{\theta,\omega}(s) = (\log \theta) / (1 - \omega^{-1} \theta^s)$
  away from the pole lattice.
* `TauCeti.LFunctions.localEulerLogDeriv_eq_tsum`: partial-fraction expansion of the local
  logarithmic derivative in terms of the paired terms
  $(s - \rho_m)^{-1} + (\log \theta) / (2\pi i m)$.
* `TauCeti.LFunctions.hasSumLocallyUniformlyOn_localEulerLogDeriv`: absolute and locally uniform
  convergence of the partial-fraction expansion away from the pole lattice.
* `TauCeti.LFunctions.exists_linear_bound_localEulerLogDeriv_terms`: linear vertical-line bound
  for the sum of norms of the partial-fraction terms along $\mathrm{Re}(s) = \sigma \ne 0$.
* `TauCeti.LFunctions.verticalIntegral_localEulerLogDeriv_eq_neg_tsum`: evaluation of the
  normalized vertical integral $(2\pi)^{-1} \int_{\mathbb{R}} \Phi(a + it)
  L'_{\theta,\omega}(a + it) / L_{\theta,\omega}(a + it)\,dt = -\sum_{m \in \mathbb{Z}}
  \Phi(\rho_m)$ for $a > 0$ via dominated convergence and vertical Cauchy integrals.
* `TauCeti.LFunctions.verticalIntegral_localEulerLogDeriv_mellin_eq_neg_tsum`: Mellin–Poisson
  bridge equating the vertical integral, the pole sum $-\sum_{m \in \mathbb{Z}} \Phi(\rho_m)$, and
  the one-sided geometric sum $-(\log \theta) \sum_{k \ge 1} \omega^k f(\theta^k)$ for
  $\Phi = \mathrm{mellin}(f)$.

## Source correspondence

* Paired cotangent partial-fraction expansion, digamma series, exponential forms, and horizontal
  bounds: `TauCeti.LFunctions.hasSum_cotPartialFracTerm`,
  `TauCeti.LFunctions.hasSumLocallyUniformlyOn_cotPartialFracTerm`,
  `TauCeti.LFunctions.exists_bound_norm_tsum_cotPartialFracTerm`,
  `TauCeti.LFunctions.exists_linear_bound_tsum_norm_cotPartialFracTerm` (from `Cotangent`).
* Vertical-line vanishing and Cauchy integral formulas:
  `TauCeti.LFunctions.verticalIntegral_eq_zero_of_leftHalfPlane_decay`,
  `TauCeti.LFunctions.verticalCauchyIntegral_eq_apply`,
  `TauCeti.LFunctions.verticalCauchyIntegral_pow_eq_iteratedDeriv`,
  `TauCeti.LFunctions.verticalCauchyIntegral_strip_sub_eq_apply` (from `CauchyIntegral`).
* Mellin–Poisson summation on geometric progressions and geometric vertical integrals:
  `TauCeti.LFunctions.tsum_mellin_eq_log_mul_tsum_zpow`,
  `TauCeti.LFunctions.tsum_mellin_imag_eq_log_mul_tsum_pnat_of_support_Ioi_one`,
  `TauCeti.LFunctions.verticalIntegral_log_div_one_sub_eq_neg_tsum_mellinInv`,
  `TauCeti.LFunctions.verticalIntegral_sub_verticalIntegral_mellin_eq_neg_tsum`
  (from `PoissonMellin`).
* Local Euler-factor partial fractions, vertical-line dominated convergence, and pole-sum /
  geometric-sum evaluations: `TauCeti.LFunctions.localEulerLogDeriv_eq_tsum`,
  `TauCeti.LFunctions.hasSumLocallyUniformlyOn_localEulerLogDeriv`,
  `TauCeti.LFunctions.exists_linear_bound_localEulerLogDeriv_terms`,
  `TauCeti.LFunctions.verticalIntegral_localEulerLogDeriv_eq_neg_tsum`,
  `TauCeti.LFunctions.verticalIntegral_localEulerLogDeriv_mellin_eq_neg_tsum`.
-/

public noncomputable section

open Complex Filter MeasureTheory Real Set Topology

namespace TauCeti.LFunctions

/-! ### 1. Local Degree-One Euler Factors and Affine Change of Variables -/

/-- Local degree-one Euler factor `L_{θ,ω}(s) = (1 - ω * θ ^ (-s))⁻¹` for `θ > 1` and a
unit-modulus parameter `ω : ℂ`. -/
def localEulerFactor (θ : ℝ) (ω s : ℂ) : ℂ :=
  (1 - ω * (θ : ℂ) ^ (-s))⁻¹

/-- Definitional unfolding of `localEulerFactor`. -/
theorem localEulerFactor_def (θ : ℝ) (ω s : ℂ) :
    localEulerFactor θ ω s = (1 - ω * (θ : ℂ) ^ (-s))⁻¹ := by rfl

/-- Logarithmic derivative `(log θ) / (1 - ω⁻¹ * θ ^ s)` of the local degree-one Euler factor
`localEulerFactor θ ω`. -/
def localEulerLogDeriv (θ : ℝ) (ω s : ℂ) : ℂ :=
  (Real.log θ : ℂ) / (1 - ω⁻¹ * (θ : ℂ) ^ s)

/-- Definitional unfolding of `localEulerLogDeriv`. -/
theorem localEulerLogDeriv_def (θ : ℝ) (ω s : ℂ) :
    localEulerLogDeriv θ ω s = (Real.log θ : ℂ) / (1 - ω⁻¹ * (θ : ℂ) ^ s) := by rfl

/-- The `m`-th pole `(log ω + 2πi m) / log θ` of `localEulerFactor θ ω` on the imaginary axis. -/
def localEulerPole (θ : ℝ) (ω : ℂ) (m : ℤ) : ℂ :=
  (Complex.log ω + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) / (Real.log θ : ℂ)

/-- Definitional unfolding of `localEulerPole`. -/
theorem localEulerPole_def (θ : ℝ) (ω : ℂ) (m : ℤ) :
    localEulerPole θ ω m =
      (Complex.log ω + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) / (Real.log θ : ℂ) := by rfl

/-- The `m`-th paired partial-fraction summand for `localEulerLogDeriv θ ω s`, namely
`(s - localEulerPole θ ω m)⁻¹ + (log θ) / (2πi m)` for `m ≠ 0` and `0` for `m = 0`. -/
def localEulerPartialFracTerm (θ : ℝ) (ω s : ℂ) (m : ℤ) : ℂ :=
  if m = 0 then 0
  else (s - localEulerPole θ ω m)⁻¹ +
    (Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))

/-- Definitional unfolding of `localEulerPartialFracTerm`. -/
theorem localEulerPartialFracTerm_def (θ : ℝ) (ω s : ℂ) (m : ℤ) :
    localEulerPartialFracTerm θ ω s m =
      if m = 0 then 0
      else (s - localEulerPole θ ω m)⁻¹ +
        (Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) := by rfl

@[simp]
theorem localEulerPartialFracTerm_zero (θ : ℝ) (ω s : ℂ) :
    localEulerPartialFracTerm θ ω s 0 = 0 := by
  simp [localEulerPartialFracTerm]

@[simp]
theorem localEulerPartialFracTerm_of_ne_zero (θ : ℝ) (ω s : ℂ) {m : ℤ} (hm : m ≠ 0) :
    localEulerPartialFracTerm θ ω s m =
      (s - localEulerPole θ ω m)⁻¹ +
        (Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) := by
  simp [localEulerPartialFracTerm, hm]

/-- The affine-linear change of variables `z(s) = (s * log θ - log ω) / (2πi)` mapping the pole
lattice `{localEulerPole θ ω m | m : ℤ}` onto `ℤ`. -/
def localEulerCoord (θ : ℝ) (ω s : ℂ) : ℂ :=
  (s * (Real.log θ : ℂ) - Complex.log ω) / (2 * (Real.pi : ℂ) * Complex.I)

/-- Definitional unfolding of `localEulerCoord`. -/
theorem localEulerCoord_def (θ : ℝ) (ω s : ℂ) :
    localEulerCoord θ ω s =
      (s * (Real.log θ : ℂ) - Complex.log ω) / (2 * (Real.pi : ℂ) * Complex.I) := by rfl

/-- For `‖ω‖ = 1`, every pole `localEulerPole θ ω m` lies on the imaginary axis. -/
@[simp]
theorem localEulerPole_re {θ : ℝ} {ω : ℂ} (hω : ‖ω‖ = 1) (m : ℤ) :
    (localEulerPole θ ω m).re = 0 := by
  rw [localEulerPole, Complex.div_ofReal_re]
  have hlog_re : (Complex.log ω).re = 0 := by
    rw [Complex.log_re, hω, Real.log_one]
  simp [hlog_re]

/-- Exponential identity `exp (2πi * localEulerCoord θ ω s) = ω⁻¹ * θ ^ s` for `θ > 0` and
`ω ≠ 0`. -/
theorem exp_two_pi_I_mul_localEulerCoord {θ : ℝ} (hθ : 0 < θ) {ω : ℂ} (hω : ω ≠ 0) (s : ℂ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * localEulerCoord θ ω s) =
      ω⁻¹ * (θ : ℂ) ^ s := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * localEulerCoord θ ω s =
      s * (Real.log θ : ℂ) - Complex.log ω := by
    rw [localEulerCoord, mul_div_cancel₀ _ h2piI]
  rw [harg, Complex.exp_sub, Complex.exp_log hω, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hθ.ne'), Complex.ofReal_log hθ.le, mul_comm (Complex.log (θ : ℂ)),
    div_eq_mul_inv, mul_comm]

/-- For `θ > 1`, `localEulerCoord θ ω s ∈ Complex.integerComplement` iff `s` avoids all
`localEulerPole θ ω m`. -/
theorem localEulerCoord_mem_integerComplement_iff {θ : ℝ} (hθ : 1 < θ) (ω s : ℂ) :
    localEulerCoord θ ω s ∈ Complex.integerComplement ↔
      ∀ m : ℤ, s ≠ localEulerPole θ ω m := by
  have hL : (Real.log θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hθ).ne'
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Complex.mem_integerComplement_iff]
  constructor
  · intro hz m hsm
    refine hz ⟨m, ?_⟩
    rw [hsm, localEulerCoord, localEulerPole, div_mul_cancel₀ _ hL]
    field_simp [h2piI]
    ring
  · rintro h ⟨m, hm⟩
    refine h m ?_
    rw [localEulerCoord, eq_div_iff h2piI] at hm
    rw [localEulerPole, eq_div_iff hL]
    linear_combination -hm

/-- Real and imaginary parts of `localEulerCoord θ ω (σ + it)` for `‖ω‖ = 1`:
`Im(z) = -(σ * log θ) / (2π)`. -/
theorem localEulerCoord_im {θ : ℝ} {ω : ℂ} (hω : ‖ω‖ = 1) (σ t : ℝ) :
    (localEulerCoord θ ω ((σ : ℂ) + (t : ℂ) * Complex.I)).im =
      -(σ * Real.log θ) / (2 * Real.pi) := by
  have hlog_re : (Complex.log ω).re = 0 := by rw [Complex.log_re, hω, Real.log_one]
  rw [localEulerCoord, div_eq_mul_inv, mul_inv, Complex.inv_I, ← mul_assoc, mul_neg,
    Complex.neg_im, Complex.mul_I_im,
    show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    zero_add, hlog_re]
  ring

/-- Real part of `localEulerCoord θ ω (σ + it)`:
`Re(z) = (t * log θ - arg ω) / (2π)`. -/
theorem localEulerCoord_re {θ : ℝ} (ω : ℂ) (σ t : ℝ) :
    (localEulerCoord θ ω ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      (t * Real.log θ - Complex.arg ω) / (2 * Real.pi) := by
  rw [localEulerCoord, div_eq_mul_inv, mul_inv, Complex.inv_I, ← mul_assoc, mul_neg,
    Complex.neg_re, Complex.mul_I_re, neg_neg,
    show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.mul_im, Complex.sub_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, zero_add, Complex.log_im]
  ring

/-- The local Euler factor is differentiable and nonzero away from its pole lattice, and its
logarithmic derivative equals `localEulerLogDeriv θ ω s`. -/
theorem hasDerivAt_localEulerFactor {θ : ℝ} (hθ : 1 < θ) {ω s : ℂ} (hω : ω ≠ 0)
    (hs : ∀ m : ℤ, s ≠ localEulerPole θ ω m) :
    HasDerivAt (localEulerFactor θ ω)
      (localEulerFactor θ ω s * localEulerLogDeriv θ ω s) s := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ0.ne'
  have hz : localEulerCoord θ ω s ∈ Complex.integerComplement :=
    (localEulerCoord_mem_integerComplement_iff hθ ω s).mpr hs
  have hexp_ne : ω⁻¹ * (θ : ℂ) ^ s ≠ 1 := by
    rw [← exp_two_pi_I_mul_localEulerCoord hθ0 hω s]
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact hz ⟨n, mul_left_cancel₀ h2piI (by linear_combination -hn)⟩
  have hcpow_ne : (θ : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hθc]; exact Complex.exp_ne_zero _
  have hden_ne : 1 - ω * (θ : ℂ) ^ (-s) ≠ 0 := by
    intro h
    apply hexp_ne
    have h1 : ω * (θ : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
    rw [Complex.cpow_neg] at h1
    calc ω⁻¹ * (θ : ℂ) ^ s = ω⁻¹ * ((ω * ((θ : ℂ) ^ s)⁻¹) * (θ : ℂ) ^ s) := by
          rw [h1, one_mul]
      _ = (ω⁻¹ * ω) * (((θ : ℂ) ^ s)⁻¹ * (θ : ℂ) ^ s) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hω, inv_mul_cancel₀ hcpow_ne, one_mul]
  have hcpow_deriv : HasDerivAt (fun w : ℂ ↦ (θ : ℂ) ^ (-w))
      (-((θ : ℂ) ^ (-s) * (Real.log θ : ℂ))) s := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (θ : ℂ) ^ (-w))
        ((θ : ℂ) ^ (-s) * Complex.log (θ : ℂ) * (-1)) s :=
      (hasDerivAt_neg s).const_cpow (Or.inl hθc)
    refine h1.congr_deriv ?_
    rw [Complex.ofReal_log hθ0.le]; ring
  have hsub_deriv : HasDerivAt (fun w : ℂ ↦ 1 - ω * (θ : ℂ) ^ (-w))
      (ω * (θ : ℂ) ^ (-s) * (Real.log θ : ℂ)) s := by
    simpa [mul_assoc] using (hcpow_deriv.const_mul ω).const_sub (1 : ℂ)
  refine (hsub_deriv.inv hden_ne).congr_deriv ?_
  rw [localEulerFactor, localEulerLogDeriv]
  have hsub1 : 1 - ω⁻¹ * (θ : ℂ) ^ s ≠ 0 := sub_ne_zero.mpr hexp_ne.symm
  rw [Complex.cpow_neg] at hden_ne ⊢
  have hrel : 1 - ω * ((θ : ℂ) ^ s)⁻¹ = -((ω * ((θ : ℂ) ^ s)⁻¹) * (1 - ω⁻¹ * (θ : ℂ) ^ s)) := by
    field_simp [hω, hcpow_ne]
    ring
  have hfac_ne : ω * ((θ : ℂ) ^ s)⁻¹ ≠ 0 := mul_ne_zero hω (inv_ne_zero hcpow_ne)
  calc -(ω * ((θ : ℂ) ^ s)⁻¹ * (Real.log θ : ℂ)) / (1 - ω * ((θ : ℂ) ^ s)⁻¹) ^ 2
      = -(ω * ((θ : ℂ) ^ s)⁻¹ * (Real.log θ : ℂ)) /
          ((1 - ω * ((θ : ℂ) ^ s)⁻¹) *
            (-((ω * ((θ : ℂ) ^ s)⁻¹) * (1 - ω⁻¹ * (θ : ℂ) ^ s)))) := by
        rw [sq]
        congr 2
    _ = (1 - ω * ((θ : ℂ) ^ s)⁻¹)⁻¹ * ((Real.log θ : ℂ) / (1 - ω⁻¹ * (θ : ℂ) ^ s)) := by
        field_simp [hden_ne, hsub1, hfac_ne]

/-- Logarithmic derivative identity
`deriv (localEulerFactor θ ω) s / localEulerFactor θ ω s = localEulerLogDeriv θ ω s`
away from the pole lattice. -/
theorem localEulerFactor_logDeriv_eq {θ : ℝ} (hθ : 1 < θ) {ω s : ℂ} (hω : ω ≠ 0)
    (hs : ∀ m : ℤ, s ≠ localEulerPole θ ω m) :
    deriv (localEulerFactor θ ω) s / localEulerFactor θ ω s = localEulerLogDeriv θ ω s := by
  have hd := hasDerivAt_localEulerFactor hθ hω hs
  have hne : localEulerFactor θ ω s ≠ 0 := by
    rw [localEulerFactor]
    refine inv_ne_zero fun h0 ↦ ?_
    have hθ0 : 0 < θ := zero_lt_one.trans hθ
    have hcpow : (θ : ℂ) ^ s ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hθ0.ne')]
      exact Complex.exp_ne_zero _
    have h1 : ω * ((θ : ℂ) ^ s)⁻¹ = 1 := by
      rw [← Complex.cpow_neg]; exact (sub_eq_zero.mp h0).symm
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * localEulerCoord θ ω s) = 1 := by
      rw [exp_two_pi_I_mul_localEulerCoord hθ0 hω s]
      calc ω⁻¹ * (θ : ℂ) ^ s = ω⁻¹ * ((ω * ((θ : ℂ) ^ s)⁻¹) * (θ : ℂ) ^ s) := by
            rw [h1, one_mul]
        _ = (ω⁻¹ * ω) * (((θ : ℂ) ^ s)⁻¹ * (θ : ℂ) ^ s) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hω, inv_mul_cancel₀ hcpow, one_mul]
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨m, hm⟩ := hexp
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact ((localEulerCoord_mem_integerComplement_iff hθ ω s).mpr hs)
      ⟨m, mul_left_cancel₀ h2piI (by linear_combination -hm)⟩
  rw [hd.deriv, mul_div_cancel_left₀ _ hne]

/-! ### 2. Partial-Fraction Expansion and Convergence for Local Euler Factors -/

/-- Rescaling relation connecting `localEulerPartialFracTerm θ ω s m` to
`cotPartialFracTerm (localEulerCoord θ ω s) m`. -/
theorem localEulerPartialFracTerm_eq_scale_cot {θ : ℝ} (hθ : 1 < θ) (ω s : ℂ) (m : ℤ) :
    localEulerPartialFracTerm θ ω s m =
      ((Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        cotPartialFracTerm (localEulerCoord θ ω s) m := by
  have hL : (Real.log θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hθ).ne'
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [localEulerPartialFracTerm_of_ne_zero θ ω s hm, cotPartialFracTerm_of_ne_zero _ hm,
      localEulerCoord, localEulerPole]
    have hsub : (s * (Real.log θ : ℂ) - Complex.log ω) / (2 * (Real.pi : ℂ) * Complex.I) -
        (m : ℂ) = ((Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          (s - (Complex.log ω + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) / (Real.log θ : ℂ)) := by
      field_simp [hL, h2piI]
      ring
    rw [hsub, mul_inv, mul_add, ← mul_assoc, mul_inv_cancel₀ (div_ne_zero hL h2piI), one_mul]
    congr 1
    field_simp [h2piI, Int.cast_ne_zero.mpr hm]

/-- The partial-fraction terms of `localEulerLogDeriv θ ω s` are absolutely summable over `ℤ`. -/
theorem summable_norm_localEulerPartialFracTerm {θ : ℝ} (hθ : 1 < θ) (ω s : ℂ) :
    Summable (fun m : ℤ ↦ ‖localEulerPartialFracTerm θ ω s m‖) := by
  refine ((summable_norm_cotPartialFracTerm (localEulerCoord θ ω s)).mul_left
    ‖(Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖).congr fun m ↦ ?_
  rw [localEulerPartialFracTerm_eq_scale_cot hθ ω s m, norm_mul]

/-- The partial-fraction series of `localEulerLogDeriv θ ω s` is summable over `ℤ`. -/
theorem summable_localEulerPartialFracTerm {θ : ℝ} (hθ : 1 < θ) (ω s : ℂ) :
    Summable (localEulerPartialFracTerm θ ω s) :=
  (summable_norm_localEulerPartialFracTerm hθ ω s).of_norm

/-- Partial-fraction identity for the logarithmic derivative of a local degree-one Euler factor:
`L'_{θ,ω}(s) / L_{θ,ω}(s) = (1 / 2) log θ - (s - ρ_0)⁻¹ - ∑'_{m ≠ 0} ((s - ρ_m)⁻¹ + log θ / (2πim))`
away from the pole lattice. -/
theorem localEulerLogDeriv_eq_tsum {θ : ℝ} (hθ : 1 < θ) {ω s : ℂ} (hω : ω ≠ 0)
    (hs : ∀ m : ℤ, s ≠ localEulerPole θ ω m) :
    localEulerLogDeriv θ ω s =
      ((Real.log θ : ℂ) / 2) - (s - localEulerPole θ ω 0)⁻¹ -
        ∑' m : ℤ, localEulerPartialFracTerm θ ω s m := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hL : (Real.log θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hθ).ne'
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hz : localEulerCoord θ ω s ∈ Complex.integerComplement :=
    (localEulerCoord_mem_integerComplement_iff hθ ω s).mpr hs
  have hcot := congrArg (((Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) * ·)
    (two_pi_I_div_one_sub_exp_eq hz)
  have hlhs : ((Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (2 * (Real.pi : ℂ) * Complex.I /
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * localEulerCoord θ ω s))) =
      localEulerLogDeriv θ ω s := by
    rw [exp_two_pi_I_mul_localEulerCoord hθ0 hω s, localEulerLogDeriv]
    field_simp [h2piI]
  have hfirst : ((Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      ((Real.pi : ℂ) * Complex.I) = (Real.log θ : ℂ) / 2 := by
    have hpiI : ((Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h2piI, hpiI]
  have hsecond : ((Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (localEulerCoord θ ω s)⁻¹ = (s - localEulerPole θ ω 0)⁻¹ := by
    rw [localEulerCoord, localEulerPole]
    have h0 : s - (Complex.log ω + 2 * (Real.pi : ℂ) * Complex.I * ((0 : ℤ) : ℂ)) /
        (Real.log θ : ℂ) = (s * (Real.log θ : ℂ) - Complex.log ω) / (Real.log θ : ℂ) := by
      simp only [Int.cast_zero, mul_zero, add_zero]
      field_simp [hL]
    rw [h0, inv_div, inv_div]
    field_simp [hL, h2piI]
  have hthird : ((Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∑' m : ℤ, cotPartialFracTerm (localEulerCoord θ ω s) m =
      ∑' m : ℤ, localEulerPartialFracTerm θ ω s m := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ (localEulerPartialFracTerm_eq_scale_cot hθ ω s m).symm
  rw [hlhs, mul_sub, mul_sub, hfirst, hsecond, hthird] at hcot
  exact hcot

/-- The partial-fraction series of `localEulerLogDeriv θ ω` converges locally uniformly on the
complement of the pole lattice. -/
theorem hasSumLocallyUniformlyOn_localEulerLogDeriv {θ : ℝ} (hθ : 1 < θ) {ω : ℂ} (hω : ω ≠ 0) :
    HasSumLocallyUniformlyOn (fun m s ↦ localEulerPartialFracTerm θ ω s m)
      (fun s ↦ ((Real.log θ : ℂ) / 2) - (s - localEulerPole θ ω 0)⁻¹ - localEulerLogDeriv θ ω s)
      {s : ℂ | ∀ m : ℤ, s ≠ localEulerPole θ ω m} := by
  let c : ℂ := (Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)
  have hcont : Continuous (localEulerCoord θ ω) := by
    unfold localEulerCoord
    exact ((continuous_id.mul continuous_const).sub continuous_const).div_const _
  have hopen : IsOpen {s : ℂ | ∀ m : ℤ, s ≠ localEulerPole θ ω m} := by
    have heq : {s : ℂ | ∀ m : ℤ, s ≠ localEulerPole θ ω m} =
        localEulerCoord θ ω ⁻¹' Complex.integerComplement := by
      ext s; exact (localEulerCoord_mem_integerComplement_iff hθ ω s).symm
    rw [heq]
    exact Complex.isOpen_compl_range_intCast.preimage hcont
  refine hasSumLocallyUniformlyOn_of_forall_compact hopen fun K hKU hK ↦ ?_
  have hK' : IsCompact (localEulerCoord θ ω '' K) := hK.image hcont
  obtain ⟨R, hR⟩ := hK'.exists_bound_of_continuousOn continuous_id.continuousOn
  let M : ℝ := max R 0
  have hsum_inv_sq : Summable (fun m : ℤ ↦ ((m : ℝ) ^ 2)⁻¹) := by
    refine (summable_inv_norm_sub_intCast_sq (0 : ℂ)).congr fun m ↦ ?_
    simp [sq_abs]
  have hcof : ∀ᶠ m : ℤ in cofinite, 2 * M + 1 ≤ |(m : ℝ)| := by
    let N : ℤ := ⌈2 * M + 1⌉₊ + 1
    have hmem : (Set.Icc (-N) N : Set ℤ)ᶜ ∈ cofinite :=
      mem_cofinite.mpr (by simpa only [compl_compl] using Set.finite_Icc (-N) N)
    filter_upwards [hmem] with m hm
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hm
    have hN : 2 * M + 1 ≤ (N : ℝ) := by
      have h1 : 2 * M + 1 ≤ (⌈2 * M + 1⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (N : ℝ) = (⌈2 * M + 1⌉₊ : ℝ) + 1 := by push_cast [N]; rfl
      linarith
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
    rcases hm with hlt | hgt
    · have hlt' : (m : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hgt' : (N : ℝ) < (m : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hsum : HasSumUniformlyOn (fun m s ↦ localEulerPartialFracTerm θ ω s m)
      (fun s ↦ ∑' m : ℤ, localEulerPartialFracTerm θ ω s m) K := by
    refine HasSumUniformlyOn.of_norm_le_summable_eventually
      ((hsum_inv_sq.mul_left (2 * M)).mul_left ‖c‖) ?_
    filter_upwards [hcof] with m hm s hs
    rw [localEulerPartialFracTerm_eq_scale_cot hθ ω s m, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    set z : ℂ := localEulerCoord θ ω s
    have hz : ‖z‖ ≤ M := (hR z ⟨s, hs, rfl⟩).trans (le_max_left R 0)
    have hMnn : 0 ≤ M := le_max_right R 0
    have hmpos : (0 : ℝ) < |(m : ℝ)| := by linarith
    have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hmpos
    have hhalf : |(m : ℝ)| / 2 ≤ ‖z - (m : ℂ)‖ := by
      have htri : ‖(m : ℂ)‖ - ‖z‖ ≤ ‖(m : ℂ) - z‖ := norm_sub_norm_le (m : ℂ) z
      rw [norm_sub_rev, Complex.norm_intCast] at htri
      linarith
    have hsubpos : 0 < ‖z - (m : ℂ)‖ := by linarith
    have hzm : z ≠ (m : ℂ) := sub_ne_zero.mp (norm_pos_iff.mp hsubpos)
    rw [cotPartialFracTerm_eq_div hm0 hzm, norm_div, norm_mul, Complex.norm_intCast]
    have hsq : |(m : ℝ)| ^ 2 = (m : ℝ) ^ 2 := sq_abs (m : ℝ)
    have hsqpos : 0 < (m : ℝ) ^ 2 := by rw [← hsq]; positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hsubpos hmpos) hsqpos]
    have hprod : (m : ℝ) ^ 2 / 2 ≤ ‖z - (m : ℂ)‖ * |(m : ℝ)| := by
      rw [← hsq]
      nlinarith [mul_le_mul_of_nonneg_right hhalf hmpos.le]
    nlinarith [mul_le_mul_of_nonneg_left hprod hMnn, mul_le_mul_of_nonneg_right hz hsqpos.le]
  refine hsum.congr_right fun s hs ↦ ?_
  have h := localEulerLogDeriv_eq_tsum hθ hω (hKU hs)
  rw [h]
  ring

/-! ### 3. Vertical-Line Linear Bounds for Local Euler Partial Fractions -/

/-- On any vertical line `Re s = σ ≠ 0`, the sum of norms of all partial-fraction terms
`‖(σ + it - ρ_0)⁻¹‖ + ∑'_{m ≠ 0} ‖localEulerPartialFracTerm θ ω (σ + it) m‖` grows at most
linearly in `1 + |t|`. -/
theorem exists_linear_bound_localEulerLogDeriv_terms {θ : ℝ} (hθ : 1 < θ) {ω : ℂ} (hω : ‖ω‖ = 1)
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C > (0 : ℝ), ∀ t : ℝ,
      ‖((σ : ℂ) + (t : ℂ) * Complex.I - localEulerPole θ ω 0)⁻¹‖ +
        ∑' m : ℤ, ‖localEulerPartialFracTerm θ ω ((σ : ℂ) + (t : ℂ) * Complex.I) m‖ ≤
        C * (1 + |t|) := by
  have hL : 0 < Real.log θ := Real.log_pos hθ
  set a : ℝ := -(σ * Real.log θ) / (2 * Real.pi)
  have ha : a ≠ 0 := by
    dsimp only [a]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hσ hL.ne')) (by positivity)
  obtain ⟨C₁, hC₁, hlin⟩ := exists_linear_bound_tsum_norm_cotPartialFracTerm ha
  set k : ℝ := Real.log θ / (2 * Real.pi)
  have hk_pos : 0 < k := by dsimp only [k]; positivity
  have hscale_norm : ‖(Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖ = k := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
      Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  set C₀ : ℝ := |σ|⁻¹ + k * C₁ * (|a| + |Complex.arg ω| / (2 * Real.pi) + k + 1)
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀_pos, fun t ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  set x : ℝ := (t * Real.log θ - Complex.arg ω) / (2 * Real.pi)
  have hz_eq : localEulerCoord θ ω s = (x : ℂ) + (a : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        add_zero]
      exact localEulerCoord_re (θ := θ) ω σ t
    · rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      exact localEulerCoord_im (θ := θ) hω σ t
  have h0_le : ‖(s - localEulerPole θ ω 0)⁻¹‖ ≤ |σ|⁻¹ := by
    rw [norm_inv]
    have hre : (s - localEulerPole θ ω 0).re = σ := by
      simp [s, localEulerPole_re hω 0]
    exact inv_anti₀ (abs_pos.mpr hσ) (hre ▸ Complex.abs_re_le_norm (s - localEulerPole θ ω 0))
  have hsum_le : ∑' m : ℤ, ‖localEulerPartialFracTerm θ ω s m‖ ≤
      k * C₁ * ‖(x : ℂ) + (a : ℂ) * Complex.I‖ := by
    have hrew : (fun m : ℤ ↦ ‖localEulerPartialFracTerm θ ω s m‖) =
        fun m : ℤ ↦ k * ‖cotPartialFracTerm ((x : ℂ) + (a : ℂ) * Complex.I) m‖ := by
      ext m
      rw [localEulerPartialFracTerm_eq_scale_cot hθ ω s m, norm_mul, hscale_norm, hz_eq]
    rw [hrew, tsum_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlin x) hk_pos.le
  have hz_norm : ‖(x : ℂ) + (a : ℂ) * Complex.I‖ ≤
      (|a| + |Complex.arg ω| / (2 * Real.pi) + k + 1) * (1 + |t|) := by
    have htri : ‖(x : ℂ) + (a : ℂ) * Complex.I‖ ≤ |x| + |a| := by
      calc ‖(x : ℂ) + (a : ℂ) * Complex.I‖
          ≤ ‖(x : ℂ)‖ + ‖(a : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x| + |a| := by simp
    have hx_le : |x| ≤ k * |t| + |Complex.arg ω| / (2 * Real.pi) := by
      dsimp only [x, k]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
      have h1 : |t * Real.log θ - Complex.arg ω| ≤ |t| * Real.log θ + |Complex.arg ω| := by
        calc |t * Real.log θ - Complex.arg ω|
            ≤ |t * Real.log θ| + |Complex.arg ω| := abs_sub _ _
          _ = |t| * Real.log θ + |Complex.arg ω| := by rw [abs_mul, abs_of_pos hL]
      calc |t * Real.log θ - Complex.arg ω| / (2 * Real.pi)
          ≤ (|t| * Real.log θ + |Complex.arg ω|) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = Real.log θ / (2 * Real.pi) * |t| + |Complex.arg ω| / (2 * Real.pi) := by ring
    have hA : 0 ≤ |a| + |Complex.arg ω| / (2 * Real.pi) := by positivity
    nlinarith [abs_nonneg t]
  have hterm2 : ∑' m : ℤ, ‖localEulerPartialFracTerm θ ω s m‖ ≤
      k * C₁ * (|a| + |Complex.arg ω| / (2 * Real.pi) + k + 1) * (1 + |t|) := by
    calc ∑' m : ℤ, ‖localEulerPartialFracTerm θ ω s m‖
        ≤ k * C₁ * ‖(x : ℂ) + (a : ℂ) * Complex.I‖ := hsum_le
      _ ≤ k * C₁ * ((|a| + |Complex.arg ω| / (2 * Real.pi) + k + 1) * (1 + |t|)) :=
          mul_le_mul_of_nonneg_left hz_norm (by positivity)
      _ = k * C₁ * (|a| + |Complex.arg ω| / (2 * Real.pi) + k + 1) * (1 + |t|) := by ring
  have hterm1 : ‖(s - localEulerPole θ ω 0)⁻¹‖ ≤ |σ|⁻¹ * (1 + |t|) := by
    have h1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    exact h0_le.trans (le_mul_of_one_le_right (by positivity) h1)
  dsimp only [C₀]
  linarith

/-! ### 4. Vertical-Line Integral Evaluation of Local Euler Logarithmic Derivatives -/

/-- **Vertical-line Cauchy evaluation of the local Euler logarithmic derivative**:
for `θ > 1`, `‖ω‖ = 1`, `0 < a < b`, and `Φ` holomorphic on `{s | Re s < b}` with left
half-plane inverse-square decay and `(1 + |t|) * ‖Φ (a + it)‖` integrable on `Re s = a`,
the normalized vertical integral of `Φ(s) * localEulerLogDeriv θ ω s` along `Re s = a` equals
`-∑'_{m : ℤ} Φ (localEulerPole θ ω m)`. -/
theorem verticalIntegral_localEulerLogDeriv_eq_neg_tsum {θ a b : ℝ} (hθ : 1 < θ) {ω : ℂ}
    (hω : ‖ω‖ = 1) (ha : 0 < a) (hab : a < b) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ {s : ℂ | s.re < b})
    (hdec : ∃ C > (0 : ℝ), ∀ s : ℂ, s.re ≤ a → ‖Φ s‖ ≤ C / (1 + ‖s‖ ^ 2))
    (hΦ_lin : Integrable (fun t : ℝ ↦ (1 + |t|) * ‖Φ ((a : ℂ) + (t : ℂ) * Complex.I)‖)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv θ ω ((a : ℂ) + (t : ℂ) * Complex.I) =
      -∑' m : ℤ, Φ (localEulerPole θ ω m) := by
  have hω0 : ω ≠ 0 := by intro h0; simp [h0] at hω
  have hΦ_int : Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_vertical_of_leftHalfPlane_decay hab hΦ hdec
  have hΦ_zero : ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) = 0 :=
    verticalIntegral_eq_zero_of_leftHalfPlane_decay hab hΦ hdec
  have hΦ_cauchy (m : ℤ) :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) /
          (((a : ℂ) + (t : ℂ) * Complex.I) - localEulerPole θ ω m) =
        Φ (localEulerPole θ ω m) :=
    verticalCauchyIntegral_eq_apply hab hΦ hdec (by rw [localEulerPole_re hω m]; exact ha)
  have hΦ_cauchy_int (m : ℤ) :
      Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I) /
        (((a : ℂ) + (t : ℂ) * Complex.I) - localEulerPole θ ω m)) :=
    integrable_verticalCauchy_of_leftHalfPlane_decay hab hΦ hdec
      (by rw [localEulerPole_re hω m]; exact ha)
  let G : ℤ → ℝ → ℂ := fun m t ↦
    Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
      localEulerPartialFracTerm θ ω ((a : ℂ) + (t : ℂ) * Complex.I) m
  have hG_int (m : ℤ) : Integrable (G m) := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [G]
    · have hrew : G m = fun t : ℝ ↦
          Φ ((a : ℂ) + (t : ℂ) * Complex.I) /
            (((a : ℂ) + (t : ℂ) * Complex.I) - localEulerPole θ ω m) +
          ((Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))) *
            Φ ((a : ℂ) + (t : ℂ) * Complex.I) := by
        ext t
        dsimp only [G]
        rw [localEulerPartialFracTerm_of_ne_zero _ _ _ hm, mul_add, div_eq_mul_inv]
        ring
      rw [hrew]
      exact (hΦ_cauchy_int m).add (hΦ_int.const_mul _)
  obtain ⟨C_lin, hC_lin, hlin_bd⟩ := exists_linear_bound_localEulerLogDeriv_terms hθ hω ha.ne'
  have hG_bound : Integrable (fun t : ℝ ↦ ∑' m : ℤ, ‖G m t‖) := by
    have hcont_t (m : ℤ) : Continuous fun t : ℝ ↦ ‖G m t‖ := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp only [G, localEulerPartialFracTerm_zero, mul_zero, norm_zero]; exact continuous_const
      · have hΦc : Continuous fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I) :=
          hΦ.continuousOn.comp_continuous
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ by
              change ((a : ℂ) + (t : ℂ) * Complex.I).re < b; simpa using hab
        have hne : ∀ t : ℝ, ((a : ℂ) + (t : ℂ) * Complex.I) - localEulerPole θ ω m ≠ 0 := by
          intro t h
          have := congrArg Complex.re h
          simp [localEulerPole_re hω m] at this
          linarith
        have htc : Continuous fun t : ℝ ↦
            localEulerPartialFracTerm θ ω ((a : ℂ) + (t : ℂ) * Complex.I) m := by
          simp only [localEulerPartialFracTerm_of_ne_zero _ _ _ hm]
          exact (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
            continuous_const).inv₀ hne).add continuous_const
        exact (hΦc.mul htc).norm
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ∑' m : ℤ, ‖G m t‖) volume :=
      (Measurable.tsum fun m ↦ (hcont_t m).measurable).aestronglyMeasurable
    refine (hΦ_lin.const_mul C_lin).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (tsum_nonneg fun m ↦ norm_nonneg _)]
    have hrew : (fun m : ℤ ↦ ‖G m t‖) = fun m : ℤ ↦
        ‖Φ ((a : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖localEulerPartialFracTerm θ ω ((a : ℂ) + (t : ℂ) * Complex.I) m‖ := by
      ext m; dsimp only [G]; rw [norm_mul]
    rw [hrew, tsum_mul_left]
    have hbd := hlin_bd t
    have hsum_le : ∑' m : ℤ, ‖localEulerPartialFracTerm θ ω ((a : ℂ) + (t : ℂ) * Complex.I) m‖ ≤
        C_lin * (1 + |t|) := by linarith [norm_nonneg (((a : ℂ) + (t : ℂ) * Complex.I -
          localEulerPole θ ω 0)⁻¹)]
    calc ‖Φ ((a : ℂ) + (t : ℂ) * Complex.I)‖ *
          ∑' m : ℤ, ‖localEulerPartialFracTerm θ ω ((a : ℂ) + (t : ℂ) * Complex.I) m‖
        ≤ ‖Φ ((a : ℂ) + (t : ℂ) * Complex.I)‖ * (C_lin * (1 + |t|)) :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ = C_lin * ((1 + |t|) * ‖Φ ((a : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
  have hG_summable_int : Summable (fun m : ℤ ↦ ∫ t : ℝ, ‖G m t‖) := by
    have htsum_eq : ∑' m : ℤ, ∫⁻ t : ℝ, ENNReal.ofReal ‖G m t‖ =
        ∫⁻ t : ℝ, ENNReal.ofReal (∑' m : ℤ, ‖G m t‖) := by
      rw [← lintegral_tsum fun m ↦ (hG_int m).norm.aemeasurable.ennreal_ofReal]
      refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      have hGt_sum : Summable (fun m : ℤ ↦ ‖G m t‖) :=
        ((summable_norm_localEulerPartialFracTerm hθ ω ((a : ℂ) + (t : ℂ) * Complex.I)).mul_left
          ‖Φ ((a : ℂ) + (t : ℂ) * Complex.I)‖).congr fun m ↦ by
            simp only [G, norm_mul]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ norm_nonneg _) hGt_sum).symm
    have hlt_top : (∑' m : ℤ, ENNReal.ofReal (∫ t : ℝ, ‖G m t‖)) < ⊤ := by
      have hconv : ∀ m : ℤ, ENNReal.ofReal (∫ t : ℝ, ‖G m t‖) =
          ∫⁻ t : ℝ, ENNReal.ofReal ‖G m t‖ := fun m ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (hG_int m).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp_rw [hconv, htsum_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal hG_bound
        (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.summable_toReal hlt_top.ne |>.congr fun m ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)
  have hpoint (t : ℝ) :
      Φ ((a : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv θ ω ((a : ℂ) + (t : ℂ) * Complex.I) =
        ((Real.log θ : ℂ) / 2) * Φ ((a : ℂ) + (t : ℂ) * Complex.I) -
          Φ ((a : ℂ) + (t : ℂ) * Complex.I) /
            (((a : ℂ) + (t : ℂ) * Complex.I) - localEulerPole θ ω 0) -
          ∑' m : ℤ, G m t := by
    have hne : ∀ m : ℤ, (a : ℂ) + (t : ℂ) * Complex.I ≠ localEulerPole θ ω m := by
      intro m h
      have := congrArg Complex.re h
      simp [localEulerPole_re hω m] at this
      linarith
    rw [localEulerLogDeriv_eq_tsum hθ hω0 hne, mul_sub, mul_sub, ← tsum_mul_left]
    simp only [G, div_eq_mul_inv]
    ring
  have htsum_G_int : Integrable (fun t : ℝ ↦ ∑' m : ℤ, G m t) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ∑' m : ℤ, G m t) volume :=
      AEStronglyMeasurable.tsum fun m ↦ (hG_int m).aestronglyMeasurable
    refine hG_bound.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
    exact norm_tsum_le_tsum_norm <|
      ((summable_norm_localEulerPartialFracTerm hθ ω ((a : ℂ) + (t : ℂ) * Complex.I)).mul_left
        ‖Φ ((a : ℂ) + (t : ℂ) * Complex.I)‖).congr fun m ↦ by simp only [G, norm_mul]
  have hG_eval (m : ℤ) :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, G m t =
        if m = 0 then 0 else Φ (localEulerPole θ ω m) := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [G]
    · simp only [hm, ↓reduceIte]
      have hrew : (∫ t : ℝ, G m t) =
          (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) /
            (((a : ℂ) + (t : ℂ) * Complex.I) - localEulerPole θ ω m)) +
          ((Real.log θ : ℂ) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))) *
            ∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) := by
        rw [← integral_const_mul, ← integral_add (hΦ_cauchy_int m) (hΦ_int.const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [G]
        rw [localEulerPartialFracTerm_of_ne_zero _ _ _ hm, mul_add, div_eq_mul_inv]
        ring
      rw [hrew, hΦ_zero, mul_zero, add_zero, hΦ_cauchy m]
  have hsum_phi_nz :
      Summable (fun m : ℤ ↦ if m = 0 then (0 : ℂ) else Φ (localEulerPole θ ω m)) := by
    have hsum_G : Summable (fun m : ℤ ↦ ∫ t : ℝ, G m t) :=
      Summable.of_norm_bounded hG_summable_int fun m ↦ norm_integral_le_integral_norm _
    exact (hsum_G.mul_left ((2 * Real.pi : ℝ) : ℂ)⁻¹).congr hG_eval
  have hsum_ite0 : Summable (fun m : ℤ ↦ if m = 0 then Φ (localEulerPole θ ω 0) else (0 : ℂ)) :=
    (hasSum_ite_eq 0 (Φ (localEulerPole θ ω 0))).summable
  have hsplit_int : ∫ t : ℝ,
      (((Real.log θ : ℂ) / 2) * Φ ((a : ℂ) + (t : ℂ) * Complex.I) -
        Φ ((a : ℂ) + (t : ℂ) * Complex.I) /
          (((a : ℂ) + (t : ℂ) * Complex.I) - localEulerPole θ ω 0) -
        ∑' m : ℤ, G m t) =
      ((Real.log θ : ℂ) / 2) * (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ, Φ ((a : ℂ) + (t : ℂ) * Complex.I) /
          (((a : ℂ) + (t : ℂ) * Complex.I) - localEulerPole θ ω 0)) -
        ∫ t : ℝ, ∑' m : ℤ, G m t := by
    have h1 := integral_sub
      (f := fun t : ℝ ↦ ((Real.log θ : ℂ) / 2) * Φ ((a : ℂ) + (t : ℂ) * Complex.I) -
        Φ ((a : ℂ) + (t : ℂ) * Complex.I) /
          (((a : ℂ) + (t : ℂ) * Complex.I) - localEulerPole θ ω 0))
      (g := fun t : ℝ ↦ ∑' m : ℤ, G m t)
      ((hΦ_int.const_mul ((Real.log θ : ℂ) / 2)).sub (hΦ_cauchy_int 0)) htsum_G_int
    have h2 := integral_sub
      (f := fun t : ℝ ↦ ((Real.log θ : ℂ) / 2) * Φ ((a : ℂ) + (t : ℂ) * Complex.I))
      (g := fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I) /
        (((a : ℂ) + (t : ℂ) * Complex.I) - localEulerPole θ ω 0))
      (hΦ_int.const_mul ((Real.log θ : ℂ) / 2)) (hΦ_cauchy_int 0)
    rw [h1, h2, integral_const_mul]
  simp_rw [hpoint]
  rw [hsplit_int, hΦ_zero, mul_zero, zero_sub,
    ← integral_tsum_of_summable_integral_norm hG_int hG_summable_int, mul_sub, mul_neg,
    hΦ_cauchy 0, ← tsum_mul_left]
  simp_rw [hG_eval]
  have hsplit : ∑' m : ℤ, Φ (localEulerPole θ ω m) =
      Φ (localEulerPole θ ω 0) +
        ∑' m : ℤ, (if m = 0 then (0 : ℂ) else Φ (localEulerPole θ ω m)) := by
    rw [← (hasSum_ite_eq (0 : ℤ) (Φ (localEulerPole θ ω 0))).tsum_eq,
      ← Summable.tsum_add hsum_ite0 hsum_phi_nz]
    refine tsum_congr fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [hm]
  rw [hsplit]
  ring

/-- **Mellin–Poisson bridge for local Euler factors**: for `θ > 1`, `‖ω‖ = 1`, `a > 0`, and a
`C³` compactly supported function `g : ℝ → ℂ` vanishing on `(-∞, 0]`, letting
`f x = g (Real.log x)` and `Φ = mellin f`, the normalized vertical integral of
`Φ(s) * localEulerLogDeriv θ ω s` along `Re s = a` equals both the pole sum
`-∑'_{m : ℤ} Φ (localEulerPole θ ω m)` and the one-sided geometric sum
`-(log θ) * ∑'_{k : ℕ+} ω ^ k * f (θ ^ k)`. -/
theorem verticalIntegral_localEulerLogDeriv_mellin_eq_neg_tsum {θ a : ℝ} (hθ : 1 < θ) {ω : ℂ}
    (hω : ‖ω‖ = 1) (ha : 0 < a) {g : ℝ → ℂ} (hg : ContDiff ℝ 3 g) (hsupp : HasCompactSupport g)
    (hzero : ∀ u ≤ 0, g u = 0) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, mellin (fun x ↦ g (Real.log x)) ((a : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv θ ω ((a : ℂ) + (t : ℂ) * Complex.I) =
      -∑' m : ℤ, mellin (fun x ↦ g (Real.log x)) (localEulerPole θ ω m) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, mellin (fun x ↦ g (Real.log x)) ((a : ℂ) + (t : ℂ) * Complex.I) *
          localEulerLogDeriv θ ω ((a : ℂ) + (t : ℂ) * Complex.I) =
      -(Real.log θ : ℂ) * ∑' k : ℕ+, ω ^ (k : ℕ) * g (Real.log (θ ^ (k : ℕ))) := by
  obtain ⟨hdiff, hdec3⟩ := leftHalfPlane_decay_of_compactSupport_mellin hg hsupp hzero
  have hdec2 := leftHalfPlane_sq_decay_of_compactSupport_mellin hg hsupp hzero a
  have hlin := integrable_one_add_abs_mul_norm_mellin_of_compactSupport hg hsupp hzero a
  have h1 := verticalIntegral_localEulerLogDeriv_eq_neg_tsum hθ hω ha (lt_add_one a)
    hdiff.differentiableOn hdec2 hlin
  refine ⟨h1, ?_⟩
  rw [h1]
  let f : ℝ → ℂ := fun x ↦ if 0 < x then g (Real.log x) else 0
  have hf_mellin : mellin f = mellin (fun x ↦ g (Real.log x)) := by
    ext s
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hxpos : 0 < x := hx
    simp [f, hxpos]
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (hg.continuous.comp_continuousOn
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx)).congr fun x hx ↦ by
        have hxpos : 0 < x := hx
        simp [f, hxpos]
  have hf_supp : ∀ x ≤ (1 : ℝ), f x = 0 := by
    intro x hx
    by_cases hx0 : 0 < x
    · simp only [f, hx0, ↓reduceIte]
      exact hzero _ (Real.log_nonpos hx0.le hx)
    · simp [f, hx0]
  have hf_decay : (fun u : ℝ ↦ f (Real.exp u)) =O[cocompact ℝ]
      (fun u : ℝ ↦ |u| ^ (-(2 : ℝ))) := by
    have hcomp : (fun u : ℝ ↦ f (Real.exp u)) =ᶠ[cocompact ℝ] 0 := by
      have h0 : (tsupport g)ᶜ ∈ cocompact ℝ := hsupp.isCompact.compl_mem_cocompact
      filter_upwards [h0] with u hu
      have hgu : g u = 0 := by
        by_contra hne
        exact hu (subset_tsupport g hne)
      simp [f, Real.exp_pos u, Real.log_exp, hgu]
    exact Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [hcomp] with u hu
      simp only [Pi.zero_apply] at hu
      rw [hu, norm_zero, one_mul]
      exact norm_nonneg _)
  have hmellin_decay : (fun t : ℝ ↦ mellin f ((t : ℂ) * Complex.I)) =O[
      cocompact ℝ] (fun t : ℝ ↦ |t| ^ (-(2 : ℝ))) := by
    rw [hf_mellin]
    obtain ⟨C, hC, hbd⟩ := hdec3 0
    refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    have hev : ∀ᶠ t : ℝ in cocompact ℝ, 1 ≤ |t| := by
      rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
      exact ⟨(Filter.eventually_le_atBot (-1 : ℝ)).mono fun t ht ↦ by
        rw [abs_of_nonpos (by linarith)]; linarith,
        (Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
        rw [abs_of_nonneg (by linarith)]; exact ht⟩
    filter_upwards [hev] with t ht
    have hre : ((t : ℂ) * Complex.I).re ≤ 0 := by simp
    have hnorm : ‖(t : ℂ) * Complex.I‖ = |t| := by simp
    have h1 := hbd ((t : ℂ) * Complex.I) hre
    rw [hnorm] at h1
    have hrpow : ‖|t| ^ (-(2 : ℝ))‖ = (|t| ^ 2)⁻¹ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
        show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg t),
        Real.rpow_natCast]
    rw [hrpow]
    have hden : |t| ^ 2 ≤ 2 * (1 + |t| ^ 3) := by nlinarith [sq_nonneg (|t| - 1)]
    have hpos : 0 < |t| ^ 2 := by positivity
    calc ‖mellin (fun x ↦ g (Real.log x)) ((t : ℂ) * Complex.I)‖
        ≤ C / (1 + |t| ^ 3) := h1
      _ = (2 * C) / (2 * (1 + |t| ^ 3)) := by
          field_simp [show (1 + |t| ^ 3 : ℝ) ≠ 0 by positivity]
      _ ≤ (2 * C) / (|t| ^ 2) := div_le_div_of_nonneg_left (by positivity) hpos hden
      _ = 2 * C * (|t| ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hpois := tsum_mellin_imag_eq_log_mul_tsum_pnat_of_support_Ioi_one hθ hω
    (by norm_num : (1 : ℝ) < 2) hf_cont hf_supp hf_decay hmellin_decay
  rw [hf_mellin] at hpois
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hfrhs : (∑' k : ℕ+, ω ^ (k : ℕ) * f (θ ^ (k : ℕ))) =
      ∑' k : ℕ+, ω ^ (k : ℕ) * g (Real.log (θ ^ (k : ℕ))) := by
    refine tsum_congr fun k ↦ ?_
    simp [f, pow_pos hθ0]
  rw [show (∑' m : ℤ, mellin (fun x ↦ g (Real.log x)) (localEulerPole θ ω m)) =
      ∑' m : ℤ, mellin (fun x ↦ g (Real.log x))
        ((Complex.log ω + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) / (Real.log θ : ℂ)) from rfl,
    hpois, hfrhs, neg_mul]

end TauCeti.LFunctions
