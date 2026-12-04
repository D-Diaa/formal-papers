/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics

import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Schwarz Waveform Relaxation Contraction Factors and Robin Symbols

Algebraic, real-analytic, and complex-analytic contraction factors for classical Dirichlet Schwarz
waveform relaxation (CSWR) and Robin / optimized Schwarz waveform relaxation (OSWR) applied to
one-dimensional constant-coefficient advection--diffusion--reaction (ADR) equations. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SchwarzWaveform.cswrRate`: classical SWR geometric contraction factor
  $\exp(-(\varepsilon / \nu)\sqrt{a^2 + 4\nu r})$.
* `PaperLib.SchwarzWaveform.cswrSuperlinearIntegral`,
  `PaperLib.SchwarzWaveform.cswrSuperlinearRate`: superlinear CSWR convergence factor in integral
  and `TauCeti.Real.erfc` forms.
* `PaperLib.SchwarzWaveform.adrCharDisc`, `PaperLib.SchwarzWaveform.adrCharRootPlus`,
  `PaperLib.SchwarzWaveform.adrCharRootMinus`: complex characteristic ADR discriminant and
  characteristic ODE roots.
* `PaperLib.SchwarzWaveform.robinSymbol`, `PaperLib.SchwarzWaveform.robinBandFactor`,
  `PaperLib.SchwarzWaveform.robinBandRate`, `PaperLib.SchwarzWaveform.robinGlobalFactor`,
  `PaperLib.SchwarzWaveform.robinGlobalRate`: frequency-domain Robin reflection symbol and its
  band-limited and global supremum contraction factors and rates.

## Main results

* `PaperLib.SchwarzWaveform.cswrRate_pos`, `PaperLib.SchwarzWaveform.cswrRate_le_one`,
  `PaperLib.SchwarzWaveform.cswrRate_pow`, `PaperLib.SchwarzWaveform.cswrRate_lt_one_iff`:
  positivity, nonexpansiveness, power law, and strict contraction characterization for CSWR.
* `PaperLib.SchwarzWaveform.cswrSuperlinearIntegral_eq_erfc`,
  `PaperLib.SchwarzWaveform.cswrSuperlinearRate_pos`,
  `PaperLib.SchwarzWaveform.cswrSuperlinearRate_lt_one`,
  `PaperLib.SchwarzWaveform.cswrSuperlinearRate_lt_gaussTail`,
  `PaperLib.SchwarzWaveform.tendsto_cswrSuperlinearRate_nat_mul_zero`: `erfc` identification,
  strict contraction, Gaussian-tail upper bound, and superlinear decay.
* `PaperLib.SchwarzWaveform.two_mul_nu_mul_adrCharRootPlus_sub_a`,
  `PaperLib.SchwarzWaveform.two_mul_nu_mul_adrCharRootMinus_sub_a`,
  `PaperLib.SchwarzWaveform.two_mul_nu_mul_adrCharRoot_sub_a`,
  `PaperLib.SchwarzWaveform.adrCharRootPlus_quadratic`,
  `PaperLib.SchwarzWaveform.adrCharRootMinus_quadratic`: linearized and quadratic characteristic
  ODE root identities.
* `PaperLib.SchwarzWaveform.re_sqrt_adrCharDisc_nonneg`,
  `PaperLib.SchwarzWaveform.re_sqrt_adrCharDisc_pos`,
  `PaperLib.SchwarzWaveform.norm_robinSymbol_le_one`,
  `PaperLib.SchwarzWaveform.norm_robinSymbol_lt_one`,
  `PaperLib.SchwarzWaveform.tendsto_norm_robinSymbol_atTop_one`,
  `PaperLib.SchwarzWaveform.robinGlobalFactor_eq_one`,
  `PaperLib.SchwarzWaveform.robinGlobalRate_eq_cswrRate`,
  `PaperLib.SchwarzWaveform.robinBandFactor_lt_one`,
  `PaperLib.SchwarzWaveform.robinBandRate_lt_cswrRate`,
  `PaperLib.SchwarzWaveform.robinBandRate_lt_one`,
  `PaperLib.SchwarzWaveform.robinBandRate_zero_overlap_lt_one`: global non-contraction at high
  frequencies and strict frequency-band Robin contraction (including at zero overlap).

## References

* M. J. Gander and L. Halpern, *Optimized Schwarz waveform relaxation methods for advection
  reaction diffusion problems*, SIAM J. Numer. Anal. **45** (2007), no. 2, 666--697,
  `doi:10.1137/050642137`.
* M. J. Gander, *Optimized Schwarz methods*, SIAM J. Numer. Anal. **44** (2006), no. 2, 699--731,
  `doi:10.1137/s0036142903425409`.
* M. J. Gander, F. Magoulès, and F. Nataf, *Optimized Schwarz methods without overlap for the
  Helmholtz equation*, SIAM J. Sci. Comput. **24** (2002), no. 1, 38--60,
  `doi:10.1137/s1064827501387012`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society, Providence, RI, 2010, `doi:10.1090/gsm/019`.
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Applied Mathematical Sciences **115**,
  Springer, New York, 2010, `doi:10.1007/978-1-4419-7055-8`.

## Tags

Schwarz waveform relaxation, Robin transmission, advection-diffusion-reaction, contraction factor
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace PaperLib.SchwarzWaveform

/-! ### Contraction and symbol definitions -/

/-- Classical Schwarz waveform relaxation (CSWR) geometric contraction factor
$\exp(-(\varepsilon / \nu)\sqrt{a^2 + 4\nu r})$. -/
@[expose]
def cswrRate (a ν r ε : ℝ) : ℝ :=
  Real.exp (-(ε / ν) * Real.sqrt (a ^ 2 + 4 * ν * r))

/-- Defining formula for `cswrRate`. -/
theorem cswrRate_def (a ν r ε : ℝ) :
    cswrRate a ν r ε = Real.exp (-(ε / ν) * Real.sqrt (a ^ 2 + 4 * ν * r)) := rfl

/-- At zero overlap $\varepsilon = 0$, the CSWR geometric contraction factor equals `1`. -/
@[simp, grind =]
theorem cswrRate_zero (a ν r : ℝ) : cswrRate a ν r 0 = 1 := by
  simp [cswrRate_def]

/-- Integral representation of the superlinear CSWR convergence factor
$(2 / \sqrt{\pi}) \int_{\varepsilon / \sqrt{\nu T}}^\infty e^{-s^2}\,\mathrm{d}s$. -/
@[expose]
def cswrSuperlinearIntegral (ε ν T : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ s in Set.Ioi (ε / Real.sqrt (ν * T)), Real.exp (-s ^ 2)

/-- Defining formula for `cswrSuperlinearIntegral`. -/
theorem cswrSuperlinearIntegral_def (ε ν T : ℝ) :
    cswrSuperlinearIntegral ε ν T =
      (2 / Real.sqrt Real.pi) * ∫ s in Set.Ioi (ε / Real.sqrt (ν * T)), Real.exp (-s ^ 2) := rfl

/-- Superlinear CSWR convergence factor expressed via the complementary error function
$\mathrm{erfc}(\varepsilon / \sqrt{\nu T})$. -/
@[expose]
def cswrSuperlinearRate (ε ν T : ℝ) : ℝ :=
  TauCeti.Real.erfc (ε / Real.sqrt (ν * T))

/-- Defining formula for `cswrSuperlinearRate`. -/
theorem cswrSuperlinearRate_def (ε ν T : ℝ) :
    cswrSuperlinearRate ε ν T = TauCeti.Real.erfc (ε / Real.sqrt (ν * T)) := rfl

/-- At zero overlap $\varepsilon = 0$, the superlinear CSWR factor equals `1`. -/
@[simp, grind =]
theorem cswrSuperlinearRate_zero (ν T : ℝ) : cswrSuperlinearRate 0 ν T = 1 := by
  simp [cswrSuperlinearRate_def]

/-- Complex characteristic discriminant $D(a, \nu, r, \omega) = (a^2 + 4\nu r) + 4\nu\omega i$
for the frequency-domain 1D ADR operator. -/
@[expose]
def adrCharDisc (a ν r ω : ℝ) : ℂ :=
  ((a ^ 2 + 4 * ν * r : ℝ) : ℂ) + ((4 * ν * ω : ℝ) : ℂ) * Complex.I

/-- Defining formula for `adrCharDisc`. -/
theorem adrCharDisc_def (a ν r ω : ℝ) :
    adrCharDisc a ν r ω =
      ((a ^ 2 + 4 * ν * r : ℝ) : ℂ) + ((4 * ν * ω : ℝ) : ℂ) * Complex.I := rfl

/-- Real part of the characteristic ADR discriminant. -/
@[simp, grind =]
theorem adrCharDisc_re (a ν r ω : ℝ) : (adrCharDisc a ν r ω).re = a ^ 2 + 4 * ν * r := by
  rw [adrCharDisc_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Imaginary part of the characteristic ADR discriminant. -/
@[simp, grind =]
theorem adrCharDisc_im (a ν r ω : ℝ) : (adrCharDisc a ν r ω).im = 4 * ν * ω := by
  rw [adrCharDisc_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Evaluation of the characteristic ADR discriminant at zero frequency. -/
@[simp, grind =]
theorem adrCharDisc_zero (a ν r : ℝ) :
    adrCharDisc a ν r 0 = ((a ^ 2 + 4 * ν * r : ℝ) : ℂ) := by
  simp [adrCharDisc_def]

/-- Positive-branch characteristic ODE root
$r_+(a, \nu, r, \omega) = (a + \sqrt{D(a, \nu, r, \omega)}) / (2\nu)$. -/
@[expose]
def adrCharRootPlus (a ν r ω : ℝ) : ℂ :=
  ((a : ℂ) + Complex.sqrt (adrCharDisc a ν r ω)) / ((2 * ν : ℝ) : ℂ)

/-- Defining formula for `adrCharRootPlus`. -/
theorem adrCharRootPlus_def (a ν r ω : ℝ) :
    adrCharRootPlus a ν r ω =
      ((a : ℂ) + Complex.sqrt (adrCharDisc a ν r ω)) / ((2 * ν : ℝ) : ℂ) := rfl

/-- Negative-branch characteristic ODE root
$r_-(a, \nu, r, \omega) = (a - \sqrt{D(a, \nu, r, \omega)}) / (2\nu)$. -/
@[expose]
def adrCharRootMinus (a ν r ω : ℝ) : ℂ :=
  ((a : ℂ) - Complex.sqrt (adrCharDisc a ν r ω)) / ((2 * ν : ℝ) : ℂ)

/-- Defining formula for `adrCharRootMinus`. -/
theorem adrCharRootMinus_def (a ν r ω : ℝ) :
    adrCharRootMinus a ν r ω =
      ((a : ℂ) - Complex.sqrt (adrCharDisc a ν r ω)) / ((2 * ν : ℝ) : ℂ) := rfl

/-- Robin reflection symbol
$R(a, \nu, r, \lambda, \omega) = (\sqrt{D} - \lambda) / (\sqrt{D} + \lambda)$. -/
@[expose]
def robinSymbol (a ν r lam ω : ℝ) : ℂ :=
  (Complex.sqrt (adrCharDisc a ν r ω) - (lam : ℂ)) /
    (Complex.sqrt (adrCharDisc a ν r ω) + (lam : ℂ))

/-- Defining formula for `robinSymbol`. -/
theorem robinSymbol_def (a ν r lam ω : ℝ) :
    robinSymbol a ν r lam ω =
      (Complex.sqrt (adrCharDisc a ν r ω) - (lam : ℂ)) /
        (Complex.sqrt (adrCharDisc a ν r ω) + (lam : ℂ)) := rfl

/-- Band-limited Robin reflection supremum $\sup_{|\omega| \le \Omega_{\max}} |R(\omega)|$. -/
@[expose]
def robinBandFactor (a ν r lam Ωmax : ℝ) : ℝ :=
  sSup ((fun ω : ℝ ↦ ‖robinSymbol a ν r lam ω‖) '' Set.Icc (-Ωmax) Ωmax)

/-- Defining formula for `robinBandFactor`. -/
theorem robinBandFactor_def (a ν r lam Ωmax : ℝ) :
    robinBandFactor a ν r lam Ωmax =
      sSup ((fun ω : ℝ ↦ ‖robinSymbol a ν r lam ω‖) '' Set.Icc (-Ωmax) Ωmax) := rfl

/-- At frequency cutoff $\Omega_{\max} = 0$, the band factor reduces to the zero-frequency
symbol modulus. -/
@[simp, grind =]
theorem robinBandFactor_zero (a ν r lam : ℝ) :
    robinBandFactor a ν r lam 0 = ‖robinSymbol a ν r lam 0‖ := by
  simp [robinBandFactor_def]

/-- Band-limited Robin SWR contraction rate
$C_{\mathrm{Robin}}(a, \nu, r, \lambda, \varepsilon, \Omega_{\max})$. -/
@[expose]
def robinBandRate (a ν r lam ε Ωmax : ℝ) : ℝ :=
  robinBandFactor a ν r lam Ωmax * cswrRate a ν r ε

/-- Defining formula for `robinBandRate`. -/
theorem robinBandRate_def (a ν r lam ε Ωmax : ℝ) :
    robinBandRate a ν r lam ε Ωmax = robinBandFactor a ν r lam Ωmax * cswrRate a ν r ε := rfl

/-- At zero overlap $\varepsilon = 0$, the band-limited Robin rate reduces to
`robinBandFactor`. -/
@[simp, grind =]
theorem robinBandRate_zero (a ν r lam Ωmax : ℝ) :
    robinBandRate a ν r lam 0 Ωmax = robinBandFactor a ν r lam Ωmax := by
  simp [robinBandRate_def]

/-- Global frequency supremum $\sup_{\omega \in \mathbb{R}} |R(a, \nu, r, \lambda, \omega)|$. -/
@[expose]
def robinGlobalFactor (a ν r lam : ℝ) : ℝ :=
  sSup (Set.range fun ω : ℝ ↦ ‖robinSymbol a ν r lam ω‖)

/-- Defining formula for `robinGlobalFactor`. -/
theorem robinGlobalFactor_def (a ν r lam : ℝ) :
    robinGlobalFactor a ν r lam = sSup (Set.range fun ω : ℝ ↦ ‖robinSymbol a ν r lam ω‖) := rfl

/-- Global Robin SWR contraction rate
$S_{\mathrm{global}}(a, \nu, r, \lambda)\, C_{\mathrm{CSWR}}(a, \nu, r, \varepsilon)$. -/
@[expose]
def robinGlobalRate (a ν r lam ε : ℝ) : ℝ :=
  robinGlobalFactor a ν r lam * cswrRate a ν r ε

/-- Defining formula for `robinGlobalRate`. -/
theorem robinGlobalRate_def (a ν r lam ε : ℝ) :
    robinGlobalRate a ν r lam ε = robinGlobalFactor a ν r lam * cswrRate a ν r ε := rfl

/-- At zero overlap $\varepsilon = 0$, the global Robin rate reduces to `robinGlobalFactor`. -/
@[simp, grind =]
theorem robinGlobalRate_zero (a ν r lam : ℝ) :
    robinGlobalRate a ν r lam 0 = robinGlobalFactor a ν r lam := by
  simp [robinGlobalRate_def]

/-! ### CSWR and superlinear `erfc` properties -/

/-- Strict positivity of the CSWR geometric contraction factor. -/
theorem cswrRate_pos (a ν r ε : ℝ) : 0 < cswrRate a ν r ε := by
  rw [cswrRate_def]
  exact Real.exp_pos _

/-- Nonexpansiveness `cswrRate a ν r ε ≤ 1` for `ν > 0` and `ε ≥ 0`. -/
theorem cswrRate_le_one (a r : ℝ) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε) :
    cswrRate a ν r ε ≤ 1 := by
  rw [cswrRate_def, Real.exp_le_one_iff, neg_mul, neg_nonpos]
  exact mul_nonneg (div_nonneg hε hν.le) (Real.sqrt_nonneg _)

/-- Multiplicative iteration law `cswrRate a ν r ε ^ k = cswrRate a ν r (k * ε)`. -/
theorem cswrRate_pow (a ν r ε : ℝ) (k : ℕ) :
    cswrRate a ν r ε ^ k = cswrRate a ν r ((k : ℝ) * ε) := by
  rw [cswrRate_def, cswrRate_def, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Characterization of strict CSWR geometric contraction: for `ν > 0`, `ε ≥ 0`, and
`0 ≤ a ^ 2 + 4 * ν * r`, `cswrRate a ν r ε < 1` holds iff `0 < ε` and `0 < a ^ 2 + 4 * ν * r`. -/
theorem cswrRate_lt_one_iff {a ν r ε : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε)
    (hdisc : 0 ≤ a ^ 2 + 4 * ν * r) :
    cswrRate a ν r ε < 1 ↔ 0 < ε ∧ 0 < a ^ 2 + 4 * ν * r := by
  rw [cswrRate_def, Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
  constructor
  · intro h
    rcases mul_pos_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · refine ⟨(div_pos_iff_of_pos_right hν).mp h1, ?_⟩
      exact lt_of_le_of_ne hdisc (fun h0 ↦ by simp [← h0] at h2)
    · exact absurd h1 (div_nonneg hε hν.le).not_gt
  · rintro ⟨hε_pos, hdisc_pos⟩
    exact mul_pos (div_pos hε_pos hν) (Real.sqrt_pos.mpr hdisc_pos)

/-- Identification of the integral superlinear CSWR factor with `TauCeti.Real.erfc`. -/
@[simp, grind =]
theorem cswrSuperlinearIntegral_eq_erfc (ε ν T : ℝ) :
    cswrSuperlinearIntegral ε ν T = cswrSuperlinearRate ε ν T := by
  rw [cswrSuperlinearIntegral_def, cswrSuperlinearRate_def, TauCeti.Real.integral_Ioi_exp_neg_sq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- Strict positivity of `cswrSuperlinearRate`. -/
theorem cswrSuperlinearRate_pos (ε ν T : ℝ) : 0 < cswrSuperlinearRate ε ν T :=
  TauCeti.Real.erfc_pos _

/-- Strict contraction `cswrSuperlinearRate ε ν T < 1` for positive `ε`, `ν`, and `T`. -/
theorem cswrSuperlinearRate_lt_one {ε ν T : ℝ} (hε : 0 < ε) (hν : 0 < ν) (hT : 0 < T) :
    cswrSuperlinearRate ε ν T < 1 := by
  have hz : 0 < ε / Real.sqrt (ν * T) := div_pos hε (Real.sqrt_pos.mpr (mul_pos hν hT))
  rw [cswrSuperlinearRate_def, ← TauCeti.Real.erfc_zero]
  exact TauCeti.Real.strictAnti_erfc hz

/-- Gaussian-tail upper bound on the superlinear CSWR factor for `ε > 0`, `ν > 0`, `T > 0`. -/
theorem cswrSuperlinearRate_lt_gaussTail {ε ν T : ℝ} (hε : 0 < ε) (hν : 0 < ν) (hT : 0 < T) :
    cswrSuperlinearRate ε ν T <
      (Real.sqrt (ν * T) / (Real.sqrt Real.pi * ε)) * Real.exp (-(ε ^ 2) / (ν * T)) := by
  have hνT : 0 < ν * T := mul_pos hν hT
  have hz : 0 < ε / Real.sqrt (ν * T) := div_pos hε (Real.sqrt_pos.mpr hνT)
  have h := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hz
  simp only [mul_zero, zero_add, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_one, pow_zero,
    TauCeti.Real.erfcAsympCoeff_zero, div_one, mul_one] at h
  rw [cswrSuperlinearRate_def]
  refine h.trans_eq ?_
  have hsq : (Real.sqrt (ν * T)) ^ 2 = ν * T := Real.sq_sqrt hνT.le
  rw [div_pow, hsq, show -(ε ^ 2 / (ν * T)) = -(ε ^ 2) / (ν * T) by ring]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi, hε.ne', (Real.sqrt_pos.mpr hνT).ne']

/-- Superlinear convergence `cswrSuperlinearRate (k * ε) ν T → 0` as `k → ∞` for `ε, ν, T > 0`. -/
theorem tendsto_cswrSuperlinearRate_nat_mul_zero {ε ν T : ℝ} (hε : 0 < ε) (hν : 0 < ν)
    (hT : 0 < T) :
    Tendsto (fun k : ℕ ↦ cswrSuperlinearRate ((k : ℝ) * ε) ν T) atTop (𝓝 0) := by
  have hc : 0 < ε / Real.sqrt (ν * T) := div_pos hε (Real.sqrt_pos.mpr (mul_pos hν hT))
  have harg : Tendsto (fun k : ℕ ↦ ((k : ℝ) * ε) / Real.sqrt (ν * T)) atTop atTop := by
    simpa [mul_div_assoc] using tendsto_natCast_atTop_atTop.atTop_mul_const hc
  exact (TauCeti.Real.tendsto_erfc_atTop.comp harg).congr
    (fun k ↦ (cswrSuperlinearRate_def ((k : ℝ) * ε) ν T).symm)

/-! ### Characteristic ODE identities and Robin frequency-band contraction -/

private lemma sq_complex_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simp [Complex.sqrt]

private lemma re_complex_sqrt (z : ℂ) : (Complex.sqrt z).re = Real.sqrt ((‖z‖ + z.re) / 2) :=
  Complex.cpow_inv_two_re z

private lemma adr_quadratic_of_two_mul_sq {a ν r ω : ℝ} {z : ℂ} (hν : ν ≠ 0)
    (hz : (2 * (ν : ℂ) * z - (a : ℂ)) ^ 2 = adrCharDisc a ν r ω) :
    -(ν : ℂ) * z ^ 2 + (a : ℂ) * z + ((r : ℂ) + (ω : ℂ) * Complex.I) = 0 := by
  have h4ν : (4 * (ν : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hν)
  apply mul_left_cancel₀ h4ν
  rw [mul_zero]
  have hdisc : adrCharDisc a ν r ω =
      (a : ℂ) ^ 2 + 4 * (ν : ℂ) * ((r : ℂ) + (ω : ℂ) * Complex.I) := by
    rw [adrCharDisc_def]; push_cast; ring
  linear_combination -hz - hdisc

/-- Linearized root identity `2 * ν * adrCharRootPlus - a = √D` for `ν ≠ 0`. -/
theorem two_mul_nu_mul_adrCharRootPlus_sub_a (a r ω : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    2 * (ν : ℂ) * adrCharRootPlus a ν r ω - (a : ℂ) = Complex.sqrt (adrCharDisc a ν r ω) := by
  rw [adrCharRootPlus_def]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hν]
  ring

/-- Linearized root identity `2 * ν * adrCharRootMinus - a = -√D` for `ν ≠ 0`. -/
theorem two_mul_nu_mul_adrCharRootMinus_sub_a (a r ω : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    2 * (ν : ℂ) * adrCharRootMinus a ν r ω - (a : ℂ) = -Complex.sqrt (adrCharDisc a ν r ω) := by
  rw [adrCharRootMinus_def]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hν]
  ring

/-- Joint linearized characteristic root identities `2 * ν * r_± - a = ± √D` for `ν ≠ 0`. -/
theorem two_mul_nu_mul_adrCharRoot_sub_a (a r ω : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    2 * (ν : ℂ) * adrCharRootPlus a ν r ω - (a : ℂ) = Complex.sqrt (adrCharDisc a ν r ω) ∧
      2 * (ν : ℂ) * adrCharRootMinus a ν r ω - (a : ℂ) = -Complex.sqrt (adrCharDisc a ν r ω) :=
  ⟨two_mul_nu_mul_adrCharRootPlus_sub_a a r ω hν,
    two_mul_nu_mul_adrCharRootMinus_sub_a a r ω hν⟩

/-- Characteristic quadratic equation for `adrCharRootPlus` when `ν ≠ 0`. -/
theorem adrCharRootPlus_quadratic (a r ω : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    -(ν : ℂ) * adrCharRootPlus a ν r ω ^ 2 + (a : ℂ) * adrCharRootPlus a ν r ω +
      ((r : ℂ) + (ω : ℂ) * Complex.I) = 0 := by
  refine adr_quadratic_of_two_mul_sq hν ?_
  rw [two_mul_nu_mul_adrCharRootPlus_sub_a a r ω hν, sq_complex_sqrt]

/-- Characteristic quadratic equation for `adrCharRootMinus` when `ν ≠ 0`. -/
theorem adrCharRootMinus_quadratic (a r ω : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    -(ν : ℂ) * adrCharRootMinus a ν r ω ^ 2 + (a : ℂ) * adrCharRootMinus a ν r ω +
      ((r : ℂ) + (ω : ℂ) * Complex.I) = 0 := by
  refine adr_quadratic_of_two_mul_sq hν ?_
  rw [two_mul_nu_mul_adrCharRootMinus_sub_a a r ω hν, neg_sq, sq_complex_sqrt]

/-- Unconditional nonnegativity of the real part `(Complex.sqrt (adrCharDisc a ν r ω)).re`. -/
theorem re_sqrt_adrCharDisc_nonneg (a ν r ω : ℝ) :
    0 ≤ (Complex.sqrt (adrCharDisc a ν r ω)).re := by
  rw [re_complex_sqrt]
  exact Real.sqrt_nonneg _

/-- Strict positivity of `(Complex.sqrt (adrCharDisc a ν r ω)).re` whenever either
`0 < a ^ 2 + 4 * ν * r` or both `ν ≠ 0` and `ω ≠ 0`. -/
theorem re_sqrt_adrCharDisc_pos {a ν r ω : ℝ}
    (h : 0 < a ^ 2 + 4 * ν * r ∨ (ν ≠ 0 ∧ ω ≠ 0)) :
    0 < (Complex.sqrt (adrCharDisc a ν r ω)).re := by
  let z : ℂ := adrCharDisc a ν r ω
  rw [re_complex_sqrt, Real.sqrt_pos]
  refine div_pos ?_ two_pos
  rcases h with hdisc | ⟨hν, hω⟩
  · have hz_re : 0 < z.re := by simpa [z] using hdisc
    linarith [Complex.re_le_norm z]
  · have hz_im : z.im ≠ 0 := by
      simp [z, mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hν) hω]
    have hsq : z.re ^ 2 < ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
      linarith [sq_pos_iff.mpr hz_im]
    linarith [(abs_lt_of_sq_lt_sq' hsq (norm_nonneg z)).1]

private lemma norm_add_ofReal_pos {z : ℂ} {lam : ℝ} (hlam : 0 < lam) (hz : 0 ≤ z.re) :
    0 < ‖z + (lam : ℂ)‖ :=
  norm_pos_iff.mpr fun h0 ↦ by
    have := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith

private lemma norm_add_ofReal_sq_sub_norm_sub_ofReal_sq (z : ℂ) (lam : ℝ) :
    ‖z + (lam : ℂ)‖ ^ 2 - ‖z - (lam : ℂ)‖ ^ 2 = 4 * lam * z.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero,
    Complex.sub_re, Complex.sub_im, sub_zero]
  ring

private lemma norm_sub_div_add_ofReal_le_one {z : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (hz : 0 ≤ z.re) :
    ‖(z - (lam : ℂ)) / (z + (lam : ℂ))‖ ≤ 1 := by
  have hden_pos : 0 < ‖z + (lam : ℂ)‖ := norm_add_ofReal_pos hlam hz
  rw [norm_div, div_le_one hden_pos]
  have hdiff : 0 ≤ ‖z + (lam : ℂ)‖ ^ 2 - ‖z - (lam : ℂ)‖ ^ 2 := by
    rw [norm_add_ofReal_sq_sub_norm_sub_ofReal_sq]
    positivity
  nlinarith [norm_nonneg (z - (lam : ℂ)), hden_pos]

private lemma norm_sub_div_add_ofReal_lt_one {z : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (hz : 0 < z.re) :
    ‖(z - (lam : ℂ)) / (z + (lam : ℂ))‖ < 1 := by
  have hden_pos : 0 < ‖z + (lam : ℂ)‖ := norm_add_ofReal_pos hlam hz.le
  rw [norm_div, div_lt_one hden_pos]
  have hdiff : 0 < ‖z + (lam : ℂ)‖ ^ 2 - ‖z - (lam : ℂ)‖ ^ 2 := by
    rw [norm_add_ofReal_sq_sub_norm_sub_ofReal_sq]
    positivity
  nlinarith [norm_nonneg (z - (lam : ℂ)), hden_pos]

/-- Nonexpansiveness `‖robinSymbol a ν r lam ω‖ ≤ 1` whenever `0 < lam`. -/
theorem norm_robinSymbol_le_one (a ν r ω : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖robinSymbol a ν r lam ω‖ ≤ 1 := by
  rw [robinSymbol_def]
  exact norm_sub_div_add_ofReal_le_one hlam (re_sqrt_adrCharDisc_nonneg a ν r ω)

/-- Pointwise strict contraction `‖robinSymbol a ν r lam ω‖ < 1` for `0 < ν`, `0 < lam`, and
either `0 < a ^ 2 + 4 * ν * r` or `ω ≠ 0`. -/
theorem norm_robinSymbol_lt_one {a ν r lam ω : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (h : 0 < a ^ 2 + 4 * ν * r ∨ ω ≠ 0) :
    ‖robinSymbol a ν r lam ω‖ < 1 := by
  rw [robinSymbol_def]
  refine norm_sub_div_add_ofReal_lt_one hlam (re_sqrt_adrCharDisc_pos ?_)
  exact h.imp id (fun hω ↦ ⟨hν.ne', hω⟩)

/-- High-frequency asymptotics `‖robinSymbol a ν r lam ω‖ → 1` as `ω → +∞` for `ν, lam > 0`. -/
theorem tendsto_norm_robinSymbol_atTop_one (a r : ℝ) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    Tendsto (fun ω : ℝ ↦ ‖robinSymbol a ν r lam ω‖) atTop (𝓝 1) := by
  let s : ℝ → ℂ := fun ω ↦ Complex.sqrt (adrCharDisc a ν r ω)
  -- Step 1: `‖√(D(ω))‖ → +∞` as `ω → +∞` via the imaginary part `4 * ν * ω`.
  have hs_top : Tendsto (fun ω : ℝ ↦ ‖s ω‖) atTop atTop := by
    rw [tendsto_atTop]
    intro M
    rw [eventually_atTop]
    refine ⟨max 0 (M ^ 2 / (4 * ν)), fun ω hω ↦ ?_⟩
    have hω0 : 0 ≤ ω := (le_max_left 0 _).trans hω
    have hM2 : M ^ 2 ≤ 4 * ν * ω :=
      (div_le_iff₀' (mul_pos (by norm_num) hν)).mp ((le_max_right 0 _).trans hω)
    have him : |(adrCharDisc a ν r ω).im| ≤ ‖adrCharDisc a ν r ω‖ := Complex.abs_im_le_norm _
    have him_eq : |(adrCharDisc a ν r ω).im| = 4 * ν * ω := by
      rw [adrCharDisc_im, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hν.le) hω0)]
    have hsq : M ^ 2 ≤ ‖s ω‖ ^ 2 := by
      rw [← norm_pow, sq_complex_sqrt]
      linarith
    nlinarith [norm_nonneg (s ω)]
  -- Step 2: Sandwich `‖robinSymbol ... ω‖` between `1 - 2 * lam / (‖s ω‖ + lam)` and `1`.
  have hlow_tend : Tendsto (fun ω : ℝ ↦ 1 - 2 * lam / (‖s ω‖ + lam)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun ω : ℝ ↦ 2 * lam / (‖s ω‖ + lam)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hs_top.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_
    (Eventually.of_forall fun ω ↦ norm_robinSymbol_le_one a ν r ω hlam)
  filter_upwards [hs_top.eventually_ge_atTop lam] with ω hω
  have hden_pos : 0 < ‖s ω + (lam : ℂ)‖ :=
    norm_add_ofReal_pos hlam (re_sqrt_adrCharDisc_nonneg a ν r ω)
  have htri_low : ‖s ω‖ - lam ≤ ‖s ω - (lam : ℂ)‖ := by
    have h := norm_sub_norm_le (s ω) (lam : ℂ)
    rwa [Complex.norm_of_nonneg hlam.le] at h
  have htri_up : ‖s ω + (lam : ℂ)‖ ≤ ‖s ω‖ + lam := by
    have h := norm_add_le (s ω) (lam : ℂ)
    rwa [Complex.norm_of_nonneg hlam.le] at h
  have h_sum_pos : 0 < ‖s ω‖ + lam := by positivity
  rw [robinSymbol_def, norm_div]
  have h1 : (‖s ω‖ - lam) / (‖s ω‖ + lam) = 1 - 2 * lam / (‖s ω‖ + lam) := by
    field_simp [h_sum_pos.ne']; ring
  rw [← h1]
  exact div_le_div₀ (by linarith) htri_low hden_pos htri_up

/-- Refutation of global strict contraction across all frequencies `ω ∈ ℝ`: for `ν > 0` and
`lam > 0`, the global supremum `robinGlobalFactor a ν r lam` equals `1`. -/
theorem robinGlobalFactor_eq_one (a r : ℝ) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    robinGlobalFactor a ν r lam = 1 := by
  let S : Set ℝ := Set.range fun ω : ℝ ↦ ‖robinSymbol a ν r lam ω‖
  have hne : S.Nonempty := ⟨‖robinSymbol a ν r lam 0‖, 0, rfl⟩
  have hbdd : BddAbove S := ⟨1, fun y ⟨ω, hy⟩ ↦ hy ▸ norm_robinSymbol_le_one a ν r ω hlam⟩
  refine le_antisymm (csSup_le hne fun y ⟨ω, hy⟩ ↦ hy ▸ norm_robinSymbol_le_one a ν r ω hlam) ?_
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨ω, hω⟩ := ((tendsto_norm_robinSymbol_atTop_one a r hν hlam).eventually
    (Ioi_mem_nhds hb)).exists
  exact hω.trans_le (le_csSup hbdd ⟨ω, rfl⟩)

/-- Consequently, the global Robin rate `robinGlobalRate a ν r lam ε` collapses to the CSWR rate
`cswrRate a ν r ε` for all `ν > 0` and `lam > 0`. -/
theorem robinGlobalRate_eq_cswrRate (a r ε : ℝ) {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    robinGlobalRate a ν r lam ε = cswrRate a ν r ε := by
  rw [robinGlobalRate_def, robinGlobalFactor_eq_one a r hν hlam, one_mul]

/-- Nonnegativity of `robinBandFactor`. -/
theorem robinBandFactor_nonneg (a ν r lam Ωmax : ℝ) :
    0 ≤ robinBandFactor a ν r lam Ωmax := by
  rw [robinBandFactor_def]
  exact Real.sSup_nonneg fun y ⟨ω, _, hy⟩ ↦ hy ▸ norm_nonneg _

/-- Nonnegativity of `robinBandRate`. -/
theorem robinBandRate_nonneg (a ν r lam ε Ωmax : ℝ) :
    0 ≤ robinBandRate a ν r lam ε Ωmax :=
  mul_nonneg (robinBandFactor_nonneg a ν r lam Ωmax) (cswrRate_pos a ν r ε).le

/-- Strict frequency-band Robin contraction `robinBandFactor a ν r lam Ωmax < 1` whenever
`0 < ν`, `0 < lam`, `0 < a ^ 2 + 4 * ν * r`, and `0 ≤ Ωmax`. -/
theorem robinBandFactor_lt_one {a ν r lam Ωmax : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hdisc : 0 < a ^ 2 + 4 * ν * r) (hΩ : 0 ≤ Ωmax) :
    robinBandFactor a ν r lam Ωmax < 1 := by
  let f : ℝ → ℝ := fun ω ↦ ‖robinSymbol a ν r lam ω‖
  -- Step 1: Establish continuity of `ω ↦ ‖robinSymbol a ν r lam ω‖` on `[-Ωmax, Ωmax]`.
  have hdisc_cont : Continuous (fun ω : ℝ ↦ adrCharDisc a ν r ω) := by
    simp only [adrCharDisc_def]
    fun_prop
  have hsqrt_cont : Continuous (fun ω : ℝ ↦ Complex.sqrt (adrCharDisc a ν r ω)) :=
    continuous_iff_continuousAt.mpr fun ω ↦
      (Complex.continuousAt_sqrt (Or.inl (by simp [hdisc.le]))).comp hdisc_cont.continuousAt
  have hcont : Continuous f := by
    simp only [f, robinSymbol_def]
    exact Continuous.norm (Continuous.div (hsqrt_cont.sub continuous_const)
      (hsqrt_cont.add continuous_const) fun ω ↦
        (norm_pos_iff.mp (norm_add_ofReal_pos hlam (re_sqrt_adrCharDisc_nonneg a ν r ω))))
  -- Step 2: Attain the maximum on the nonempty compact band `[-Ωmax, Ωmax]` and apply `< 1`.
  have hne : (Set.Icc (-Ωmax) Ωmax).Nonempty := ⟨0, neg_nonpos.mpr hΩ, hΩ⟩
  obtain ⟨ω₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have him_ne : (f '' Set.Icc (-Ωmax) Ωmax).Nonempty := ⟨f 0, 0, ⟨neg_nonpos.mpr hΩ, hΩ⟩, rfl⟩
  have hle : robinBandFactor a ν r lam Ωmax ≤ f ω₀ := by
    rw [robinBandFactor_def]
    exact csSup_le him_ne fun y ⟨ω, hω, hy⟩ ↦ hy ▸ hmax hω
  exact hle.trans_lt (norm_robinSymbol_lt_one hν hlam (Or.inl hdisc))

/-- Strict improvement of the band-limited Robin rate over CSWR for every `ε : ℝ` (in particular
for physical overlap `0 ≤ ε`): `robinBandRate a ν r lam ε Ωmax < cswrRate a ν r ε`. -/
theorem robinBandRate_lt_cswrRate (ε : ℝ) {a ν r lam Ωmax : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hdisc : 0 < a ^ 2 + 4 * ν * r) (hΩ : 0 ≤ Ωmax) :
    robinBandRate a ν r lam ε Ωmax < cswrRate a ν r ε := by
  rw [robinBandRate_def]
  simpa using mul_lt_mul_of_pos_right (robinBandFactor_lt_one hν hlam hdisc hΩ)
    (cswrRate_pos a ν r ε)

/-- Strict contraction of the band-limited Robin rate `robinBandRate < 1` for `ε ≥ 0`. -/
theorem robinBandRate_lt_one {a ν r lam ε Ωmax : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hdisc : 0 < a ^ 2 + 4 * ν * r) (hε : 0 ≤ ε) (hΩ : 0 ≤ Ωmax) :
    robinBandRate a ν r lam ε Ωmax < 1 :=
  (robinBandRate_lt_cswrRate ε hν hlam hdisc hΩ).trans_le (cswrRate_le_one a r hν hε)

/-- Strict contraction of the band-limited Robin rate even at zero overlap `ε = 0`. -/
theorem robinBandRate_zero_overlap_lt_one {a ν r lam Ωmax : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (hdisc : 0 < a ^ 2 + 4 * ν * r) (hΩ : 0 ≤ Ωmax) :
    robinBandRate a ν r lam 0 Ωmax < 1 :=
  (robinBandRate_lt_cswrRate 0 hν hlam hdisc hΩ).trans_eq (cswrRate_zero a ν r)

end PaperLib.SchwarzWaveform

end
