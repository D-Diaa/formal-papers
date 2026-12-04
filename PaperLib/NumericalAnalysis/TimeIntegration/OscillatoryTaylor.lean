/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.NumericalAnalysis.TimeIntegration.FilteredTrigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Taylor Quadrature and Remainder Bounds for Oscillatory Monomial-Exponential Integrals

This module develops complex oscillatory quadrature theory for monomial-exponential integrals
`∫ ξ in 0..τ, ξ ^ q * exp (i * ω * ξ)`, truncated degree-`(r + 1)` Taylor approximations,
resonance-split oscillatory quadrature, and exponential-Euler / `sinc ^ 2` Fourier stabilizing
filters. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `NumericalAnalysis.oscMonomialIntegral`: the oscillatory monomial-exponential integral
  `I_q(ω, τ) = ∫ ξ in (0 : ℝ)..τ, (ξ : ℂ) ^ q * Complex.exp (Complex.I * ω * ξ)`.
- `NumericalAnalysis.oscMonomialTaylor`: the truncated degree-`(r + 1)` Taylor quadrature
  `T_{q,r}(ω, τ)` of `oscMonomialIntegral q ω τ`.
- `NumericalAnalysis.oscResonanceSplitTaylor`: the resonance-split oscillatory quadrature
  integrating the dominant frequency `ω_dom` exactly and Taylor-expanding the low-frequency factor
  `exp (i * ω_low * ξ)`.
- `NumericalAnalysis.expImagFilter`: the exponential-Euler Fourier stabilizing filter
  `(1 - exp (-i * x)) / (i * x)` (normalized to `1` at `x = 0`).
- `NumericalAnalysis.sincSqFilter`: the squared-sinc Fourier stabilizing filter `Real.sinc x ^ 2`.

## Main results

- `NumericalAnalysis.oscMonomialIntegral_eq_exp_mul_phiSeries`,
  `NumericalAnalysis.oscMonomialIntegral_zero_deg_eq_phiSeries`,
  `NumericalAnalysis.oscMonomialIntegral_eq_closedForm`: closed-form representations via entire
  `φ`-functions (`NumericalAnalysis.phiSeries`) and polynomial-exponential sums.
- `NumericalAnalysis.norm_exp_I_mul_ofReal_sub_taylor_le`,
  `NumericalAnalysis.norm_oscMonomialIntegral_sub_taylor_of_le`,
  `NumericalAnalysis.norm_oscMonomialIntegral_sub_taylor_nat_le`,
  `NumericalAnalysis.norm_oscMonomialIntegral_sub_taylor_nat_le_mul`,
  `NumericalAnalysis.norm_oscMonomialIntegral_sub_taylor_of_lt_of_abs_le_one`,
  `NumericalAnalysis.norm_oscMonomialIntegral_sub_resonanceSplitTaylor_le`: sharp purely imaginary
  exponential Taylor remainder, full-Taylor oscillatory quadrature error, high-degree truncation
  bound, and uniform-in-dominant-frequency resonance-split remainder bounds.
- `NumericalAnalysis.norm_expImagFilter_sub_one_le_half_abs`,
  `NumericalAnalysis.norm_expImagFilter_sub_one_le`, `NumericalAnalysis.norm_expImagFilter_mul_le`,
  `NumericalAnalysis.expImagFilter_mul_pi_norm_eq_two`,
  `NumericalAnalysis.abs_sincSqFilter_sub_one_le_sq_div_three`,
  `NumericalAnalysis.abs_sincSqFilter_sub_one_le`, `NumericalAnalysis.sq_mul_sincSqFilter`,
  `NumericalAnalysis.abs_sq_mul_sincSqFilter_le`,
  `NumericalAnalysis.pi_sq_mul_sincSqFilter_half_pi`: consistency, stability, and sharpness
  identities for exponential-Euler and squared-sinc stabilizing filters.

## References

- A. Iserles and S. P. Nørsett, *On Quadrature Methods for Highly Oscillatory Integrals and Their
  Implementation*, BIT Numerical Mathematics **44** (2004), no. 4, 755–772,
  doi:10.1007/s10543-004-5243-3.
- A. Iserles and S. P. Nørsett, *Efficient quadrature of highly oscillatory integrals using
  derivatives*, Proceedings of the Royal Society A **461** (2005), 1383–1399,
  doi:10.1098/rspa.2004.1401.
- M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010), 209–286,
  doi:10.1017/s0962492910000048.
- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer Series in Computational Mathematics
  **31**, Springer-Verlag, Berlin, 2002, doi:10.1007/978-3-662-05018-7.
- A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*, Cambridge Texts
  in Applied Mathematics, Cambridge University Press, 2008, doi:10.1017/cbo9780511995569.

## Tags

oscillatory quadrature, Taylor remainder, resonance splitting, exponential integrator, filter
-/

public section

open MeasureTheory

namespace NumericalAnalysis

/-! ### 1. Oscillatory Monomial-Exponential Integrals and Truncated Taylor Quadrature -/

section OscillatoryMonomial

/-- Oscillatory monomial-exponential integral
$I_q(\omega, \tau) = \int_0^\tau \xi^q \exp(i \omega \xi)\,d\xi$ for monomial degree
$q \in \mathbb{N}$, real frequency $\omega \in \mathbb{R}$, and real step $\tau \in \mathbb{R}$. -/
@[expose] noncomputable def oscMonomialIntegral (q : ℕ) (ω τ : ℝ) : ℂ :=
  ∫ ξ in (0 : ℝ)..τ, (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ))

/-- Definitional formula for `oscMonomialIntegral`. -/
theorem oscMonomialIntegral_def (q : ℕ) (ω τ : ℝ) :
    oscMonomialIntegral q ω τ =
      ∫ ξ in (0 : ℝ)..τ, (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)) :=
  rfl

private theorem abs_intervalIntegral_abs_pow_le_of_le {a : ℝ} (ha : 0 ≤ a) (g : ℝ → ℂ) (C : ℝ)
    (m : ℕ) (hg_cont : Continuous g)
    (hg_bound : ∀ ξ ∈ Set.Icc (0 : ℝ) a, ‖g ξ‖ ≤ C * |ξ| ^ m) :
    ‖∫ ξ in (0 : ℝ)..a, g ξ‖ ≤ C * a ^ (m + 1) / (m + 1 : ℝ) := by
  have hint_norm : IntervalIntegrable (fun ξ ↦ ‖g ξ‖) volume 0 a :=
    hg_cont.norm.intervalIntegrable 0 a
  have hint_rhs : IntervalIntegrable (fun ξ : ℝ ↦ C * ξ ^ m) volume 0 a :=
    ((continuous_pow m).const_mul C).intervalIntegrable 0 a
  calc ‖∫ ξ in (0 : ℝ)..a, g ξ‖
      ≤ ∫ ξ in (0 : ℝ)..a, ‖g ξ‖ := intervalIntegral.norm_integral_le_integral_norm ha
    _ ≤ ∫ ξ in (0 : ℝ)..a, C * ξ ^ m := by
        refine intervalIntegral.integral_mono_on ha hint_norm hint_rhs fun ξ hξ ↦ ?_
        simpa [abs_of_nonneg hξ.1] using hg_bound ξ hξ
    _ = C * ∫ ξ in (0 : ℝ)..a, ξ ^ m := intervalIntegral.integral_const_mul C _
    _ = C * ((a ^ (m + 1) - (0 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1)) := by
        rw [integral_pow m]
    _ = C * a ^ (m + 1) / (m + 1 : ℝ) := by
        rw [zero_pow (Nat.succ_ne_zero m), sub_zero, mul_div_assoc]

private theorem norm_intervalIntegral_le_abs_pow (τ : ℝ) (g : ℝ → ℂ) (C : ℝ) (m : ℕ)
    (hg_cont : Continuous g) (hg_bound : ∀ ξ : ℝ, ‖g ξ‖ ≤ C * |ξ| ^ m) :
    ‖∫ ξ in (0 : ℝ)..τ, g ξ‖ ≤ C * |τ| ^ (m + 1) / (m + 1 : ℝ) := by
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    exact abs_intervalIntegral_abs_pow_le_of_le hτ g C m hg_cont fun ξ _ ↦ hg_bound ξ
  · have hneg : 0 ≤ -τ := by linarith
    rw [abs_of_neg hτ]
    have hcomp := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := -τ)
    simp only [neg_zero, neg_neg] at hcomp
    rw [intervalIntegral.integral_symm τ 0, norm_neg, ← hcomp]
    refine abs_intervalIntegral_abs_pow_le_of_le hneg (fun ξ ↦ g (-ξ)) C m
      (hg_cont.comp continuous_neg) fun ξ _ ↦ ?_
    simpa [abs_neg] using hg_bound (-ξ)

/-- At step size $\tau = 0$, the oscillatory monomial-exponential integral vanishes. -/
@[simp, grind =]
theorem oscMonomialIntegral_zero_time (q : ℕ) (ω : ℝ) :
    oscMonomialIntegral q ω 0 = 0 := by
  simp [oscMonomialIntegral]

/-- At zero frequency $\omega = 0$, the oscillatory monomial-exponential integral evaluates to
$\tau^{q+1} / (q + 1)$. -/
@[simp, grind =]
theorem oscMonomialIntegral_zero_freq (q : ℕ) (τ : ℝ) :
    oscMonomialIntegral q 0 τ = (τ : ℂ) ^ (q + 1) / ((q : ℂ) + 1) := by
  rw [oscMonomialIntegral_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have hcast : (fun ξ : ℝ ↦ (ξ : ℂ) ^ q) = fun ξ : ℝ ↦ ((ξ ^ q : ℝ) : ℂ) := by
    ext ξ; norm_cast
  rw [hcast, intervalIntegral.integral_ofReal, integral_pow q, zero_pow (Nat.succ_ne_zero q),
    sub_zero]
  push_cast
  rfl

/-- Complex conjugation flips the sign of the frequency in `oscMonomialIntegral`:
$\overline{I_q(\omega, \tau)} = I_q(-\omega, \tau)$. -/
theorem conj_oscMonomialIntegral (q : ℕ) (ω τ : ℝ) :
    starRingEnd ℂ (oscMonomialIntegral q ω τ) = oscMonomialIntegral q (-ω) τ := by
  rw [oscMonomialIntegral_def, oscMonomialIntegral_def]
  let f : ℝ → ℂ := fun ξ ↦ (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hcomm := (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) 0 τ)
  change Complex.conjCLE.toContinuousLinearMap (∫ ξ in (0 : ℝ)..τ, f ξ) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  change starRingEnd ℂ ((ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ))) = _
  rw [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_I, mul_assoc]

/-- Change-of-variables scaling law for `oscMonomialIntegral`: for every real $\tau$,
$I_q(\omega, \tau) = \tau^{q+1} I_q(\tau \omega, 1)$. -/
theorem oscMonomialIntegral_scale (q : ℕ) (ω τ : ℝ) :
    oscMonomialIntegral q ω τ = (τ : ℂ) ^ (q + 1) * oscMonomialIntegral q (τ * ω) 1 := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [zero_pow (Nat.succ_ne_zero q)]
  · rw [oscMonomialIntegral_def, oscMonomialIntegral_def]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun ξ : ℝ ↦ (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := τ) hτ
    simp only [mul_zero, mul_one] at hcomp
    have hsubst : ∫ ξ in (0 : ℝ)..τ,
          (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)) =
        (τ : ℂ) * ∫ θ in (0 : ℝ)..1,
          ((τ * θ : ℝ) : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * ((τ * θ : ℝ) : ℂ)) := by
      have hsmul := congrArg (fun z : ℂ ↦ τ • z) hcomp
      rw [smul_inv_smul₀ hτ, Complex.real_smul] at hsmul
      exact hsmul.symm
    rw [hsubst, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    push_cast
    rw [mul_pow, pow_succ']
    ring_nf

/-- Exact Duhamel $\varphi$-series representation of `oscMonomialIntegral` for every degree
$q \in \mathbb{N}$ and all $\omega, \tau \in \mathbb{R}$:
$I_q(\omega, \tau) = q!\,\tau^{q+1} \exp(i \omega \tau)\,\varphi_{q+1}(-i \omega \tau)$. -/
theorem oscMonomialIntegral_eq_exp_mul_phiSeries (q : ℕ) (ω τ : ℝ) :
    oscMonomialIntegral q ω τ =
      (q.factorial : ℂ) * (τ : ℂ) ^ (q + 1) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
        phiSeries (q + 1) (-Complex.I * (ω : ℂ) * (τ : ℂ)) := by
  rw [oscMonomialIntegral_scale, phiSeries_succ_eq_integral, oscMonomialIntegral_def,
    ← intervalIntegral.integral_const_mul (r := (τ : ℂ) ^ (q + 1)),
    ← intervalIntegral.integral_const_mul
      (r := (q.factorial : ℂ) * (τ : ℂ) ^ (q + 1) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hqf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
  rw [Complex.real_smul, ← Complex.exp_eq_exp_ℂ]
  have hexp : Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
        Complex.exp (((1 - θ : ℝ) : ℂ) * (-Complex.I * (ω : ℂ) * (τ : ℂ))) =
      Complex.exp (Complex.I * ((τ * ω : ℝ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hfac : (q.factorial : ℂ) * (((θ ^ q / (q.factorial : ℝ) : ℝ) : ℂ)) = (θ : ℂ) ^ q := by
    push_cast; field_simp
  calc (τ : ℂ) ^ (q + 1) * ((θ : ℂ) ^ q * Complex.exp (Complex.I * ((τ * ω : ℝ) : ℂ) * (θ : ℂ)))
      = (q.factorial : ℂ) * (((θ ^ q / (q.factorial : ℝ) : ℝ) : ℂ)) * (τ : ℂ) ^ (q + 1) *
          (Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
            Complex.exp (((1 - θ : ℝ) : ℂ) * (-Complex.I * (ω : ℂ) * (τ : ℂ)))) := by
        rw [hfac, hexp]; ring
    _ = (q.factorial : ℂ) * (τ : ℂ) ^ (q + 1) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
          (((θ ^ q / (q.factorial : ℝ) : ℝ) : ℂ) *
            Complex.exp (((1 - θ : ℝ) : ℂ) * (-Complex.I * (ω : ℂ) * (τ : ℂ)))) := by ring

/-- At monomial degree $q = 0$, `oscMonomialIntegral 0 ω τ` equals $\tau\,\varphi_1(i \omega \tau)$
for all $\omega, \tau \in \mathbb{R}$. -/
theorem oscMonomialIntegral_zero_deg_eq_phiSeries (ω τ : ℝ) :
    oscMonomialIntegral 0 ω τ = (τ : ℂ) * phiSeries 1 (Complex.I * (ω : ℂ) * (τ : ℂ)) := by
  rw [oscMonomialIntegral_scale, phiSeries_succ_eq_integral_sub, oscMonomialIntegral_def]
  simp only [zero_add, pow_one, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one,
    one_smul, ← Complex.exp_eq_exp_ℂ]
  refine congrArg ((τ : ℂ) * ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  rw [Complex.real_smul]; congr 1; push_cast; ring

/-- Frequency-uniform a priori bound on `oscMonomialIntegral` valid for all $q \in \mathbb{N}$ and
all $\omega, \tau \in \mathbb{R}$ (positive, zero, or negative):
$\|I_q(\omega, \tau)\| \le |\tau|^{q+1} / (q + 1)$. -/
theorem norm_oscMonomialIntegral_le (q : ℕ) (ω τ : ℝ) :
    ‖oscMonomialIntegral q ω τ‖ ≤ |τ| ^ (q + 1) / (q + 1 : ℝ) := by
  rw [oscMonomialIntegral_def]
  let g : ℝ → ℂ := fun ξ ↦ (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have h := norm_intervalIntegral_le_abs_pow τ g 1 q hg fun ξ ↦ by
    dsimp [g]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (ω : ℂ) * (ξ : ℂ) = Complex.I * ((ω * ξ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one, one_mul]
  simpa only [one_mul] using h

/-- Truncated Taylor quadrature of degree $r + 1$ for `oscMonomialIntegral q ω τ`:
for $(q : \mathbb{Z}) \le r$, sums
$\frac{(i \omega)^\ell \tau^{\ell + q + 1}}{\ell!\,(\ell + q + 1)}$ over $0 \le \ell \le r - q$,
and vanishes when $r < q$. -/
@[expose] noncomputable def oscMonomialTaylor (q : ℕ) (r : ℤ) (ω τ : ℝ) : ℂ :=
  ∑ l ∈ Finset.range (r + 1 - (q : ℤ)).toNat,
    (Complex.I * (ω : ℂ)) ^ l * (τ : ℂ) ^ (l + q + 1) /
      ((l.factorial : ℂ) * ((l + q + 1 : ℕ) : ℂ))

/-- Definitional formula for `oscMonomialTaylor`. -/
theorem oscMonomialTaylor_def (q : ℕ) (r : ℤ) (ω τ : ℝ) :
    oscMonomialTaylor q r ω τ =
      ∑ l ∈ Finset.range (r + 1 - (q : ℤ)).toNat,
        (Complex.I * (ω : ℂ)) ^ l * (τ : ℂ) ^ (l + q + 1) /
          ((l.factorial : ℂ) * ((l + q + 1 : ℕ) : ℂ)) :=
  rfl

/-- When $r < q$, the truncated Taylor quadrature `oscMonomialTaylor q r ω τ` vanishes. -/
@[simp, grind =]
theorem oscMonomialTaylor_of_lt {q : ℕ} {r : ℤ} (h : r < (q : ℤ)) (ω τ : ℝ) :
    oscMonomialTaylor q r ω τ = 0 := by
  rw [oscMonomialTaylor_def, Int.toNat_of_nonpos (by omega), Finset.range_zero, Finset.sum_empty]

/-- Explicit summation formula for `oscMonomialTaylor q r ω τ` when $(q : \mathbb{Z}) \le r$,
confirming that the truncation upper bound $(r + 1 - q)$ is positive. -/
theorem oscMonomialTaylor_of_le {q : ℕ} {r : ℤ} (h : (q : ℤ) ≤ r) (ω τ : ℝ) :
    0 < (r + 1 - (q : ℤ)).toNat ∧
      oscMonomialTaylor q r ω τ =
        ∑ l ∈ Finset.range (r + 1 - (q : ℤ)).toNat,
          (Complex.I * (ω : ℂ)) ^ l * (τ : ℂ) ^ (l + q + 1) /
            ((l.factorial : ℂ) * ((l + q + 1 : ℕ) : ℂ)) :=
  ⟨by omega, rfl⟩

/-- Natural-order specialization of `oscMonomialTaylor` when $q \le r$: the summation upper bound is
$r + 1 - q$. -/
theorem oscMonomialTaylor_nat_of_le {q r : ℕ} (h : q ≤ r) (ω τ : ℝ) :
    oscMonomialTaylor q (r : ℤ) ω τ =
      ∑ l ∈ Finset.range (r + 1 - q),
        (Complex.I * (ω : ℂ)) ^ l * (τ : ℂ) ^ (l + q + 1) /
          ((l.factorial : ℂ) * ((l + q + 1 : ℕ) : ℂ)) := by
  rw [oscMonomialTaylor_def, show ((r : ℤ) + 1 - (q : ℤ)).toNat = r + 1 - q by omega]

/-- At step size $\tau = 0$, `oscMonomialTaylor` vanishes identically. -/
@[simp, grind =]
theorem oscMonomialTaylor_zero_time (q : ℕ) (r : ℤ) (ω : ℝ) :
    oscMonomialTaylor q r ω 0 = 0 := by
  rw [oscMonomialTaylor_def]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [Complex.ofReal_zero, zero_pow (by omega), mul_zero, zero_div]

/-- Zero-frequency exactness: whenever $(q : \mathbb{Z}) \le r$, `oscMonomialTaylor q r 0 τ` equals
the exact integral `oscMonomialIntegral q 0 τ = τ^{q+1} / (q + 1)`. -/
theorem oscMonomialTaylor_zero_freq_of_le {q : ℕ} {r : ℤ} (h : (q : ℤ) ≤ r) (τ : ℝ) :
    oscMonomialTaylor q r 0 τ = (τ : ℂ) ^ (q + 1) / ((q : ℂ) + 1) := by
  rw [oscMonomialTaylor_def, Finset.sum_eq_single 0]
  · simp
  · intro l _ hl; simp [zero_pow hl]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- Zero-frequency exactness relative to `oscMonomialIntegral`. -/
theorem oscMonomialTaylor_zero_freq_eq_integral {q : ℕ} {r : ℤ} (h : (q : ℤ) ≤ r) (τ : ℝ) :
    oscMonomialTaylor q r 0 τ = oscMonomialIntegral q 0 τ := by
  rw [oscMonomialTaylor_zero_freq_of_le h, oscMonomialIntegral_zero_freq]

/-- Conjugation symmetry of `oscMonomialTaylor`:
$\overline{T_{q,r}(\omega, \tau)} = T_{q,r}(-\omega, \tau)$. -/
theorem conj_oscMonomialTaylor (q : ℕ) (r : ℤ) (ω τ : ℝ) :
    starRingEnd ℂ (oscMonomialTaylor q r ω τ) = oscMonomialTaylor q r (-ω) τ := by
  rw [oscMonomialTaylor_def, oscMonomialTaylor_def, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [Complex.conj_I, Complex.conj_ofReal]

end OscillatoryMonomial

/-! ### 2. Sharp Purely Imaginary Exponential Taylor Remainder and Full-Taylor Error Bounds -/

section TaylorRemainder

private noncomputable def expImagRemainder (m : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ)) -
    ∑ l ∈ Finset.range m, (Complex.I * (x : ℂ)) ^ l / (l.factorial : ℂ)

private theorem continuous_expImagRemainder (m : ℕ) : Continuous (expImagRemainder m) := by
  unfold expImagRemainder; fun_prop

private theorem hasDerivAt_ofReal_pow (n : ℕ) (ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (ξ : ℂ) ^ n) ξ := by
  have hcast : (fun s : ℝ ↦ (s : ℂ) ^ (n + 1)) = (Complex.ofRealCLM ∘ fun s : ℝ ↦ s ^ (n + 1)) := by
    ext s; simp
  rw [hcast]
  have hreal : HasDerivAt (fun s : ℝ ↦ s ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * ξ ^ n) ξ := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) ξ
  simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hreal

private theorem hasDerivAt_exp_const_mul_ofReal (c : ℂ) (ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (ξ : ℂ))) ξ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c ξ := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
  simpa [mul_comm] using hlin.cexp

private theorem hasDerivAt_expImagRemainder_succ (m : ℕ) (s : ℝ) :
    HasDerivAt (expImagRemainder (m + 1)) (Complex.I * expImagRemainder m s) s := by
  unfold expImagRemainder
  have hexp := hasDerivAt_exp_const_mul_ofReal Complex.I s
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ l ∈ Finset.range (m + 1), (Complex.I * (t : ℂ)) ^ l / (l.factorial : ℂ))
      (Complex.I * ∑ l ∈ Finset.range m, (Complex.I * (s : ℂ)) ^ l / (l.factorial : ℂ)) s := by
    have hsplit : (fun t : ℝ ↦
          ∑ l ∈ Finset.range (m + 1), (Complex.I * (t : ℂ)) ^ l / (l.factorial : ℂ)) =
        fun t : ℝ ↦ 1 + ∑ l ∈ Finset.range m,
          (Complex.I * (t : ℂ)) ^ (l + 1) / ((l + 1).factorial : ℂ) := by
      ext t
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit]
    have hterms : HasDerivAt
        (fun t : ℝ ↦ ∑ l ∈ Finset.range m,
          (Complex.I * (t : ℂ)) ^ (l + 1) / ((l + 1).factorial : ℂ))
        (∑ l ∈ Finset.range m,
          Complex.I * ((Complex.I * (s : ℂ)) ^ l / (l.factorial : ℂ))) s := by
      refine HasDerivAt.fun_sum fun l _ ↦ ?_
      have hrew : (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ (l + 1) / ((l + 1).factorial : ℂ)) =
          fun t : ℝ ↦ (Complex.I ^ (l + 1) / ((l + 1).factorial : ℂ)) * (t : ℂ) ^ (l + 1) := by
        ext t
        rw [mul_pow]
        ring
      rw [hrew]
      refine ((hasDerivAt_ofReal_pow l s).const_mul
        (Complex.I ^ (l + 1) / ((l + 1).factorial : ℂ))).congr_deriv ?_
      have hlf : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
      have hl1 : ((l + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ' Complex.I l, mul_pow]
      field_simp
    simpa [Finset.mul_sum] using hterms.const_add (1 : ℂ)
  exact (hexp.sub hsum).congr_deriv (by ring)

/-- Sharp scalar Taylor remainder estimate for the purely imaginary exponential $\exp(i x)$:
for every order $m \in \mathbb{N}$ and every real $x \in \mathbb{R}$,
$\left\|\exp(i x) - \sum_{\ell = 0}^{m - 1} \frac{(i x)^\ell}{\ell!}\right\| \le
\frac{|x|^m}{m!}$. -/
theorem norm_exp_I_mul_ofReal_sub_taylor_le (m : ℕ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ l ∈ Finset.range m, (Complex.I * (x : ℂ)) ^ l / (l.factorial : ℂ)‖ ≤
      |x| ^ m / (m.factorial : ℝ) := by
  change ‖expImagRemainder m x‖ ≤ |x| ^ m / (m.factorial : ℝ)
  induction m generalizing x with
  | zero => simp [expImagRemainder]
  | succ m ih =>
    have h0 : expImagRemainder (m + 1) 0 = 0 := by
      simp [expImagRemainder, Finset.sum_range_succ']
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (expImagRemainder (m + 1)) (Complex.I * expImagRemainder m s) s :=
      fun s _ ↦ hasDerivAt_expImagRemainder_succ m s
    have hint : IntervalIntegrable (fun s ↦ Complex.I * expImagRemainder m s) volume 0 x :=
      ((continuous_expImagRemainder m).const_mul Complex.I).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [h0, sub_zero] at hftc
    rw [← hftc]
    have hbound := norm_intervalIntegral_le_abs_pow x
      (fun s ↦ Complex.I * expImagRemainder m s) ((m.factorial : ℝ)⁻¹) m
      ((continuous_expImagRemainder m).const_mul Complex.I) fun s ↦ by
        rw [norm_mul, Complex.norm_I, one_mul, inv_mul_eq_div]; exact ih s
    calc ‖∫ s in (0 : ℝ)..x, Complex.I * expImagRemainder m s‖
        ≤ (m.factorial : ℝ)⁻¹ * |x| ^ (m + 1) / (m + 1 : ℝ) := hbound
      _ = |x| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp

private theorem integral_monomial_mul_taylor (q m : ℕ) (ω τ : ℝ) :
    (∫ ξ in (0 : ℝ)..τ,
        (ξ : ℂ) ^ q * ∑ l ∈ Finset.range m,
          (Complex.I * (ω : ℂ) * (ξ : ℂ)) ^ l / (l.factorial : ℂ)) =
      ∑ l ∈ Finset.range m,
        (Complex.I * (ω : ℂ)) ^ l * (τ : ℂ) ^ (l + q + 1) /
          ((l.factorial : ℂ) * ((l + q + 1 : ℕ) : ℂ)) := by
  have hrew : (fun ξ : ℝ ↦ (ξ : ℂ) ^ q * ∑ l ∈ Finset.range m,
        (Complex.I * (ω : ℂ) * (ξ : ℂ)) ^ l / (l.factorial : ℂ)) =
      fun ξ : ℝ ↦ ∑ l ∈ Finset.range m,
        ((Complex.I * (ω : ℂ)) ^ l / (l.factorial : ℂ)) * ((ξ ^ (l + q) : ℝ) : ℂ) := by
    ext ξ; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast; rw [mul_pow, pow_add]; ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_pow (l + q),
      zero_pow (Nat.succ_ne_zero (l + q)), sub_zero]
    have hlf : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    have hlq : ((l + q + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + q)
    push_cast at hlq ⊢; field_simp
  · intro l _; exact Continuous.intervalIntegrable (by fun_prop) 0 τ

private theorem norm_integral_monomial_mul_expImagRemainder_le (q m : ℕ) (ω_dom ω_low τ : ℝ) :
    ‖∫ ξ in (0 : ℝ)..τ,
        (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω_dom : ℂ) * (ξ : ℂ)) *
          expImagRemainder m (ω_low * ξ)‖ ≤
      |ω_low| ^ m * |τ| ^ (m + q + 1) / ((m.factorial : ℝ) * ((m + q + 1 : ℕ) : ℝ)) := by
  let g : ℝ → ℂ := fun ξ ↦
    (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω_dom : ℂ) * (ξ : ℂ)) *
      expImagRemainder m (ω_low * ξ)
  have hg : Continuous g :=
    ((Complex.continuous_ofReal.pow q).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      ((continuous_expImagRemainder m).comp (continuous_const.mul continuous_id))
  have hbound := norm_intervalIntegral_le_abs_pow τ g
    (|ω_low| ^ m / (m.factorial : ℝ)) (m + q) hg fun ξ ↦ by
      dsimp [g]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * (ω_dom : ℂ) * (ξ : ℂ) = Complex.I * ((ω_dom * ξ : ℝ) : ℂ) by
          push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      have hrem := norm_exp_I_mul_ofReal_sub_taylor_le m (ω_low * ξ)
      change ‖expImagRemainder m (ω_low * ξ)‖ ≤ |ω_low * ξ| ^ m / (m.factorial : ℝ) at hrem
      calc |ξ| ^ q * ‖expImagRemainder m (ω_low * ξ)‖
          ≤ |ξ| ^ q * (|ω_low * ξ| ^ m / (m.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hrem (pow_nonneg (abs_nonneg ξ) q)
        _ = (|ω_low| ^ m / (m.factorial : ℝ)) * |ξ| ^ (m + q) := by
            rw [abs_mul, mul_pow, pow_add]; ring
  calc ‖∫ ξ in (0 : ℝ)..τ, g ξ‖
      ≤ (|ω_low| ^ m / (m.factorial : ℝ)) * |τ| ^ (m + q + 1) / ((m + q : ℕ) + 1 : ℝ) := hbound
    _ = |ω_low| ^ m * |τ| ^ (m + q + 1) / ((m.factorial : ℝ) * ((m + q + 1 : ℕ) : ℝ)) := by
        rw [show ((m + q : ℕ) + 1 : ℝ) = ((m + q + 1 : ℕ) : ℝ) by push_cast; ring,
          div_mul_eq_mul_div, div_div]

/-- Sharp full-Taylor remainder bound for `oscMonomialIntegral` at integer truncation order $r$
with $(q : \mathbb{Z}) \le r$, valid for all real $\omega, \tau$:
$\|I_q(\omega, \tau) - T_{q,r}(\omega, \tau)\| \le
\frac{|\omega|^{r + 1 - q} |\tau|^{r + 2}}{(r + 1 - q)!\,(r + 2)}$. -/
theorem norm_oscMonomialIntegral_sub_taylor_of_le {q : ℕ} {r : ℤ} (h : (q : ℤ) ≤ r) (ω τ : ℝ) :
    ‖oscMonomialIntegral q ω τ - oscMonomialTaylor q r ω τ‖ ≤
      |ω| ^ (r + 1 - (q : ℤ)).toNat * |τ| ^ (r + 2).toNat /
        (((r + 1 - (q : ℤ)).toNat.factorial : ℝ) * ((r + 2).toNat : ℝ)) := by
  set m : ℕ := (r + 1 - (q : ℤ)).toNat
  have hm_add : m + q + 1 = (r + 2).toNat := by omega
  rw [oscMonomialIntegral_def, oscMonomialTaylor_def, ← integral_monomial_mul_taylor q m ω τ]
  have hint1 : IntervalIntegrable
      (fun ξ : ℝ ↦ (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ))) volume 0 τ :=
    Continuous.intervalIntegrable (by fun_prop) 0 τ
  have hint2 : IntervalIntegrable
      (fun ξ : ℝ ↦ (ξ : ℂ) ^ q * ∑ l ∈ Finset.range m,
        (Complex.I * (ω : ℂ) * (ξ : ℂ)) ^ l / (l.factorial : ℂ)) volume 0 τ :=
    Continuous.intervalIntegrable (by fun_prop) 0 τ
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hsub : (fun ξ : ℝ ↦ (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ)) -
        (ξ : ℂ) ^ q * ∑ l ∈ Finset.range m,
          (Complex.I * (ω : ℂ) * (ξ : ℂ)) ^ l / (l.factorial : ℂ)) =
      fun ξ : ℝ ↦ (ξ : ℂ) ^ q * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (ξ : ℂ)) *
        expImagRemainder m (ω * ξ) := by
    ext ξ; simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [← mul_sub]; congr 1; unfold expImagRemainder; push_cast; simp only [mul_assoc]
  rw [hsub, ← hm_add]
  exact norm_integral_monomial_mul_expImagRemainder_le q m 0 ω τ

/-- Natural-order full-Taylor remainder bound for $q \le r$:
$\|I_q(\omega, \tau) - T_{q,r}(\omega, \tau)\| \le
\frac{|\omega|^{r + 1 - q} |\tau|^{r + 2}}{(r + 1 - q)!\,(r + 2)}$. -/
theorem norm_oscMonomialIntegral_sub_taylor_nat_le {q r : ℕ} (h : q ≤ r) (ω τ : ℝ) :
    ‖oscMonomialIntegral q ω τ - oscMonomialTaylor q (r : ℤ) ω τ‖ ≤
      |ω| ^ (r + 1 - q) * |τ| ^ (r + 2) / (((r + 1 - q).factorial : ℝ) * (r + 2 : ℝ)) := by
  have h1 : ((r : ℤ) + 1 - (q : ℤ)).toNat = r + 1 - q := by omega
  have h2 : ((r : ℤ) + 2).toNat = r + 2 := by omega
  simpa [h1, h2] using norm_oscMonomialIntegral_sub_taylor_of_le (Int.ofNat_le.mpr h) ω τ

/-- Factorial-free corollary of `norm_oscMonomialIntegral_sub_taylor_nat_le`: for $q \le r$,
$\|I_q(\omega, \tau) - T_{q,r}(\omega, \tau)\| \le |\omega|^{r + 1 - q} |\tau|^{r + 2}$. -/
theorem norm_oscMonomialIntegral_sub_taylor_nat_le_mul {q r : ℕ} (h : q ≤ r) (ω τ : ℝ) :
    ‖oscMonomialIntegral q ω τ - oscMonomialTaylor q (r : ℤ) ω τ‖ ≤
      |ω| ^ (r + 1 - q) * |τ| ^ (r + 2) := by
  refine (norm_oscMonomialIntegral_sub_taylor_nat_le h ω τ).trans ?_
  have hf : (1 : ℝ) ≤ ((r + 1 - q).factorial : ℝ) := by exact_mod_cast (r + 1 - q).factorial_pos
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hf (by linarith))

/-- High-degree remainder bound when $r < q$ (where $T_{q,r}(\omega, \tau) = 0$):
for all $\omega, \tau \in \mathbb{R}$,
$\|I_q(\omega, \tau) - T_{q,r}(\omega, \tau)\| \le |\tau|^{q + 1} / (q + 1)$. -/
theorem norm_oscMonomialIntegral_sub_taylor_of_lt {q : ℕ} {r : ℤ} (h : r < (q : ℤ)) (ω τ : ℝ) :
    ‖oscMonomialIntegral q ω τ - oscMonomialTaylor q r ω τ‖ ≤ |τ| ^ (q + 1) / (q + 1 : ℝ) := by
  rw [oscMonomialTaylor_of_lt h, sub_zero]
  exact norm_oscMonomialIntegral_le q ω τ

/-- High-degree step-order bound when $-1 \le r < q$ and $|\tau| \le 1$:
$\|I_q(\omega, \tau) - T_{q,r}(\omega, \tau)\| \le |\tau|^{r + 2} / (q + 1)$. -/
theorem norm_oscMonomialIntegral_sub_taylor_of_lt_of_abs_le_one {q : ℕ} {r : ℤ}
    (hr : -1 ≤ r) (h : r < (q : ℤ)) (ω : ℝ) {τ : ℝ} (hτ : |τ| ≤ 1) :
    ‖oscMonomialIntegral q ω τ - oscMonomialTaylor q r ω τ‖ ≤
      |τ| ^ (r + 2).toNat / (q + 1 : ℝ) := by
  refine (norm_oscMonomialIntegral_sub_taylor_of_lt h ω τ).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg τ) hτ (by omega))
    (by positivity)

end TaylorRemainder

/-! ### 3. Resonance-Split Oscillatory Quadrature and Closed-Form Polynomial-Exponential Formula -/

section ResonanceSplit

/-- Closed-form polynomial-exponential formula for `oscMonomialIntegral` at nonzero frequency
$\omega \ne 0$, obtained by iterated integration by parts:
$I_q(\omega, \tau) = \frac{q!}{(-i \omega)^{q+1}} \left(1 - \exp(i \omega \tau)
\sum_{j = 0}^q \frac{(-i \omega \tau)^j}{j!}\right)$. -/
theorem oscMonomialIntegral_eq_closedForm (q : ℕ) {ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) :
    oscMonomialIntegral q ω τ =
      ((q.factorial : ℂ) / (-Complex.I * (ω : ℂ)) ^ (q + 1)) *
        (1 - Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
          ∑ j ∈ Finset.range (q + 1),
            (-Complex.I * (ω : ℂ) * (τ : ℂ)) ^ j / (j.factorial : ℂ)) := by
  set α : ℂ := -Complex.I * (ω : ℂ)
  have hne : α ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hω)
  induction q with
  | zero =>
    -- Step 1: Base case `q = 0` via the fundamental theorem of calculus.
    rw [oscMonomialIntegral_def]
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
      Finset.range_one, Finset.sum_singleton, div_one, mul_one]
    have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt (fun s : ℝ ↦ -Complex.exp (-α * (s : ℂ)) / α)
          (Complex.exp (-α * (ξ : ℂ))) ξ := fun ξ _ ↦
      ((hasDerivAt_exp_const_mul_ofReal (-α) ξ).neg.div_const α).congr_deriv (by field_simp)
    have hrew_int : (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ))) =
        fun ξ : ℝ ↦ Complex.exp (-α * (ξ : ℂ)) := by
      ext ξ
      congr 1
      dsimp [α]
      ring
    rw [hrew_int, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) = Complex.exp (-α * (τ : ℂ)) by
      congr 1; dsimp [α]; ring]
    field_simp
    ring
  | succ q ih =>
    -- Step 2: Inductive step `q ↦ q + 1` via integration by parts on `F(ξ) = -ξ^{q+1} e^{-α ξ}/α`.
    let F : ℝ → ℂ := fun ξ ↦ -(ξ : ℂ) ^ (q + 1) * Complex.exp (-α * (ξ : ℂ)) / α
    have hF_deriv : ∀ ξ ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt F
        ((ξ : ℂ) ^ (q + 1) * Complex.exp (-α * (ξ : ℂ)) -
          (((q + 1 : ℕ) : ℂ) / α) * ((ξ : ℂ) ^ q * Complex.exp (-α * (ξ : ℂ)))) ξ := fun ξ _ ↦ by
      have hpow : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) ^ (q + 1))
          (-(((q + 1 : ℕ) : ℂ) * (ξ : ℂ) ^ q)) ξ := (hasDerivAt_ofReal_pow q ξ).neg
      have hexp := hasDerivAt_exp_const_mul_ofReal (-α) ξ
      refine ((hpow.mul hexp).div_const α).congr_deriv ?_
      field_simp
      ring
    have hrew1 : (fun ξ : ℝ ↦ (ξ : ℂ) ^ (q + 1) * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ))) =
        fun ξ : ℝ ↦ (ξ : ℂ) ^ (q + 1) * Complex.exp (-α * (ξ : ℂ)) := by
      ext ξ
      congr 2
      dsimp [α]
      ring
    have hrew0 : (fun ξ : ℝ ↦ (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω : ℂ) * (ξ : ℂ))) =
        fun ξ : ℝ ↦ (ξ : ℂ) ^ q * Complex.exp (-α * (ξ : ℂ)) := by
      ext ξ
      congr 2
      dsimp [α]
      ring
    have hint1 : IntervalIntegrable
        (fun ξ : ℝ ↦ (ξ : ℂ) ^ (q + 1) * Complex.exp (-α * (ξ : ℂ))) volume 0 τ :=
      Continuous.intervalIntegrable (by fun_prop) 0 τ
    have hint2 : IntervalIntegrable
        (fun ξ : ℝ ↦ (((q + 1 : ℕ) : ℂ) / α) *
          ((ξ : ℂ) ^ q * Complex.exp (-α * (ξ : ℂ)))) volume 0 τ :=
      Continuous.intervalIntegrable (by fun_prop) 0 τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
       ← hrew1, ← hrew0, ← oscMonomialIntegral_def, ← oscMonomialIntegral_def,
       show F 0 = 0 by simp [F, zero_pow (Nat.succ_ne_zero q)], sub_zero] at hftc
    -- Step 3: Substitute the induction hypothesis and absorb the boundary term at `j = q + 1`.
    rw [eq_add_of_sub_eq hftc, ih, Finset.sum_range_succ (n := q + 1)]
    dsimp only [F]
    have hqf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
    have hq1 : ((q + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
    rw [show Complex.exp (-α * (τ : ℂ)) = Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) by
      congr 1; dsimp [α]; ring,
      Nat.factorial_succ, Nat.cast_mul, pow_succ' α (q + 1), mul_pow α (τ : ℂ) (q + 1)]
    field_simp
    ring

/-- Resonance-split oscillatory quadrature of degree $r + 1$ for
$\int_0^\tau \xi^q \exp(i (\omega_{\mathrm{dom}} + \omega_{\mathrm{low}}) \xi)\,d\xi$:
integrates $\xi^{q + \ell} \exp(i \omega_{\mathrm{dom}} \xi)$ exactly against the truncated Taylor
expansion of $\exp(i \omega_{\mathrm{low}} \xi)$ up to $\ell \le r - q$. -/
@[expose] noncomputable def oscResonanceSplitTaylor (q : ℕ) (r : ℤ) (ω_dom ω_low τ : ℝ) : ℂ :=
  ∑ l ∈ Finset.range (r + 1 - (q : ℤ)).toNat,
    ((Complex.I * (ω_low : ℂ)) ^ l / (l.factorial : ℂ)) * oscMonomialIntegral (q + l) ω_dom τ

/-- Definitional formula for `oscResonanceSplitTaylor`. -/
theorem oscResonanceSplitTaylor_def (q : ℕ) (r : ℤ) (ω_dom ω_low τ : ℝ) :
    oscResonanceSplitTaylor q r ω_dom ω_low τ =
      ∑ l ∈ Finset.range (r + 1 - (q : ℤ)).toNat,
        ((Complex.I * (ω_low : ℂ)) ^ l / (l.factorial : ℂ)) *
          oscMonomialIntegral (q + l) ω_dom τ :=
  rfl

/-- When $r < q$, `oscResonanceSplitTaylor` vanishes. -/
@[simp, grind =]
theorem oscResonanceSplitTaylor_of_lt {q : ℕ} {r : ℤ} (h : r < (q : ℤ))
    (ω_dom ω_low τ : ℝ) :
    oscResonanceSplitTaylor q r ω_dom ω_low τ = 0 := by
  rw [oscResonanceSplitTaylor_def, Int.toNat_of_nonpos (by omega), Finset.range_zero,
    Finset.sum_empty]

/-- At step size $\tau = 0$, `oscResonanceSplitTaylor` vanishes identically. -/
@[simp, grind =]
theorem oscResonanceSplitTaylor_zero_time (q : ℕ) (r : ℤ) (ω_dom ω_low : ℝ) :
    oscResonanceSplitTaylor q r ω_dom ω_low 0 = 0 := by
  simp [oscResonanceSplitTaylor]

/-- At $\omega_{\mathrm{dom}} = 0$, resonance-split quadrature coincides identically with the full
Taylor quadrature `oscMonomialTaylor q r ω_low τ`. -/
@[simp, grind =]
theorem oscResonanceSplitTaylor_zero_dom (q : ℕ) (r : ℤ) (ω_low τ : ℝ) :
    oscResonanceSplitTaylor q r 0 ω_low τ = oscMonomialTaylor q r ω_low τ := by
  rw [oscResonanceSplitTaylor_def, oscMonomialTaylor_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [oscMonomialIntegral_zero_freq, show q + l + 1 = l + q + 1 by omega,
    show ((q + l : ℕ) : ℂ) + 1 = ((l + q + 1 : ℕ) : ℂ) by push_cast; ring]
  ring

/-- At $\omega_{\mathrm{low}} = 0$ and $(q : \mathbb{Z}) \le r$, resonance-split quadrature is
exact: `oscResonanceSplitTaylor q r ω_dom 0 τ = oscMonomialIntegral q ω_dom τ`. -/
@[simp, grind =]
theorem oscResonanceSplitTaylor_zero_low_of_le {q : ℕ} {r : ℤ} (h : (q : ℤ) ≤ r)
    (ω_dom τ : ℝ) :
    oscResonanceSplitTaylor q r ω_dom 0 τ = oscMonomialIntegral q ω_dom τ := by
  rw [oscResonanceSplitTaylor_def, Finset.sum_eq_single 0]
  · simp
  · intro l _ hl; simp [zero_pow hl]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- Conjugation symmetry of `oscResonanceSplitTaylor`:
$\overline{T_{q,r}^{\mathrm{res}}(\omega_{\mathrm{dom}}, \omega_{\mathrm{low}}, \tau)} =
T_{q,r}^{\mathrm{res}}(-\omega_{\mathrm{dom}}, -\omega_{\mathrm{low}}, \tau)$. -/
theorem conj_oscResonanceSplitTaylor (q : ℕ) (r : ℤ) (ω_dom ω_low τ : ℝ) :
    starRingEnd ℂ (oscResonanceSplitTaylor q r ω_dom ω_low τ) =
      oscResonanceSplitTaylor q r (-ω_dom) (-ω_low) τ := by
  rw [oscResonanceSplitTaylor_def, oscResonanceSplitTaylor_def, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, conj_oscMonomialIntegral]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal]

/-- Uniform-in-$\omega_{\mathrm{dom}}$ remainder bound for resonance-split oscillatory quadrature
at integer truncation order $(q : \mathbb{Z}) \le r$: the dominant frequency $\omega_{\mathrm{dom}}$
cancels identically inside $|\exp(i \omega_{\mathrm{dom}} \xi)| = 1$, leaving error controlled
solely by $|\omega_{\mathrm{low}}|^{r + 1 - q}$. -/
theorem norm_oscMonomialIntegral_sub_resonanceSplitTaylor_of_le {q : ℕ} {r : ℤ}
    (h : (q : ℤ) ≤ r) (ω_dom ω_low τ : ℝ) :
    ‖oscMonomialIntegral q (ω_dom + ω_low) τ - oscResonanceSplitTaylor q r ω_dom ω_low τ‖ ≤
      |ω_low| ^ (r + 1 - (q : ℤ)).toNat * |τ| ^ (r + 2).toNat /
        (((r + 1 - (q : ℤ)).toNat.factorial : ℝ) * ((r + 2).toNat : ℝ)) := by
  set m : ℕ := (r + 1 - (q : ℤ)).toNat
  have hm_add : m + q + 1 = (r + 2).toNat := by omega
  -- Step 1: Rewrite the resonance-split sum as a single integral of the low-frequency Taylor sum.
  have hsum_int : oscResonanceSplitTaylor q r ω_dom ω_low τ =
      ∫ ξ in (0 : ℝ)..τ, (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω_dom : ℂ) * (ξ : ℂ)) *
        ∑ l ∈ Finset.range m, (Complex.I * (ω_low : ℂ) * (ξ : ℂ)) ^ l / (l.factorial : ℂ) := by
    rw [oscResonanceSplitTaylor_def]
    have hrew : (fun ξ : ℝ ↦ (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω_dom : ℂ) * (ξ : ℂ)) *
          ∑ l ∈ Finset.range m, (Complex.I * (ω_low : ℂ) * (ξ : ℂ)) ^ l / (l.factorial : ℂ)) =
        fun ξ : ℝ ↦ ∑ l ∈ Finset.range m,
          ((Complex.I * (ω_low : ℂ)) ^ l / (l.factorial : ℂ)) *
            ((ξ : ℂ) ^ (q + l) * Complex.exp (Complex.I * (ω_dom : ℂ) * (ξ : ℂ))) := by
      ext ξ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_pow, pow_add]
      ring
    rw [hrew, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, oscMonomialIntegral_def]
    · intro l _
      exact Continuous.intervalIntegrable (by fun_prop) 0 τ
  -- Step 2: Subtract the two integrals and factor out `exp (i * ω_dom * ξ)`.
  rw [oscMonomialIntegral_def, hsum_int]
  have hint1 : IntervalIntegrable
      (fun ξ : ℝ ↦ (ξ : ℂ) ^ q *
        Complex.exp (Complex.I * ((ω_dom + ω_low : ℝ) : ℂ) * (ξ : ℂ))) volume 0 τ :=
    Continuous.intervalIntegrable (by fun_prop) 0 τ
  have hint2 : IntervalIntegrable
      (fun ξ : ℝ ↦ (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω_dom : ℂ) * (ξ : ℂ)) *
        ∑ l ∈ Finset.range m, (Complex.I * (ω_low : ℂ) * (ξ : ℂ)) ^ l / (l.factorial : ℂ))
      volume 0 τ :=
    Continuous.intervalIntegrable (by fun_prop) 0 τ
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hsub : (fun ξ : ℝ ↦ (ξ : ℂ) ^ q *
          Complex.exp (Complex.I * ((ω_dom + ω_low : ℝ) : ℂ) * (ξ : ℂ)) -
        (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω_dom : ℂ) * (ξ : ℂ)) *
          ∑ l ∈ Finset.range m, (Complex.I * (ω_low : ℂ) * (ξ : ℂ)) ^ l / (l.factorial : ℂ)) =
      fun ξ : ℝ ↦ (ξ : ℂ) ^ q * Complex.exp (Complex.I * (ω_dom : ℂ) * (ξ : ℂ)) *
        expImagRemainder m (ω_low * ξ) := by
    ext ξ
    have hexp_split : Complex.exp (Complex.I * ((ω_dom + ω_low : ℝ) : ℂ) * (ξ : ℂ)) =
        Complex.exp (Complex.I * (ω_dom : ℂ) * (ξ : ℂ)) *
          Complex.exp (Complex.I * (ω_low : ℂ) * (ξ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_split, ← mul_assoc, ← mul_sub]
    congr 1
    unfold expImagRemainder
    push_cast
    simp only [mul_assoc]
  -- Step 3: Apply the frequency-uniform monomial-remainder bound.
  rw [hsub, ← hm_add]
  exact norm_integral_monomial_mul_expImagRemainder_le q m ω_dom ω_low τ

/-- Natural-order uniform-in-$\omega_{\mathrm{dom}}$ remainder bound for resonance-split oscillatory
quadrature when $q \le r$:
$\|I_q(\omega_{\mathrm{dom}} + \omega_{\mathrm{low}}, \tau) -
T_{q,r}^{\mathrm{res}}(\omega_{\mathrm{dom}}, \omega_{\mathrm{low}}, \tau)\| \le
\frac{|\omega_{\mathrm{low}}|^{r + 1 - q} |\tau|^{r + 2}}{(r + 1 - q)!\,(r + 2)}$. -/
theorem norm_oscMonomialIntegral_sub_resonanceSplitTaylor_le {q r : ℕ} (h : q ≤ r)
    (ω_dom ω_low τ : ℝ) :
    ‖oscMonomialIntegral q (ω_dom + ω_low) τ - oscResonanceSplitTaylor q (r : ℤ) ω_dom ω_low τ‖ ≤
      |ω_low| ^ (r + 1 - q) * |τ| ^ (r + 2) / (((r + 1 - q).factorial : ℝ) * (r + 2 : ℝ)) := by
  have h1 : ((r : ℤ) + 1 - (q : ℤ)).toNat = r + 1 - q := by omega
  have h2 : ((r : ℤ) + 2).toNat = r + 2 := by omega
  simpa [h1, h2] using
    norm_oscMonomialIntegral_sub_resonanceSplitTaylor_of_le (Int.ofNat_le.mpr h) ω_dom ω_low τ

end ResonanceSplit

/-! ### 4. Exponential-Euler and $\mathrm{sinc}^2$ Stabilizing Filters -/

section StabilizingFilters

/-- Exponential-Euler Fourier stabilizing filter
$\Psi_{\mathrm{exp}}(x) = \frac{1 - \exp(-i x)}{i x}$ for $x \ne 0$, normalized to $1$ at
$x = 0$. -/
@[expose] noncomputable def expImagFilter (x : ℝ) : ℂ :=
  if x = 0 then 1 else (1 - Complex.exp (-Complex.I * (x : ℂ))) / (Complex.I * (x : ℂ))

/-- Definitional formula for `expImagFilter`. -/
theorem expImagFilter_def (x : ℝ) :
    expImagFilter x =
      if x = 0 then 1 else (1 - Complex.exp (-Complex.I * (x : ℂ))) / (Complex.I * (x : ℂ)) :=
  rfl

/-- Normalization of `expImagFilter` at zero. -/
@[simp, grind =]
theorem expImagFilter_zero : expImagFilter 0 = 1 := by
  simp [expImagFilter]

/-- Nonzero evaluation of `expImagFilter`. -/
theorem expImagFilter_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    expImagFilter x = (1 - Complex.exp (-Complex.I * (x : ℂ))) / (Complex.I * (x : ℂ)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Exact identity `expImagFilter x = phiSeries 1 (-I * x)` valid for all $x \in \mathbb{R}$,
including $x = 0$. -/
theorem expImagFilter_eq_phiSeries (x : ℝ) :
    expImagFilter x = phiSeries 1 (-Complex.I * (x : ℂ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hne : -Complex.I * (x : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hx)
    rw [expImagFilter_of_ne_zero hx, phiSeries_succ_eq_div 0 hne, phiSeries_zero,
      ← Complex.exp_eq_exp_ℂ]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one]
    field_simp
    ring

/-- Conjugation symmetry of `expImagFilter`:
$\overline{\Psi_{\mathrm{exp}}(x)} = \Psi_{\mathrm{exp}}(-x)$. -/
theorem conj_expImagFilter (x : ℝ) :
    starRingEnd ℂ (expImagFilter x) = expImagFilter (-x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [expImagFilter_of_ne_zero hx, expImagFilter_of_ne_zero (neg_ne_zero.mpr hx)]
    simp only [map_div₀, map_sub, map_one, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg, Complex.ofReal_neg]
    field_simp

/-- Uniform unit bound $\|\Psi_{\mathrm{exp}}(x)\| \le 1$ for every $x \in \mathbb{R}$. -/
theorem norm_expImagFilter_le_one (x : ℝ) : ‖expImagFilter x‖ ≤ 1 := by
  have hphi : expImagFilter x = oscMonomialIntegral 0 (-x) 1 := by
    rw [expImagFilter_eq_phiSeries, oscMonomialIntegral_zero_deg_eq_phiSeries]
    simp [mul_neg]
  rw [hphi]
  simpa using norm_oscMonomialIntegral_le 0 (-x) 1

/-- Sharp first-order consistency bound $\|\Psi_{\mathrm{exp}}(x) - 1\| \le |x| / 2$ for every
$x \in \mathbb{R}$. -/
theorem norm_expImagFilter_sub_one_le_half_abs (x : ℝ) :
    ‖expImagFilter x - 1‖ ≤ |x| / 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [expImagFilter_of_ne_zero hx]
    have hIx : Complex.I * (x : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
    have hrew : (1 - Complex.exp (-Complex.I * (x : ℂ))) / (Complex.I * (x : ℂ)) - 1 =
        -(Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) -
          ∑ l ∈ Finset.range 2, (Complex.I * ((-x : ℝ) : ℂ)) ^ l / (l.factorial : ℂ)) /
          (Complex.I * (x : ℂ)) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Complex.ofReal_neg,
        mul_neg, neg_mul]
      rw [div_sub_one hIx, neg_div]
      ring
    rw [hrew, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hpos : 0 < |x| := abs_pos.mpr hx
    have hrem := norm_exp_I_mul_ofReal_sub_taylor_le 2 (-x)
    rw [abs_neg, show (2 : ℕ).factorial = 2 by rfl, Nat.cast_ofNat] at hrem
    calc ‖Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) -
            ∑ l ∈ Finset.range 2, (Complex.I * ((-x : ℝ) : ℂ)) ^ l / (l.factorial : ℂ)‖ / |x|
        ≤ (|x| ^ 2 / 2) / |x| := div_le_div_of_nonneg_right hrem hpos.le
      _ = |x| / 2 := by field_simp

/-- Unscaled consistency corollary $\|\Psi_{\mathrm{exp}}(x) - 1\| \le |x|$ for every
$x \in \mathbb{R}$. -/
theorem norm_expImagFilter_sub_one_le (x : ℝ) :
    ‖expImagFilter x - 1‖ ≤ |x| :=
  (norm_expImagFilter_sub_one_le_half_abs x).trans (half_le_self (abs_nonneg x))

/-- Exact identity $\Psi_{\mathrm{exp}}(x) \cdot x = -i (1 - \exp(-i x))$ valid for all
$x \in \mathbb{R}$, including $x = 0$. -/
theorem expImagFilter_mul_eq (x : ℝ) :
    expImagFilter x * (x : ℂ) = -Complex.I * (1 - Complex.exp (-Complex.I * (x : ℂ))) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [expImagFilter_of_ne_zero hx]
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    calc (1 - Complex.exp (-Complex.I * (x : ℂ))) / (Complex.I * (x : ℂ)) * (x : ℂ)
        = (1 - Complex.exp (-Complex.I * (x : ℂ))) / Complex.I := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hxC]
      _ = -Complex.I * (1 - Complex.exp (-Complex.I * (x : ℂ))) := by
            rw [div_eq_iff hI]
            calc 1 - Complex.exp (-Complex.I * (x : ℂ))
                = (-(Complex.I ^ 2)) * (1 - Complex.exp (-Complex.I * (x : ℂ))) := by simp
              _ = -Complex.I * (1 - Complex.exp (-Complex.I * (x : ℂ))) * Complex.I := by ring

/-- Sharp derivative-stabilization bound $\|\Psi_{\mathrm{exp}}(x) \cdot x\| \le 2$ valid for every
$x \in \mathbb{R}$. -/
theorem norm_expImagFilter_mul_le (x : ℝ) :
    ‖expImagFilter x * (x : ℂ)‖ ≤ 2 := by
  rw [expImagFilter_mul_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hexp_norm : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
    rw [show -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  calc ‖1 - Complex.exp (-Complex.I * (x : ℂ))‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-Complex.I * (x : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_one, hexp_norm]; norm_num

/-- Sharpness witness for `norm_expImagFilter_mul_le`: at $x = \pi$,
$\|\Psi_{\mathrm{exp}}(\pi) \cdot \pi\| = 2$ (strictly exceeding $1$). -/
theorem expImagFilter_mul_pi_norm_eq_two :
    ‖expImagFilter Real.pi * (Real.pi : ℂ)‖ = 2 := by
  rw [expImagFilter_mul_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp]
  norm_num

/-- Squared-sinc Fourier stabilizing filter $\Psi_{\mathrm{sinc}}(x) = \mathrm{sinc}(x)^2$. -/
@[expose] noncomputable def sincSqFilter (x : ℝ) : ℝ := Real.sinc x ^ 2

/-- Definitional formula for `sincSqFilter`. -/
theorem sincSqFilter_def (x : ℝ) : sincSqFilter x = Real.sinc x ^ 2 := rfl

/-- Pointwise evaluation of `sincSqFilter`. -/
theorem sincSqFilter_apply (x : ℝ) : sincSqFilter x = Real.sinc x ^ 2 := rfl

/-- Normalization of `sincSqFilter` at zero. -/
@[simp, grind =]
theorem sincSqFilter_zero : sincSqFilter 0 = 1 := by simp [sincSqFilter]

/-- Evenness of `sincSqFilter`. -/
@[simp, grind =]
theorem sincSqFilter_neg (x : ℝ) : sincSqFilter (-x) = sincSqFilter x := by simp [sincSqFilter]

/-- Continuity of `sincSqFilter`. -/
@[fun_prop]
theorem continuous_sincSqFilter : Continuous sincSqFilter :=
  Real.continuous_sinc.pow 2

/-- Non-negativity of `sincSqFilter`. -/
theorem sincSqFilter_nonneg (x : ℝ) : 0 ≤ sincSqFilter x := sq_nonneg _

/-- Upper unit bound $\Psi_{\mathrm{sinc}}(x) \le 1$ for every $x \in \mathbb{R}$. -/
theorem sincSqFilter_le_one (x : ℝ) : sincSqFilter x ≤ 1 := by
  rw [sincSqFilter_def, ← sq_abs]
  nlinarith [Real.abs_sinc_le_one x, abs_nonneg (Real.sinc x)]

/-- Sharp quadratic consistency bound $|\Psi_{\mathrm{sinc}}(x) - 1| \le x^2 / 3$ for every
$x \in \mathbb{R}$. -/
theorem abs_sincSqFilter_sub_one_le_sq_div_three (x : ℝ) :
    |sincSqFilter x - 1| ≤ x ^ 2 / 3 := by
  rw [sincSqFilter_def]
  have hfac : Real.sinc x ^ 2 - 1 = (Real.sinc x - 1) * (Real.sinc x + 1) := by ring
  have hsum : |Real.sinc x + 1| ≤ 2 := by
    have hs := Real.abs_sinc_le_one x
    rw [abs_le] at hs ⊢; constructor <;> linarith
  rw [hfac, abs_mul]
  calc |Real.sinc x - 1| * |Real.sinc x + 1|
      ≤ (x ^ 2 / 6) * 2 :=
        mul_le_mul (abs_sinc_sub_one_le_sq_div_six x) hsum (abs_nonneg _) (by positivity)
    _ = x ^ 2 / 3 := by ring

/-- Unscaled quadratic consistency corollary $|\Psi_{\mathrm{sinc}}(x) - 1| \le x^2$ for every
$x \in \mathbb{R}$. -/
theorem abs_sincSqFilter_sub_one_le (x : ℝ) :
    |sincSqFilter x - 1| ≤ x ^ 2 := by
  refine (abs_sincSqFilter_sub_one_le_sq_div_three x).trans ?_
  nlinarith [sq_nonneg x]

/-- Exact derivative-absorption identity $x^2 \Psi_{\mathrm{sinc}}(x) = \sin^2 x$ valid for every
$x \in \mathbb{R}$ (including $x = 0$). -/
theorem sq_mul_sincSqFilter (x : ℝ) :
    x ^ 2 * sincSqFilter x = Real.sin x ^ 2 := by
  rw [sincSqFilter_def, ← mul_pow, Real.mul_sinc]

/-- Uniform stability bound $|x^2 \Psi_{\mathrm{sinc}}(x)| \le 1$ for every $x \in \mathbb{R}$. -/
theorem abs_sq_mul_sincSqFilter_le (x : ℝ) :
    |x ^ 2 * sincSqFilter x| ≤ 1 := by
  rw [sq_mul_sincSqFilter, abs_pow]
  nlinarith [Real.abs_sin_le_one x, abs_nonneg (Real.sin x)]

/-- Half-angle evaluation witness $\pi^2 \Psi_{\mathrm{sinc}}(\pi / 2) = 4$ corresponding to
$4 \sin^2(\pi / 2) = 4$. -/
theorem pi_sq_mul_sincSqFilter_half_pi :
    Real.pi ^ 2 * sincSqFilter (Real.pi / 2) = 4 := by
  have h := sq_mul_sincSqFilter (Real.pi / 2)
  rw [Real.sin_pi_div_two, one_pow] at h
  linarith

end StabilizingFilters

end NumericalAnalysis
