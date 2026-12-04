/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.LatticeWalk.HeatKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Edgeworth Expansion for Continuous-Time Lattice Heat Kernels

We establish the exact even Gaussian-Fourier Hermite moment identities up to eighth order, prove
the sixth-order one-dimensional Edgeworth expansion of the continuous-time simple symmetric random
walk heat kernel `contSrw1D`, and lift it by coordinatewise multiplication to the `d`-dimensional
Gaussian-Edgeworth product expansion for `∏ j : Fin d, contSrw1D s (x j)` (`1 ≤ s`, `2 ≤ d`).

## Main declarations

- `TauCeti.Probability.hermite4`: fourth probabilists' Hermite polynomial `u ^ 4 - 6 * u ^ 2 + 3`.
- `TauCeti.Probability.contSrw1DGaussian`: normalized 1D Gaussian heat kernel
  `(2 * π * s) ^ (-1 / 2) * exp (-y ^ 2 / (2 * s))`.
- `TauCeti.Probability.contSrw1DCorr2`: second-order 1D Edgeworth correction integral.
- `TauCeti.Probability.exists_contSrw1D_edgeworth_bound`: uniform `O(s ^ (-7 / 2))` sixth-order
  1D Edgeworth expansion of `contSrw1D s k` for `1 ≤ s`.
- `TauCeti.Probability.latticeEdgeworthIntegrand`,
  `TauCeti.Probability.exists_prod_contSrw1D_edgeworth_bound`: `d`-dimensional Gaussian-Edgeworth
  main integrand and product expansion bound for `∏ j : Fin d, contSrw1D s (x j)` (`2 ≤ d`,
  `1 ≤ s`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Finset Nat Real

namespace TauCeti.Probability

/-! ### Step 1: 1D Gaussian-Fourier Moment Identities -/

section GaussianFourierMoments

/-- Normalized 1D Gaussian heat kernel `(2πs)^(-1/2) * exp (-y^2 / (2s))`. -/
def contSrw1DGaussian (s y : ℝ) : ℝ :=
  (2 * Real.pi * s) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / (2 * s))

/-- Definitional expansion of `contSrw1DGaussian`. -/
theorem contSrw1DGaussian_def (s y : ℝ) :
    contSrw1DGaussian s y =
      (2 * Real.pi * s) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / (2 * s)) := (rfl)

/-- Nonnegativity of `contSrw1DGaussian s y` for `0 < s`. -/
theorem contSrw1DGaussian_nonneg {s : ℝ} (hs : 0 < s) (y : ℝ) :
    0 ≤ contSrw1DGaussian s y := by
  rw [contSrw1DGaussian_def]; positivity

/-- Fourth probabilists' Hermite polynomial `u ^ 4 - 6 * u ^ 2 + 3`. -/
def hermite4 (u : ℝ) : ℝ := u ^ 4 - 6 * u ^ 2 + 3

/-- Definitional expansion of `hermite4`. -/
@[simp, grind =]
theorem hermite4_def (u : ℝ) : hermite4 u = u ^ 4 - 6 * u ^ 2 + 3 := (rfl)

open scoped Pointwise in
private lemma integrable_pow_exp_sq (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun θ : ℝ ↦ θ ^ n * Real.exp (-b * θ ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hp : IntegrableOn (fun θ : ℝ ↦ |θ| ^ n * Real.exp (-b * θ ^ 2)) (Ici 0) :=
    h.integrableOn.congr_fun (fun θ (hθ : 0 ≤ θ) ↦ by
      dsimp only; rw [Real.rpow_natCast, abs_of_nonneg hθ]) measurableSet_Ici
  have hn : IntegrableOn (fun θ : ℝ ↦ |θ| ^ n * Real.exp (-b * θ ^ 2)) (Iic 0) := by
    have hc := hp.comp_neg; rw [show -(Ici (0 : ℝ)) = Iic (0 : ℝ) by ext x; simp] at hc
    exact hc.congr_fun (fun θ _ ↦ by simp [abs_neg]) measurableSet_Iic
  have ha : Integrable (fun θ : ℝ ↦ |θ| ^ n * Real.exp (-b * θ ^ 2)) := by
    have hu := hn.union hp; rwa [Iic_union_Ici, integrableOn_univ] at hu
  exact ha.mono' (by fun_prop) (ae_of_all _ fun θ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)])

private lemma integrable_pow_exp_half (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun θ : ℝ ↦ θ ^ n * Real.exp (-s * θ ^ 2 / 2)) :=
  (integrable_pow_exp_sq n (half_pos hs)).congr (ae_of_all _ fun θ ↦ by dsimp only; congr 2; ring)

private lemma integrable_pow_exp_sq_cos (n : ℕ) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    Integrable (fun θ : ℝ ↦ θ ^ n * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ)) :=
  (integrable_pow_exp_half n hs).norm.mono' (by fun_prop) (ae_of_all _ fun θ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

private def expHalfI (s y : ℝ) (m : ℕ) (θ : ℝ) : ℂ :=
  ((θ ^ m * Real.exp (-s * θ ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (θ : ℂ))

private lemma integrable_expHalfI {s : ℝ} (hs : 0 < s) (y : ℝ) (m : ℕ) :
    Integrable (expHalfI s y m) :=
  (integrable_pow_exp_half m hs).norm.mono'
    (show AEStronglyMeasurable
      (fun θ : ℝ ↦ ((θ ^ m * Real.exp (-s * θ ^ 2 / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (y : ℂ) * (θ : ℂ))) volume by fun_prop)
    (ae_of_all _ fun θ ↦ by
      dsimp only [expHalfI]; rw [norm_mul, Complex.norm_real,
        show Complex.I * (y : ℂ) * (θ : ℂ) = ((y * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])

private lemma re_integral_expHalfI {s : ℝ} (hs : 0 < s) (y : ℝ) (m : ℕ) :
    (∫ θ : ℝ, expHalfI s y m θ).re =
      ∫ θ : ℝ, θ ^ m * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ) := by
  rw [← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (integrable_expHalfI hs y m)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only [expHalfI]; rw [Complex.reCLM_apply,
    show Complex.I * (y : ℂ) * (θ : ℂ) = ((y * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

private lemma integral_expHalfI_zero {s : ℝ} (hs : 0 < s) (y : ℝ) :
    ∫ θ : ℝ, expHalfI s y 0 θ = ((2 * Real.pi * contSrw1DGaussian s y : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((s / 2 : ℝ) : ℂ).re := by simpa using half_pos hs
  rw [integral_congr_ae (ae_of_all _ fun θ ↦ show expHalfI s y 0 θ =
      Complex.exp (Complex.I * (y : ℂ) * (θ : ℂ)) *
        Complex.exp (-((s / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) by
      dsimp [expHalfI]; rw [pow_zero, one_mul, Complex.ofReal_exp, mul_comm]; congr 2; push_cast
      ring),
    fourierIntegral_gaussian hb (y : ℂ),
    show ((Real.pi : ℂ) / ((s / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      (((2 * Real.pi / s) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) by
      rw [show (Real.pi : ℂ) / ((s / 2 : ℝ) : ℂ) = ((2 * Real.pi / s : ℝ) : ℂ) by
          push_cast; field_simp, Complex.ofReal_cpow (by positivity)]; push_cast; rfl,
    show Complex.exp (-(y : ℂ) ^ 2 / (4 * ((s / 2 : ℝ) : ℂ))) =
      ((Real.exp (-y ^ 2 / (2 * s)) : ℝ) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp; ring,
    ← Complex.ofReal_mul]
  congr 1; rw [contSrw1DGaussian_def, ← mul_assoc]; congr 1
  have h2pi := Real.two_pi_pos; have h2pis : (0 : ℝ) < 2 * Real.pi * s := by positivity
  rw [Real.div_rpow h2pi.le hs.le, neg_div, Real.rpow_neg h2pis.le, Real.mul_rpow h2pi.le hs.le,
    div_eq_mul_inv, mul_inv, ← mul_assoc,
    show 2 * Real.pi * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ = (2 * Real.pi) ^ ((1 : ℝ) / 2) by
      rw [← Real.rpow_neg h2pi.le]
      nth_rw 1 [← Real.rpow_one (2 * Real.pi)]
      rw [← Real.rpow_add h2pi]; congr 1; norm_num]

private lemma integral_exp_neg_mul_sq_mul_cos {s : ℝ} (hs : 0 < s) (y : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ : ℝ, Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ) =
      contSrw1DGaussian s y := by
  have h := congrArg Complex.re (integral_expHalfI_zero hs y)
  rw [re_integral_expHalfI hs y 0, Complex.ofReal_re] at h
  simp only [pow_zero, one_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Complex integration-by-parts recurrence for `∫ θ, expHalfI s y n θ`. -/
private lemma integral_pow_exp_ibp_complex {s : ℝ} (hs : 0 < s) (y : ℝ) (n : ℕ) :
    (s : ℂ) * ∫ θ : ℝ, expHalfI s y (n + 1) θ =
      (n : ℂ) * (if n = 0 then 0 else ∫ θ : ℝ, expHalfI s y (n - 1) θ) +
        Complex.I * (y : ℂ) * ∫ θ : ℝ, expHalfI s y n θ := by
  let u : ℝ → ℂ := fun θ ↦ (θ : ℂ) ^ n * Complex.exp (Complex.I * (y : ℂ) * (θ : ℂ))
  let u' : ℝ → ℂ := fun θ ↦
    ((n : ℂ) * (if n = 0 then 0 else (θ : ℂ) ^ (n - 1)) + Complex.I * (y : ℂ) * (θ : ℂ) ^ n) *
      Complex.exp (Complex.I * (y : ℂ) * (θ : ℂ))
  let v : ℝ → ℂ := fun θ ↦ -((Real.exp (-s * θ ^ 2 / 2) : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun θ ↦ ((s * θ * Real.exp (-s * θ ^ 2 / 2) : ℝ) : ℂ)
  have hu (θ : ℝ) : HasDerivAt u (u' θ) θ := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ n)
        ((n : ℂ) * (if n = 0 then 0 else (θ : ℂ) ^ (n - 1))) θ := by
      cases n with
      | zero => simp [hasDerivAt_const]
      | succ m => simpa using (hasDerivAt_pow (m + 1) (θ : ℂ)).comp_ofReal
    have he := (Complex.hasDerivAt_exp _).comp θ
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (y : ℂ)))
    exact (hp.mul he).congr_deriv (by dsimp only [u', Function.comp_apply]; ring)
  have hv (θ : ℝ) : HasDerivAt v (v' θ) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-s * t ^ 2 / 2))
        (s * θ * Real.exp (-s * θ ^ 2 / 2)) θ := by
      convert (((hasDerivAt_pow 2 θ).const_mul (-s)).div_const 2).exp.neg using 1; ring
    simpa [v, v'] using h1.ofReal_comp
  have h1_int : Integrable (fun θ : ℝ ↦
      (n : ℂ) * (if n = 0 then 0 else expHalfI s y (n - 1) θ)) := by
    cases n with
    | zero => simp
    | succ m => simpa using (integrable_expHalfI hs y m).const_mul ((m + 1 : ℕ) : ℂ)
  have h2_int := (integrable_expHalfI hs y n).const_mul (Complex.I * (y : ℂ))
  have hprod_eq (θ : ℝ) : -(u' θ * v θ) =
      (n : ℂ) * (if n = 0 then 0 else expHalfI s y (n - 1) θ) +
        Complex.I * (y : ℂ) * expHalfI s y n θ := by
    cases n <;> simp only [u', v, expHalfI, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] <;>
      push_cast <;> ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun θ _ ↦ hu θ) (fun θ _ ↦ hv θ)
    (((integrable_expHalfI hs y (n + 1)).const_mul (s : ℂ)).congr (ae_of_all _ fun θ ↦ by
      simp only [Pi.mul_apply, u, v', expHalfI]; push_cast; rw [pow_succ]; ring))
    ((h1_int.add h2_int).neg.congr (ae_of_all _ fun θ ↦ by
      simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, ← hprod_eq θ, neg_neg]))
    ((integrable_expHalfI hs y n).neg.congr (ae_of_all _ fun θ ↦ by
      simp only [Pi.neg_apply, Pi.mul_apply, u, v, expHalfI]; push_cast; ring))
  rwa [show ∫ θ : ℝ, u θ * v' θ = (s : ℂ) * ∫ θ : ℝ, expHalfI s y (n + 1) θ by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun θ ↦ by
        dsimp [u, v', expHalfI]; push_cast; rw [pow_succ]; ring),
    show -∫ θ : ℝ, u' θ * v θ = (n : ℂ) * (if n = 0 then 0 else ∫ θ : ℝ, expHalfI s y (n - 1) θ) +
        Complex.I * (y : ℂ) * ∫ θ : ℝ, expHalfI s y n θ by
      rw [← integral_neg, integral_congr_ae (ae_of_all _ hprod_eq), integral_add h1_int h2_int,
        integral_const_mul, integral_const_mul]; cases n <;> simp] at hibp

/-- Exact even Gaussian-Fourier moments up to order 8 via Hermite polynomials. -/
private lemma gaussian_fourier_moments {s : ℝ} (hs : 0 < s) (y : ℝ) :
    let C0 := 2 * Real.pi * contSrw1DGaussian s y; let u := y / Real.sqrt s
    (∫ θ : ℝ, θ ^ 4 * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ) =
        s ^ (-2 : ℤ) * (u ^ 4 - 6 * u ^ 2 + 3) * C0) ∧
    (∫ θ : ℝ, θ ^ 6 * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ) =
        s ^ (-3 : ℤ) * (-u ^ 6 + 15 * u ^ 4 - 45 * u ^ 2 + 15) * C0) ∧
    (∫ θ : ℝ, θ ^ 8 * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ) =
        s ^ (-4 : ℤ) * (u ^ 8 - 28 * u ^ 6 + 210 * u ^ 4 - 420 * u ^ 2 + 105) * C0) := by
  intro C0 u
  let I : ℕ → ℂ := fun m ↦ ∫ θ : ℝ, expHalfI s y m θ
  have hI0 : I 0 = (C0 : ℂ) := integral_expHalfI_zero hs y
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hrec (n : ℕ) : I (n + 1) =
      ((n : ℂ) * (if n = 0 then 0 else I (n - 1)) + Complex.I * (y : ℂ) * I n) / (s : ℂ) :=
    (eq_div_iff hsc).mpr (by rw [mul_comm]; exact integral_pow_exp_ibp_complex hs y n)
  have h1 := hrec 0; have h2 := hrec 1; have h3 := hrec 2; have h4 := hrec 3
  have h5 := hrec 4; have h6 := hrec 5; have h7 := hrec 6; have h8 := hrec 7
  simp only [↓reduceIte, Nat.cast_zero, zero_mul, zero_add, OfNat.ofNat_ne_zero,
    one_ne_zero] at h1 h2 h3 h4 h5 h6 h7 h8
  have hI4 : I 4 = (((3 / s ^ 2 - 6 * y ^ 2 / s ^ 3 + y ^ 4 / s ^ 4) * C0 : ℝ) : ℂ) := by
    rw [h4, h3, h2, h1, hI0]; push_cast; field_simp [hsc]; ring_nf
    simp only [Complex.I_sq, Complex.I_pow_four]; ring
  have hI6 : I 6 = (((15 / s ^ 3 - 45 * y ^ 2 / s ^ 4 + 15 * y ^ 4 / s ^ 5 -
      y ^ 6 / s ^ 6) * C0 : ℝ) : ℂ) := by
    rw [h6, h5, hI4, h3, h2, h1, hI0]; push_cast; field_simp [hsc]; ring_nf
    simp only [Complex.I_sq, Complex.I_pow_four]; ring
  have hI8 : I 8 = (((105 / s ^ 4 - 420 * y ^ 2 / s ^ 5 + 210 * y ^ 4 / s ^ 6 -
      28 * y ^ 6 / s ^ 7 + y ^ 8 / s ^ 8) * C0 : ℝ) : ℂ) := by
    rw [h8, h7, hI6, h5, hI4, h3, h2, h1, hI0]; push_cast; field_simp [hsc]; ring_nf
    simp only [Complex.I_sq, Complex.I_pow_four]; ring
  have hu2 : u ^ 2 = y ^ 2 / s := by dsimp [u]; rw [div_pow, Real.sq_sqrt hs.le]
  have hp4 : u ^ 4 = y ^ 4 / s ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]; ring
  have hp6 : u ^ 6 = y ^ 6 / s ^ 3 := by rw [show u ^ 6 = (u ^ 2) ^ 3 by ring, hu2]; ring
  have hp8 : u ^ 8 = y ^ 8 / s ^ 4 := by rw [show u ^ 8 = (u ^ 2) ^ 4 by ring, hu2]; ring
  exact ⟨by rw [← re_integral_expHalfI hs y 4, show (∫ θ, expHalfI s y 4 θ) = I 4 from rfl, hI4,
              Complex.ofReal_re, hp4, hu2, zpow_neg, zpow_ofNat]; field_simp [hs.ne']; ring,
    by rw [← re_integral_expHalfI hs y 6, show (∫ θ, expHalfI s y 6 θ) = I 6 from rfl, hI6,
          Complex.ofReal_re, hp6, hp4, hu2, zpow_neg, zpow_ofNat]; field_simp [hs.ne']; ring,
    by rw [← re_integral_expHalfI hs y 8, show (∫ θ, expHalfI s y 8 θ) = I 8 from rfl, hI8,
          Complex.ofReal_re, hp8, hp6, hp4, hu2, zpow_neg, zpow_ofNat]; field_simp [hs.ne']; ring⟩

private lemma pow_two_mul_exp_le (n : ℕ) (u : ℝ) :
    u ^ (2 * n) * Real.exp (-u ^ 2 / 2) ≤ (4 : ℝ) ^ n * (n ! : ℝ) * Real.exp (-u ^ 2 / 4) := by
  have h1 : (u ^ 2 / 4) ^ n / (n ! : ℝ) ≤ Real.exp (u ^ 2 / 4) :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (n + 1))
  rw [div_pow, div_div] at h1
  have h2 : u ^ (2 * n) ≤ (4 : ℝ) ^ n * (n ! : ℝ) * Real.exp (u ^ 2 / 4) := by
    rw [pow_mul]; linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ n * (n ! : ℝ))).mp h1]
  exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

private lemma integral_corr1 {s : ℝ} (hs : 0 < s) (y : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ : ℝ, (s * θ ^ 4 / 24) * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ) =
      contSrw1DGaussian s y * (hermite4 (y / Real.sqrt s) / (24 * s)) := by
  rw [integral_congr_ae (ae_of_all _ fun θ ↦ show (s * θ ^ 4 / 24) * Real.exp (-s * θ ^ 2 / 2) *
      Real.cos (y * θ) = (s / 24) * (θ ^ 4 * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ)) by ring),
    integral_const_mul, (gaussian_fourier_moments hs y).1, zpow_neg, zpow_ofNat, hermite4_def]
  field_simp [hs.ne', Real.two_pi_pos.ne']

/-- Second-order 1D Edgeworth correction integral
`(2 * π)⁻¹ * ∫ θ, (-s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152) * exp (-s * θ ^ 2 / 2) * cos (y * θ)`.
-/
def contSrw1DCorr2 (s y : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ : ℝ,
    (-s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152) * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ)

/-- Definitional expansion of `contSrw1DCorr2`. -/
theorem contSrw1DCorr2_def (s y : ℝ) :
    contSrw1DCorr2 s y =
      (2 * Real.pi)⁻¹ * ∫ θ : ℝ,
        (-s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152) *
          Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ) := (rfl)

private lemma two_pi_rpow_neg_half_le_one : (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≤ 1 := by
  rw [neg_div, Real.rpow_neg Real.two_pi_pos.le]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num))

private lemma contSrw1DGaussian_mul_poly_le {s y P C : ℝ} (hs : 0 < s)
    (hP : |P| * Real.exp (-(y / Real.sqrt s) ^ 2 / 2) ≤
      C * Real.exp (-(y / Real.sqrt s) ^ 2 / 4)) :
    contSrw1DGaussian s y * |P| ≤ C * s ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / (4 * s)) := by
  have hu2 : (y / Real.sqrt s) ^ 2 = y ^ 2 / s := by rw [div_pow, Real.sq_sqrt hs.le]
  rw [contSrw1DGaussian_def, Real.mul_rpow Real.two_pi_pos.le hs.le,
    show Real.exp (-y ^ 2 / (2 * s)) = Real.exp (-(y / Real.sqrt s) ^ 2 / 2) by
      congr 1; rw [hu2]; ring]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right two_pi_rpow_neg_half_le_one
    (by positivity : (0 : ℝ) ≤ s ^ (-(1 : ℝ) / 2))) hP (by positivity) (by positivity)
  rw [show Real.exp (-(y / Real.sqrt s) ^ 2 / 4) = Real.exp (-y ^ 2 / (4 * s)) by
    congr 1; rw [hu2]; ring] at h1
  linarith [show (2 * Real.pi) ^ (-(1 : ℝ) / 2) * s ^ (-(1 : ℝ) / 2) *
      Real.exp (-(y / Real.sqrt s) ^ 2 / 2) * |P| = (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        s ^ (-(1 : ℝ) / 2) * (|P| * Real.exp (-(y / Real.sqrt s) ^ 2 / 2)) by ring]

/-- Uniform Gaussian-decay bound on the first-order Hermite correction term. -/
theorem abs_contSrw1DGaussian_mul_hermite4_le {s : ℝ} (hs : 0 < s) (y : ℝ) :
    |contSrw1DGaussian s y * (hermite4 (y / Real.sqrt s) / (24 * s))| ≤
      20 * s ^ (-(3 : ℝ) / 2) * Real.exp (-y ^ 2 / (4 * s)) := by
  set u := y / Real.sqrt s
  have h4 := pow_two_mul_exp_le 2 u; norm_num [Nat.factorial] at h4
  have h2 := pow_two_mul_exp_le 1 u; norm_num [Nat.factorial] at h2
  have h0 : Real.exp (-u ^ 2 / 2) ≤ Real.exp (-u ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have hH : |hermite4 u| * Real.exp (-u ^ 2 / 2) ≤ 59 * Real.exp (-u ^ 2 / 4) := by
    have htri : |hermite4 u| ≤ u ^ 4 + 6 * u ^ 2 + 3 := by
      rw [hermite4_def, abs_le]
      exact ⟨by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)], by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_right htri (Real.exp_pos (-u ^ 2 / 2)).le]
  have hdiv := div_le_div_of_nonneg_right (contSrw1DGaussian_mul_poly_le hs hH)
    (by positivity : (0 : ℝ) ≤ 24 * s)
  have hpow : s ^ (-(1 : ℝ) / 2) / s = s ^ (-(3 : ℝ) / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs]; congr 1; norm_num
  rw [abs_mul, abs_of_nonneg (contSrw1DGaussian_nonneg hs y), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 24 * s), ← mul_div_assoc]
  rw [show 59 * s ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / (4 * s)) / (24 * s) =
      (59 / 24) * (s ^ (-(3 : ℝ) / 2) * Real.exp (-y ^ 2 / (4 * s))) by rw [← hpow]; ring] at hdiv
  nlinarith [show (0 : ℝ) ≤ s ^ (-(3 : ℝ) / 2) * Real.exp (-y ^ 2 / (4 * s)) by positivity]

/-- Uniform Gaussian-decay bound on the second-order 1D Edgeworth correction `contSrw1DCorr2`. -/
theorem abs_contSrw1DCorr2_le {s : ℝ} (hs : 0 < s) (y : ℝ) :
    |contSrw1DCorr2 s y| ≤ 200 * s ^ (-(5 : ℝ) / 2) * Real.exp (-y ^ 2 / (4 * s)) := by
  have hsplit : contSrw1DCorr2 s y = (2 * Real.pi)⁻¹ *
      (((-s / 720) * ∫ θ : ℝ, θ ^ 6 * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ)) +
        ((s ^ 2 / 1152) * ∫ θ : ℝ, θ ^ 8 * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ))) := by
    rw [contSrw1DCorr2_def]; congr 1; rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_pow_exp_sq_cos 6 hs y).const_mul _)
        ((integrable_pow_exp_sq_cos 8 hs y).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by ring)
  set u := y / Real.sqrt s; obtain ⟨_, hm6, hm8⟩ := gaussian_fourier_moments hs y
  set P : ℝ := -(-u ^ 6 + 15 * u ^ 4 - 45 * u ^ 2 + 15) / 720 +
    (u ^ 8 - 28 * u ^ 6 + 210 * u ^ 4 - 420 * u ^ 2 + 105) / 1152
  rw [hsplit, hm6, hm8, show (2 * Real.pi)⁻¹ *
      ((-s / 720) * (s ^ (-3 : ℤ) * (-u ^ 6 + 15 * u ^ 4 - 45 * u ^ 2 + 15) *
          (2 * Real.pi * contSrw1DGaussian s y)) +
        (s ^ 2 / 1152) * (s ^ (-4 : ℤ) * (u ^ 8 - 28 * u ^ 6 + 210 * u ^ 4 - 420 * u ^ 2 + 105) *
          (2 * Real.pi * contSrw1DGaussian s y))) = (contSrw1DGaussian s y * P) * s ^ (-2 : ℤ) by
      simp only [zpow_neg, zpow_ofNat, P]; field_simp [hs.ne', Real.two_pi_pos.ne']]
  have h8 := pow_two_mul_exp_le 4 u; norm_num [Nat.factorial] at h8
  have h6 := pow_two_mul_exp_le 3 u; norm_num [Nat.factorial] at h6
  have h4 := pow_two_mul_exp_le 2 u; norm_num [Nat.factorial] at h4
  have h2 := pow_two_mul_exp_le 1 u; norm_num [Nat.factorial] at h2
  have h0 : Real.exp (-u ^ 2 / 2) ≤ Real.exp (-u ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have hPexp : |P| * Real.exp (-u ^ 2 / 2) ≤ 200 * Real.exp (-u ^ 2 / 4) := by
    have hP_le : |P| ≤ u ^ 8 / 1152 + u ^ 6 / 30 + u ^ 4 / 4 + u ^ 2 / 2 + 1 := by
      rw [abs_le]; dsimp [P]
      have : 0 ≤ u ^ 8 ∧ 0 ≤ u ^ 6 ∧ 0 ≤ u ^ 4 ∧ 0 ≤ u ^ 2 :=
        ⟨by positivity, by positivity, by positivity, by positivity⟩
      constructor <;> nlinarith
    have hm := mul_le_mul_of_nonneg_right hP_le (Real.exp_pos (-u ^ 2 / 2)).le
    linarith [Real.exp_pos (-u ^ 2 / 4),
      show (u ^ 8 / 1152 + u ^ 6 / 30 + u ^ 4 / 4 + u ^ 2 / 2 + 1) * Real.exp (-u ^ 2 / 2) =
        u ^ 8 * Real.exp (-u ^ 2 / 2) / 1152 + u ^ 6 * Real.exp (-u ^ 2 / 2) / 30 +
        u ^ 4 * Real.exp (-u ^ 2 / 2) / 4 + u ^ 2 * Real.exp (-u ^ 2 / 2) / 2 +
        Real.exp (-u ^ 2 / 2) by ring]
  have hpow : s ^ (-(1 : ℝ) / 2) * s ^ (-2 : ℤ) = s ^ (-(5 : ℝ) / 2) := by
    rw [← Real.rpow_intCast s (-2), ← Real.rpow_add hs]; congr 1; norm_num
  rw [abs_mul, abs_mul, abs_of_nonneg (contSrw1DGaussian_nonneg hs y),
    abs_of_pos (zpow_pos hs (-2))]
  exact (mul_le_mul_of_nonneg_right (contSrw1DGaussian_mul_poly_le hs hPexp)
    (zpow_pos hs (-2)).le).trans_eq (by rw [← hpow]; ring)

/-- Elementary exponential-decay bound `exp (-a * x) ≤ n! / a ^ n * x ^ (-n)` for `a, x > 0`. -/
theorem exp_neg_mul_rpow_le {a : ℝ} (ha : 0 < a) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-a * x) ≤ (n ! : ℝ) / a ^ n * x ^ (-(n : ℝ)) := by
  have hterm : (a * x) ^ n / (n ! : ℝ) ≤ Real.exp (a * x) :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg ha.le hx.le) (n + 1))
  rw [show Real.exp (-a * x) = (Real.exp (a * x))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
    Real.rpow_neg hx.le, Real.rpow_natCast]
  exact (inv_anti₀ (by positivity) hterm).trans_eq (by rw [inv_div, mul_pow]; field_simp)

end GaussianFourierMoments

/-! ### Step 2: 1D 6th-Order Edgeworth Expansion of `contSrw1D` -/

section Edgeworth1D

private lemma integral_add3 {f0 f1 f2 : ℝ → ℝ}
    (h0 : Integrable f0) (h1 : Integrable f1) (h2 : Integrable f2) :
    ∫ x : ℝ, ((f0 x + f1 x) + f2 x) = ((∫ x : ℝ, f0 x) + ∫ x : ℝ, f1 x) + ∫ x : ℝ, f2 x := by
  have h01 : Integrable (fun x ↦ f0 x + f1 x) := h0.add h1
  rw [integral_add h01 h2, integral_add h0 h1]

private lemma integral_add4 {f0 f1 f2 f3 : ℝ → ℝ}
    (h0 : Integrable f0) (h1 : Integrable f1) (h2 : Integrable f2) (h3 : Integrable f3) :
    ∫ x : ℝ, (((f0 x + f1 x) + f2 x) + f3 x) =
      (((∫ x : ℝ, f0 x) + ∫ x : ℝ, f1 x) + ∫ x : ℝ, f2 x) + ∫ x : ℝ, f3 x := by
  have h012 : Integrable (fun x ↦ (f0 x + f1 x) + f2 x) := (h0.add h1).add h2
  rw [integral_add h012 h3, integral_add3 h0 h1 h2]

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h0 : 0 ≤ f 0) (hf' : ∀ x ≥ 0, 0 ≤ f' x) : ∀ x ≥ 0, 0 ≤ f x := fun x hx ↦ by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact h0
  · obtain ⟨c, hc, hm⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt) (fun y _ ↦ hd y)
    have h1 : 0 ≤ (f x - f 0) / (x - 0) := by rw [← hm]; exact hf' c hc.1.le
    rw [sub_zero] at h1
    linarith [(div_nonneg_iff.mp h1).resolve_right (fun h ↦ by linarith) |>.1]

/-- 8th-order Taylor remainder bound for `cos θ`. -/
private lemma abs_cos_sub_taylor6_le (θ : ℝ) :
    |Real.cos θ - (1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720)| ≤ θ ^ 8 / 40320 := by
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / ((n + 1)! : ℝ))
      (x ^ n / (n ! : ℝ)) x := by
    convert (hasDerivAt_pow (n + 1) x).div_const ((n + 1)! : ℝ) using 1
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; field_simp [Nat.factorial_ne_zero n]
  have h1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x := nonneg_of_deriv_nonneg
    (fun x ↦ (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)) (by simp)
    (fun x _ ↦ by linarith [Real.cos_le_one x])
  have h2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := nonneg_of_deriv_nonneg
    (fun x ↦ ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x 1).sub (hd 1 x))).congr_deriv
      (by norm_num [Nat.factorial]; ring)) (by simp) h1
  have h3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) := nonneg_of_deriv_nonneg
    (fun x ↦ ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub (hd 2 x))).congr_deriv
      (by norm_num [Nat.factorial])) (by simp) h2
  have h4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := nonneg_of_deriv_nonneg
    (fun x ↦ ((((hasDerivAt_const x 1).sub (hd 1 x)).add (hd 3 x)).sub
      (Real.hasDerivAt_cos x)).congr_deriv (by norm_num [Nat.factorial]; ring)) (by simp) h3
  have h5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := nonneg_of_deriv_nonneg
    (fun x ↦ ((((hasDerivAt_id x).sub (hd 2 x)).add (hd 4 x)).sub
      (Real.hasDerivAt_sin x)).congr_deriv (by norm_num [Nat.factorial])) (by simp) h4
  have h6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_deriv_nonneg (fun x ↦ ((Real.hasDerivAt_cos x).sub
      ((((hasDerivAt_const x 1).sub (hd 1 x)).add (hd 3 x)).sub (hd 5 x))).congr_deriv
      (by norm_num [Nat.factorial]; ring)) (by simp) h5
  have h7 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
    nonneg_of_deriv_nonneg (fun x ↦ ((Real.hasDerivAt_sin x).sub
      ((((hasDerivAt_id x).sub (hd 2 x)).add (hd 4 x)).sub (hd 6 x))).congr_deriv
      (by norm_num [Nat.factorial])) (by simp) h6
  have h8 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x :=
    nonneg_of_deriv_nonneg (fun x ↦ ((((((hasDerivAt_const x 1).sub (hd 1 x)).add (hd 3 x)).sub
      (hd 5 x)).add (hd 7 x)).sub (Real.hasDerivAt_cos x)).congr_deriv
      (by norm_num [Nat.factorial]; ring)) (by simp) h7
  have hlo := h6 |θ| (abs_nonneg θ); have hhi := h8 |θ| (abs_nonneg θ)
  have hev (k : ℕ) : |θ| ^ (2 * k) = θ ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
  rw [Real.cos_abs, sq_abs, hev 2, hev 3] at hlo
  rw [Real.cos_abs, sq_abs, hev 2, hev 3, hev 4] at hhi
  rw [abs_le]; exact ⟨by linarith [show (0 : ℝ) ≤ θ ^ 8 / 40320 by positivity], by linarith⟩

private lemma abs_exp_sub_quad_le {w : ℝ} (hw : |w| ≤ 1) :
    |Real.exp w - (1 + w + w ^ 2 / 2)| ≤ |w| ^ 3 := by
  have hb := Real.exp_bound hw (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb; norm_num [Nat.factorial] at hb
  have : |Real.exp w - (1 + w + w ^ 2 / 2)| ≤ |w| ^ 3 * (2 / 9) := by simpa [add_assoc] using hb
  nlinarith [show (0 : ℝ) ≤ |w| ^ 3 by positivity]

private def edgeworthPoly (s θ : ℝ) : ℝ :=
  1 + s * θ ^ 4 / 24 + (-s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152)

private lemma integrable_edgeworth {s : ℝ} (hs : 0 < s) (y : ℝ) :
    Integrable (fun θ : ℝ ↦ Real.exp (-s * θ ^ 2 / 2) * edgeworthPoly s θ * Real.cos (y * θ)) :=
  ((((integrable_pow_exp_sq_cos 0 hs y).add
      ((integrable_pow_exp_sq_cos 4 hs y).const_mul (s / 24))).add
    ((integrable_pow_exp_sq_cos 6 hs y).const_mul (-s / 720))).add
    ((integrable_pow_exp_sq_cos 8 hs y).const_mul (s ^ 2 / 1152))).congr
    (ae_of_all _ fun θ ↦ by simp only [Pi.add_apply, pow_zero, one_mul, edgeworthPoly]; ring)

private lemma abs_exp_cos_sub_edgeworth_le {s θ : ℝ} (hs : 1 ≤ s)
    (hθ : |θ| ≤ s ^ (-(3 : ℝ) / 8)) :
    |Real.exp (-s * (1 - Real.cos θ)) - Real.exp (-s * θ ^ 2 / 2) * edgeworthPoly s θ| ≤
      Real.exp (-s * θ ^ 2 / 2) * (s * θ ^ 8 / 40320 + s ^ 2 * θ ^ 10 + s ^ 3 * θ ^ 12) := by
  have hs_pos : 0 < s := by linarith
  have hθ2_le : θ ^ 2 ≤ 1 := by
    have := hθ.trans (Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num))
    rw [← sq_abs]; nlinarith [abs_nonneg θ]
  have hθ4_bound : s * θ ^ 4 ≤ 1 := by
    have h1 : θ ^ 4 ≤ s ^ (-(3 : ℝ) / 2) := by
      rw [show θ ^ 4 = |θ| ^ 4 by rw [show θ ^ 4 = (θ ^ 2) ^ 2 by ring, ← sq_abs θ]; ring]
      exact (pow_le_pow_left₀ (abs_nonneg θ) hθ 4).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; congr 1; norm_num)
    calc s * θ ^ 4 ≤ s ^ (1 : ℝ) * s ^ (-(3 : ℝ) / 2) := by rw [Real.rpow_one]; gcongr
      _ = s ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hs_pos]; congr 1; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)
  set r : ℝ := Real.cos θ - 1 + θ ^ 2 / 2; set w : ℝ := s * r
  have hr_taylor : |r - (θ ^ 4 / 24 - θ ^ 6 / 720)| ≤ θ ^ 8 / 40320 := by
    simpa [r, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using abs_cos_sub_taylor6_le θ
  have h8le6 : θ ^ 8 ≤ θ ^ 6 := (mul_le_of_le_one_right (by positivity) hθ2_le).trans_eq' (by ring)
  have h6le4 : θ ^ 6 ≤ θ ^ 4 := (mul_le_of_le_one_right (by positivity) hθ2_le).trans_eq' (by ring)
  have hr_le : |r| ≤ θ ^ 4 / 24 := by
    have := abs_le.mp hr_taylor; rw [abs_le]
    exact ⟨by nlinarith [show (0 : ℝ) ≤ θ ^ 8 by positivity], by nlinarith⟩
  have hw_le : |w| ≤ s * θ ^ 4 / 24 := by
    dsimp [w]; rw [abs_mul, abs_of_pos hs_pos]
    exact (mul_le_mul_of_nonneg_left hr_le hs_pos.le).trans_eq (by ring)
  have hexp_w := abs_exp_sub_quad_le (hw_le.trans (by linarith))
  rw [show Real.exp (-s * (1 - Real.cos θ)) = Real.exp (-s * θ ^ 2 / 2) * Real.exp w by
      rw [← Real.exp_add]; congr 1; dsimp [w, r]; ring,
    ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have htri := abs_sub_le (Real.exp w) (1 + w + w ^ 2 / 2) (edgeworthPoly s θ)
  have hcube : |w| ^ 3 ≤ s ^ 3 * θ ^ 12 / 13824 :=
    (pow_le_pow_left₀ (abs_nonneg w) hw_le 3).trans_eq (by ring)
  have hrm : |r - θ ^ 4 / 24| ≤ θ ^ 6 / 600 := by
    have := abs_le.mp hr_taylor; rw [abs_le]
    exact ⟨by nlinarith, by nlinarith [show (0 : ℝ) ≤ θ ^ 8 by positivity]⟩
  have hrp : |r + θ ^ 4 / 24| ≤ θ ^ 4 / 12 := by
    have := abs_add_le r (θ ^ 4 / 24)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ θ ^ 4 / 24)] at this; linarith
  have hdiff : |(1 + w + w ^ 2 / 2) - edgeworthPoly s θ| ≤
      s * θ ^ 8 / 40320 + s ^ 2 * θ ^ 10 / 2 := by
    rw [show (1 + w + w ^ 2 / 2) - edgeworthPoly s θ = s * (r - (θ ^ 4 / 24 - θ ^ 6 / 720)) +
        s ^ 2 / 2 * ((r - θ ^ 4 / 24) * (r + θ ^ 4 / 24)) by dsimp [w, edgeworthPoly]; ring]
    have ht1 : |s * (r - (θ ^ 4 / 24 - θ ^ 6 / 720))| ≤ s * θ ^ 8 / 40320 := by
      rw [abs_mul, abs_of_pos hs_pos]; nlinarith
    have ht2 : |s ^ 2 / 2 * ((r - θ ^ 4 / 24) * (r + θ ^ 4 / 24))| ≤ s ^ 2 * θ ^ 10 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2 / 2), abs_mul]
      have := (mul_le_mul hrm hrp (abs_nonneg _) (by positivity)).trans_eq
        (show (θ ^ 6 / 600) * (θ ^ 4 / 12) = θ ^ 10 / 7200 by ring)
      nlinarith [show (0 : ℝ) ≤ s ^ 2 * θ ^ 10 by positivity]
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  nlinarith [show (0 : ℝ) ≤ s ^ 2 * θ ^ 10 by positivity,
    show (0 : ℝ) ≤ s ^ 3 * θ ^ 12 by positivity]

private lemma integral_pow_even_exp_sq_le (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ θ : ℝ, θ ^ (2 * m) * Real.exp (-s * θ ^ 2 / 2) ≤
      (4 : ℝ) ^ m * (m ! : ℝ) * 4 * s ^ (-((2 * m + 1 : ℕ) : ℝ) / 2) := by
  have hpoint (θ : ℝ) : θ ^ (2 * m) * Real.exp (-s * θ ^ 2 / 2) ≤
      (4 : ℝ) ^ m * (m ! : ℝ) * s ^ (-(m : ℝ)) * Real.exp (-(s / 4) * θ ^ 2) := by
    have h := pow_two_mul_exp_le m (Real.sqrt s * θ)
    rw [mul_pow, show Real.sqrt s ^ (2 * m) = s ^ m by rw [pow_mul, Real.sq_sqrt hs.le],
      show -(Real.sqrt s * θ) ^ 2 / 2 = -s * θ ^ 2 / 2 by rw [mul_pow, Real.sq_sqrt hs.le]; ring,
      show -(Real.sqrt s * θ) ^ 2 / 4 = -(s / 4) * θ ^ 2 by rw [mul_pow, Real.sq_sqrt hs.le]; ring]
      at h
    have hsm : (0 : ℝ) < s ^ m := pow_pos hs m
    have hdiv := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hsm.le)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsm.ne', one_mul] at hdiv
    exact hdiv.trans_eq (by rw [Real.rpow_neg hs.le, Real.rpow_natCast]; ring)
  refine (integral_mono (integrable_pow_exp_half (2 * m) hs)
    ((integrable_exp_neg_mul_sq (by linarith : (0 : ℝ) < s / 4)).const_mul _) hpoint).trans ?_
  rw [integral_const_mul, integral_gaussian (s / 4)]
  have hsqrt : Real.sqrt (Real.pi / (s / 4)) ≤ 4 * s ^ (-(1 : ℝ) / 2) := by
    rw [show Real.pi / (s / 4) = (4 * Real.pi) * s⁻¹ by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow s⁻¹, Real.inv_rpow hs.le,
      ← Real.rpow_neg hs.le, neg_div]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_four])) (by positivity)
  have hpow : s ^ (-(m : ℝ)) * s ^ (-(1 : ℝ) / 2) = s ^ (-((2 * m + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add hs]; congr 1; push_cast; ring
  exact (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq (by rw [← hpow]; ring)

private lemma scaled_even_moment_le {s : ℝ} (hs : 1 ≤ s) (m k : ℕ) (hk : k ≤ m) :
    s ^ k * (∫ θ : ℝ, θ ^ (2 * m) * Real.exp (-(s / 2) * θ ^ 2 / 2)) ≤
      (4 : ℝ) ^ m * (m ! : ℝ) * 4 * (2 : ℝ) ^ (2 * m + 1) * s ^ (-(1 : ℝ) / 2) := by
  have hs_pos : 0 < s := by linarith
  have hm := integral_pow_even_exp_sq_le m (half_pos hs_pos)
  rw [Real.div_rpow hs_pos.le (by norm_num : (0 : ℝ) ≤ 2), neg_div,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hm
  have h2 : (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (2 * m + 1) := by
    rw [← Real.rpow_natCast (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m + 1)])
  have hexp : s ^ k * s ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) ≤ s ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast s k, ← Real.rpow_add hs_pos]
    exact Real.rpow_le_rpow_of_exponent_le hs
      (by have : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk; push_cast; linarith)
  have h1 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ s ^ k)
  rw [show s ^ k * ((4 : ℝ) ^ m * (m ! : ℝ) * 4 *
        (s ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2))) =
      (4 : ℝ) ^ m * (m ! : ℝ) * 4 * (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) *
        (s ^ k * s ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2))) by ring] at h1
  exact h1.trans (mul_le_mul (by gcongr) hexp (by positivity) (by positivity))

private lemma s_mul_delta_sq {s : ℝ} (hs : 0 < s) :
    s * (s ^ (-(3 : ℝ) / 8)) ^ 2 = s ^ ((1 : ℝ) / 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
    show s * s ^ (-(3 : ℝ) / 8 * (2 : ℕ)) = s ^ (1 : ℝ) * s ^ (-(3 : ℝ) / 8 * (2 : ℕ)) by
      rw [Real.rpow_one], ← Real.rpow_add hs]; congr 1; norm_num

private lemma edgeworth_partA {s : ℝ} (hs : 1 ≤ s) (y : ℝ) :
    let δ := s ^ (-(3 : ℝ) / 8)
    let f := fun θ : ℝ ↦ Real.exp (-s * (1 - Real.cos θ)) * Real.cos (y * θ)
    |(2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(-δ), f θ) + (∫ θ in δ..Real.pi, f θ))| ≤
      (14 ! : ℝ) / (2 / Real.pi ^ 2) ^ 14 * s ^ (-(7 : ℝ) / 2) := by
  intro δ f; have hs_pos : 0 < s := by linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hs_pos _
  have hδ_lt_pi : δ < Real.pi := lt_of_le_of_lt
    (Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)) (by linarith [Real.pi_gt_three])
  set a : ℝ := 2 / Real.pi ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  set B : ℝ := (14 ! : ℝ) / a ^ 14 * s ^ (-(7 : ℝ) / 2)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hpt {θ : ℝ} (h1 : δ ≤ |θ|) (h2 : |θ| ≤ Real.pi) : |f θ| ≤ B := by
    have hcos : a * θ ^ 2 ≤ 1 - Real.cos θ := by
      have := Real.cos_le_one_sub_mul_cos_sq h2; dsimp [a]; linarith
    have hθ2 : δ ^ 2 ≤ θ ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ hδ_pos.le h1 2
    have hexp : Real.exp (-s * (1 - Real.cos θ)) ≤ Real.exp (-a * s ^ ((1 : ℝ) / 4)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hθ2 (mul_nonneg ha.le hs_pos.le)
      have := mul_le_mul_of_nonneg_left hcos hs_pos.le
      rw [show -a * s ^ ((1 : ℝ) / 4) = -(a * s * δ ^ 2) by
        dsimp [δ]; rw [← s_mul_delta_sq hs_pos]; ring]; linarith
    have htail := exp_neg_mul_rpow_le ha 14 (Real.rpow_pos_of_pos hs_pos ((1 : ℝ) / 4))
    rw [← Real.rpow_mul hs_pos.le,
      show ((1 : ℝ) / 4) * -((14 : ℕ) : ℝ) = -(7 : ℝ) / 2 by norm_num] at htail
    dsimp [f]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
      (hexp.trans htail)
  have hA1 : |∫ θ in (-Real.pi)..(-δ), f θ| ≤ Real.pi * B := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -δ)
      (f := f) (C := B) fun θ hθ ↦ by
        rw [uIoc_of_le (by linarith)] at hθ; have hneg : θ < 0 := by linarith [hθ.2]
        simpa [Real.norm_eq_abs] using hpt
          (by rw [abs_of_neg hneg]; linarith [hθ.2]) (by rw [abs_of_neg hneg]; linarith [hθ.1])
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ -δ - -Real.pi)] at h; nlinarith
  have hA2 : |∫ θ in δ..Real.pi, f θ| ≤ Real.pi * B := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi)
      (f := f) (C := B) fun θ hθ ↦ by
        rw [uIoc_of_le hδ_lt_pi.le] at hθ; have hpos : 0 < θ := by linarith [hθ.1]
        simpa [Real.norm_eq_abs] using hpt
          (by rw [abs_of_pos hpos]; linarith [hθ.1]) (by rw [abs_of_pos hpos]; linarith [hθ.2])
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.pi - δ)] at h; nlinarith
  rw [abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hA1 hA2))
    (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero]; ring)

private lemma edgeworth_partB {s : ℝ} (hs : 1 ≤ s) (y : ℝ) :
    let δ := s ^ (-(3 : ℝ) / 8)
    let f := fun θ : ℝ ↦ Real.exp (-s * (1 - Real.cos θ)) * Real.cos (y * θ)
    let g := fun θ : ℝ ↦ Real.exp (-s * θ ^ 2 / 2) * edgeworthPoly s θ * Real.cos (y * θ)
    |(2 * Real.pi)⁻¹ * ∫ θ in Ioc (-δ) δ, (f θ - g θ)| ≤ 10 ^ 9 * s ^ (-(7 : ℝ) / 2) := by
  intro δ f g; have hs_pos : 0 < s := by linarith
  have i8 := (integrable_pow_exp_half 8 hs_pos).const_mul (s / 40320)
  have i10 := (integrable_pow_exp_half 10 hs_pos).const_mul (s ^ 2)
  have i12 := (integrable_pow_exp_half 12 hs_pos).const_mul (s ^ 3)
  have hdom : Integrable (fun θ : ℝ ↦
      Real.exp (-s * θ ^ 2 / 2) * (s * θ ^ 8 / 40320 + s ^ 2 * θ ^ 10 + s ^ 3 * θ ^ 12)) :=
    ((i8.add i10).add i12).congr (ae_of_all _ fun θ ↦ by simp only [Pi.add_apply]; ring)
  have hdom_eval : ∫ θ : ℝ, Real.exp (-s * θ ^ 2 / 2) *
        (s * θ ^ 8 / 40320 + s ^ 2 * θ ^ 10 + s ^ 3 * θ ^ 12) =
      (s / 40320) * (∫ θ : ℝ, θ ^ 8 * Real.exp (-s * θ ^ 2 / 2)) +
      s ^ 2 * (∫ θ : ℝ, θ ^ 10 * Real.exp (-s * θ ^ 2 / 2)) +
      s ^ 3 * (∫ θ : ℝ, θ ^ 12 * Real.exp (-s * θ ^ 2 / 2)) := by
    rw [integral_congr_ae (ae_of_all _ fun θ ↦ show Real.exp (-s * θ ^ 2 / 2) *
          (s * θ ^ 8 / 40320 + s ^ 2 * θ ^ 10 + s ^ 3 * θ ^ 12) =
        (((s / 40320) * (θ ^ 8 * Real.exp (-s * θ ^ 2 / 2)) +
          s ^ 2 * (θ ^ 10 * Real.exp (-s * θ ^ 2 / 2))) +
          s ^ 3 * (θ ^ 12 * Real.exp (-s * θ ^ 2 / 2))) by ring),
      integral_add3 i8 i10 i12, integral_const_mul, integral_const_mul, integral_const_mul]
  have hint : IntegrableOn (fun θ ↦ f θ - g θ) (Ioc (-δ) δ) :=
    (show Continuous (fun θ ↦ f θ - g θ) by dsimp [f, g, edgeworthPoly]; fun_prop).integrableOn_Ioc
  have h1 : |∫ θ in Ioc (-δ) δ, (f θ - g θ)| ≤
      (s / 40320) * (∫ θ : ℝ, θ ^ 8 * Real.exp (-s * θ ^ 2 / 2)) +
      s ^ 2 * (∫ θ : ℝ, θ ^ 10 * Real.exp (-s * θ ^ 2 / 2)) +
      s ^ 3 * (∫ θ : ℝ, θ ^ 12 * Real.exp (-s * θ ^ 2 / 2)) := by
    rw [← hdom_eval]
    calc |∫ θ in Ioc (-δ) δ, (f θ - g θ)|
        ≤ ∫ θ in Ioc (-δ) δ, |f θ - g θ| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun θ ↦ f θ - g θ)
      _ ≤ ∫ θ in Ioc (-δ) δ, Real.exp (-s * θ ^ 2 / 2) *
            (s * θ ^ 8 / 40320 + s ^ 2 * θ ^ 10 + s ^ 3 * θ ^ 12) :=
          setIntegral_mono_on hint.abs hdom.integrableOn measurableSet_Ioc fun θ hθ ↦ by
            rw [show f θ - g θ = (Real.exp (-s * (1 - Real.cos θ)) -
                Real.exp (-s * θ ^ 2 / 2) * edgeworthPoly s θ) * Real.cos (y * θ) by
                dsimp [f, g]; ring, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
              (abs_exp_cos_sub_edgeworth_le hs (abs_le.mpr ⟨le_of_lt hθ.1, hθ.2⟩))
      _ ≤ _ := setIntegral_le_integral hdom (ae_of_all _ fun θ ↦ by positivity)
  have hterm (m k : ℕ) (hmk : (k : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2 = -(7 : ℝ) / 2) :
      s ^ k * (∫ θ : ℝ, θ ^ (2 * m) * Real.exp (-s * θ ^ 2 / 2)) ≤
        (4 : ℝ) ^ m * (m ! : ℝ) * 4 * s ^ (-(7 : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (integral_pow_even_exp_sq_le m hs_pos) (by positivity)).trans_eq
      (by rw [show s ^ k * ((4 : ℝ) ^ m * (m ! : ℝ) * 4 * s ^ (-((2 * m + 1 : ℕ) : ℝ) / 2)) =
            (4 : ℝ) ^ m * (m ! : ℝ) * 4 * (s ^ k * s ^ (-((2 * m + 1 : ℕ) : ℝ) / 2)) by ring,
          ← Real.rpow_natCast s k, ← Real.rpow_add hs_pos]; congr 2; linarith)
  have b8 := hterm 4 1 (by norm_num); rw [pow_one] at b8
  have b10 := hterm 5 2 (by norm_num); have b12 := hterm 6 3 (by norm_num)
  have hnum : (4 : ℝ) ^ 4 * (4 ! : ℝ) * 4 / 40320 +
      (4 : ℝ) ^ 5 * (5 ! : ℝ) * 4 + (4 : ℝ) ^ 6 * (6 ! : ℝ) * 4 ≤ 10 ^ 9 := by
    norm_num [Nat.factorial]
  rw [abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
    (h1.trans (by nlinarith [show (0 : ℝ) ≤ s ^ (-(7 : ℝ) / 2) by positivity]))
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma edgeworth_partC {s : ℝ} (hs : 1 ≤ s) (y : ℝ) :
    let δ := s ^ (-(3 : ℝ) / 8)
    let g := fun θ : ℝ ↦ Real.exp (-s * θ ^ 2 / 2) * edgeworthPoly s θ * Real.cos (y * θ)
    |(2 * Real.pi)⁻¹ * ∫ θ in (Ioc (-δ) δ)ᶜ, g θ| ≤
      ((12 ! : ℝ) / (1 / 4 : ℝ) ^ 12 * 10 ^ 8) * s ^ (-(7 : ℝ) / 2) := by
  intro δ g; have hs_pos : 0 < s := by linarith
  have hs2 : 0 < s / 2 := half_pos hs_pos
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hs_pos _
  set E0 : ℝ := Real.exp (-(1 / 4 : ℝ) * s ^ ((1 : ℝ) / 4))
  have hE0_le : E0 ≤ (12 ! : ℝ) / (1 / 4 : ℝ) ^ 12 * s ^ (-(3 : ℝ)) := by
    have h := exp_neg_mul_rpow_le (by norm_num : (0 : ℝ) < 1 / 4) 12
      (Real.rpow_pos_of_pos hs_pos ((1 : ℝ) / 4))
    rwa [← Real.rpow_mul hs_pos.le,
      show ((1 : ℝ) / 4) * -((12 : ℕ) : ℝ) = -(3 : ℝ) by norm_num] at h
  have i0 := integrable_pow_exp_half 0 hs2
  have i4 := (integrable_pow_exp_half 4 hs2).const_mul (s / 24)
  have i6 := (integrable_pow_exp_half 6 hs2).const_mul (s / 720)
  have i8 := (integrable_pow_exp_half 8 hs2).const_mul (s ^ 2 / 1152)
  have hdom_C : Integrable (fun θ : ℝ ↦ E0 * (Real.exp (-(s / 2) * θ ^ 2 / 2) *
      (1 + s * θ ^ 4 / 24 + s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152))) :=
    ((((i0.add i4).add i6).add i8).const_mul E0).congr (ae_of_all _ fun θ ↦ by
      simp only [Pi.add_apply, pow_zero, one_mul]; ring)
  have hdom_eval : ∫ θ : ℝ, E0 * (Real.exp (-(s / 2) * θ ^ 2 / 2) *
        (1 + s * θ ^ 4 / 24 + s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152)) =
      E0 * ((∫ θ : ℝ, θ ^ 0 * Real.exp (-(s / 2) * θ ^ 2 / 2)) +
        (s / 24) * (∫ θ : ℝ, θ ^ 4 * Real.exp (-(s / 2) * θ ^ 2 / 2)) +
        (s / 720) * (∫ θ : ℝ, θ ^ 6 * Real.exp (-(s / 2) * θ ^ 2 / 2)) +
        (s ^ 2 / 1152) * (∫ θ : ℝ, θ ^ 8 * Real.exp (-(s / 2) * θ ^ 2 / 2))) := by
    rw [integral_const_mul, integral_congr_ae (ae_of_all _ fun θ ↦ show
        Real.exp (-(s / 2) * θ ^ 2 / 2) *
          (1 + s * θ ^ 4 / 24 + s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152) =
        (((θ ^ 0 * Real.exp (-(s / 2) * θ ^ 2 / 2) +
          (s / 24) * (θ ^ 4 * Real.exp (-(s / 2) * θ ^ 2 / 2))) +
          (s / 720) * (θ ^ 6 * Real.exp (-(s / 2) * θ ^ 2 / 2))) +
          (s ^ 2 / 1152) * (θ ^ 8 * Real.exp (-(s / 2) * θ ^ 2 / 2))) by
          rw [pow_zero, one_mul]; ring),
      integral_add4 i0 i4 i6 i8, integral_const_mul, integral_const_mul, integral_const_mul]
  have h1 : |∫ θ in (Ioc (-δ) δ)ᶜ, g θ| ≤
      E0 * ((∫ θ : ℝ, θ ^ 0 * Real.exp (-(s / 2) * θ ^ 2 / 2)) +
        (s / 24) * (∫ θ : ℝ, θ ^ 4 * Real.exp (-(s / 2) * θ ^ 2 / 2)) +
        (s / 720) * (∫ θ : ℝ, θ ^ 6 * Real.exp (-(s / 2) * θ ^ 2 / 2)) +
        (s ^ 2 / 1152) * (∫ θ : ℝ, θ ^ 8 * Real.exp (-(s / 2) * θ ^ 2 / 2))) := by
    rw [← hdom_eval]
    calc |∫ θ in (Ioc (-δ) δ)ᶜ, g θ|
        ≤ ∫ θ in (Ioc (-δ) δ)ᶜ, |g θ| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
      _ ≤ ∫ θ in (Ioc (-δ) δ)ᶜ, E0 * (Real.exp (-(s / 2) * θ ^ 2 / 2) *
            (1 + s * θ ^ 4 / 24 + s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152)) := by
          refine setIntegral_mono_on (integrable_edgeworth hs_pos y).integrableOn.abs
            hdom_C.integrableOn measurableSet_Ioc.compl fun θ hθ ↦ ?_
          have hδ_le_abs : δ ≤ |θ| := by
            rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hθ
            rcases hθ with hle | hgt
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hexp_sp : Real.exp (-s * θ ^ 2 / 2) ≤ E0 * Real.exp (-(s / 2) * θ ^ 2 / 2) := by
            rw [show Real.exp (-s * θ ^ 2 / 2) =
                Real.exp (-s * θ ^ 2 / 4) * Real.exp (-(s / 2) * θ ^ 2 / 2) by
                  rw [← Real.exp_add]; congr 1; ring]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            have hθ2 : δ ^ 2 ≤ θ ^ 2 := by
              rw [← sq_abs θ]; exact pow_le_pow_left₀ hδ_pos.le hδ_le_abs 2
            have := mul_le_mul_of_nonneg_left hθ2 hs_pos.le
            rw [s_mul_delta_sq hs_pos] at this; linarith
          have hP_abs : |edgeworthPoly s θ| ≤
              1 + s * θ ^ 4 / 24 + s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152 := by
            rw [abs_le]; dsimp [edgeworthPoly]
            have : 0 ≤ s * θ ^ 4 ∧ 0 ≤ s * θ ^ 6 ∧ 0 ≤ s ^ 2 * θ ^ 8 :=
              ⟨by positivity, by positivity, by positivity⟩
            constructor <;> linarith
          dsimp [g]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact ((mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
            (mul_le_mul hexp_sp hP_abs (abs_nonneg _) (by positivity))).trans_eq (by ring)
      _ ≤ _ := setIntegral_le_integral hdom_C (ae_of_all _ fun θ ↦ by positivity)
  have hb0 := scaled_even_moment_le hs 0 0 (by omega)
  have hb4 := scaled_even_moment_le hs 2 1 (by omega)
  have hb6 := scaled_even_moment_le hs 3 1 (by omega)
  have hb8 := scaled_even_moment_le hs 4 2 (by omega)
  simp only [pow_zero, one_mul, pow_one] at hb0 hb4 hb6
  have hnum : (4 : ℝ) ^ 0 * (0 ! : ℝ) * 4 * (2 : ℝ) ^ 1 +
      (4 : ℝ) ^ 2 * (2 ! : ℝ) * 4 * (2 : ℝ) ^ 5 / 24 +
      (4 : ℝ) ^ 3 * (3 ! : ℝ) * 4 * (2 : ℝ) ^ 7 / 720 +
      (4 : ℝ) ^ 4 * (4 ! : ℝ) * 4 * (2 : ℝ) ^ 9 / 1152 ≤ 10 ^ 8 := by norm_num [Nat.factorial]
  have hsum_C : (∫ θ : ℝ, θ ^ 0 * Real.exp (-(s / 2) * θ ^ 2 / 2)) +
      (s / 24) * (∫ θ : ℝ, θ ^ 4 * Real.exp (-(s / 2) * θ ^ 2 / 2)) +
      (s / 720) * (∫ θ : ℝ, θ ^ 6 * Real.exp (-(s / 2) * θ ^ 2 / 2)) +
      (s ^ 2 / 1152) * (∫ θ : ℝ, θ ^ 8 * Real.exp (-(s / 2) * θ ^ 2 / 2)) ≤
      10 ^ 8 * s ^ (-(1 : ℝ) / 2) := by
    nlinarith [show (0 : ℝ) ≤ s ^ (-(1 : ℝ) / 2) by positivity]
  have hpow72 : s ^ (-(3 : ℝ)) * s ^ (-(1 : ℝ) / 2) = s ^ (-(7 : ℝ) / 2) := by
    rw [← Real.rpow_add hs_pos]; congr 1; norm_num
  rw [abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  calc (2 * Real.pi)⁻¹ * |∫ θ in (Ioc (-δ) δ)ᶜ, g θ|
      ≤ 1 * (E0 * (10 ^ 8 * s ^ (-(1 : ℝ) / 2))) :=
        mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
          (h1.trans (mul_le_mul_of_nonneg_left hsum_C (Real.exp_pos _).le))
          (abs_nonneg _) zero_le_one
    _ ≤ ((12 ! : ℝ) / (1 / 4 : ℝ) ^ 12 * s ^ (-(3 : ℝ))) * (10 ^ 8 * s ^ (-(1 : ℝ) / 2)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hE0_le (by positivity)
    _ = ((12 ! : ℝ) / (1 / 4 : ℝ) ^ 12 * 10 ^ 8) * s ^ (-(7 : ℝ) / 2) := by rw [← hpow72]; ring

/-- 1D 6th-order Edgeworth expansion of `contSrw1D s k` for all `1 ≤ s` and `k : ℤ`. -/
theorem exists_contSrw1D_edgeworth_bound :
    ∃ C > 0, ∀ {s : ℝ}, 1 ≤ s → ∀ k : ℤ,
      |contSrw1D s k -
        (contSrw1DGaussian s (k : ℝ) *
          (1 + hermite4 ((k : ℝ) / Real.sqrt s) / (24 * s)) +
            contSrw1DCorr2 s (k : ℝ))| ≤ C * s ^ (-(7 : ℝ) / 2) := by
  refine ⟨(14 ! : ℝ) / (2 / Real.pi ^ 2) ^ 14 + 10 ^ 9 + (12 ! : ℝ) / (1 / 4 : ℝ) ^ 12 * 10 ^ 8,
    by positivity, ?_⟩
  intro s hs k; have hs_pos : 0 < s := by linarith
  set δ : ℝ := s ^ (-(3 : ℝ) / 8); have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hs_pos _
  set y : ℝ := (k : ℝ)
  set f : ℝ → ℝ := fun θ ↦ Real.exp (-s * (1 - Real.cos θ)) * Real.cos (y * θ)
  set g : ℝ → ℝ := fun θ ↦ Real.exp (-s * θ ^ 2 / 2) * edgeworthPoly s θ * Real.cos (y * θ)
  have i0 : Integrable (fun θ : ℝ ↦ Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ)) :=
    (integrable_pow_exp_sq_cos 0 hs_pos y).congr
      (ae_of_all _ fun θ ↦ by dsimp only; rw [pow_zero, one_mul])
  have i1 : Integrable (fun θ : ℝ ↦
      (s * θ ^ 4 / 24) * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ)) :=
    ((integrable_pow_exp_sq_cos 4 hs_pos y).const_mul (s / 24)).congr
      (ae_of_all _ fun θ ↦ by dsimp only; ring)
  have i2 : Integrable (fun θ : ℝ ↦ (-s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152) *
      Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ)) :=
    (((integrable_pow_exp_sq_cos 6 hs_pos y).const_mul (-s / 720)).add
      ((integrable_pow_exp_sq_cos 8 hs_pos y).const_mul (s ^ 2 / 1152))).congr
      (ae_of_all _ fun θ ↦ by simp only [Pi.add_apply]; ring)
  have hg_eval : (2 * Real.pi)⁻¹ * ∫ θ : ℝ, g θ =
      contSrw1DGaussian s y * (1 + hermite4 (y / Real.sqrt s) / (24 * s)) +
        contSrw1DCorr2 s y := by
    rw [integral_congr_ae (ae_of_all _ fun θ ↦ show g θ =
          ((Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ) +
            (s * θ ^ 4 / 24) * Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ)) +
          (-s * θ ^ 6 / 720 + s ^ 2 * θ ^ 8 / 1152) *
            Real.exp (-s * θ ^ 2 / 2) * Real.cos (y * θ)) by dsimp [g, edgeworthPoly]; ring),
      integral_add3 i0 i1 i2, mul_add, mul_add,
      integral_exp_neg_mul_sq_mul_cos hs_pos y, integral_corr1 hs_pos y, ← contSrw1DCorr2_def]
    ring
  rw [← hg_eval, contSrw1D_def]
  change |(2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, f θ) -
      (2 * Real.pi)⁻¹ * (∫ θ : ℝ, g θ)| ≤ _
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_int (u v : ℝ) : IntervalIntegrable f volume u v := hf_cont.intervalIntegrable u v
  rw [show (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, f θ) -
      (2 * Real.pi)⁻¹ * (∫ θ : ℝ, g θ) =
      (2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(-δ), f θ) + (∫ θ in δ..Real.pi, f θ)) +
      (2 * Real.pi)⁻¹ * (∫ θ in Ioc (-δ) δ, (f θ - g θ)) -
      (2 * Real.pi)⁻¹ * (∫ θ in (Ioc (-δ) δ)ᶜ, g θ) by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int (-Real.pi) δ) (hf_int δ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hf_int (-Real.pi) (-δ)) (hf_int (-δ) δ),
      ← integral_add_compl (s := Ioc (-δ) δ) measurableSet_Ioc (integrable_edgeworth hs_pos y),
      intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
      integral_sub hf_cont.integrableOn_Ioc (integrable_edgeworth hs_pos y).integrableOn]; ring]
  have hA := edgeworth_partA hs y; dsimp only at hA
  have hB := edgeworth_partB hs y; dsimp only at hB
  have hC := edgeworth_partC hs y; dsimp only at hC
  have htri1 := abs_sub ((2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(-δ), f θ) +
      (∫ θ in δ..Real.pi, f θ)) + (2 * Real.pi)⁻¹ * (∫ θ in Ioc (-δ) δ, (f θ - g θ)))
    ((2 * Real.pi)⁻¹ * (∫ θ in (Ioc (-δ) δ)ᶜ, g θ))
  have htri2 := abs_add_le
    ((2 * Real.pi)⁻¹ * ((∫ θ in (-Real.pi)..(-δ), f θ) + (∫ θ in δ..Real.pi, f θ)))
    ((2 * Real.pi)⁻¹ * (∫ θ in Ioc (-δ) δ, (f θ - g θ)))
  dsimp only [f, g, δ] at htri1 htri2 ⊢
  linarith [show ((14 ! : ℝ) / (2 / Real.pi ^ 2) ^ 14 + 10 ^ 9 +
      (12 ! : ℝ) / (1 / 4 : ℝ) ^ 12 * 10 ^ 8) * s ^ (-(7 : ℝ) / 2) =
    (14 ! : ℝ) / (2 / Real.pi ^ 2) ^ 14 * s ^ (-(7 : ℝ) / 2) + 10 ^ 9 * s ^ (-(7 : ℝ) / 2) +
    (12 ! : ℝ) / (1 / 4 : ℝ) ^ 12 * 10 ^ 8 * s ^ (-(7 : ℝ) / 2) by ring]

end Edgeworth1D

/-! ### Step 3: `d`-Dimensional Product Expansion for `1 ≤ s` -/

section ProductExpansion

/-- Leading plus subleading `d`-dimensional Gaussian-Edgeworth heat kernel integrand. -/
def latticeEdgeworthIntegrand (d : ℕ) (x : Fin d → ℤ) (s : ℝ) : ℝ :=
  (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-(∑ j : Fin d, (x j : ℝ) ^ 2) / (2 * s)) *
    (1 + (∑ j : Fin d, hermite4 ((x j : ℝ) / Real.sqrt s)) / (24 * s))

/-- Definitional expansion of `latticeEdgeworthIntegrand`. -/
theorem latticeEdgeworthIntegrand_def (d : ℕ) (x : Fin d → ℤ) (s : ℝ) :
    latticeEdgeworthIntegrand d x s =
      (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-(∑ j : Fin d, (x j : ℝ) ^ 2) / (2 * s)) *
        (1 + (∑ j : Fin d, hermite4 ((x j : ℝ) / Real.sqrt s)) / (24 * s)) := (rfl)

private lemma prod_contSrw1DGaussian_eq {d : ℕ} {s : ℝ} (hs : 0 < s) (x : Fin d → ℤ) :
    ∏ j : Fin d, contSrw1DGaussian s (x j : ℝ) =
      (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-(∑ j : Fin d, (x j : ℝ) ^ 2) / (2 * s)) := by
  simp only [contSrw1DGaussian_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  congr 1
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * s)]
    congr 1; ring
  · rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_prod_sub_prod_le {ι : Type*} (t : Finset ι) (u v : ι → ℝ) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hu : ∀ j ∈ t, |u j| ≤ M) (hv : ∀ j ∈ t, |v j| ≤ M)
    (hdiff : ∀ j ∈ t, |u j - v j| ≤ ε) :
    |∏ j ∈ t, u j - ∏ j ∈ t, v j| ≤ (t.card : ℝ) * ε * M ^ (t.card - 1) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hprod_u : |∏ j ∈ s, u j| ≤ M ^ s.card := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))).trans_eq (by simp)
    have h1 : |(u a - v a) * ∏ j ∈ s, u j| ≤ ε * M ^ s.card := by
      rw [abs_mul]; exact mul_le_mul (hdiff a (Finset.mem_insert_self a s)) hprod_u
        (abs_nonneg _) hε
    have h2 : |v a * (∏ j ∈ s, u j - ∏ j ∈ s, v j)| ≤ (s.card : ℝ) * ε * M ^ s.card := by
      rw [abs_mul]
      refine (mul_le_mul (hv a (Finset.mem_insert_self a s))
        (ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hv j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hdiff j (Finset.mem_insert_of_mem hj))) (abs_nonneg _) hM).trans ?_
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · simp [h0]
      · rw [show M * ((s.card : ℝ) * ε * M ^ (s.card - 1)) =
            (s.card : ℝ) * ε * (M * M ^ (s.card - 1)) by ring, ← pow_succ',
          Nat.sub_add_cancel hpos]
    rw [show u a * ∏ j ∈ s, u j - v a * ∏ j ∈ s, v j =
        (u a - v a) * ∏ j ∈ s, u j + v a * (∏ j ∈ s, u j - ∏ j ∈ s, v j) by ring,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma abs_prod_add_sub_linear_le {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (a b : ι → ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : ∀ j ∈ t, |a j| ≤ α) (hb : ∀ j ∈ t, |b j| ≤ β) :
    |∏ j ∈ t, (a j + b j) - (∏ j ∈ t, a j + ∑ j ∈ t, b j * ∏ i ∈ t.erase j, a i)| ≤
      (t.card : ℝ) ^ 2 * β ^ 2 * (α + β) ^ (t.card - 2) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hL : ∏ j ∈ insert x s, a j + ∑ j ∈ insert x s, b j * ∏ i ∈ (insert x s).erase j, a i =
        a x * (∏ j ∈ s, a j + ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i) + b x * ∏ j ∈ s, a j := by
      rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.erase_insert hx,
        show ∑ j ∈ s, b j * ∏ i ∈ (insert x s).erase j, a i =
            a x * ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ x := fun h ↦ hx (h ▸ hj)
          rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [hx])]; ring]; ring
    rw [Finset.prod_insert hx, hL, Finset.card_insert_of_notMem hx,
      show (a x + b x) * ∏ j ∈ s, (a j + b j) -
          (a x * (∏ j ∈ s, a j + ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i) + b x * ∏ j ∈ s, a j) =
        a x * (∏ j ∈ s, (a j + b j) - (∏ j ∈ s, a j + ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i)) +
          b x * (∏ j ∈ s, (a j + b j) - ∏ j ∈ s, a j) by ring]
    rcases Nat.eq_zero_or_pos s.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]
      simp only [Finset.prod_empty, Finset.sum_empty, add_zero, sub_self, mul_zero, abs_zero,
        Finset.card_empty, zero_add, Nat.cast_one, one_pow, one_mul, Nat.one_le_ofNat,
        Nat.sub_eq_zero_of_le, pow_zero]
      positivity
    · have hdiff := abs_prod_sub_prod_le s (fun j ↦ a j + b j) a (add_nonneg hα hβ) hβ
        (fun j hj ↦ (abs_add_le _ _).trans
          (add_le_add (ha j (Finset.mem_insert_of_mem hj)) (hb j (Finset.mem_insert_of_mem hj))))
        (fun j hj ↦ (ha j (Finset.mem_insert_of_mem hj)).trans (le_add_of_nonneg_right hβ))
        (fun j hj ↦ by simpa [add_sub_cancel_left] using hb j (Finset.mem_insert_of_mem hj))
      have hterm2 : |b x * (∏ j ∈ s, (a j + b j) - ∏ j ∈ s, a j)| ≤
          (s.card : ℝ) * β ^ 2 * (α + β) ^ (s.card - 1) := by
        rw [abs_mul]
        exact (mul_le_mul (hb x (Finset.mem_insert_self x s)) hdiff (abs_nonneg _) hβ).trans_eq
          (by ring)
      have hterm1 : |a x * (∏ j ∈ s, (a j + b j) -
            (∏ j ∈ s, a j + ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i))| ≤
          (s.card : ℝ) ^ 2 * β ^ 2 * (α + β) ^ (s.card - 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hge2
        · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1.symm
          simp only [Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton,
            Finset.prod_empty, mul_one, sub_self, mul_zero, abs_zero, Finset.card_singleton,
            Nat.cast_one, one_pow, one_mul, tsub_self, pow_zero]
          positivity
        · rw [abs_mul]
          refine (mul_le_mul (ha x (Finset.mem_insert_self x s))
            (ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
              (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))) (abs_nonneg _) hα).trans ?_
          exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hβ) (by positivity)).trans_eq
            (by rw [show (α + β) * ((s.card : ℝ) ^ 2 * β ^ 2 * (α + β) ^ (s.card - 2)) =
              (s.card : ℝ) ^ 2 * β ^ 2 * ((α + β) * (α + β) ^ (s.card - 2)) by ring,
              ← pow_succ', show s.card - 2 + 1 = s.card - 1 by omega])
      rw [show s.card + 1 - 2 = s.card - 1 by omega, Nat.cast_add, Nat.cast_one]
      refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
      have : 0 ≤ β ^ 2 * (α + β) ^ (s.card - 1) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) s.card]

/-- `d`-dimensional product Edgeworth expansion of `∏ j, contSrw1D s (x j)` for `2 ≤ d` and
`1 ≤ s`. -/
theorem exists_prod_contSrw1D_edgeworth_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {s : ℝ}, 1 ≤ s → ∀ x : Fin d → ℤ,
      |(∏ j : Fin d, contSrw1D s (x j)) - latticeEdgeworthIntegrand d x s| ≤
        C₁ * s ^ (-(d : ℝ) / 2 - 2) * Real.exp (-(∑ j : Fin d, (x j : ℝ) ^ 2) / (4 * s)) +
          C₂ * s ^ (-(d : ℝ) / 2 - 3) := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := exists_contSrw1D_edgeworth_bound
  refine ⟨(d : ℝ) ^ 2 * 220 ^ 2 * 221 ^ (d - 2) + 200 * (d : ℝ), by positivity,
    (d : ℝ) * Ce * (221 + Ce) ^ (d - 1), by positivity, fun {s} hs x ↦ ?_⟩
  have hs_pos : 0 < s := by linarith
  set S : ℝ := ∑ j : Fin d, (x j : ℝ) ^ 2
  let e : Fin d → ℝ := fun j ↦ Real.exp (-(x j : ℝ) ^ 2 / (4 * s))
  let A : Fin d → ℝ := fun j ↦ contSrw1DGaussian s (x j : ℝ)
  let B : Fin d → ℝ := fun j ↦
    contSrw1DGaussian s (x j : ℝ) * (hermite4 ((x j : ℝ) / Real.sqrt s) / (24 * s))
  let Q : Fin d → ℝ := fun j ↦ contSrw1DCorr2 s (x j : ℝ)
  let W : Fin d → ℝ := fun j ↦ A j + (B j + Q j)
  have he_pos (j : Fin d) : 0 < e j := Real.exp_pos _
  have he_le1 (j : Fin d) : e j ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hprod_e : ∏ j : Fin d, e j = Real.exp (-S / (4 * s)) := by
    simp only [e, S, ← Real.exp_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  have hA_le (j : Fin d) : |A j| ≤ s ^ (-(1 : ℝ) / 2) * e j := by
    rw [abs_of_nonneg (contSrw1DGaussian_nonneg hs_pos _)]; dsimp [A, e]
    rw [contSrw1DGaussian_def, Real.mul_rpow Real.two_pi_pos.le hs_pos.le]
    have hexp : Real.exp (-(x j : ℝ) ^ 2 / (2 * s)) ≤ Real.exp (-(x j : ℝ) ^ 2 / (4 * s)) :=
      Real.exp_le_exp.mpr (by
        have : 0 ≤ (x j : ℝ) ^ 2 / s := by positivity
        linarith [show -(x j : ℝ) ^ 2 / (2 * s) = -(1 / 2) * ((x j : ℝ) ^ 2 / s) by ring,
          show -(x j : ℝ) ^ 2 / (4 * s) = -(1 / 4) * ((x j : ℝ) ^ 2 / s) by ring])
    exact (mul_le_mul (mul_le_mul_of_nonneg_right two_pi_rpow_neg_half_le_one (by positivity))
      hexp (Real.exp_pos _).le (by positivity)).trans_eq (by rw [one_mul])
  have hB_le (j : Fin d) : |B j| ≤ 20 * s ^ (-(3 : ℝ) / 2) * e j :=
    abs_contSrw1DGaussian_mul_hermite4_le hs_pos (x j : ℝ)
  have hQ_le (j : Fin d) : |Q j| ≤ 200 * s ^ (-(5 : ℝ) / 2) * e j :=
    abs_contSrw1DCorr2_le hs_pos (x j : ℝ)
  have hs53 : s ^ (-(5 : ℝ) / 2) ≤ s ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hs31 : s ^ (-(3 : ℝ) / 2) ≤ s ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hs71 : s ^ (-(7 : ℝ) / 2) ≤ s ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hW_le (j : Fin d) : |W j| ≤ 221 * s ^ (-(1 : ℝ) / 2) := by
    have := (abs_add_le (A j) (B j + Q j)).trans
      (add_le_add (hA_le j) ((abs_add_le (B j) (Q j)).trans (add_le_add (hB_le j) (hQ_le j))))
    have := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ s ^ (-(1 : ℝ) / 2)) (he_le1 j)
    have := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 20 * s ^ (-(3 : ℝ) / 2)) (he_le1 j)
    have := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 200 * s ^ (-(5 : ℝ) / 2)) (he_le1 j)
    linarith [hs53.trans hs31]
  have hE_le (j : Fin d) : |contSrw1D s (x j) - W j| ≤ Ce * s ^ (-(7 : ℝ) / 2) := by
    simpa only [W, A, B, Q, mul_add, mul_one, add_assoc] using hCe hs (x j)
  have hstep1 : |∏ j : Fin d, contSrw1D s (x j) - ∏ j : Fin d, W j| ≤
      ((d : ℝ) * Ce * (221 + Ce) ^ (d - 1)) * s ^ (-(d : ℝ) / 2 - 3) := by
    have h := abs_prod_sub_prod_le Finset.univ (fun j ↦ contSrw1D s (x j)) W
      (by positivity : (0 : ℝ) ≤ (221 + Ce) * s ^ (-(1 : ℝ) / 2)) (by positivity)
      (fun j _ ↦ by have := abs_sub_abs_le_abs_sub (contSrw1D s (x j)) (W j)
                    nlinarith [hW_le j, hE_le j])
      (fun j _ ↦ (hW_le j).trans (by nlinarith [show (0 : ℝ) ≤ s ^ (-(1 : ℝ) / 2) by positivity]))
      (fun j _ ↦ hE_le j)
    rw [Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.rpow_natCast (s ^ _),
      ← Real.rpow_mul hs_pos.le] at h
    refine h.trans_eq ?_
    rw [show (d : ℝ) * (Ce * s ^ (-(7 : ℝ) / 2)) *
        ((221 + Ce) ^ (d - 1) * s ^ (-(1 : ℝ) / 2 * ((d - 1 : ℕ) : ℝ))) =
        (d : ℝ) * Ce * (221 + Ce) ^ (d - 1) *
          (s ^ (-(7 : ℝ) / 2) * s ^ (-(1 : ℝ) / 2 * ((d - 1 : ℕ) : ℝ))) by ring,
      ← Real.rpow_add hs_pos]
    congr 2; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have hmain_eq : (∏ j : Fin d, A j) +
      ∑ j : Fin d, B j * ∏ i ∈ Finset.univ.erase j, A i = latticeEdgeworthIntegrand d x s := by
    have hBsum : ∑ j : Fin d, B j * ∏ i ∈ Finset.univ.erase j, A i =
        (∏ j : Fin d, A j) * ((∑ j : Fin d, hermite4 ((x j : ℝ) / Real.sqrt s)) / (24 * s)) := by
      rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ j)]; dsimp [A, B]; ring
    rw [hBsum, prod_contSrw1DGaussian_eq hs_pos x, latticeEdgeworthIntegrand_def]; ring
  have hstep2 : |∏ j : Fin d, W j - latticeEdgeworthIntegrand d x s| ≤
      ((d : ℝ) ^ 2 * 220 ^ 2 * 221 ^ (d - 2) + 200 * (d : ℝ)) *
        s ^ (-(d : ℝ) / 2 - 2) * Real.exp (-S / (4 * s)) := by
    let a' : Fin d → ℝ := fun j ↦ A j / e j
    let b' : Fin d → ℝ := fun j ↦ (B j + Q j) / e j
    have hquad_norm := abs_prod_add_sub_linear_le Finset.univ a' b'
      (by positivity : (0 : ℝ) ≤ s ^ (-(1 : ℝ) / 2))
      (by positivity : (0 : ℝ) ≤ 220 * s ^ (-(3 : ℝ) / 2))
      (fun j _ ↦ by
        dsimp [a']; rw [abs_div, abs_of_pos (he_pos j), div_le_iff₀ (he_pos j)]; exact hA_le j)
      (fun j _ ↦ by
        dsimp [b']; rw [abs_div, abs_of_pos (he_pos j), div_le_iff₀ (he_pos j)]
        have := (abs_add_le (B j) (Q j)).trans (add_le_add (hB_le j) (hQ_le j))
        nlinarith [he_pos j])
    have hfactor : ∏ j : Fin d, W j - (∏ j : Fin d, A j +
          ∑ j : Fin d, (B j + Q j) * ∏ i ∈ Finset.univ.erase j, A i) =
        (∏ j : Fin d, e j) * (∏ j : Fin d, (a' j + b' j) -
          (∏ j : Fin d, a' j + ∑ j : Fin d, b' j * ∏ i ∈ Finset.univ.erase j, a' i)) := by
      have hW_f : ∏ j : Fin d, W j = (∏ j : Fin d, e j) * ∏ j : Fin d, (a' j + b' j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by dsimp [W, a', b']; field_simp [(he_pos j).ne']
      have hA_f : ∏ j : Fin d, A j = (∏ j : Fin d, e j) * ∏ j : Fin d, a' j := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by dsimp [a']; field_simp [(he_pos j).ne']
      have hL_f : ∑ j : Fin d, (B j + Q j) * ∏ i ∈ Finset.univ.erase j, A i =
          (∏ j : Fin d, e j) * ∑ j : Fin d, b' j * ∏ i ∈ Finset.univ.erase j, a' i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpe : ∏ i ∈ Finset.univ.erase j, A i =
            (∏ i ∈ Finset.univ.erase j, e i) * ∏ i ∈ Finset.univ.erase j, a' i := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by dsimp [a']; field_simp [(he_pos i).ne']
        have hbj : B j + Q j = e j * b' j := by dsimp [b']; field_simp [(he_pos j).ne']
        rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ j), hpe, hbj]; ring
      rw [hW_f, hA_f, hL_f]; ring
    have hQ_sum : |∑ j : Fin d, Q j * ∏ i ∈ Finset.univ.erase j, A i| ≤
        200 * (d : ℝ) * s ^ (-(d : ℝ) / 2 - 2) * Real.exp (-S / (4 * s)) := by
      have hterm (j : Fin d) : |Q j * ∏ i ∈ Finset.univ.erase j, A i| ≤
          200 * s ^ (-(d : ℝ) / 2 - 2) * Real.exp (-S / (4 * s)) := by
        rw [abs_mul, Finset.abs_prod]
        have hpr : ∏ i ∈ Finset.univ.erase j, |A i| ≤
            (s ^ (-(1 : ℝ) / 2)) ^ (d - 1) * ∏ i ∈ Finset.univ.erase j, e i := by
          have h := Finset.prod_le_prod₀ (s := Finset.univ.erase j) (fun _ _ ↦ abs_nonneg _)
            (fun i _ ↦ hA_le i)
          simpa only [Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin] using h
        refine (mul_le_mul (hQ_le j) hpr (by positivity) (by positivity)).trans_eq ?_
        rw [show 200 * s ^ (-(5 : ℝ) / 2) * e j *
            ((s ^ (-(1 : ℝ) / 2)) ^ (d - 1) * ∏ i ∈ Finset.univ.erase j, e i) =
            200 * (s ^ (-(5 : ℝ) / 2) * (s ^ (-(1 : ℝ) / 2)) ^ (d - 1)) *
              (e j * ∏ i ∈ Finset.univ.erase j, e i) by ring,
          Finset.mul_prod_erase Finset.univ e (Finset.mem_univ j), hprod_e,
          ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos,
          show -(5 : ℝ) / 2 + -(1 : ℝ) / 2 * ((d - 1 : ℕ) : ℝ) = -(d : ℝ) / 2 - 2 by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    have hquad_bound : |∏ j : Fin d, W j - (∏ j : Fin d, A j +
          ∑ j : Fin d, (B j + Q j) * ∏ i ∈ Finset.univ.erase j, A i)| ≤
        ((d : ℝ) ^ 2 * 220 ^ 2 * 221 ^ (d - 2)) *
          s ^ (-(d : ℝ) / 2 - 2) * Real.exp (-S / (4 * s)) := by
      rw [hfactor, abs_mul, hprod_e, abs_of_pos (Real.exp_pos _)]
      rw [Finset.card_univ, Fintype.card_fin] at hquad_norm
      have hpow_le : (s ^ (-(1 : ℝ) / 2) + 220 * s ^ (-(3 : ℝ) / 2)) ^ (d - 2) ≤
          (221 * s ^ (-(1 : ℝ) / 2)) ^ (d - 2) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (d - 2)
      have hcomb : (d : ℝ) ^ 2 * (220 * s ^ (-(3 : ℝ) / 2)) ^ 2 *
            (221 * s ^ (-(1 : ℝ) / 2)) ^ (d - 2) =
          (d : ℝ) ^ 2 * 220 ^ 2 * 221 ^ (d - 2) * s ^ (-(d : ℝ) / 2 - 2) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs_pos.le,
          show (d : ℝ) ^ 2 * (220 ^ 2 * s ^ (-(3 : ℝ) / 2 * (2 : ℕ))) *
              (221 ^ (d - 2) * s ^ (-(1 : ℝ) / 2 * ((d - 2 : ℕ) : ℝ))) =
            (d : ℝ) ^ 2 * 220 ^ 2 * 221 ^ (d - 2) *
              (s ^ (-(3 : ℝ) / 2 * (2 : ℕ)) * s ^ (-(1 : ℝ) / 2 * ((d - 2 : ℕ) : ℝ))) by ring,
          ← Real.rpow_add hs_pos,
          show -(3 : ℝ) / 2 * (2 : ℕ) + -(1 : ℝ) / 2 * ((d - 2 : ℕ) : ℝ) = -(d : ℝ) / 2 - 2 by
            rw [Nat.cast_sub hd, Nat.cast_ofNat]; ring]
      exact (mul_le_mul_of_nonneg_left (hquad_norm.trans
        ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq hcomb))
        (Real.exp_pos _).le).trans_eq (by ring)
    rw [show ∏ j : Fin d, W j - latticeEdgeworthIntegrand d x s =
        (∏ j : Fin d, W j - (∏ j : Fin d, A j +
            ∑ j : Fin d, (B j + Q j) * ∏ i ∈ Finset.univ.erase j, A i)) +
          ∑ j : Fin d, Q j * ∏ i ∈ Finset.univ.erase j, A i by
        rw [← hmain_eq]; simp_rw [add_mul, Finset.sum_add_distrib]; ring]
    exact (abs_add_le _ _).trans ((add_le_add hquad_bound hQ_sum).trans_eq (by ring))
  exact (abs_sub_le (∏ j : Fin d, contSrw1D s (x j)) (∏ j : Fin d, W j)
    (latticeEdgeworthIntegrand d x s)).trans
    (add_le_add hstep1 hstep2 |>.trans_eq (add_comm _ _))

/-- Concrete witness: `hermite4 0 = 3`. -/
theorem hermite4_zero : hermite4 0 = 3 := by norm_num [hermite4_def]

end ProductExpansion

end TauCeti.Probability
