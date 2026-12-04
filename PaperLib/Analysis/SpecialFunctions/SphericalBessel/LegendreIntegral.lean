/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Half-Integer Bessel Bridge, Parity, and Legendre–Plane-Wave Integrals

Bridges `Complex.sphericalBesselJ n z` to Mathlib's half-integer Bessel function
`Complex.besselJ (n + 1 / 2) z` for `z ≠ 0` (and in particular on `Complex.slitPlane` and
`(0, ∞)`), establishes the parity `Complex.sphericalBesselJ_neg`, proves the Legendre–Fourier /
plane-wave integral formulas `Complex.integral_legendre_mul_exp_I_mul` and
`Complex.integral_legendre_mul_exp_neg_I_mul` via $n$-fold integration by parts and Rodrigues'
formula, and records low-degree evaluations and branch-cut behavior.

## Main results

* `Complex.sphericalBesselJ_eq_mul_besselJ_add_half_of_ne_zero`,
  `Complex.sqrt_two_mul_pi_mul_besselJ_add_half_of_ne_zero`,
  `Complex.sphericalBesselJ_eq_mul_besselJ_add_half`,
  `Complex.sqrt_two_mul_pi_mul_besselJ_add_half`,
  `Complex.two_pi_rpow_half_mul_besselJ_add_half`: half-integer Bessel bridges for `z ≠ 0`, on
  `Complex.slitPlane`, and on `(0, ∞)`.
* `Complex.sphericalBesselJ_neg`: parity `j_n(-z) = (-1)^n j_n(z)`.
* `Complex.integral_legendre_mul_exp_I_mul`, `Complex.integral_legendre_mul_exp_neg_I_mul`:
  Legendre–Fourier / plane-wave integral identities on `[-1, 1]`.
* `Complex.integral_legendre_zero_mul_exp_I_mul`,
  `Complex.integral_legendre_zero_mul_exp_I_mul_zero`,
  `Complex.integral_legendre_one_mul_exp_neg_I_mul_one`,
  `Complex.sphericalBesselJ_half_neg_one_eq`, `Complex.div_cpow_half_besselJ_half_neg_one_ne`,
  `Complex.sphericalBesselJ_half_zero_ne`: low-degree evaluations and branch-cut checks.

## References

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions* (1999), Cambridge University Press,
  `doi:10.1017/cbo9781107325937`.
* D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory* (2012),
  Springer, `doi:10.1007/978-1-4614-4942-3`.
* G. Szegő, *Orthogonal Polynomials* (1939), American Mathematical Society,
  `doi:10.1090/coll/023`.
* R. Mehrem, *The plane wave expansion, infinite integrals and identities involving spherical
  Bessel functions* (2010), Applied Mathematics and Computation 217(12), 5360–5365,
  `doi:10.1016/j.amc.2010.12.004`.

## Tags

spherical Bessel function, half-integer Bessel function, Legendre polynomial, plane-wave integral,
Rodrigues formula
-/

public section

open PaperLib.Polynomial

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Polynomial Real

namespace Complex

/-! ### Half-integer Bessel bridge and parity -/

private lemma cpow_neg_half_mul_div_two_cpow_half {z : ℂ} (hz : z ≠ 0) :
    z ^ (-(1 / 2 : ℂ)) * (z / 2) ^ (1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have harg : (z / 2).arg = z.arg := by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring]
    exact arg_mul_real (by norm_num : (0 : ℝ) < 2⁻¹) z
  have hnorm : ‖z / 2‖ = ‖z‖ * 2⁻¹ := by
    rw [norm_div, Complex.norm_ofNat, div_eq_mul_inv]
  have hlog : log (z / 2) = log z - (Real.log 2 : ℂ) := by
    rw [log, log, harg, hnorm, Real.log_mul (norm_ne_zero_iff.mpr hz) (by norm_num),
      Real.log_inv]
    push_cast; ring
  rw [cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hz2, hlog, ← exp_add]
  have hexp : log z * -(1 / 2 : ℂ) + (log z - (Real.log 2 : ℂ)) * (1 / 2 : ℂ) =
      ((-Real.log 2 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp, ← ofReal_exp, show -Real.log 2 / 2 = Real.log 2 * -(1 / 2 : ℝ) by ring,
    Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_neg zero_le_two,
    ← Real.sqrt_eq_rpow]
  push_cast; ring

private lemma real_Gamma_add_nat_add_three_halves (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 / 2 + 1) =
      ((2 * m + 1)‼ : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (m + 1) := by
  rw [show (m : ℝ) + 1 / 2 + 1 = ((m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    Real.Gamma_nat_add_half_eq_factorial (m + 1)]
  have hfac : (2 * (m + 1)).factorial =
      2 ^ (m + 1) * (m + 1).factorial * (2 * m + 1)‼ := by
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, Nat.factorial_eq_mul_doubleFactorial, ← h1, Nat.doubleFactorial_two_mul]
  have hfour : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
    rw [← mul_pow]; norm_num
  rw [hfac, hfour]
  have h2 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hmf : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [h2, hmf]

private lemma Gamma_add_nat_add_three_halves (m : ℕ) :
    Gamma (((m : ℂ) + 1 / 2) + 1) =
      (((2 * m + 1)‼ : ℕ) : ℂ) * (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (m + 1) := by
  have hcast : ((m : ℂ) + 1 / 2) + 1 = (((m : ℝ) + 1 / 2 + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Gamma_ofReal, real_Gamma_add_nat_add_three_halves m]
  push_cast; rfl

/-- Half-integer Bessel bridge `j_n(z) = √(π / 2) z^{-1/2} J_{n + 1/2}(z)` for `z ≠ 0`. -/
theorem sphericalBesselJ_eq_mul_besselJ_add_half_of_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ n z =
      (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (-(1 / 2 : ℂ)) * besselJ ((n : ℂ) + 1 / 2) z := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hsum := hasSum_regularizedHGFun (a := 0) (b := {((n : ℂ) + 1 / 2) + 1}) (by simp)
    (-(z / 2) ^ 2)
  have hmul := hsum.mul_left
    ((Real.sqrt (Real.pi / 2) : ℂ) * z ^ (-(1 / 2 : ℂ)) * (z / 2) ^ ((n : ℂ) + 1 / 2))
  have hbessel : besselJ ((n : ℂ) + 1 / 2) z =
      (z / 2) ^ ((n : ℂ) + 1 / 2) *
        regularizedHGFun 0 {((n : ℂ) + 1 / 2) + 1} (-(z / 2) ^ 2) := by
    rw [besselJ_def]
  rw [mul_assoc ((Real.sqrt (Real.pi / 2) : ℂ) * z ^ (-(1 / 2 : ℂ))), ← hbessel] at hmul
  refine (hasSum_sphericalBesselJ n z).unique (hmul.congr_fun fun k ↦ ?_)
  rw [regularizedHGFunCoeff_zero_singleton]
  have hgam : Gamma (((n : ℂ) + 1 / 2) + 1 + k) =
      (((2 * (n + k) + 1)‼ : ℕ) : ℂ) * (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (n + k + 1) := by
    rw [show ((n : ℂ) + 1 / 2) + 1 + k = (((n + k : ℕ) : ℂ) + 1 / 2) + 1 by push_cast; ring]
    exact Gamma_add_nat_add_three_halves (n + k)
  have hpow : (z / 2) ^ ((n : ℂ) + 1 / 2) = (z / 2) ^ n * (z / 2) ^ (1 / 2 : ℂ) := by
    rw [add_comm (n : ℂ) (1 / 2 : ℂ), cpow_add _ _ hz2, cpow_natCast, mul_comm]
  have hsqrt_div : (Real.sqrt (Real.pi / 2) : ℂ) =
      (Real.sqrt Real.pi : ℂ) / (Real.sqrt 2 : ℂ) := by
    rw [Real.sqrt_div Real.pi_nonneg]; push_cast; rfl
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two]; norm_cast
  have hneg_pow : (-(z / 2) ^ 2) ^ k = (-1 : ℂ) ^ k * z ^ (2 * k) / (2 : ℂ) ^ (2 * k) := by
    rw [show -(z / 2) ^ 2 = (-1 : ℂ) * (z ^ 2 / 2 ^ 2) by ring, mul_pow, div_pow, ← pow_mul,
      ← pow_mul, mul_div_assoc]
  have hsqrt_pi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt_2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hdf_ne : (((2 * (n + k) + 1)‼ : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hk_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [hgam, hpow,
    show (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (-(1 / 2 : ℂ)) *
          ((z / 2) ^ n * (z / 2) ^ (1 / 2 : ℂ)) =
        (Real.sqrt (Real.pi / 2) : ℂ) * (z ^ (-(1 / 2 : ℂ)) * (z / 2) ^ (1 / 2 : ℂ)) *
          (z / 2) ^ n by ring,
    cpow_neg_half_mul_div_two_cpow_half hz, hsqrt_div, hneg_pow, sphericalBesselJTerm_def]
  rw [div_pow, pow_add z n (2 * k),
    show (2 : ℂ) ^ (n + k + 1) = (2 : ℂ) ^ (n + 1) * 2 ^ k by
      rw [← pow_add]; congr 1; omega,
    show (2 : ℂ) ^ (2 * k) = 2 ^ k * 2 ^ k by rw [← pow_add]; congr 1; omega,
    pow_succ (2 : ℂ) n]
  push_cast
  field_simp [hsqrt_pi_ne, hsqrt_2_ne, hdf_ne, hk_ne]
  rw [hsqrt2_sq]

/-- Half-integer Bessel bridge `j_n(z) = √(π / 2) z^{-1/2} J_{n + 1/2}(z)`
on `Complex.slitPlane`. -/
theorem sphericalBesselJ_eq_mul_besselJ_add_half (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalBesselJ n z =
      (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (-(1 / 2 : ℂ)) * besselJ ((n : ℂ) + 1 / 2) z :=
  sphericalBesselJ_eq_mul_besselJ_add_half_of_ne_zero n (slitPlane_ne_zero hz)

/-- Normalized half-integer Bessel bridge
`√(2 π) z^{-1/2} J_{n + 1/2}(z) = 2 j_n(z)` for `z ≠ 0`. -/
theorem sqrt_two_mul_pi_mul_besselJ_add_half_of_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) * besselJ ((n : ℂ) + 1 / 2) z =
      2 * sphericalBesselJ n z := by
  have hsqrt : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
    rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  rw [sphericalBesselJ_eq_mul_besselJ_add_half_of_ne_zero n hz, hsqrt, ofReal_mul, ofReal_ofNat]
  ring

/-- Normalized half-integer Bessel bridge
`√(2 π) z^{-1/2} J_{n + 1/2}(z) = 2 j_n(z)` on `Complex.slitPlane`. -/
theorem sqrt_two_mul_pi_mul_besselJ_add_half (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) * besselJ ((n : ℂ) + 1 / 2) z =
      2 * sphericalBesselJ n z :=
  sqrt_two_mul_pi_mul_besselJ_add_half_of_ne_zero n (slitPlane_ne_zero hz)

/-- Half-integer Bessel bridge in complex-power form
`(2 π)^{1/2} ω^{-1/2} J_{n + 1/2}(ω) = 2 j_n(ω)` for `0 < ω`. -/
theorem two_pi_rpow_half_mul_besselJ_add_half (n : ℕ) {ω : ℝ} (hω : 0 < ω) :
    ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) * (ω : ℂ) ^ (-(1 / 2 : ℂ)) *
        besselJ ((n : ℂ) + 1 / 2) ω =
      2 * sphericalBesselJ n ω := by
  have hpow : (2 * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Real.sqrt_eq_rpow]
  rw [hpow]
  exact sqrt_two_mul_pi_mul_besselJ_add_half n (ofReal_mem_slitPlane.mpr hω)

/-- Parity of the spherical Bessel function of the first kind: `j_n(-z) = (-1)^n j_n(z)`. -/
theorem sphericalBesselJ_neg (n : ℕ) (z : ℂ) :
    sphericalBesselJ n (-z) = (-1 : ℂ) ^ n * sphericalBesselJ n z := by
  refine (hasSum_sphericalBesselJ n (-z)).unique
    (((hasSum_sphericalBesselJ n z).mul_left ((-1 : ℂ) ^ n)).congr_fun fun k ↦ ?_)
  rw [sphericalBesselJTerm_def, sphericalBesselJTerm_def, neg_pow z (n + 2 * k), pow_add,
    (show (-1 : ℂ) ^ (2 * k) = 1 by rw [pow_mul, neg_one_sq, one_pow])]
  ring

/-! ### Rodrigues integration by parts and plane-wave Legendre integrals -/

private lemma X_sq_sub_one_pow_dvd_iterate_derivative_mul (m k : ℕ) (p : ℚ[X]) :
    (Polynomial.X ^ 2 - 1 : ℚ[X]) ^ k ∣
      Polynomial.derivative^[m] ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ (k + m) * p) := by
  induction m generalizing k p with
  | zero => simp [dvd_mul_right]
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hder : Polynomial.derivative ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ (k + (m + 1)) * p) =
        (Polynomial.X ^ 2 - 1 : ℚ[X]) ^ (k + m) *
          (Polynomial.C ((k + m + 1 : ℕ) : ℚ) * (2 * Polynomial.X) * p +
            (Polynomial.X ^ 2 - 1) * Polynomial.derivative p) := by
      have hC : Polynomial.C (((k + m : ℕ) : ℚ) + 1) = Polynomial.C ((k + m + 1 : ℕ) : ℚ) := by
        push_cast; rfl
      have h2C : (Polynomial.C (2 : ℚ) : ℚ[X]) = 2 := by rw [Polynomial.C_ofNat]
      rw [show k + (m + 1) = (k + m) + 1 by omega, Polynomial.derivative_mul,
        Polynomial.derivative_pow_succ, Polynomial.derivative_sub, Polynomial.derivative_X_sq,
        Polynomial.derivative_one, sub_zero, hC, h2C]
      ring
    rw [hder]
    exact ih k _

private lemma aeval_iterate_derivative_X_sq_sub_one_pow_endpoints {n m : ℕ} (hm : m < n) :
    Polynomial.aeval (1 : ℝ) (Polynomial.derivative^[m] ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ n)) = 0 ∧
    Polynomial.aeval (-1 : ℝ)
      (Polynomial.derivative^[m] ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ n)) = 0 := by
  have hdvd : (Polynomial.X ^ 2 - 1 : ℚ[X]) ∣
      Polynomial.derivative^[m] ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ n) := by
    have h := X_sq_sub_one_pow_dvd_iterate_derivative_mul m (n - m) 1
    rw [Nat.sub_add_cancel hm.le, mul_one] at h
    simpa using (pow_dvd_pow (Polynomial.X ^ 2 - 1 : ℚ[X]) (by omega : 1 ≤ n - m)).trans
      (by simpa using h)
  rcases hdvd with ⟨q, hq⟩
  constructor <;> simp [hq]

private lemma ofReal_aeval_rat (p : ℚ[X]) (t : ℝ) :
    ((Polynomial.aeval t p : ℝ) : ℂ) = Polynomial.aeval (t : ℂ) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, ← coe_algebraMap, Polynomial.hom_eval₂]
  congr 1

private lemma integral_aeval_derivative_mul_exp_I_mul (p : ℚ[X]) (z : ℂ)
    (h1 : Polynomial.aeval (1 : ℝ) p = 0) (hm1 : Polynomial.aeval (-1 : ℝ) p = 0) :
    ∫ t in (-1 : ℝ)..1,
        ((Polynomial.aeval t (Polynomial.derivative p) : ℝ) : ℂ) * exp (I * z * t) =
      (-I * z) *
        ∫ t in (-1 : ℝ)..1, ((Polynomial.aeval t p : ℝ) : ℂ) * exp (I * z * t) := by
  let u : ℝ → ℂ := fun t ↦ exp (I * z * (t : ℂ))
  let u' : ℝ → ℂ := fun t ↦ (I * z) * exp (I * z * (t : ℂ))
  let v : ℝ → ℂ := fun t ↦ Polynomial.aeval (t : ℂ) p
  let v' : ℝ → ℂ := fun t ↦ Polynomial.aeval (t : ℂ) (Polynomial.derivative p)
  have hu : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ ↦ by
    have hd : HasDerivAt (fun w : ℂ ↦ I * z * w) (I * z) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul (I * z)
    exact (hd.cexp.comp_ofReal).congr_deriv (by ring)
  have hv : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ ↦
    (p.hasDerivAt_aeval (t : ℂ)).comp_ofReal.congr_deriv (by simp [v'])
  have hu'_int : IntervalIntegrable u' volume (-1) 1 :=
    (by fun_prop : Continuous u').intervalIntegrable (-1) 1
  have hv'_int : IntervalIntegrable v' volume (-1) 1 := by
    have hc : Continuous v' := by
      simp only [v', Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      fun_prop
    exact hc.intervalIntegrable (-1) 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hv1 : v 1 = 0 := by
    dsimp [v]; rw [← ofReal_one, ← ofReal_aeval_rat, h1, ofReal_zero]
  have hvm1 : v (-1) = 0 := by
    dsimp [v]; rw [← ofReal_aeval_rat, hm1, ofReal_zero]
  rw [hv1, hvm1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hL : (∫ t in (-1 : ℝ)..1,
      ((Polynomial.aeval t (Polynomial.derivative p) : ℝ) : ℂ) * exp (I * z * t)) =
      ∫ t in (-1 : ℝ)..1, u t * v' t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [u, v']; rw [ofReal_aeval_rat, mul_comm]
  have hR : (∫ t in (-1 : ℝ)..1, ((Polynomial.aeval t p : ℝ) : ℂ) * exp (I * z * t)) =
      ∫ t in (-1 : ℝ)..1, exp (I * z * (t : ℂ)) * v t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [v]; rw [ofReal_aeval_rat, mul_comm]
  have hu' : (∫ t in (-1 : ℝ)..1, u' t * v t) =
      (I * z) * ∫ t in (-1 : ℝ)..1, exp (I * z * (t : ℂ)) * v t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [u']; ring
  rw [hL, hibp, hu', hR]; ring

private lemma integral_iterate_derivative_X_sq_sub_one_pow_mul_exp
    (n m : ℕ) (hm : m ≤ n) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1,
        ((Polynomial.aeval t
          (Polynomial.derivative^[m] ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ n)) : ℝ) : ℂ) *
          exp (I * z * t) =
      (-I * z) ^ m *
        ∫ t in (-1 : ℝ)..1,
          ((Polynomial.aeval t ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ n) : ℝ) : ℂ) *
            exp (I * z * t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < n := hm
    obtain ⟨h1, hm1⟩ := aeval_iterate_derivative_X_sq_sub_one_pow_endpoints hm_lt
    rw [Function.iterate_succ_apply',
      integral_aeval_derivative_mul_exp_I_mul _ z h1 hm1, ih hm_lt.le, pow_succ']
    ring

private lemma rodrigues_integral_eq (n : ℕ) (z : ℂ) :
    ((2 ^ n * (n ! : ℂ)) : ℂ) *
        ∫ t in (-1 : ℝ)..1, ((Polynomial.aeval t (PaperLib.Polynomial.legendre n) : ℝ) : ℂ) *
          exp (I * z * t) =
      (I * z) ^ n *
        ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ n : ℝ) : ℂ) * exp (I * z * t) := by
  have hrod := congrArg (fun p : ℚ[X] ↦
    ∫ t in (-1 : ℝ)..1, ((Polynomial.aeval t p : ℝ) : ℂ) * exp (I * z * t))
    (PaperLib.Polynomial.rodrigues_legendre n)
  have hL : (∫ t in (-1 : ℝ)..1,
      ((Polynomial.aeval t (Polynomial.C (2 ^ n * (n ! : ℚ)) * legendre n) : ℝ) : ℂ) *
        exp (I * z * t)) =
      ((2 ^ n * (n ! : ℂ)) : ℂ) *
        ∫ t in (-1 : ℝ)..1,
          ((Polynomial.aeval t (PaperLib.Polynomial.legendre n) : ℝ) : ℂ) * exp (I * z * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_natCast, ofReal_mul, ofReal_pow, ofReal_ofNat, ofReal_natCast]
    ring
  have hR_int : (∫ t in (-1 : ℝ)..1,
      ((Polynomial.aeval t ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ n) : ℝ) : ℂ) * exp (I * z * t)) =
      (-1 : ℂ) ^ n * ∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ n : ℝ) : ℂ) * exp (I * z * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hpoly : (Polynomial.aeval t ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ n) : ℝ) =
        (-1 : ℝ) ^ n * (1 - t ^ 2) ^ n := by
      simp only [map_pow, map_sub, Polynomial.aeval_X, map_one]
      rw [← mul_pow]; congr 1; ring
    rw [hpoly, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one]; ring
  rw [hL, integral_iterate_derivative_X_sq_sub_one_pow_mul_exp n n le_rfl z, hR_int] at hrod
  rw [hrod, ← mul_assoc, ← mul_pow, show (-I * z) * (-1 : ℂ) = I * z by ring]

private lemma integral_one_sub_sq_pow_mul_pow_odd (n k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n * t ^ (2 * k + 1) = 0 := by
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ n * t ^ (2 * k + 1)
  have hcomp : ∫ t in (-1 : ℝ)..1, g (-t) = ∫ t in (-1 : ℝ)..1, g t := by
    simp [intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) g]
  have hneg : ∀ t : ℝ, g (-t) = -g t := fun t ↦ by
    dsimp [g]
    rw [neg_sq, show (-t) ^ (2 * k + 1) = -t ^ (2 * k + 1) by
      rw [pow_succ, neg_pow t (2 * k),
        (show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul, neg_one_sq, one_pow]), one_mul]
      ring]
    ring
  simp_rw [hneg, intervalIntegral.integral_neg] at hcomp
  change -(∫ t in (-1 : ℝ)..1, g t) = ∫ t in (-1 : ℝ)..1, g t at hcomp
  linarith

private lemma integral_one_sub_sq_pow_mul_pow_even (n k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n * t ^ (2 * k) =
      Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1) /
        Real.Gamma ((n : ℝ) + k + 3 / 2) := by
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ n * t ^ (2 * k)
  have hg_cont : Continuous g := by fun_prop
  have hg_L : IntervalIntegrable g volume (-1) 0 := hg_cont.intervalIntegrable (-1) 0
  have hg_R : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable 0 1
  have hsym : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    simpa [g, neg_zero, neg_sq, pow_mul] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  have hsplit : ∫ t in (-1 : ℝ)..1, g t = 2 * ∫ t in (0 : ℝ)..1, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_L hg_R, hsym, two_mul]
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu0.le hu1
  have hsq_inj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) hsq_inj
    (fun u : ℝ ↦ u ^ ((k : ℝ) + 1 / 2 - 1) * (1 - u) ^ ((n : ℝ) + 1 - 1))
  rw [hsq_img] at hsub
  have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        ((t ^ 2) ^ ((k : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ ((n : ℝ) + 1 - 1)) =
      2 * ∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hpow1 : t * (t ^ 2) ^ ((k : ℝ) - 1 / 2) = t ^ (2 * k) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht0,
        show 1 + 2 * ((k : ℝ) - 1 / 2) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hpow2 : (1 - t ^ 2) ^ ((n : ℝ) + 1 - 1) = (1 - t ^ 2) ^ n := by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht0), show (k : ℝ) + 1 / 2 - 1 = (k : ℝ) - 1 / 2 by ring]
    rw [hpow2]; dsimp [g]
    linear_combination 2 * (1 - t ^ 2) ^ n * hpow1
  have hbeta : ∫ u in Ioo (0 : ℝ) 1,
        u ^ ((k : ℝ) + 1 / 2 - 1) * (1 - u) ^ ((n : ℝ) + 1 - 1) =
      ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((n : ℝ) + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity)
  rw [hbeta, hcongr, ← hsplit] at hsub
  rw [← hsub, ProbabilityTheory.beta,
    show (k : ℝ) + 1 / 2 + ((n : ℝ) + 1) = (n : ℝ) + k + 3 / 2 by ring]

private lemma hasSum_integral_one_sub_sq_pow_mul_exp_I_mul (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ ((2 ^ n * (n ! : ℂ)) : ℂ) *
        (2 * ((-1 : ℂ) ^ k * z ^ (2 * k) /
          ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ))))
      (∫ t in (-1 : ℝ)..1, (((1 - t ^ 2) ^ n : ℝ) : ℂ) * exp (I * z * t)) := by
  -- Step 1: Dominated convergence for the exponential power series on [-1, 1]
  let F : ℕ → ℝ → ℂ := fun m t ↦
    (((1 - t ^ 2) ^ n : ℝ) : ℂ) * ((I * z * (t : ℂ)) ^ m / (m.factorial : ℂ))
  let bound : ℕ → ℝ → ℝ := fun m _ ↦ ‖z‖ ^ m / (m.factorial : ℝ)
  have hF_meas (m : ℕ) :
      AEStronglyMeasurable (F m) (volume.restrict (Ι (-1 : ℝ) 1)) :=
    (by fun_prop : Continuous (F m)).aestronglyMeasurable
  have hF_le (m : ℕ) :
      ∀ᵐ t ∂volume, t ∈ Ι (-1 : ℝ) 1 → ‖F m t‖ ≤ bound m t := by
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have h1t_nonneg : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h1t_le : (1 - t ^ 2) ^ n ≤ 1 :=
      pow_le_one₀ h1t_nonneg (by nlinarith [sq_nonneg t])
    have hz_le : ‖I * z * (t : ℂ)‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg z) ht_abs
    dsimp [F, bound]
    rw [norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h1t_nonneg n),
      norm_pow, norm_natCast]
    calc (1 - t ^ 2) ^ n * (‖I * z * (t : ℂ)‖ ^ m / (m.factorial : ℝ))
        ≤ 1 * (‖z‖ ^ m / (m.factorial : ℝ)) :=
          mul_le_mul h1t_le (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hz_le m) (by positivity))
            (by positivity) zero_le_one
      _ = ‖z‖ ^ m / (m.factorial : ℝ) := one_mul _
  have hbound_sum : ∀ᵐ t ∂volume,
      t ∈ Ι (-1 : ℝ) 1 → Summable fun m ↦ bound m t :=
    Eventually.of_forall fun _ _ ↦ Real.summable_pow_div_factorial ‖z‖
  have hbound_int :
      IntervalIntegrable (fun t ↦ ∑' m, bound m t) volume (-1) 1 := by
    simp only [bound]
    exact intervalIntegrable_const
  have hlim : ∀ᵐ t ∂volume,
      t ∈ Ι (-1 : ℝ) 1 → HasSum (fun m ↦ F m t) ((((1 - t ^ 2) ^ n : ℝ) : ℂ) * exp (I * z * t)) :=
    Eventually.of_forall fun t _ ↦ by
      have hexp : HasSum (fun m : ℕ ↦ (I * z * (t : ℂ)) ^ m / (m.factorial : ℂ))
          (exp (I * z * (t : ℂ))) := by
        simpa [exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (I * z * (t : ℂ))
      exact hexp.mul_left (((1 - t ^ 2) ^ n : ℝ) : ℂ)
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas
    hF_le hbound_sum hbound_int hlim
  -- Step 2: Drop odd terms by parity and restrict the sum to even indices m = 2 * k
  have hterm (m : ℕ) : (∫ t in (-1 : ℝ)..1, F m t) =
      ((I * z) ^ m / (m.factorial : ℂ)) *
        ((∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ n * t ^ m : ℝ) : ℂ) := by
    have hF_eq : F m = fun t : ℝ ↦ ((I * z) ^ m / (m.factorial : ℂ)) *
        ((((1 - t ^ 2) ^ n * t ^ m : ℝ) : ℂ)) := by
      ext t; dsimp [F]; rw [mul_pow]; push_cast; ring
    have hcomm := ofRealCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t ^ 2) ^ n * t ^ m).intervalIntegrable
        (μ := volume) (-1) 1)
    dsimp only [ofRealCLM_apply] at hcomm
    rw [hF_eq, intervalIntegral.integral_const_mul, ← hcomm]
  have hodd : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ ↦ 2 * k) →
      (∫ t in (-1 : ℝ)..1, F m t) = 0 := by
    intro m hm
    have hne : m ≠ 2 * (m / 2) := fun h ↦ hm ⟨m / 2, h.symm⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    rw [hterm, integral_one_sub_sq_pow_mul_pow_odd n k, ofReal_zero, mul_zero]
  have heven := ((mul_right_injective₀ two_ne_zero).hasSum_iff hodd).mpr hdom
  -- Step 3: Evaluate the even beta moments and match the spherical Bessel series terms
  refine heven.congr_fun fun k ↦ ?_
  dsimp [Function.comp_def]
  rw [hterm, integral_one_sub_sq_pow_mul_pow_even n k]
  have hgn : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hgk : Real.Gamma ((k : ℝ) + 1 / 2) =
      ((2 * k).factorial : ℝ) * Real.sqrt Real.pi / ((4 : ℝ) ^ k * (k.factorial : ℝ)) :=
    Real.Gamma_nat_add_half_eq_factorial k
  have hgnk : Real.Gamma ((n : ℝ) + k + 3 / 2) =
      ((2 * (n + k) + 1)‼ : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ (n + k + 1) := by
    rw [show (n : ℝ) + k + 3 / 2 = ((n + k : ℕ) : ℝ) + 1 / 2 + 1 by push_cast; ring]
    exact real_Gamma_add_nat_add_three_halves (n + k)
  rw [hgn, hgk, hgnk]
  have hIz : (I * z) ^ (2 * k) = (-1 : ℂ) ^ k * z ^ (2 * k) := by
    rw [mul_pow, pow_mul I 2 k, I_sq, pow_mul z 2 k]
  have h4 : (4 : ℂ) ^ k = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by
    rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2k : ((2 * k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hdf : ((2 * (n + k) + 1)‼ : ℂ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have h2k_pow : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  push_cast
  rw [hIz, h4, show (2 : ℂ) ^ (n + k + 1) = 2 * (2 : ℂ) ^ n * (2 : ℂ) ^ k by
    rw [pow_succ, pow_add]; ring]
  field_simp [hpi, h2k, hk, hdf, h2n, h2k_pow]

/-- **Legendre–Fourier / plane-wave integral** on `[-1, 1]`:
`∫_{-1}^1 P_n(t) exp(i z t) dt = 2 i^n j_n(z)`. -/
theorem integral_legendre_mul_exp_I_mul (n : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1,
        ((Polynomial.aeval t (PaperLib.Polynomial.legendre n) : ℝ) : ℂ) * exp (I * z * t) =
      2 * I ^ n * sphericalBesselJ n z := by
  have hne : ((2 ^ n * (n ! : ℂ)) : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n two_ne_zero) (by exact_mod_cast Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hne
  rw [rodrigues_integral_eq n z]
  have hL := (hasSum_integral_one_sub_sq_pow_mul_exp_I_mul n z).mul_left ((I * z) ^ n)
  have hR := ((hasSum_sphericalBesselJ n z).mul_left (2 * I ^ n)).mul_left ((2 ^ n * (n ! : ℂ)) : ℂ)
  refine hL.unique (hR.congr_fun fun k ↦ ?_)
  rw [sphericalBesselJTerm_def, mul_pow, pow_add z n (2 * k)]
  ring

/-- **Conjugate Legendre–Fourier / plane-wave integral** on `[-1, 1]`:
`∫_{-1}^1 P_n(t) exp(-i z t) dt = 2 (-1)^n i^n j_n(z)`. -/
theorem integral_legendre_mul_exp_neg_I_mul (n : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1,
        ((Polynomial.aeval t (PaperLib.Polynomial.legendre n) : ℝ) : ℂ) * exp (-I * z * t) =
      2 * (-1 : ℂ) ^ n * I ^ n * sphericalBesselJ n z := by
  have heq : (∫ t in (-1 : ℝ)..1,
      ((Polynomial.aeval t (PaperLib.Polynomial.legendre n) : ℝ) : ℂ) * exp (-I * z * t)) =
      ∫ t in (-1 : ℝ)..1,
        ((Polynomial.aeval t (PaperLib.Polynomial.legendre n) : ℝ) : ℂ) * exp (I * (-z) * t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring_nf
  rw [heq, integral_legendre_mul_exp_I_mul n (-z), sphericalBesselJ_neg n z]
  ring

/-! ### Low-degree evaluations and branch-cut behavior -/

/-- Degree-zero plane-wave Legendre integral for `z ≠ 0`:
`∫_{-1}^1 P_0(t) exp(i z t) dt = 2 sin z / z`. -/
theorem integral_legendre_zero_mul_exp_I_mul {z : ℂ} (hz : z ≠ 0) :
    ∫ t in (-1 : ℝ)..1,
        ((Polynomial.aeval t (PaperLib.Polynomial.legendre 0) : ℝ) : ℂ) * exp (I * z * t) =
      2 * sin z / z := by
  rw [integral_legendre_mul_exp_I_mul 0 z, pow_zero, mul_one, sphericalBesselJ_zero_eq hz,
    mul_div_assoc]

/-- Degree-zero plane-wave Legendre integral at `z = 0`:
`∫_{-1}^1 P_0(t) exp(0) dt = 2`. -/
theorem integral_legendre_zero_mul_exp_I_mul_zero :
    ∫ t in (-1 : ℝ)..1,
        ((Polynomial.aeval t (PaperLib.Polynomial.legendre 0) : ℝ) : ℂ) * exp (I * 0 * t) =
      2 := by
  rw [integral_legendre_mul_exp_I_mul 0 0, pow_zero, mul_one, sphericalBesselJ_zero_arg, mul_one]

/-- Degree-one plane-wave Legendre integral at `z = 1`:
`∫_{-1}^1 t exp(-i t) dt = -2 i j_1(1)`. -/
theorem integral_legendre_one_mul_exp_neg_I_mul_one :
    ∫ t in (-1 : ℝ)..1, (t : ℂ) * exp (-I * t) = -2 * I * sphericalBesselJ 1 1 := by
  have h := integral_legendre_mul_exp_neg_I_mul 1 1
  have hl : (∫ t in (-1 : ℝ)..1,
      ((Polynomial.aeval t (PaperLib.Polynomial.legendre 1) : ℝ) : ℂ) * exp (-I * 1 * t)) =
      ∫ t in (-1 : ℝ)..1, (t : ℂ) * exp (-I * t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [PaperLib.Polynomial.legendre_one, Polynomial.aeval_X, mul_one]
  rw [hl, pow_one, pow_one] at h
  rw [h]; ring

private lemma neg_ofReal_cpow_half {r : ℝ} (hr : 0 < r) :
    (-(r : ℂ)) ^ (1 / 2 : ℂ) = I * (Real.sqrt r : ℂ) := by
  have hneg_ne : -(r : ℂ) ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr hr.ne')
  have harg : (-(r : ℂ)).arg = Real.pi := by
    rw [show -(r : ℂ) = (-1 : ℂ) * (r : ℂ) by ring, arg_mul_real hr, arg_neg_one]
  have hnorm : ‖-(r : ℂ)‖ = r := by
    rw [norm_neg, norm_real, Real.norm_of_nonneg hr.le]
  rw [cpow_def_of_ne_zero hneg_ne, log, harg, hnorm,
    show ((Real.log r : ℂ) + (Real.pi : ℂ) * I) * (1 / 2 : ℂ) =
      ((Real.log r * (1 / 2 : ℝ) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
    exp_add, ← ofReal_exp, exp_mul_I, ← ofReal_cos, Real.cos_pi_div_two, ofReal_zero,
    ← ofReal_sin, Real.sin_pi_div_two, ofReal_one, zero_add, one_mul, Real.exp_mul,
    Real.exp_log hr, ← Real.sqrt_eq_rpow]
  ring

private lemma besselJ_half_neg_one_eq :
    besselJ (1 / 2 : ℂ) (-1) = I * (Real.sqrt (2 / Real.pi) : ℂ) * Real.sin 1 := by
  have h1 : besselJ (1 / 2 : ℂ) (-1) =
      ((-1 : ℂ) / 2) ^ (1 / 2 : ℂ) *
        regularizedHGFun 0 {(1 / 2 : ℂ) + 1} (-((-1 : ℂ) / 2) ^ 2) := by
    rw [besselJ_def]
  have h2 : besselJ (1 / 2 : ℂ) 1 =
      ((1 : ℂ) / 2) ^ (1 / 2 : ℂ) *
        regularizedHGFun 0 {(1 / 2 : ℂ) + 1} (-((1 : ℂ) / 2) ^ 2) := by
    rw [besselJ_def]
  have hneg_pow : ((-1 : ℂ) / 2) ^ (1 / 2 : ℂ) = I / (Real.sqrt 2 : ℂ) := by
    rw [show (-1 : ℂ) / 2 = -((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
      neg_ofReal_cpow_half (by norm_num : (0 : ℝ) < 2⁻¹), Real.sqrt_inv, ofReal_inv,
      div_eq_mul_inv]
  have hpos_real : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.sqrt_eq_rpow, one_div]
  have hpos_pow : ((1 : ℂ) / 2) ^ (1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [← ofReal_one, ← ofReal_ofNat, ← ofReal_div,
      ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 2), hpos_real, ofReal_inv]
  have hsq : (-((-1 : ℂ) / 2) ^ 2) = (-((1 : ℂ) / 2) ^ 2) := by ring
  have hbridge := sphericalBesselJ_eq_mul_besselJ_add_half 0 (ofReal_mem_slitPlane.mpr one_pos)
  rw [ofReal_one, one_cpow, mul_one, sphericalBesselJ_zero_eq one_ne_zero, div_one,
    ← ofReal_one, ← ofReal_sin, Real.sqrt_div Real.pi_nonneg, Nat.cast_zero, zero_add] at hbridge
  have hJ1 : besselJ (1 / 2 : ℂ) 1 = (Real.sqrt (2 / Real.pi) : ℂ) * Real.sin 1 := by
    have hsqrt_pi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqrt_2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
    rw [Real.sqrt_div zero_le_two, ofReal_div]
    rw [ofReal_div] at hbridge
    field_simp [hsqrt_pi, hsqrt_2] at hbridge ⊢
    linear_combination hbridge.symm
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  rw [h1, hneg_pow, hsq]
  rw [hpos_pow] at h2
  have hF : regularizedHGFun 0 {(1 / 2 : ℂ) + 1} (-((1 : ℂ) / 2) ^ 2) =
      (Real.sqrt 2 : ℂ) * besselJ (1 / 2 : ℂ) 1 := by
    rw [h2]; field_simp [hsqrt2_ne]
  rw [hF, hJ1]
  field_simp [hsqrt2_ne]

/-- Exact branch-cut check at `z = -1 ∉ slitPlane`:
`(-1)^(-1/2) = -I` and `(z/2)^(1/2) = I / √2` satisfy `(-I) * (I / √2) = 1 / √2`, so
`√(π / 2) (-1)^{-1/2} J_{1/2}(-1) = j_0(-1) = sin 1`. -/
theorem sphericalBesselJ_half_neg_one_eq :
    (Real.sqrt (Real.pi / 2) : ℂ) * (-1 : ℂ) ^ (-(1 / 2 : ℂ)) * besselJ (1 / 2) (-1) =
      sphericalBesselJ 0 (-1) := by
  simpa using (sphericalBesselJ_eq_mul_besselJ_add_half_of_ne_zero 0 (z := -1) (by norm_num)).symm

/-- Branch-cut failure at `z = -1 ∉ slitPlane`: combining `√(π / 2) * z^{-1/2}` into
`(π / (2 z))^{1/2}` fails on the branch cut `(-∞, 0)` because `(π / (-2))^{1/2} = i √(π / 2)`
while `√(π / 2) (-1)^{-1/2} = -i √(π / 2)`, giving `-j_0(-1) ≠ j_0(-1)`. -/
theorem div_cpow_half_besselJ_half_neg_one_ne :
    ((Real.pi : ℂ) / (2 * (-1 : ℂ))) ^ (1 / 2 : ℂ) * besselJ (1 / 2) (-1) ≠
      sphericalBesselJ 0 (-1) := by
  have hpow : ((Real.pi : ℂ) / (2 * (-1 : ℂ))) ^ (1 / 2 : ℂ) =
      I * (Real.sqrt (Real.pi / 2) : ℂ) := by
    rw [show (Real.pi : ℂ) / (2 * (-1 : ℂ)) = -(((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring,
      neg_ofReal_cpow_half (by positivity : (0 : ℝ) < Real.pi / 2)]
  have hsinc : sphericalBesselJ 0 (-1) = (Real.sin 1 : ℂ) := by
    rw [sphericalBesselJ_zero_eq (by norm_num : (-1 : ℂ) ≠ 0), sin_neg, div_neg, div_one, neg_neg,
      ← ofReal_one, ← ofReal_sin]
  have hprod : (Real.sqrt (Real.pi / 2) : ℂ) * (Real.sqrt (2 / Real.pi) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity),
      show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one,
      ofReal_one]
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  rw [hpow, besselJ_half_neg_one_eq, hsinc]
  have hlhs : I * (Real.sqrt (Real.pi / 2) : ℂ) *
      (I * (Real.sqrt (2 / Real.pi) : ℂ) * Real.sin 1) = -(Real.sin 1 : ℂ) := by
    calc I * (Real.sqrt (Real.pi / 2) : ℂ) *
          (I * (Real.sqrt (2 / Real.pi) : ℂ) * Real.sin 1)
        = I ^ 2 * ((Real.sqrt (Real.pi / 2) : ℂ) * (Real.sqrt (2 / Real.pi) : ℂ)) *
            Real.sin 1 := by ring
      _ = -(Real.sin 1 : ℂ) := by rw [I_sq, hprod]; ring
  rw [hlhs]
  intro heq
  have hre := congrArg re heq
  simp only [neg_re, ofReal_re] at hre
  linarith

/-- Behavior at `z = 0`: the half-integer Bessel bridge fails at the origin, where the
left-hand side vanishes while `j_0(0) = 1`. -/
theorem sphericalBesselJ_half_zero_ne :
    (Real.sqrt (Real.pi / 2) : ℂ) * (0 : ℂ) ^ (-(1 / 2 : ℂ)) * besselJ (1 / 2) 0 ≠
      sphericalBesselJ 0 0 := by
  simp [besselJ_zero]

end Complex
