module

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.OrthogonalPolynomials.GeneralRadialZernike
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hankel and Circular-Aperture Fourier Transforms of Radial Zernike Polynomials

This module establishes the classical zero-order Hankel transform of azimuthally symmetric
radial Zernike polynomials $R_{2m}^0(\rho) = P_m^{(0,0)}(2\rho^2 - 1)$ on $[0, 1]$ and the
resulting two-dimensional circular-aperture Fourier transform of the normalized radial Zernike
modes $Z_{2m}^0(\rho, \theta) = \sqrt{2m + 1}\, R_{2m}^0(\rho)$ (Noll 1976; Born & Wolf;
Dai 1996).

## Main declarations

- `Polynomial.integral_pow_mul_zernikeRadial_zero_of_lt`: vanishing of sub-degree even monomial
  moments $\int_0^1 \rho^{2j} R_{2m}^0(\rho)\,\rho\,\mathrm{d}\rho = 0$ for $j < m$.
- `Polynomial.integral_pow_mul_zernikeRadial_zero`: exact even monomial moment identity
  $\int_0^1 \rho^{2(m+s)} R_{2m}^0(\rho)\,\rho\,\mathrm{d}\rho =
  \frac{((m + s)!)^2}{2\,s!\,(2m + s + 1)!}$ for $m, s \in \mathbb{N}$.
- `Polynomial.integral_zernikeRadial_mul_besselJ_zero`: exact zero-order Hankel transform
  $\int_0^1 R_{2m}^0(\rho)\, J_0(a\rho)\,\rho\,\mathrm{d}\rho = (-1)^m \frac{J_{2m + 1}(a)}{a}$
  for all $m \in \mathbb{N}$ and $a \neq 0$.
- `Polynomial.integral_zernikeRadial_mul_besselJ_zero_at_zero`: zero-frequency limit
  $\int_0^1 R_{2m}^0(\rho)\, J_0(0)\,\rho\,\mathrm{d}\rho = \frac{1}{2}\delta_{m, 0}$.
- `Polynomial.polarFourierTransform_zernikePolar_zero`: polar two-dimensional aperture Fourier
  transform $\int_0^1 \int_0^{2\pi} Z_{2m}^0(\rho, \theta)
  e^{-i 2\pi f_r R \rho \cos(\theta - \phi_f)} \,\mathrm{d}\theta\,\rho\,\mathrm{d}\rho =
  (-1)^m \sqrt{2m + 1}\, \frac{J_{2m + 1}(2\pi f_r R)}{f_r R}$ for $f_r R \neq 0$.
- `Polynomial.fourierTransform_zernikeDisk_zero`: Cartesian two-dimensional unit-disk Fourier
  transform $\int_{x \in B(0, 1)} Z_{2m}^0(x)\, e^{-i 2\pi R \langle \xi, x \rangle}\,\mathrm{d}x =
  (-1)^m \sqrt{2m + 1}\, \frac{J_{2m + 1}(2\pi R \|\xi\|)}{R \|\xi\|}$ for $R \|\xi\| \neq 0$.
-/

open MeasureTheory Set Filter Real
open scoped Interval Matrix

public section

namespace Polynomial

section MonomialMoments

private lemma zernikeRadial_two_mul_eq_radialZernikePoly (m : ℕ) :
    C (Real.sqrt (4 * (m : ℝ) + 2)) * zernikeRadial (2 * m) 0 = radialZernikePoly 2 0 m := by
  rw [zernikeRadial_eq_jacobiPoly (Nat.zero_le _) (by simp), radialZernikePoly_def]
  simp only [Nat.cast_zero, Nat.sub_zero, pow_zero, one_mul, Nat.mul_div_right _ zero_lt_two,
    zero_add, C_ofNat]
  ring_nf

private lemma integral_comp_two_mul_sq_sub_one_mul_aux {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ρ in (0 : ℝ)..1, f (2 * ρ ^ 2 - 1) * ρ = (1 / 4 : ℝ) * ∫ t in (-1 : ℝ)..1, f t := by
  have hd : ∀ ρ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 - 1) (4 * ρ) ρ :=
    fun ρ _ ↦ by simpa [mul_assoc] using
      (((hasDerivAt_pow 2 ρ).const_mul (2 : ℝ)).sub_const (1 : ℝ)).congr_deriv (by ring)
  have hsub := intervalIntegral.integral_comp_mul_deriv hd
    (continuous_const.mul continuous_id).continuousOn hf
  simp only [Function.comp_def, show (2 : ℝ) * 0 ^ 2 - 1 = -1 by norm_num,
    show (2 : ℝ) * 1 ^ 2 - 1 = 1 by norm_num] at hsub
  rw [show (fun ρ : ℝ ↦ f (2 * ρ ^ 2 - 1) * (4 * ρ)) =
      fun ρ ↦ 4 * (f (2 * ρ ^ 2 - 1) * ρ) by ext ρ; ring,
    intervalIntegral.integral_const_mul] at hsub
  linarith

/-- Sub-degree even monomial moments of azimuthally symmetric radial Zernike polynomials vanish:
for every $j < m$, $\int_0^1 \rho^{2j} R_{2m}^0(\rho)\,\rho\,\mathrm{d}\rho = 0$. -/
theorem integral_pow_mul_zernikeRadial_zero_of_lt {m j : ℕ} (hjm : j < m) :
    ∫ ρ in (0 : ℝ)..1, ρ ^ (2 * j) * (zernikeRadial (2 * m) 0).eval ρ * ρ = 0 := by
  let Q : ℝ[X] := (C (1 / 2 : ℝ) * (X + 1)) ^ j
  have hQ_deg : Q.degree < (m : WithBot ℕ) := by
    have hlin : (C (1 / 2 : ℝ) * (X + 1)).natDegree ≤ 1 := by
      refine natDegree_mul_le.trans ?_
      simp
    have hnd : Q.natDegree ≤ j := (natDegree_pow_le).trans (by nlinarith)
    exact (degree_le_natDegree).trans_lt (Nat.cast_lt.mpr (lt_of_le_of_lt hnd hjm))
  have hfun : (fun ρ : ℝ ↦ ρ ^ (2 * j) * (zernikeRadial (2 * m) 0).eval ρ * ρ) =
      fun ρ ↦ (Q.eval (2 * ρ ^ 2 - 1) * (jacobiPoly ℝ 0 0 m).eval (2 * ρ ^ 2 - 1)) * ρ := by
    ext ρ
    rw [zernikeRadial_eq_jacobiPoly (Nat.zero_le _) (by simp)]
    simp only [Q, Nat.cast_zero, Nat.sub_zero, pow_zero, one_mul,
      Nat.mul_div_right _ zero_lt_two, eval_pow, eval_mul, eval_C, eval_add, eval_X, eval_one,
      eval_comp, eval_sub, eval_ofNat]
    have hρ2 : (1 / 2 : ℝ) * (2 * ρ ^ 2 - 1 + 1) = ρ ^ 2 := by ring
    rw [hρ2, ← pow_mul]
  rw [hfun, integral_comp_two_mul_sq_sub_one_mul_aux (f := fun t ↦ Q.eval t *
    (jacobiPoly ℝ 0 0 m).eval t) (by fun_prop)]
  have horth := integral_jacobiWeight_mul_poly_eq_zero (α := 0) (β := 0)
    (by norm_num) (by norm_num) m hQ_deg
  have hcongr : ∫ t in (-1 : ℝ)..1, Q.eval t * (jacobiPoly ℝ 0 0 m).eval t =
      ∫ t in (-1 : ℝ)..1, (1 - t) ^ (0 : ℝ) * (1 + t) ^ (0 : ℝ) * Q.eval t *
        (jacobiPoly ℝ 0 0 m).eval t :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [Real.rpow_zero]
  rw [hcongr, horth, mul_zero]

private lemma zernikeMonomialCoeff_two_zero_div_sqrt (m s : ℕ) :
    zernikeMonomialCoeff 2 0 m (m + s) / Real.sqrt (4 * (m : ℝ) + 2) =
      (((m + s).factorial : ℝ) ^ 2) /
        (2 * (s.factorial : ℝ) * ((2 * m + s + 1).factorial : ℝ)) := by
  have hsqrt : Real.sqrt (4 * (m : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [zernikeMonomialCoeff_def]
  simp only [Nat.cast_zero, add_zero, sub_self, zero_div, Nat.cast_ofNat]
  have hrc : Ring.choose ((m + s : ℕ) + (m : ℝ)) m = (((2 * m + s).choose m : ℕ) : ℝ) := by
    have hcast : ((m + s : ℕ) : ℝ) + (m : ℝ) = ((2 * m + s : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Ring.choose_natCast]
  rw [hrc]
  have hch1 : (((m + s).choose m : ℕ) : ℝ) * (m.factorial : ℝ) * (s.factorial : ℝ) =
      ((m + s).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m s)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  have hch2 : (((2 * m + s).choose m : ℕ) : ℝ) * (m.factorial : ℝ) * ((m + s).factorial : ℝ) =
      ((2 * m + s).factorial : ℝ) := by
    have hle : m ≤ 2 * m + s := by omega
    have hsub : 2 * m + s - m = m + s := by omega
    have hnat := Nat.choose_mul_factorial_mul_factorial hle
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hs_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hms_ne : ((m + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + s).factorial_ne_zero
  have h2ms_ne : ((2 * m + s).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * m + s).factorial_ne_zero
  have hfac_succ : ((2 * m + s + 1).factorial : ℝ) =
      ((2 * m + s + 1 : ℕ) : ℝ) * ((2 * m + s).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * m + s)
  have hlin : 2 * ((m + s : ℕ) : ℝ) + 2 * 0 + 2 * (m : ℝ) + 2 =
      2 * ((2 * m + s + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have hch1_eq : (((m + s).choose m : ℕ) : ℝ) =
      ((m + s).factorial : ℝ) / ((m.factorial : ℝ) * (s.factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hm_ne hs_ne)]; linarith [hch1]
  have hch2_eq : (((2 * m + s).choose m : ℕ) : ℝ) =
      ((2 * m + s).factorial : ℝ) / ((m.factorial : ℝ) * ((m + s).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hm_ne hms_ne)]; linarith [hch2]
  have hsqrt_eq : Real.sqrt (2 * 0 + 4 * (m : ℝ) + 2) = Real.sqrt (4 * (m : ℝ) + 2) := by
    congr 1; ring
  rw [hch1_eq, hch2_eq, hfac_succ, hlin, hsqrt_eq]
  field_simp [hsqrt, hm_ne, hs_ne, hms_ne, h2ms_ne]

/-- Exact even monomial moment identity for azimuthally symmetric radial Zernike polynomials:
for all $m, s \in \mathbb{N}$,
$\int_0^1 \rho^{2(m + s)} R_{2m}^0(\rho)\,\rho\,\mathrm{d}\rho =
\frac{((m + s)!)^2}{2\,s!\,(2m + s + 1)!}$. -/
theorem integral_pow_mul_zernikeRadial_zero (m s : ℕ) :
    ∫ ρ in (0 : ℝ)..1, ρ ^ (2 * (m + s)) * (zernikeRadial (2 * m) 0).eval ρ * ρ =
      (((m + s).factorial : ℝ) ^ 2) /
        (2 * (s.factorial : ℝ) * ((2 * m + s + 1).factorial : ℝ)) := by
  have hsqrt : Real.sqrt (4 * (m : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmom := integral_pow_mul_radialZernikePoly (by decide : 0 < 2) 0 m (m + s)
    (Nat.le_add_right m s)
  have hfun : (fun ρ : ℝ ↦ ρ ^ (0 + 2 * (m + s)) * (radialZernikePoly 2 0 m).eval ρ *
      ρ ^ (2 - 1)) = fun ρ : ℝ ↦ Real.sqrt (4 * (m : ℝ) + 2) *
      (ρ ^ (2 * (m + s)) * (zernikeRadial (2 * m) 0).eval ρ * ρ) := by
    ext ρ
    rw [← zernikeRadial_two_mul_eq_radialZernikePoly m]
    simp only [zero_add, eval_mul, eval_C]
    ring
  rw [hfun, intervalIntegral.integral_const_mul] at hmom
  have hdiv := congrArg (· / Real.sqrt (4 * (m : ℝ) + 2)) hmom
  rw [mul_div_cancel_left₀ _ hsqrt, zernikeMonomialCoeff_two_zero_div_sqrt] at hdiv
  exact hdiv

end MonomialMoments

section HankelTransform

private lemma bound_zernikeRadial_Icc (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, |(zernikeRadial (2 * m) 0).eval ρ| ≤ M := by
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc
    (zernikeRadial (2 * m) 0).continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun ρ hρ ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (hM ρ hρ).trans (le_max_left M 0)

private lemma summable_bessel_majorant (a M : ℝ) :
    Summable (fun j : ℕ ↦ ((|a| / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) * M) := by
  have hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (|a| / 2) ^ (2 * j + 0) /
      (j.factorial * (j + 0).factorial)) (besselJ (0 : ℕ) |a|) := by
    simpa using Real.hasSum_besselJ_natCast 0 |a|
  refine (hsum.summable.norm.mul_right M).congr fun j ↦ ?_
  simp only [Nat.add_zero, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, sq, Nat.cast_nonneg, abs_of_nonneg, abs_abs, abs_two]

/-- **Hankel transform of order zero of radial Zernike polynomials**: for every $m \in \mathbb{N}$
and $a \in \mathbb{R}$ with $a \neq 0$,
$\int_0^1 R_{2m}^0(\rho)\, J_0(a\rho)\,\rho\,\mathrm{d}\rho = (-1)^m \frac{J_{2m + 1}(a)}{a}$. -/
theorem integral_zernikeRadial_mul_besselJ_zero (m : ℕ) {a : ℝ} (ha : a ≠ 0) :
    ∫ ρ in (0 : ℝ)..1, (zernikeRadial (2 * m) 0).eval ρ * Real.besselJ 0 (a * ρ) * ρ =
      (-1 : ℝ) ^ m * Real.besselJ (Nat.cast (2 * m + 1)) a / a := by
  let F : ℕ → ℝ → ℝ := fun j ρ ↦
    ((-1 : ℝ) ^ j * (a / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) *
      (ρ ^ (2 * j) * (zernikeRadial (2 * m) 0).eval ρ * ρ)
  obtain ⟨M, hM0, hM⟩ := bound_zernikeRadial_Icc m
  let bound : ℕ → ℝ → ℝ := fun j _ ↦ ((|a| / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) * M
  have hpt : ∀ ρ ∈ Ioc (0 : ℝ) 1,
      HasSum (fun j : ℕ ↦ F j ρ)
        ((zernikeRadial (2 * m) 0).eval ρ * Real.besselJ 0 (a * ρ) * ρ) := by
    intro ρ _
    have hb := (Real.hasSum_besselJ_natCast 0 (a * ρ)).mul_left
      ((zernikeRadial (2 * m) 0).eval ρ * ρ)
    simp only [Nat.cast_zero, Nat.add_zero] at hb
    have hmul : (zernikeRadial (2 * m) 0).eval ρ * ρ * Real.besselJ 0 (a * ρ) =
        (zernikeRadial (2 * m) 0).eval ρ * Real.besselJ 0 (a * ρ) * ρ := by ring
    rw [hmul] at hb
    have hfun_eq : (fun j : ℕ ↦ (zernikeRadial (2 * m) 0).eval ρ * ρ *
        ((-1 : ℝ) ^ j * (a * ρ / 2) ^ (2 * j) / (j.factorial * j.factorial))) =
        fun j : ℕ ↦ F j ρ := by
      ext j
      dsimp only [F]
      simp only [div_pow, mul_pow, sq]
      ring
    rwa [hfun_eq] at hb
  have hdom : HasSum (fun j : ℕ ↦ ∫ ρ in (0 : ℝ)..1, F j ρ)
      (∫ ρ in (0 : ℝ)..1, (zernikeRadial (2 * m) 0).eval ρ * Real.besselJ 0 (a * ρ) * ρ) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine hasSum_integral_of_dominated_convergence bound
      (fun j ↦ (by fun_prop : Continuous (F j)).integrableOn_Ioc.aestronglyMeasurable)
      (fun j ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ summable_bessel_majorant a M)
      (integrable_const (∑' j : ℕ, ((|a| / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) * M))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hpt))
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun ρ hρ ↦ ?_)
    have hρ0 : 0 ≤ ρ := hρ.1.le
    have hρ1 : ρ ≤ 1 := hρ.2
    have hρpow : ρ ^ (2 * j) ≤ 1 := pow_le_one₀ hρ0 hρ1
    have hfac_pos : 0 < ((j.factorial : ℝ) ^ 2) := sq_pos_of_pos (Nat.cast_pos.mpr j.factorial_pos)
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_of_pos hfac_pos, abs_of_nonneg hρ0,
      abs_of_nonneg (pow_nonneg hρ0 _), abs_div, abs_two]
    calc ((|a| / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) * (ρ ^ (2 * j) *
          |(zernikeRadial (2 * m) 0).eval ρ| * ρ)
        ≤ ((|a| / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) * (1 * M * 1) := by
          gcongr
          exact hM ρ ⟨hρ0, hρ1⟩
      _ = ((|a| / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) * M := by ring
  have hshift : HasSum (fun s : ℕ ↦ ∫ ρ in (0 : ℝ)..1, F (s + m) ρ)
      (∫ ρ in (0 : ℝ)..1, (zernikeRadial (2 * m) 0).eval ρ * Real.besselJ 0 (a * ρ) * ρ) := by
    refine (hasSum_nat_add_iff m (f := fun j ↦ ∫ ρ in (0 : ℝ)..1, F j ρ)).mpr ?_
    have hsum0 : ∑ j ∈ Finset.range m, ∫ ρ in (0 : ℝ)..1, F j ρ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul,
        integral_pow_mul_zernikeRadial_zero_of_lt (Finset.mem_range.mp hj), mul_zero]
    simpa [hsum0] using hdom
  have hrhs : HasSum (fun s : ℕ ↦ ∫ ρ in (0 : ℝ)..1, F (s + m) ρ)
      ((-1 : ℝ) ^ m * Real.besselJ (Nat.cast (2 * m + 1)) a / a) := by
    have hb := ((Real.hasSum_besselJ_natCast (2 * m + 1) a).mul_left ((-1 : ℝ) ^ m)).div_const a
    have hfun_eq : (fun s : ℕ ↦ (-1 : ℝ) ^ m * ((-1 : ℝ) ^ s * (a / 2) ^ (2 * s + (2 * m + 1)) /
        (s.factorial * (s + (2 * m + 1)).factorial)) / a) =
        fun s : ℕ ↦ ∫ ρ in (0 : ℝ)..1, F (s + m) ρ := by
      ext s
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul, show s + m = m + s by omega,
        integral_pow_mul_zernikeRadial_zero m s]
      have hms_ne : ((m + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + s).factorial_ne_zero
      have hs_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
      have h2ms_ne : ((2 * m + s + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (2 * m + s + 1).factorial_ne_zero
      have hidx : s + (2 * m + 1) = 2 * m + s + 1 := by omega
      have hexp : 2 * (m + s) + 1 = 2 * s + (2 * m + 1) := by omega
      have hpow2 : (a / 2) ^ (2 * (m + s)) = (2 / a) * (a / 2) ^ (2 * s + (2 * m + 1)) := by
        rw [← hexp, pow_succ]
        field_simp [ha]
      rw [hidx, pow_add (-1 : ℝ) m s, hpow2]
      field_simp [ha, hms_ne, hs_ne, h2ms_ne]
    rwa [hfun_eq] at hb
  exact hshift.unique hrhs

/-- Zero-frequency limit of the radial Zernike Hankel transform:
$\int_0^1 R_{2m}^0(\rho)\, J_0(0)\,\rho\,\mathrm{d}\rho = \frac{1}{2}\delta_{m, 0}$. -/
theorem integral_zernikeRadial_mul_besselJ_zero_at_zero (m : ℕ) :
    ∫ ρ in (0 : ℝ)..1, (zernikeRadial (2 * m) 0).eval ρ * Real.besselJ 0 0 * ρ =
      if m = 0 then 1 / 2 else 0 := by
  rw [Real.besselJ_zero_zero]
  cases m with
  | zero =>
    simp only [Nat.mul_zero, zernikeRadial_zero_zero, eval_one, mul_one, one_mul, ↓reduceIte]
    have hd : ∀ ρ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ρ ρ := fun ρ _ ↦ by
      convert ((hasDerivAt_pow 2 ρ).div_const 2) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
    norm_num
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h0 := integral_pow_mul_zernikeRadial_zero_of_lt (m := k + 1) (j := 0) (Nat.succ_pos k)
    simpa [pow_zero] using h0

end HankelTransform

section ApertureFourierTransform

private lemma integral_polar_zernikePolar_zero_inner (m : ℕ) (fr R ρ φf : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((zernikePolar (2 * m) 0 ρ θ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * 2 * Real.pi * fr * R * ρ * Real.cos (θ - φf)) =
      2 * Real.pi * Real.sqrt (2 * (m : ℝ) + 1) *
        (((zernikeRadial (2 * m) 0).eval ρ : ℝ) : ℂ) *
        (Real.besselJ 0 (2 * Real.pi * fr * R * ρ) : ℂ) := by
  have hpol : ∀ θ : ℝ, ((zernikePolar (2 * m) 0 ρ θ : ℝ) : ℂ) =
      (Real.sqrt (2 * (m : ℝ) + 1) : ℂ) * (((zernikeRadial (2 * m) 0).eval ρ : ℝ) : ℂ) := by
    intro θ
    rw [zernikePolar_eq (Nat.zero_le _) (by simp), zernikeNormConst_zero, zernikeAngular_zero,
      mul_one]
    push_cast
    rfl
  have hexp : ∀ θ : ℝ, Complex.exp (-Complex.I * 2 * Real.pi * fr * R * ρ * Real.cos (θ - φf)) =
      Complex.exp (Complex.I * ((-2 * Real.pi * fr * R * ρ : ℝ) : ℂ) * Real.cos (θ - φf)) := by
    intro θ
    congr 1
    push_cast
    ring
  simp_rw [hpol, hexp, mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have harg : (fun x : ℝ ↦ Complex.exp (Complex.I *
      (↑(-2 * (Real.pi * (fr * (R * ρ)))) * ↑(Real.cos (x - φf))))) =
      fun x : ℝ ↦ Complex.exp (Complex.I * ((-2 * Real.pi * fr * R * ρ : ℝ) : ℂ) *
        Real.cos (x - φf)) := by
    ext x
    congr 1
    push_cast
    ring
  rw [harg, Real.integral_exp_I_mul_cos_sub (-2 * Real.pi * fr * R * ρ) φf]
  have heven : Real.besselJ 0 (-2 * Real.pi * fr * R * ρ) =
      Real.besselJ 0 (2 * (Real.pi * (fr * (R * ρ)))) := by
    have hneg : -2 * Real.pi * fr * R * ρ = -(2 * (Real.pi * (fr * (R * ρ)))) := by ring
    rw [hneg, Real.even_besselJ_zero]
  rw [heven]
  ring

/-- **Polar circular-aperture Fourier transform of radially symmetric Zernike modes**: for any
$m \in \mathbb{N}$ and $f_r, R, \phi_f \in \mathbb{R}$ with $f_r R \neq 0$,
$\int_0^1 \left(\int_0^{2\pi} Z_{2m}^0(\rho, \theta)
e^{-i 2\pi f_r R \rho \cos(\theta - \phi_f)}\,\mathrm{d}\theta\right)\rho\,\mathrm{d}\rho =
(-1)^m \sqrt{2m + 1}\, \frac{J_{2m + 1}(2\pi f_r R)}{f_r R}$. -/
theorem polarFourierTransform_zernikePolar_zero (m : ℕ) {fr R : ℝ} (hfrR : fr * R ≠ 0) (φf : ℝ) :
    ∫ ρ in (0 : ℝ)..1,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((zernikePolar (2 * m) 0 ρ θ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * 2 * Real.pi * fr * R * ρ * Real.cos (θ - φf))) * (ρ : ℂ) =
      ((-1 : ℂ) ^ m * (Real.sqrt (2 * (m : ℝ) + 1) : ℂ)) *
        (Real.besselJ ((2 * m + 1 : ℕ) : ℝ) (2 * Real.pi * fr * R) : ℂ) / ((fr * R : ℝ) : ℂ) := by
  simp_rw [integral_polar_zernikePolar_zero_inner]
  have hre : (fun ρ : ℝ ↦ 2 * (Real.pi : ℂ) * (Real.sqrt (2 * (m : ℝ) + 1) : ℂ) *
      (((zernikeRadial (2 * m) 0).eval ρ : ℝ) : ℂ) *
      (Real.besselJ 0 (2 * Real.pi * fr * R * ρ) : ℂ) * (ρ : ℂ)) =
      fun ρ : ℝ ↦ (2 * (Real.pi : ℂ) * (Real.sqrt (2 * (m : ℝ) + 1) : ℂ)) *
        (((zernikeRadial (2 * m) 0).eval ρ *
          Real.besselJ 0 (2 * Real.pi * fr * R * ρ) * ρ : ℝ) : ℂ) := by
    ext ρ
    push_cast
    ring
  rw [hre, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have ha : 2 * Real.pi * fr * R ≠ 0 := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [mul_assoc]
    exact mul_ne_zero h2pi hfrR
  rw [integral_zernikeRadial_mul_besselJ_zero m (a := 2 * Real.pi * fr * R) ha]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfrRC : ((fr * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfrR
  field_simp [hpi, hfrRC]

private lemma integral_ball_fin_two_eq_polar_complex (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f x =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (p.1 : ℂ) * f !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have he_apply (p : ℝ × ℝ) : e p = !₂[p.1, p.2] := PiLp.ext fun i ↦ by fin_cases i <;> rfl
  rw [← integral_indicator measurableSet_ball, ← he_mp.integral_comp',
    ← integral_comp_polarCoord_symm]
  have hset : ∀ p ∈ polarCoord.target,
      p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator f (e (polarCoord.symm p)) =
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * f !₂[q.1 * Real.cos q.2, q.1 * Real.sin q.2]) p := by
    intro p hp
    have hep : e (polarCoord.symm p) = !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by
      rw [he_apply]; rfl
    have hnorm : ‖!₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2]‖ = p.1 := by
      have hsq : ‖!₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2]‖ ^ 2 = p.1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
          sq_abs]
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = p.1 ^ 2 := mul_one _
      nlinarith [norm_nonneg !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2], hp.1.le]
    have hiff : e (polarCoord.symm p) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
        p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
      rw [Metric.mem_ball, dist_zero_right, hep, hnorm]
      exact ⟨fun hlt ↦ ⟨⟨hp.1, hlt⟩, hp.2⟩, fun hmem ↦ hmem.1.2⟩
    by_cases hmem : e (polarCoord.symm p) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · rw [indicator_of_mem hmem, indicator_of_mem (hiff.mp hmem), hep, Complex.real_smul]
    · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hiff.mpr hmem), smul_zero]
  have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hset,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_right.mpr hsub]

/-- **Cartesian two-dimensional circular-aperture Fourier transform of radially symmetric Zernike
modes**: for any $m \in \mathbb{N}$, aperture radius $R \in \mathbb{R}$, and spatial frequency
vector $\xi \in \mathbb{R}^2$ with $R \|\xi\| \neq 0$,
$\int_{x \in B(0, 1)} Z_{2m}^0(x)\, e^{-i 2\pi R \langle \xi, x \rangle}\,\mathrm{d}x =
(-1)^m \sqrt{2m + 1}\, \frac{J_{2m + 1}(2\pi R \|\xi\|)}{R \|\xi\|}$. -/
theorem fourierTransform_zernikeDisk_zero (m : ℕ) {R : ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hRξ : R * ‖ξ‖ ≠ 0) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((zernikeDisk (2 * m) 0 x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * 2 * Real.pi * R * (@inner ℝ _ _ ξ x : ℂ)) =
      ((-1 : ℂ) ^ m * (Real.sqrt (2 * (m : ℝ) + 1) : ℂ)) *
        (Real.besselJ ((2 * m + 1 : ℕ) : ℝ) (2 * Real.pi * R * ‖ξ‖) : ℂ) / ((R * ‖ξ‖ : ℝ) : ℂ) := by
  let φf : ℝ := Complex.arg ⟨ξ 0, ξ 1⟩
  have hξ_polar : ξ 0 = ‖ξ‖ * Real.cos φf ∧ ξ 1 = ‖ξ‖ * Real.sin φf := by
    have hz : (⟨ξ 0, ξ 1⟩ : ℂ) = (‖ξ‖ : ℂ) * Complex.exp (Complex.I * φf) := by
      have hnorm : ‖(⟨ξ 0, ξ 1⟩ : ℂ)‖ = ‖ξ‖ := by
        rw [Complex.norm_def, EuclideanSpace.norm_eq]
        simp [Complex.normSq_apply, sq]
      simpa [φf, hnorm, mul_comm] using (Complex.norm_mul_exp_arg_mul_I (⟨ξ 0, ξ 1⟩ : ℂ)).symm
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      at hre
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_comm Complex.I, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      at him
    exact ⟨by simpa using hre, by simpa using him⟩
  rw [integral_ball_fin_two_eq_polar_complex]
  have hinner_eq : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
      (p.1 : ℂ) * (↑(zernikeDisk (2 * m) 0 !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2]) *
        Complex.exp (-Complex.I * 2 * Real.pi * R *
          (@inner ℝ _ _ ξ !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] : ℂ))) =
      ((zernikePolar (2 * m) 0 p.1 p.2 : ℂ) *
        Complex.exp (-Complex.I * 2 * Real.pi * ‖ξ‖ * R * p.1 * Real.cos (p.2 - φf))) *
        (p.1 : ℂ) := by
    intro p hp
    let x : EuclideanSpace ℝ (Fin 2) := !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2]
    change (p.1 : ℂ) * ((zernikeDisk (2 * m) 0 x : ℂ) *
      Complex.exp (-Complex.I * 2 * Real.pi * R * (@inner ℝ _ _ ξ x : ℂ))) = _
    rw [zernikeDisk_polarCoord hp.1.1 hp.2]
    have hdot : @inner ℝ _ _ ξ x = ‖ξ‖ * p.1 * Real.cos (p.2 - φf) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      rw [hξ_polar.1, hξ_polar.2, Real.cos_sub]
      ring
    rw [hdot, mul_comm (p.1 : ℂ)]
    congr 2
    congr 1
    push_cast
    ring
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hinner_eq]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦
      ((zernikePolar (2 * m) 0 p.1 p.2 : ℂ) *
        Complex.exp (-Complex.I * 2 * Real.pi * ‖ξ‖ * R * p.1 * Real.cos (p.2 - φf))) *
        (p.1 : ℂ)) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)
      (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        ((zernikePolar (2 * m) 0 p.1 p.2 : ℂ) *
          Complex.exp (-Complex.I * 2 * Real.pi * ‖ξ‖ * R * p.1 * Real.cos (p.2 - φf))) *
          (p.1 : ℂ)) := by
      have hp1 : Continuous (fun p : ℝ × ℝ ↦ zernikePolar (2 * m) 0 p.1 p.2) :=
        continuous_zernikePolar (2 * m) 0
      fun_prop
    exact hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  have hθ_shift : ∀ r : ℝ,
      ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ((zernikePolar (2 * m) 0 r θ : ℂ) *
          Complex.exp (-Complex.I * 2 * Real.pi * ‖ξ‖ * R * r * Real.cos (θ - φf))) * (r : ℂ) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (zernikePolar (2 * m) 0 r θ : ℂ) *
          Complex.exp (-Complex.I * 2 * Real.pi * ‖ξ‖ * R * r * Real.cos (θ - φf))) * (r : ℂ) := by
    intro r
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      intervalIntegral.integral_mul_const]
    congr 1
    have hper : Function.Periodic (fun θ : ℝ ↦ (zernikePolar (2 * m) 0 r θ : ℂ) *
        Complex.exp (-Complex.I * 2 * Real.pi * ‖ξ‖ * R * r * Real.cos (θ - φf)))
        (2 * Real.pi) := by
      intro θ
      dsimp only
      have hzp : zernikePolar (2 * m) 0 r (θ + 2 * Real.pi) = zernikePolar (2 * m) 0 r θ := by
        simp [zernikePolar_def, zernikeAngular_zero]
      have hcos : Real.cos (θ + 2 * Real.pi - φf) = Real.cos (θ - φf) := by
        rw [show θ + 2 * Real.pi - φf = (θ - φf) + 2 * Real.pi by ring, Real.cos_add_two_pi]
      rw [hzp, hcos]
    have hpi2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have hper_eq := hper.intervalIntegral_add_eq (-Real.pi) 0
    rwa [hpi2, zero_add] at hper_eq
  simp_rw [hθ_shift]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hξR : ‖ξ‖ * R ≠ 0 := by rwa [mul_comm]
  rw [polarFourierTransform_zernikePolar_zero m hξR φf]
  have hcomm : 2 * Real.pi * ‖ξ‖ * R = 2 * Real.pi * R * ‖ξ‖ := by ring
  rw [hcomm, mul_comm (‖ξ‖ : ℝ) R]

end ApertureFourierTransform

end Polynomial
