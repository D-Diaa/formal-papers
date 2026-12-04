module

public import PaperLib.Analysis.Fourier.EndpointCorrection.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Scaled Bernoulli Endpoint-Correction Polynomials, Asymptotics, and Convergence Rates

Develops the scaled Bernoulli endpoint-correction basis `B_k` on `[0, T]` (`T > 0`), its explicit
low-degree forms (`k = 0, 1, 2`), derivative recursion, zero-mean normalization, Kronecker-delta
endpoint derivative jumps, exact complex and real Fourier coefficients, repeated integration by
parts for complex Fourier coefficients, quantitative and big-O Eckhoff asymptotic expansions, and
`L^2` and `L^∞` convergence rates under endpoint compatibility.

## Main declarations

* `FourierSeries.bernoulliCorr`, `FourierSeries.bernoulliCorr_zero`,
  `FourierSeries.bernoulliCorr_one`, `FourierSeries.bernoulliCorr_two`,
  `FourierSeries.contDiff_bernoulliCorr`, `FourierSeries.hasDerivAt_bernoulliCorr_zero`,
  `FourierSeries.hasDerivAt_bernoulliCorr_succ`, `FourierSeries.integral_bernoulliCorr_eq_zero`,
  `FourierSeries.bernoulliCorr_endpoint_jump`: scaled Bernoulli polynomials, derivative recursion,
  zero-mean property, and Kronecker-delta derivative jump identity.
* `FourierSeries.bernoulliCosCoeff`, `FourierSeries.bernoulliSinCoeff`,
  `FourierSeries.fourierCoeffOn_bernoulliCorr`, `FourierSeries.realFourierCosCoeff_bernoulliCorr`,
  `FourierSeries.realFourierSinCoeff_bernoulliCorr`,
  `FourierSeries.realFourierPartialSum_bernoulliCorr`: exact complex and real Fourier coefficients
  and partial sums of `B_k`.
* `FourierSeries.endpointJump`, `FourierSeries.fourierCoeffOn_iterated_ibp`,
  `FourierSeries.abs_realFourierCosCoeff_sub_bernoulli_le`,
  `FourierSeries.abs_realFourierSinCoeff_sub_bernoulli_le`: endpoint derivative jumps, iterated
  integration by parts, and quantitative Eckhoff asymptotic expansions.
* `FourierSeries.abs_realFourierCosCoeff_le_of_compatible`,
  `FourierSeries.abs_realFourierSinCoeff_le_of_compatible`,
  `FourierSeries.l2_error_realFourierPartialSum_le_of_compatible`,
  `FourierSeries.sup_error_realFourierPartialSum_le_of_compatible`: compatible algebraic decay and
  `L^2`/`L^∞` approximation error rates.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics ComplexConjugate Real Topology

namespace FourierSeries

/-! ### 1. Scaled Bernoulli Correction Polynomials -/

/-- The `k`-th scaled Bernoulli endpoint-correction polynomial on `[0, T]`:
`B_k(t) = (T^k / (k+1)!) · bernoulliFun (k + 1) (t / T)`. -/
def bernoulliCorr (T : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  T ^ k / ((k + 1).factorial : ℝ) * bernoulliFun (k + 1) (t / T)

lemma bernoulliCorr_def (T : ℝ) (k : ℕ) (t : ℝ) :
    bernoulliCorr T k t = T ^ k / ((k + 1).factorial : ℝ) * bernoulliFun (k + 1) (t / T) := rfl

lemma bernoulliCorr_zero (T : ℝ) (t : ℝ) : bernoulliCorr T 0 t = t / T - 1 / 2 := by
  simp [bernoulliCorr]

lemma bernoulliCorr_one {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    bernoulliCorr T 1 t = t ^ 2 / (2 * T) - t / 2 + T / 12 := by
  rw [bernoulliCorr_def, bernoulliFun_two]; norm_num [Nat.factorial]; field_simp [hT]; ring

private lemma bernoulliFun_three (x : ℝ) :
    bernoulliFun 3 x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  have h := bernoulliFun_eq_integral 2 0 x
  change bernoulliFun 3 x = bernoulliFun 3 0 + ∫ t in (0 : ℝ)..x, ((3 : ℕ) : ℝ) * bernoulliFun 2 t
    at h
  rw [bernoulliFun_eval_zero, bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    Rat.cast_zero, zero_add, Nat.cast_ofNat] at h
  have hd : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u) (3 * bernoulliFun 2 t) t :=
    fun t _ ↦ by
      rw [bernoulliFun_two]
      exact (((hasDerivAt_pow 3 t).sub ((hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ))).add
        ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  rw [h, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 x)]; ring

lemma bernoulliCorr_two {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    bernoulliCorr T 2 t = t ^ 3 / (6 * T) - t ^ 2 / 4 + T * t / 12 := by
  rw [bernoulliCorr_def, bernoulliFun_three]; norm_num [Nat.factorial]; field_simp [hT]; ring

/-- Smoothness (`C^∞`) of `FourierSeries.bernoulliCorr T k`. -/
theorem contDiff_bernoulliCorr (T : ℝ) (k : ℕ) : ContDiff ℝ ⊤ (bernoulliCorr T k) :=
  contDiff_const.mul ((contDiff_bernoulliFun (k + 1)).comp (contDiff_id.div_const T))

@[fun_prop] lemma continuous_bernoulliCorr (T : ℝ) (k : ℕ) : Continuous (bernoulliCorr T k) :=
  (contDiff_bernoulliCorr T k).continuous

/-- Derivative of `B_0`: `B_0'(t) = 1 / T`. -/
theorem hasDerivAt_bernoulliCorr_zero (T : ℝ) (t : ℝ) :
    HasDerivAt (bernoulliCorr T 0) (1 / T) t := by
  rw [funext (bernoulliCorr_zero T)]
  simpa using ((hasDerivAt_id t).div_const T).sub_const (1 / 2 : ℝ)

/-- Derivative recursion `B_{k+1}'(t) = B_k(t)` for `T ≠ 0`. -/
theorem hasDerivAt_bernoulliCorr_succ {T : ℝ} (hT : T ≠ 0) (k : ℕ) (t : ℝ) :
    HasDerivAt (bernoulliCorr T (k + 1)) (bernoulliCorr T k t) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ bernoulliFun (k + 2) (u / T))
      (((k + 2 : ℕ) : ℝ) * bernoulliFun (k + 1) (t / T) * (1 / T)) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_bernoulliFun (k + 2) (t / T)).comp t ((hasDerivAt_id t).div_const T)
  refine (hd.const_mul (T ^ (k + 1) / ((k + 2).factorial : ℝ))).congr_deriv ?_
  have hf1 : (((k + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [bernoulliCorr_def, Nat.factorial_succ, Nat.cast_mul, pow_succ]; field_simp [hT, hf1, hk2]

lemma deriv_bernoulliCorr_zero (T : ℝ) (t : ℝ) : deriv (bernoulliCorr T 0) t = 1 / T :=
  (hasDerivAt_bernoulliCorr_zero T t).deriv

lemma deriv_bernoulliCorr_succ {T : ℝ} (hT : T ≠ 0) (k : ℕ) (t : ℝ) :
    deriv (bernoulliCorr T (k + 1)) t = bernoulliCorr T k t :=
  (hasDerivAt_bernoulliCorr_succ hT k t).deriv

/-- Iterated derivatives of `bernoulliCorr T k` for `j ≤ k`: `B_k^{(j)} = B_{k - j}`. -/
theorem iteratedDeriv_bernoulliCorr_of_le {T : ℝ} (hT : T ≠ 0) {j k : ℕ} (hjk : j ≤ k) :
    iteratedDeriv j (bernoulliCorr T k) = bernoulliCorr T (k - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hjk), show k - j = (k - (j + 1)) + 1 by omega]
    ext t; exact deriv_bernoulliCorr_succ hT (k - (j + 1)) t

/-- The `(k + 1)`-th derivative of `bernoulliCorr T k` is the constant `1 / T`. -/
theorem iteratedDeriv_bernoulliCorr_succ {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    iteratedDeriv (k + 1) (bernoulliCorr T k) = fun _ ↦ 1 / T := by
  rw [iteratedDeriv_succ, iteratedDeriv_bernoulliCorr_of_le hT le_rfl, Nat.sub_self]
  ext t; exact deriv_bernoulliCorr_zero T t

/-- All derivatives of `bernoulliCorr T k` of order `j > k + 1` vanish identically. -/
theorem iteratedDeriv_bernoulliCorr_of_gt {T : ℝ} (hT : T ≠ 0) {j k : ℕ} (hjk : k + 1 < j) :
    iteratedDeriv j (bernoulliCorr T k) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = (m + 1) + (k + 1) := ⟨j - (k + 2), by omega⟩
  rw [iteratedDeriv_eq_iterate, Function.iterate_add_apply, ← iteratedDeriv_eq_iterate (n := k + 1),
    iteratedDeriv_bernoulliCorr_succ hT k, Function.iterate_succ_apply,
    show deriv (fun _ : ℝ ↦ (1 / T : ℝ)) = 0 by ext; simp, ← iteratedDeriv_eq_iterate (n := m)]
  ext; exact iteratedDeriv_const_zero

/-- Zero-mean normalization `∫_0^T B_k(t) dt = 0` for all `T : ℝ` and `k : ℕ`. -/
theorem integral_bernoulliCorr_eq_zero (T : ℝ) (k : ℕ) :
    ∫ t in (0 : ℝ)..T, bernoulliCorr T k t = 0 := by
  by_cases hT : T = 0
  · subst hT; simp
  · simp only [bernoulliCorr_def, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_div (f := bernoulliFun (k + 1)) hT, zero_div, div_self hT,
      integral_bernoulliFun_eq_zero (Nat.succ_ne_zero k), smul_zero, mul_zero]

/-- **Kronecker-delta endpoint jump property**: `B_k^{(j)}(T) - B_k^{(j)}(0) = δ_{kj}`
for `T ≠ 0`. -/
theorem bernoulliCorr_endpoint_jump {T : ℝ} (hT : T ≠ 0) (j k : ℕ) :
    iteratedDeriv j (bernoulliCorr T k) T - iteratedDeriv j (bernoulliCorr T k) 0 =
      if k = j then 1 else 0 := by
  by_cases hjk : j ≤ k
  · rw [iteratedDeriv_bernoulliCorr_of_le hT hjk, bernoulliCorr_def, bernoulliCorr_def,
      div_self hT, zero_div, ← mul_sub, bernoulliFun_eval_one, add_sub_cancel_left]
    split_ifs <;> [simp [show k - j = 0 by omega]; omega; omega; simp]
  · by_cases heq : j = k + 1
    · subst heq
      rw [iteratedDeriv_bernoulliCorr_succ hT k, sub_self, ite_eq_right_iff.mpr (by omega)]
    · rw [iteratedDeriv_bernoulliCorr_of_gt hT (by omega : k + 1 < j)]; simp [show k ≠ j by omega]

/-! ### 2. Exact Complex and Real Fourier Coefficients of `B_k` -/

/-- Exact cosine Fourier coefficient `α_{k,n}` of `bernoulliCorr T k` on `[0, T]`. -/
def bernoulliCosCoeff (T : ℝ) (k n : ℕ) : ℝ :=
  if Even k then 0
  else (-1 : ℝ) ^ ((k - 1) / 2) * T ^ k / (2 ^ k * Real.pi ^ (k + 1) * (n : ℝ) ^ (k + 1))

lemma bernoulliCosCoeff_def (T : ℝ) (k n : ℕ) :
    bernoulliCosCoeff T k n = if Even k then 0
      else (-1 : ℝ) ^ ((k - 1) / 2) * T ^ k / (2 ^ k * Real.pi ^ (k + 1) * (n : ℝ) ^ (k + 1)) :=
  rfl

lemma bernoulliCosCoeff_of_even (T : ℝ) {k : ℕ} (hk : Even k) (n : ℕ) :
    bernoulliCosCoeff T k n = 0 := by simp [bernoulliCosCoeff, hk]

lemma bernoulliCosCoeff_of_odd (T : ℝ) {k : ℕ} (hk : Odd k) (n : ℕ) :
    bernoulliCosCoeff T k n =
      (-1 : ℝ) ^ ((k - 1) / 2) * T ^ k / (2 ^ k * Real.pi ^ (k + 1) * (n : ℝ) ^ (k + 1)) := by
  simp [bernoulliCosCoeff, Nat.not_even_iff_odd.mpr hk]

/-- Exact sine Fourier coefficient `β_{k,n}` of `bernoulliCorr T k` on `[0, T]`. -/
def bernoulliSinCoeff (T : ℝ) (k n : ℕ) : ℝ :=
  if Even k then (-1 : ℝ) ^ (k / 2 + 1) * T ^ k / (2 ^ k * Real.pi ^ (k + 1) * (n : ℝ) ^ (k + 1))
  else 0

lemma bernoulliSinCoeff_def (T : ℝ) (k n : ℕ) :
    bernoulliSinCoeff T k n = if Even k then
        (-1 : ℝ) ^ (k / 2 + 1) * T ^ k / (2 ^ k * Real.pi ^ (k + 1) * (n : ℝ) ^ (k + 1))
      else 0 := rfl

lemma bernoulliSinCoeff_of_even (T : ℝ) {k : ℕ} (hk : Even k) (n : ℕ) :
    bernoulliSinCoeff T k n =
      (-1 : ℝ) ^ (k / 2 + 1) * T ^ k / (2 ^ k * Real.pi ^ (k + 1) * (n : ℝ) ^ (k + 1)) := by
  simp [bernoulliSinCoeff, hk]

lemma bernoulliSinCoeff_of_odd (T : ℝ) {k : ℕ} (hk : Odd k) (n : ℕ) :
    bernoulliSinCoeff T k n = 0 := by simp [bernoulliSinCoeff, Nat.not_even_iff_odd.mpr hk]

/-- Complex Fourier coefficient of `bernoulliCorr T k` on `[0, T]`:
`c_n(B_k) = -T^k / (2π i n)^{k+1}` for all `n : ℤ`. -/
theorem fourierCoeffOn_bernoulliCorr {T : ℝ} (hT : 0 < T) (k : ℕ) (n : ℤ) :
    fourierCoeffOn hT (fun t ↦ (bernoulliCorr T k t : ℂ)) n =
      -(T : ℂ) ^ k / (2 * Real.pi * Complex.I * n) ^ (k + 1) := by
  have hscale : fourierCoeffOn hT (fun t ↦ (bernoulliFun (k + 1) (t / T) : ℂ)) n =
      bernoulliFourierCoeff (k + 1) n := by
    rw [bernoulliFourierCoeff, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
      sub_zero, sub_zero, div_one, one_smul,
      show (fun t : ℝ ↦ fourier (-n) (t : AddCircle T) • (bernoulliFun (k + 1) (t / T) : ℂ)) =
        fun t ↦ (fun x : ℝ ↦ fourier (-n) (x : AddCircle (1 : ℝ)) •
          (bernoulliFun (k + 1) x : ℂ)) (t / T) by
        ext t; simp only [smul_eq_mul, fourier_coe_apply, Complex.ofReal_div, Complex.ofReal_one,
          div_one]; congr 2; ring,
      intervalIntegral.integral_comp_div
        (f := fun x : ℝ ↦ fourier (-n) (x : AddCircle (1 : ℝ)) • (bernoulliFun (k + 1) x : ℂ))
        hT.ne', zero_div, div_self hT.ne', smul_smul, one_div, inv_mul_cancel₀ hT.ne', one_smul]
  rw [show (fun t : ℝ ↦ (bernoulliCorr T k t : ℂ)) =
      fun t ↦ ((T ^ k / ((k + 1).factorial : ℝ) : ℝ) : ℂ) * (bernoulliFun (k + 1) (t / T) : ℂ) by
      ext t; simp [bernoulliCorr_def],
    fourierCoeffOn.const_mul, hscale, bernoulliFourierCoeff_eq (Nat.succ_ne_zero k) n]
  have hfac : (((k + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast; field_simp [hfac]

/-- The `0`-th cosine coefficient of `bernoulliCorr T k` vanishes. -/
@[simp] theorem realFourierCosCoeff_bernoulliCorr_zero (T : ℝ) (k : ℕ) :
    realFourierCosCoeff T (bernoulliCorr T k) 0 = 0 := by
  rw [realFourierCosCoeff_zero_index, integral_bernoulliCorr_eq_zero, mul_zero]

private lemma complex_bernoulli_coeff_parts (T : ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    2 * (-(T : ℂ) ^ k / (2 * Real.pi * Complex.I * (n : ℤ)) ^ (k + 1)).re =
      bernoulliCosCoeff T k n ∧
    -2 * (-(T : ℂ) ^ k / (2 * Real.pi * Complex.I * (n : ℤ)) ^ (k + 1)).im =
      bernoulliSinCoeff T k n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden (r : ℕ) : (2 * Real.pi * (n : ℝ)) ^ (r + 1) =
      2 * (2 ^ r * Real.pi ^ (r + 1) * (n : ℝ) ^ (r + 1)) := by
    rw [mul_pow, mul_pow, pow_succ (2 : ℝ)]; ring
  rw [show -(T : ℂ) ^ k / (2 * Real.pi * Complex.I * (n : ℤ)) ^ (k + 1) =
      ((-(T ^ k / (2 * Real.pi * (n : ℝ)) ^ (k + 1)) : ℝ) : ℂ) * (Complex.I ^ (k + 1))⁻¹ by
    rw [show (2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ)) ^ (k + 1) =
        (((2 * Real.pi * (n : ℝ)) ^ (k + 1) : ℝ) : ℂ) * Complex.I ^ (k + 1) by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) =
        ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_pow]; push_cast; rfl,
      div_mul_eq_div_div, div_eq_mul_inv]; push_cast; ring]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hI : (Complex.I ^ (m + m + 1))⁻¹ = -(((-1 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
      rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul, Complex.I_sq, mul_inv,
        Complex.inv_I, show ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m by
          rw [inv_eq_iff_eq_inv, ← inv_pow, inv_neg, inv_one]]; push_cast; ring
    rw [show ((-(T ^ (m + m) / (2 * Real.pi * (n : ℝ)) ^ (m + m + 1)) : ℝ) : ℂ) *
        (Complex.I ^ (m + m + 1))⁻¹ =
        ((((-1 : ℝ) ^ m * T ^ (m + m) / (2 * Real.pi * (n : ℝ)) ^ (m + m + 1)) : ℝ) : ℂ) *
          Complex.I by rw [hI]; push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, Complex.mul_im, add_zero]
    rw [bernoulliCosCoeff_of_even T ⟨m, rfl⟩, bernoulliSinCoeff_of_even T ⟨m, rfl⟩]
    refine ⟨by ring, ?_⟩
    rw [show (m + m) / 2 = m by omega, hden (m + m), pow_succ]
    field_simp [hn_ne, Real.pi_ne_zero]; ring
  · have hI : (Complex.I ^ (2 * m + 1 + 1))⁻¹ = -(((-1 : ℝ) ^ m : ℝ) : ℂ) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, Complex.I_sq, pow_succ,
        show ((-1 : ℂ) ^ m * (-1 : ℂ))⁻¹ = -((-1 : ℂ) ^ m) by
          rw [mul_inv, inv_neg, inv_one, ← inv_pow, inv_neg, inv_one]; ring]; push_cast; rfl
    rw [show ((-(T ^ (2 * m + 1) / (2 * Real.pi * (n : ℝ)) ^ (2 * m + 1 + 1)) : ℝ) : ℂ) *
        (Complex.I ^ (2 * m + 1 + 1))⁻¹ =
        ((((-1 : ℝ) ^ m * T ^ (2 * m + 1) /
          (2 * Real.pi * (n : ℝ)) ^ (2 * m + 1 + 1)) : ℝ) : ℂ) by rw [hI]; push_cast; ring,
      Complex.ofReal_re, Complex.ofReal_im,
      bernoulliCosCoeff_of_odd T ⟨m, rfl⟩, bernoulliSinCoeff_of_odd T ⟨m, rfl⟩]
    refine ⟨?_, by ring⟩
    rw [show (2 * m + 1 - 1) / 2 = m by omega, hden (2 * m + 1)]
    field_simp [hn_ne, Real.pi_ne_zero]

/-- Exact cosine Fourier coefficients of `bernoulliCorr T k` for `1 ≤ n`. -/
theorem realFourierCosCoeff_bernoulliCorr {T : ℝ} (hT : 0 < T) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    realFourierCosCoeff T (bernoulliCorr T k) n = bernoulliCosCoeff T k n := by
  rw [realFourierCosCoeff_eq_two_mul_re_fourierCoeffOn hT
    ((continuous_bernoulliCorr T k).intervalIntegrable 0 T) n,
    fourierCoeffOn_bernoulliCorr hT k (n : ℤ)]
  exact (complex_bernoulli_coeff_parts T k hn).1

/-- Exact sine Fourier coefficients of `bernoulliCorr T k` for `1 ≤ n`. -/
theorem realFourierSinCoeff_bernoulliCorr {T : ℝ} (hT : 0 < T) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    realFourierSinCoeff T (bernoulliCorr T k) n = bernoulliSinCoeff T k n := by
  rw [realFourierSinCoeff_eq_neg_two_mul_im_fourierCoeffOn hT
    ((continuous_bernoulliCorr T k).intervalIntegrable 0 T) n,
    fourierCoeffOn_bernoulliCorr hT k (n : ℤ)]
  exact (complex_bernoulli_coeff_parts T k hn).2

/-- Explicit formula for the real truncated Fourier partial sum of `bernoulliCorr T k`. -/
theorem realFourierPartialSum_bernoulliCorr {T : ℝ} (hT : 0 < T) (k N : ℕ) (t : ℝ) :
    realFourierPartialSum T (bernoulliCorr T k) N t =
      ∑ n ∈ Finset.Icc 1 N,
        (bernoulliCosCoeff T k n * Real.cos (fourierFreq T n * t) +
          bernoulliSinCoeff T k n * Real.sin (fourierFreq T n * t)) := by
  rw [realFourierPartialSum_def, realFourierCosCoeff_bernoulliCorr_zero, zero_div, zero_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [realFourierCosCoeff_bernoulliCorr hT k hn1, realFourierSinCoeff_bernoulliCorr hT k hn1]

/-! ### 3. Iterated Integration by Parts and Eckhoff Asymptotic Expansions -/

/-- The `k`-th endpoint jump `A_k(f) = f^{(k)}(T) - f^{(k)}(0)` on `[0, T]`. -/
def endpointJump (T : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k f T - iteratedDeriv k f 0

lemma endpointJump_def (T : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    endpointJump T f k = iteratedDeriv k f T - iteratedDeriv k f 0 := rfl

@[simp, grind =] lemma endpointJump_zero_fun (T : ℝ) (k : ℕ) :
    endpointJump T 0 k = 0 := by simp [endpointJump]

@[simp, grind =] lemma endpointJump_zero (T : ℝ) (f : ℝ → ℝ) :
    endpointJump T f 0 = f T - f 0 := by simp [endpointJump]

lemma endpointJump_add {T : ℝ} {f g : ℝ → ℝ} {k : ℕ}
    (hf0 : ContDiffAt ℝ k f 0) (hfT : ContDiffAt ℝ k f T)
    (hg0 : ContDiffAt ℝ k g 0) (hgT : ContDiffAt ℝ k g T) :
    endpointJump T (fun t ↦ f t + g t) k = endpointJump T f k + endpointJump T g k := by
  simp only [endpointJump_def, show (fun t ↦ f t + g t) = f + g from rfl,
    iteratedDeriv_add hfT hgT, iteratedDeriv_add hf0 hg0]; ring

lemma endpointJump_sub {T : ℝ} {f g : ℝ → ℝ} {k : ℕ}
    (hf0 : ContDiffAt ℝ k f 0) (hfT : ContDiffAt ℝ k f T)
    (hg0 : ContDiffAt ℝ k g 0) (hgT : ContDiffAt ℝ k g T) :
    endpointJump T (fun t ↦ f t - g t) k = endpointJump T f k - endpointJump T g k := by
  simp only [endpointJump_def, show (fun t ↦ f t - g t) = f - g from rfl,
    iteratedDeriv_sub hfT hgT, iteratedDeriv_sub hf0 hg0]; ring

lemma endpointJump_smul (T c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    endpointJump T (fun t ↦ c * f t) k = c * endpointJump T f k := by
  simp only [endpointJump_def, iteratedDeriv_const_mul_field]; ring

@[simp] lemma endpointJump_bernoulliCorr {T : ℝ} (hT : T ≠ 0) (j k : ℕ) :
    endpointJump T (bernoulliCorr T k) j = if k = j then 1 else 0 :=
  bernoulliCorr_endpoint_jump hT j k

/-- **Exact iterated integration-by-parts formula** for complex Fourier coefficients on `[0, T]`. -/
theorem fourierCoeffOn_iterated_ibp {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k < q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hint : IntervalIntegrable (iteratedDeriv q f) volume 0 T) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn hT (fun t ↦ (f t : ℂ)) n =
      ∑ k ∈ Finset.range q,
        (endpointJump T f k : ℂ) * (-(T : ℂ) ^ k / (2 * Real.pi * Complex.I * n) ^ (k + 1)) +
      ((T : ℂ) / (2 * Real.pi * Complex.I * n)) ^ q *
        fourierCoeffOn hT (fun t ↦ ((iteratedDeriv q f t : ℝ) : ℂ)) n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq_cont : ContinuousOn (iteratedDeriv q f) (Icc 0 T) := fun t ht ↦
      (hderiv q (Nat.lt_succ_self q) t ht).continuousAt.continuousWithinAt
    rw [ih (fun k hk ↦ hderiv k (Nat.lt_succ_of_lt hk))
      (hq_cont.intervalIntegrable_of_Icc hT.le), Finset.sum_range_succ]
    have hibp := fourierCoeffOn_of_hasDerivAt hT hn
      (f := fun t ↦ ((iteratedDeriv q f t : ℝ) : ℂ))
      (f' := fun t ↦ ((iteratedDeriv (q + 1) f t : ℝ) : ℂ))
      (fun t ht ↦ (hderiv q (Nat.lt_succ_self q) t (by rwa [uIcc_of_le hT.le] at ht)).ofReal_comp)
      ⟨hint.1.ofReal, hint.2.ofReal⟩
    rw [sub_zero, QuotientAddGroup.mk_zero, fourier_eval_zero, one_mul, ← Complex.ofReal_sub,
      Complex.ofReal_zero, sub_zero] at hibp
    rw [hibp, endpointJump_def, add_assoc]; congr 1
    have hden : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
    set D : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = -D by dsimp [D]; ring,
      div_pow, div_pow, pow_succ, pow_succ]; field_simp [hden]; ring

private lemma hasDerivAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) :
    (∀ k ≤ q, ∀ t : ℝ, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t) ∧
    Continuous (iteratedDeriv (q + 1) f) :=
  ⟨fun k hk t ↦ by
    simpa [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_of_le hk)) t).hasDerivAt,
    hf.continuous_iteratedDeriv (q + 1) le_rfl⟩

private lemma norm_fourierCoeffOn_sub_bernoulli_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    {M : ℝ} (hM : ∀ t ∈ Icc 0 T, |iteratedDeriv (q + 1) f t| ≤ M)
    (hint : IntervalIntegrable (iteratedDeriv (q + 1) f) volume 0 T) {n : ℕ} (hn : 1 ≤ n) :
    ‖fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (n : ℤ) -
      ∑ k ∈ Finset.range q,
        (endpointJump T f k : ℂ) * (-(T : ℂ) ^ k / (2 * Real.pi * Complex.I * (n : ℤ)) ^ (k + 1))‖ ≤
      ((|endpointJump T f q| * T ^ q + T ^ (q + 1) * M) / (2 * Real.pi) ^ (q + 1)) /
        (n : ℝ) ^ (q + 1) := by
  have hn_ne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hibp := fourierCoeffOn_iterated_ibp hT (q := q + 1)
    (fun k hk ↦ hderiv k (Nat.lt_succ_iff.mp hk)) hint hn_ne
  rw [Finset.sum_range_succ] at hibp
  rw [show fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (n : ℤ) -
      ∑ k ∈ Finset.range q,
        (endpointJump T f k : ℂ) *
          (-(T : ℂ) ^ k / (2 * Real.pi * Complex.I * (n : ℤ)) ^ (k + 1)) =
      (endpointJump T f q : ℂ) * (-(T : ℂ) ^ q / (2 * Real.pi * Complex.I * (n : ℤ)) ^ (q + 1)) +
      ((T : ℂ) / (2 * Real.pi * Complex.I * (n : ℤ))) ^ (q + 1) *
        fourierCoeffOn hT (fun t ↦ ((iteratedDeriv (q + 1) f t : ℝ) : ℂ)) (n : ℤ) by
      rw [hibp]; ring]
  have hden_norm : ‖(2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ))‖ = 2 * Real.pi * (n : ℝ) := by
    simp [abs_of_pos Real.pi_pos]
  have h1 : ‖(endpointJump T f q : ℂ) *
      (-(T : ℂ) ^ q / (2 * Real.pi * Complex.I * (n : ℤ)) ^ (q + 1))‖ =
      |endpointJump T f q| * T ^ q / (2 * Real.pi * (n : ℝ)) ^ (q + 1) := by
    rw [norm_mul, norm_div, norm_neg, norm_pow, norm_pow, hden_norm,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT]; ring
  have hcoeff_le :
      ‖fourierCoeffOn hT (fun t ↦ ((iteratedDeriv (q + 1) f t : ℝ) : ℂ)) (n : ℤ)‖ ≤ M :=
    TauCeti.norm_fourierCoeffOn_le hT (fun t ht ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hM t (Ioc_subset_Icc_self ht)) (n : ℤ)
  have h2 : ‖((T : ℂ) / (2 * Real.pi * Complex.I * (n : ℤ))) ^ (q + 1) *
      fourierCoeffOn hT (fun t ↦ ((iteratedDeriv (q + 1) f t : ℝ) : ℂ)) (n : ℤ)‖ ≤
      T ^ (q + 1) * M / (2 * Real.pi * (n : ℝ)) ^ (q + 1) := by
    rw [norm_mul, norm_pow, norm_div, hden_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hT, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff_le (by positivity))
      (by positivity)
  calc _ ≤ _ + _ := norm_add_le _ _
    _ ≤ |endpointJump T f q| * T ^ q / (2 * Real.pi * (n : ℝ)) ^ (q + 1) +
        T ^ (q + 1) * M / (2 * Real.pi * (n : ℝ)) ^ (q + 1) := add_le_add h1.le h2
    _ = ((|endpointJump T f q| * T ^ q + T ^ (q + 1) * M) / (2 * Real.pi) ^ (q + 1)) /
        (n : ℝ) ^ (q + 1) := by rw [mul_pow, div_div, ← add_div]

private lemma isBigO_inv_rpow_of_bound {g : ℕ → ℝ} {p : ℝ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |g n| ≤ C / (n : ℝ) ^ p) :
    g =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ p := by
  obtain ⟨C, _, hC⟩ := h
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) ^ p :=
    div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) p)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn0, mul_one_div]; exact hC n hn

private lemma isBigO_inv_pow_of_bound {g : ℕ → ℝ} {p : ℕ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |g n| ≤ C / (n : ℝ) ^ p) :
    g =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ p := by
  simpa [Real.rpow_natCast] using isBigO_inv_rpow_of_bound (p := (p : ℝ)) (by
    obtain ⟨C, hC0, hC⟩ := h; exact ⟨C, hC0, fun n hn ↦ by simpa [Real.rpow_natCast] using hC n hn⟩)

private lemma abs_realFourierCoeff_sub_bernoulli_le_aux {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |realFourierCosCoeff T f n -
          ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliCosCoeff T k n| ≤
        C / (n : ℝ) ^ (q + 1) ∧
      |realFourierSinCoeff T f n -
          ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliSinCoeff T k n| ≤
        C / (n : ℝ) ^ (q + 1) := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩ hcont.abs
  set M : ℝ := |iteratedDeriv (q + 1) f t₀|
  have hf_int : IntervalIntegrable f volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT.le fun t ht ↦ by
      simpa using (hderiv 0 (Nat.zero_le q) t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (iteratedDeriv (q + 1) f) volume 0 T :=
    hcont.intervalIntegrable_of_Icc hT.le
  refine ⟨2 * ((|endpointJump T f q| * T ^ q + T ^ (q + 1) * M) / (2 * Real.pi) ^ (q + 1)),
    by positivity, fun n hn ↦ ?_⟩
  set z : ℂ := fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (n : ℤ) -
    ∑ k ∈ Finset.range q, (endpointJump T f k : ℂ) *
      (-(T : ℂ) ^ k / (2 * Real.pi * Complex.I * (n : ℤ)) ^ (k + 1))
  have hz : 2 * ‖z‖ ≤
      2 * ((|endpointJump T f q| * T ^ q + T ^ (q + 1) * M) / (2 * Real.pi) ^ (q + 1)) /
        (n : ℝ) ^ (q + 1) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_fourierCoeffOn_sub_bernoulli_le hT hderiv (fun t ht ↦ ht₀ ht) hint hn) two_pos.le
  have hcos : realFourierCosCoeff T f n -
      ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliCosCoeff T k n = 2 * z.re := by
    rw [realFourierCosCoeff_eq_two_mul_re_fourierCoeffOn hT hf_int n, Complex.sub_re,
      Complex.re_sum, mul_sub, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← mul_assoc, mul_comm 2, mul_assoc, (complex_bernoulli_coeff_parts T k hn).1]
  have hsin : realFourierSinCoeff T f n -
      ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliSinCoeff T k n = -2 * z.im := by
    rw [realFourierSinCoeff_eq_neg_two_mul_im_fourierCoeffOn hT hf_int n, Complex.sub_im,
      Complex.im_sum, mul_sub, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← mul_assoc, mul_comm (-2), mul_assoc, (complex_bernoulli_coeff_parts T k hn).2]
  refine ⟨?_, ?_⟩
  · rw [hcos, abs_mul, abs_of_pos two_pos]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) two_pos.le).trans hz
  · rw [hsin, abs_mul, abs_neg, abs_of_pos two_pos]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) two_pos.le).trans hz

/-- **Quantitative Eckhoff asymptotic expansion for cosine coefficients**:
`|a_n(f) - ∑_{k=0}^{q-1} A_k(f) α_{k,n}| ≤ C / n^{q+1}` for all `n ≥ 1`. -/
theorem abs_realFourierCosCoeff_sub_bernoulli_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |realFourierCosCoeff T f n -
          ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliCosCoeff T k n| ≤
        C / (n : ℝ) ^ (q + 1) := by
  obtain ⟨C, hC0, hC⟩ := abs_realFourierCoeff_sub_bernoulli_le_aux hT hderiv hcont
  exact ⟨C, hC0, fun n hn ↦ (hC n hn).1⟩

/-- **Quantitative Eckhoff asymptotic expansion for sine coefficients**:
`|b_n(f) - ∑_{k=0}^{q-1} A_k(f) β_{k,n}| ≤ C / n^{q+1}` for all `n ≥ 1`. -/
theorem abs_realFourierSinCoeff_sub_bernoulli_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |realFourierSinCoeff T f n -
          ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliSinCoeff T k n| ≤
        C / (n : ℝ) ^ (q + 1) := by
  obtain ⟨C, hC0, hC⟩ := abs_realFourierCoeff_sub_bernoulli_le_aux hT hderiv hcont
  exact ⟨C, hC0, fun n hn ↦ (hC n hn).2⟩

/-- Big-O Eckhoff asymptotic expansion for cosine coefficients. -/
theorem isBigO_realFourierCosCoeff_sub_bernoulli {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    (fun n : ℕ ↦ realFourierCosCoeff T f n -
        ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliCosCoeff T k n)
      =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (q + 1) :=
  isBigO_inv_pow_of_bound (abs_realFourierCosCoeff_sub_bernoulli_le hT hderiv hcont)

/-- Big-O Eckhoff asymptotic expansion for sine coefficients. -/
theorem isBigO_realFourierSinCoeff_sub_bernoulli {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T)) :
    (fun n : ℕ ↦ realFourierSinCoeff T f n -
        ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliSinCoeff T k n)
      =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (q + 1) :=
  isBigO_inv_pow_of_bound (abs_realFourierSinCoeff_sub_bernoulli_le hT hderiv hcont)

/-- Big-O Eckhoff asymptotic expansion for cosine coefficients of a `C^{q+1}` function. -/
theorem isBigO_realFourierCosCoeff_sub_bernoulli_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    {q : ℕ} (hf : ContDiff ℝ (q + 1) f) :
    (fun n : ℕ ↦ realFourierCosCoeff T f n -
        ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliCosCoeff T k n)
      =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (q + 1) := by
  obtain ⟨hd, hc⟩ := hasDerivAt_iteratedDeriv_of_contDiff hf
  exact isBigO_realFourierCosCoeff_sub_bernoulli hT (fun k hk t _ ↦ hd k hk t) hc.continuousOn

/-- Big-O Eckhoff asymptotic expansion for sine coefficients of a `C^{q+1}` function. -/
theorem isBigO_realFourierSinCoeff_sub_bernoulli_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    {q : ℕ} (hf : ContDiff ℝ (q + 1) f) :
    (fun n : ℕ ↦ realFourierSinCoeff T f n -
        ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliSinCoeff T k n)
      =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (q + 1) := by
  obtain ⟨hd, hc⟩ := hasDerivAt_iteratedDeriv_of_contDiff hf
  exact isBigO_realFourierSinCoeff_sub_bernoulli hT (fun k hk t _ ↦ hd k hk t) hc.continuousOn

/-! ### 4. Compatible Decay and `L^2` / `L^∞` Error Rates -/

/-- Algebraic decay `|a_n(f)| ≤ C / n^{q+1}` under endpoint compatibility (all `q : ℕ`). -/
theorem abs_realFourierCosCoeff_le_of_compatible {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T))
    (hcomp : ∀ j < q, iteratedDeriv j f 0 = iteratedDeriv j f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |realFourierCosCoeff T f n| ≤ C / (n : ℝ) ^ (q + 1) := by
  obtain ⟨C, hC0, hC⟩ := abs_realFourierCosCoeff_sub_bernoulli_le hT hderiv hcont
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliCosCoeff T k n = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [endpointJump_def, hcomp k (Finset.mem_range.mp hk), sub_self, zero_mul]
  simpa [hsum] using hC n hn

/-- Algebraic decay `|b_n(f)| ≤ C / n^{q+1}` under endpoint compatibility (all `q : ℕ`). -/
theorem abs_realFourierSinCoeff_le_of_compatible {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T))
    (hcomp : ∀ j < q, iteratedDeriv j f 0 = iteratedDeriv j f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |realFourierSinCoeff T f n| ≤ C / (n : ℝ) ^ (q + 1) := by
  obtain ⟨C, hC0, hC⟩ := abs_realFourierSinCoeff_sub_bernoulli_le hT hderiv hcont
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.range q, endpointJump T f k * bernoulliSinCoeff T k n = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [endpointJump_def, hcomp k (Finset.mem_range.mp hk), sub_self, zero_mul]
  simpa [hsum] using hC n hn

/-- Big-O cosine coefficient decay under endpoint compatibility. -/
theorem isBigO_realFourierCosCoeff_of_compatible {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T))
    (hcomp : ∀ j < q, iteratedDeriv j f 0 = iteratedDeriv j f T) :
    (fun n : ℕ ↦ realFourierCosCoeff T f n) =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (q + 1) :=
  isBigO_inv_pow_of_bound (abs_realFourierCosCoeff_le_of_compatible hT hderiv hcont hcomp)

/-- Big-O sine coefficient decay under endpoint compatibility. -/
theorem isBigO_realFourierSinCoeff_of_compatible {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T))
    (hcomp : ∀ j < q, iteratedDeriv j f 0 = iteratedDeriv j f T) :
    (fun n : ℕ ↦ realFourierSinCoeff T f n) =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (q + 1) :=
  isBigO_inv_pow_of_bound (abs_realFourierSinCoeff_le_of_compatible hT hderiv hcont hcomp)

private lemma one_div_pow_le_telescoping {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (m + 1) ≤
      (1 / (m : ℝ)) * (1 / (n : ℝ) ^ m - 1 / ((n + 1 : ℕ) : ℝ) ^ m) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hpow_diff : (m : ℝ) * (n : ℝ) ^ (m - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m := by
    have hgeom := geom_sum₂_mul ((n + 1 : ℕ) : ℝ) (n : ℝ) m
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, mul_one] at hgeom
    rw [← hgeom,
      show (m : ℝ) * (n : ℝ) ^ (m - 1) = ∑ _j ∈ Finset.range m, (n : ℝ) ^ (m - 1) by simp]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : j ≤ m - 1 := by have := Finset.mem_range.mp hj; omega
    calc (n : ℝ) ^ (m - 1) = (n : ℝ) ^ j * (n : ℝ) ^ (m - 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj']
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ j * (n : ℝ) ^ (m - 1 - j) := by gcongr; exact_mod_cast Nat.le_succ n
  have hprod : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  rw [show (1 / (m : ℝ)) * (1 / (n : ℝ) ^ m - 1 / ((n + 1 : ℕ) : ℝ) ^ m) =
      (((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) /
        ((m : ℝ) * (n : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ m) by field_simp [hm0.ne', hn0.ne', hn1.ne'],
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * ((m : ℝ) * (n : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ m)
      = (m : ℝ) * (n : ℝ) ^ (m - 1) * (n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ m := by rw [hprod]; ring
    _ ≤ (((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hpow_diff (by exact_mod_cast Nat.le_succ n) hn0.le
            (by linarith [show (0 : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ (m - 1) by positivity]))
          (by positivity)
    _ = (((n + 1 : ℕ) : ℝ) ^ m - (n : ℝ) ^ m) * ((n + 1 : ℕ) : ℝ) ^ (m + 1) := by
        rw [pow_succ]; ring

private lemma summable_tail_mul_one_div_pow {c : ℝ} (hc : 0 ≤ c) {p : ℕ} (hp : 1 < p) (N : ℕ) :
    Summable (fun n : ℕ ↦ if n ≤ N then (0 : ℝ) else c * (1 / (n : ℝ) ^ p)) := by
  have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ p) := by
    simpa [one_div] using Real.summable_nat_pow_inv.mpr hp
  exact (hbase.mul_left c).of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> [positivity; exact le_rfl])

private lemma tsum_tail_one_div_pow_le {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∑' n : ℕ, (if n ≤ N then (0 : ℝ) else 1 / (n : ℝ) ^ (m + 1)) ≤
      1 / ((m : ℝ) * (N : ℝ) ^ m) := by
  have hite : Summable (fun n : ℕ ↦ if n ≤ N then (0 : ℝ) else (1 : ℝ) / (n : ℝ) ^ (m + 1)) := by
    simpa using summable_tail_mul_one_div_pow zero_le_one (by omega : 1 < m + 1) N
  have hsplit := hite.sum_add_tsum_nat_add (N + 1)
  rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
    (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).elim, zero_add] at hsplit
  rw [← hsplit, tsum_congr fun k ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_comm k (N + 1)]]
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
  calc ∑ k ∈ Finset.range K, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ (m + 1)
      ≤ ∑ k ∈ Finset.range K,
          (1 / (m : ℝ)) * (1 / ((N + k : ℕ) : ℝ) ^ m - 1 / ((N + (k + 1) : ℕ) : ℝ) ^ m) :=
        Finset.sum_le_sum fun k _ ↦ by
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using
            one_div_pow_le_telescoping hm (by omega : 1 ≤ N + k)
    _ = (1 / (m : ℝ)) * (1 / (N : ℝ) ^ m - 1 / ((N + K : ℕ) : ℝ) ^ m) := by
        rw [← Finset.mul_sum]; congr 1
        simpa using Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((N + k : ℕ) : ℝ) ^ m) K
    _ ≤ (1 / (m : ℝ)) * (1 / (N : ℝ) ^ m) := by
        gcongr; linarith [show (0 : ℝ) ≤ 1 / ((N + K : ℕ) : ℝ) ^ m by positivity]
    _ = 1 / ((m : ℝ) * (N : ℝ) ^ m) := by ring

private lemma sq_le_of_abs_le_max {a C₁ C₂ d : ℝ} (h : |a| ≤ C₁ / d) (hd : 0 ≤ d) :
    a ^ 2 ≤ (max C₁ C₂ / d) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (h.trans (div_le_div_of_nonneg_right (le_max_left _ _) hd)) 2

/-- **`L^2` error rate under endpoint compatibility**: valid for all `q : ℕ` (including `q = 0`). -/
theorem l2_error_realFourierPartialSum_le_of_compatible {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T))
    (hcomp : ∀ j < q, iteratedDeriv j f 0 = iteratedDeriv j f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.sqrt (∫ t in (0 : ℝ)..T, (f t - realFourierPartialSum T f N t) ^ 2) ≤
        C / (N : ℝ) ^ ((q : ℝ) + 1 / 2) := by
  obtain ⟨Ca, hCa0, hCa⟩ := abs_realFourierCosCoeff_le_of_compatible hT hderiv hcont hcomp
  obtain ⟨Cb, _, hCb⟩ := abs_realFourierSinCoeff_le_of_compatible hT hderiv hcont hcomp
  set C₀ : ℝ := max Ca Cb
  have hC₀0 : 0 ≤ C₀ := le_trans hCa0 (le_max_left _ _)
  have hf_cont : ContinuousOn f (Icc 0 T) := fun t ht ↦ by
    simpa using (hderiv 0 (Nat.zero_le q) t ht).continuousAt.continuousWithinAt
  have hf_L2 : MemLp f 2 (volume.restrict (Ioc 0 T)) :=
    (hf_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top
  refine ⟨Real.sqrt (T / (2 * q + 1 : ℕ)) * C₀, by positivity, fun N hN ↦ ?_⟩
  have hparseval := hasSum_l2_error_realFourierPartialSum hT hf_L2 N
  have hsumm_rhs := summable_tail_mul_one_div_pow (c := T * C₀ ^ 2) (by positivity)
    (p := 2 * q + 2) (by omega) N
  have hle_sq : ∫ t in (0 : ℝ)..T, (f t - realFourierPartialSum T f N t) ^ 2 ≤
      T * C₀ ^ 2 / (((2 * q + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * q + 1)) := by
    rw [← hparseval.tsum_eq]
    calc _ ≤ ∑' n : ℕ, (if n ≤ N then 0 else T * C₀ ^ 2 * (1 / (n : ℝ) ^ (2 * q + 2))) :=
          hparseval.summable.tsum_le_tsum (fun n ↦ by
            split_ifs with hle
            · exact le_rfl
            · have ha2 : realFourierCosCoeff T f n ^ 2 ≤ (C₀ / (n : ℝ) ^ (q + 1)) ^ 2 :=
                sq_le_of_abs_le_max (hCa n (by omega)) (by positivity)
              have hb2 : realFourierSinCoeff T f n ^ 2 ≤ (C₀ / (n : ℝ) ^ (q + 1)) ^ 2 := by
                simpa [C₀, max_comm] using
                  sq_le_of_abs_le_max (C₂ := Ca) (hCb n (by omega)) (by positivity)
              calc _ ≤ (T / 2) * ((C₀ / (n : ℝ) ^ (q + 1)) ^ 2 +
                    (C₀ / (n : ℝ) ^ (q + 1)) ^ 2) := by gcongr
                _ = T * C₀ ^ 2 * (1 / (n : ℝ) ^ (2 * q + 2)) := by
                    rw [div_pow, ← pow_mul, show (q + 1) * 2 = 2 * q + 2 by omega]; ring) hsumm_rhs
      _ = T * C₀ ^ 2 * ∑' n : ℕ, (if n ≤ N then (0 : ℝ) else 1 / (n : ℝ) ^ (2 * q + 2)) := by
          rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by split_ifs <;> ring
      _ ≤ T * C₀ ^ 2 * (1 / (((2 * q + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * q + 1))) := by
          gcongr; exact tsum_tail_one_div_pow_le (m := 2 * q + 1) (by omega) hN
      _ = _ := by ring
  have hsqrt_pow : Real.sqrt ((N : ℝ) ^ (2 * q + 1)) = (N : ℝ) ^ ((q : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg N)]; congr 1; push_cast; ring
  calc Real.sqrt (∫ t in (0 : ℝ)..T, (f t - realFourierPartialSum T f N t) ^ 2)
      ≤ Real.sqrt (T * C₀ ^ 2 / (((2 * q + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * q + 1))) :=
        Real.sqrt_le_sqrt hle_sq
    _ = Real.sqrt (T / (2 * q + 1 : ℕ)) * C₀ / (N : ℝ) ^ ((q : ℝ) + 1 / 2) := by
        rw [show T * C₀ ^ 2 / (((2 * q + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * q + 1)) =
            (T / (2 * q + 1 : ℕ)) * C₀ ^ 2 / (N : ℝ) ^ (2 * q + 1) by ring,
          Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq hC₀0, hsqrt_pow]

/-- Big-O `L^2` error rate under endpoint compatibility (valid for all `q : ℕ`). -/
theorem isBigO_l2_error_realFourierPartialSum_of_compatible {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    {q : ℕ}
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T))
    (hcomp : ∀ j < q, iteratedDeriv j f 0 = iteratedDeriv j f T) :
    (fun N : ℕ ↦ Real.sqrt (∫ t in (0 : ℝ)..T, (f t - realFourierPartialSum T f N t) ^ 2))
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ ((q : ℝ) + 1 / 2) := by
  obtain ⟨C, hC0, hC⟩ := l2_error_realFourierPartialSum_le_of_compatible hT hderiv hcont hcomp
  exact isBigO_inv_rpow_of_bound ⟨C, hC0, fun N hN ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hC N hN⟩

/-- **`L^∞` error rate under endpoint compatibility**: for `1 ≤ q` and `N ≥ 1`,
`sup_{t ∈ [0, T]} |f(t) - S_N[f](t)| ≤ C / N^q`. -/
theorem sup_error_realFourierPartialSum_le_of_compatible {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 1 ≤ q)
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T))
    (hcomp : ∀ j < q, iteratedDeriv j f 0 = iteratedDeriv j f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc 0 T,
      |f t - realFourierPartialSum T f N t| ≤ C / (N : ℝ) ^ q := by
  obtain ⟨Ca, hCa0, hCa⟩ := abs_realFourierCosCoeff_le_of_compatible hT hderiv hcont hcomp
  obtain ⟨Cb, _, hCb⟩ := abs_realFourierSinCoeff_le_of_compatible hT hderiv hcont hcomp
  set C₀ : ℝ := max Ca Cb
  have hC₀0 : 0 ≤ C₀ := le_trans hCa0 (le_max_left _ _)
  have hf_cont : ContinuousOn f (Icc 0 T) := fun t ht ↦ by
    simpa using (hderiv 0 (Nat.zero_le q) t ht).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable_of_Icc hT.le
  have hf0T : f 0 = f T := by simpa using hcomp 0 (by omega)
  have : Fact (0 < T) := ⟨hT⟩
  let F : C(AddCircle T, ℂ) := ⟨AddCircle.liftIco T 0 (fun t ↦ (f t : ℂ)),
    AddCircle.liftIco_zero_continuous (by exact_mod_cast hf0T)
      (Complex.continuous_ofReal.comp_continuousOn hf_cont)⟩
  have hF_coeff (k : ℤ) : fourierCoeff F k = fourierCoeffOn hT (fun t ↦ (f t : ℂ)) k := by
    change fourierCoeff (AddCircle.liftIco T 0 (fun t ↦ (f t : ℂ))) k = _
    simpa only [zero_add] using fourierCoeff_liftIco_eq (T := T) (a := 0) (fun t ↦ (f t : ℂ)) k
  have hcoeff_le (n : ℕ) (hn : 1 ≤ n) :
      ‖fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (n : ℤ)‖ ≤ C₀ / (n : ℝ) ^ (q + 1) ∧
      ‖fourierCoeffOn hT (fun t ↦ (f t : ℂ)) (-(n : ℤ))‖ ≤ C₀ / (n : ℝ) ^ (q + 1) := by
    obtain ⟨h1, h2⟩ := norm_sq_fourierCoeffOn_ofReal hT hf_int n
    have ha2 : realFourierCosCoeff T f n ^ 2 ≤ (C₀ / (n : ℝ) ^ (q + 1)) ^ 2 :=
      sq_le_of_abs_le_max (hCa n hn) (by positivity)
    have hb2 : realFourierSinCoeff T f n ^ 2 ≤ (C₀ / (n : ℝ) ^ (q + 1)) ^ 2 := by
      simpa [C₀, max_comm] using sq_le_of_abs_le_max (C₂ := Ca) (hCb n hn) (by positivity)
    have hbd (x : ℂ) (hx : ‖x‖ ^ 2 =
        (realFourierCosCoeff T f n ^ 2 + realFourierSinCoeff T f n ^ 2) / 4) :
        ‖x‖ ≤ C₀ / (n : ℝ) ^ (q + 1) := by
      nlinarith [hx, ha2, hb2, norm_nonneg x, show (0 : ℝ) ≤ C₀ / (n : ℝ) ^ (q + 1) by positivity]
    exact ⟨hbd _ h1, hbd _ h2⟩
  have hbase_summ : Summable (fun n : ℕ ↦ C₀ / (n : ℝ) ^ (q + 1)) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.mpr (by omega : 1 < q + 1)).mul_left C₀
  have hsumm_norm : Summable (fun k : ℤ ↦ ‖fourierCoeff F k‖) :=
    Summable.of_nat_of_neg
      (Summable.of_norm_bounded_eventually_nat hbase_summ <| by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.norm_of_nonneg (norm_nonneg _), hF_coeff]; exact (hcoeff_le n hn).1)
      (Summable.of_norm_bounded_eventually_nat hbase_summ <| by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.norm_of_nonneg (norm_nonneg _), hF_coeff]; exact (hcoeff_le n hn).2)
  refine ⟨2 * C₀ / (q : ℝ), by positivity, fun N hN t ht ↦ ?_⟩
  have hpt : HasSum
      (fun k : ℤ ↦ fourierCoeffOn hT (fun s ↦ (f s : ℂ)) k * fourier k (t : AddCircle T))
      (f t : ℂ) := by
    have h0 := has_pointwise_sum_fourier_series_of_summable hsumm_norm.of_norm (t : AddCircle T)
    have hFt : F (t : AddCircle T) = (f t : ℂ) := by
      change AddCircle.liftIco T 0 (fun s ↦ (f s : ℂ)) (t : AddCircle T) = (f t : ℂ)
      rcases lt_or_eq_of_le ht.2 with hlt | heq
      · rw [AddCircle.liftIco_coe_apply (by simp [ht.1, hlt])]
      · rw [heq, show (T : AddCircle T) = ((0 : ℝ) : AddCircle T) by simp,
          AddCircle.liftIco_coe_apply (by simp [hT]), hf0T]
    rw [hFt] at h0; exact h0.congr_fun fun k ↦ by rw [smul_eq_mul, hF_coeff]
  have hdiff_sum : HasSum (fun k : ℤ ↦
      if k ∈ Finset.Icc (-(N : ℤ)) N then (0 : ℂ)
      else fourierCoeffOn hT (fun s ↦ (f s : ℂ)) k * fourier k (t : AddCircle T))
      ((f t - realFourierPartialSum T f N t : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, ofReal_realFourierPartialSum hT hf_int N t]
    have hfin : HasSum
        (fun k : ℤ ↦ if k ∈ Finset.Icc (-(N : ℤ)) N then
          fourierCoeffOn hT (fun s ↦ (f s : ℂ)) k * fourier k (t : AddCircle T) else 0)
        (∑ k ∈ Finset.Icc (-(N : ℤ)) N, if k ∈ Finset.Icc (-(N : ℤ)) N then
          fourierCoeffOn hT (fun s ↦ (f s : ℂ)) k * fourier k (t : AddCircle T) else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk h).elim
    rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ (h hk).elim] at hfin
    exact (hpt.sub hfin).congr_fun fun k ↦ by split_ifs <;> simp
  have hnorm_summ : Summable (fun k : ℤ ↦
      ‖if k ∈ Finset.Icc (-(N : ℤ)) N then (0 : ℂ)
      else fourierCoeffOn hT (fun s ↦ (f s : ℂ)) k * fourier k (t : AddCircle T)‖) :=
    hsumm_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      split_ifs <;> [simp; rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, hF_coeff]]
  have hnat_sum : ∑' k : ℤ, ‖if k ∈ Finset.Icc (-(N : ℤ)) N then (0 : ℂ)
        else fourierCoeffOn hT (fun s ↦ (f s : ℂ)) k * fourier k (t : AddCircle T)‖ =
      ∑' n : ℕ, (if n ≤ N then (0 : ℝ) else
        ‖fourierCoeffOn hT (fun s ↦ (f s : ℂ)) (n : ℤ)‖ +
          ‖fourierCoeffOn hT (fun s ↦ (f s : ℂ)) (-(n : ℤ))‖) := by
    have hnat := hnorm_summ.hasSum.nat_add_neg
    rw [show ‖if (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N then (0 : ℂ)
        else fourierCoeffOn hT (fun s ↦ (f s : ℂ)) 0 * fourier 0 (t : AddCircle T)‖ = 0 by simp,
      add_zero] at hnat
    rw [← hnat.tsum_eq]; refine tsum_congr fun n ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hle : n ≤ N <;> simp [hle, fourier_apply, Circle.norm_coe]
  have htail_summ := summable_tail_mul_one_div_pow (c := 2 * C₀) (by positivity)
    (p := q + 1) (by omega) N
  have hterm_le (n : ℕ) : (if n ≤ N then (0 : ℝ) else
        ‖fourierCoeffOn hT (fun s ↦ (f s : ℂ)) (n : ℤ)‖ +
          ‖fourierCoeffOn hT (fun s ↦ (f s : ℂ)) (-(n : ℤ))‖) ≤
      if n ≤ N then (0 : ℝ) else 2 * C₀ * (1 / (n : ℝ) ^ (q + 1)) := by
    split_ifs with hle
    · exact le_rfl
    · obtain ⟨h1, h2⟩ := hcoeff_le n (by omega)
      linarith [show 2 * C₀ * (1 / (n : ℝ) ^ (q + 1)) =
        C₀ / (n : ℝ) ^ (q + 1) + C₀ / (n : ℝ) ^ (q + 1) by ring]
  calc |f t - realFourierPartialSum T f N t|
      ≤ ∑' k : ℤ, ‖if k ∈ Finset.Icc (-(N : ℤ)) N then (0 : ℂ)
          else fourierCoeffOn hT (fun s ↦ (f s : ℂ)) k * fourier k (t : AddCircle T)‖ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hdiff_sum.tsum_eq]
        exact norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' n : ℕ, (if n ≤ N then (0 : ℝ) else 2 * C₀ * (1 / (n : ℝ) ^ (q + 1))) := by
        rw [hnat_sum]
        exact (htail_summ.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          hterm_le).tsum_le_tsum hterm_le htail_summ
    _ = 2 * C₀ * ∑' n : ℕ, (if n ≤ N then (0 : ℝ) else 1 / (n : ℝ) ^ (q + 1)) := by
        rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by split_ifs <;> ring
    _ ≤ 2 * C₀ * (1 / ((q : ℝ) * (N : ℝ) ^ q)) := by gcongr; exact tsum_tail_one_div_pow_le hq hN
    _ = (2 * C₀ / (q : ℝ)) / (N : ℝ) ^ q := by ring

/-- Big-O `L^∞` error rate under endpoint compatibility (`1 ≤ q`). -/
theorem isBigO_sup_error_realFourierPartialSum_of_compatible {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    {q : ℕ} (hq : 1 ≤ q)
    (hderiv : ∀ k ≤ q, ∀ t ∈ Icc 0 T, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hcont : ContinuousOn (iteratedDeriv (q + 1) f) (Icc 0 T))
    (hcomp : ∀ j < q, iteratedDeriv j f 0 = iteratedDeriv j f T) :
    (fun N : ℕ ↦ sSup ((fun t ↦ |f t - realFourierPartialSum T f N t|) '' Icc 0 T))
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ q := by
  obtain ⟨C, hC0, hC⟩ := sup_error_realFourierPartialSum_le_of_compatible hT hq hderiv hcont hcomp
  refine isBigO_inv_pow_of_bound ⟨C, hC0, fun N hN ↦ ?_⟩
  have hbd : BddAbove ((fun t ↦ |f t - realFourierPartialSum T f N t|) '' Icc 0 T) :=
    ⟨C / (N : ℝ) ^ q, by rintro _ ⟨t, ht, rfl⟩; exact hC N hN t ht⟩
  rw [abs_of_nonneg (le_csSup_of_le hbd ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩ (abs_nonneg _))]
  exact csSup_le ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hC N hN t ht)

/-- `L^2` error rate specialization for `ContDiff ℝ (q + 1) f`. -/
theorem l2_error_realFourierPartialSum_le_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1) f) (hcomp : ∀ j < q, iteratedDeriv j f 0 = iteratedDeriv j f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.sqrt (∫ t in (0 : ℝ)..T, (f t - realFourierPartialSum T f N t) ^ 2) ≤
        C / (N : ℝ) ^ ((q : ℝ) + 1 / 2) := by
  obtain ⟨hd, hc⟩ := hasDerivAt_iteratedDeriv_of_contDiff hf
  exact l2_error_realFourierPartialSum_le_of_compatible hT (fun k hk t _ ↦ hd k hk t)
    hc.continuousOn hcomp

/-- `L^∞` error rate specialization for `ContDiff ℝ (q + 1) f` with `1 ≤ q`. -/
theorem sup_error_realFourierPartialSum_le_of_contDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hf : ContDiff ℝ (q + 1) f)
    (hcomp : ∀ j < q, iteratedDeriv j f 0 = iteratedDeriv j f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc 0 T,
      |f t - realFourierPartialSum T f N t| ≤ C / (N : ℝ) ^ q := by
  obtain ⟨hd, hc⟩ := hasDerivAt_iteratedDeriv_of_contDiff hf
  exact sup_error_realFourierPartialSum_le_of_compatible hT hq (fun k hk t _ ↦ hd k hk t)
    hc.continuousOn hcomp

end FourierSeries

end
end
