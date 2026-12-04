/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.BrownianMotion.HermiteMartingale
public import PaperLib.Probability.GaussianConvolution.Basic
public import PaperLib.Probability.GaussianConvolution.HeatPolynomial
public import PaperLib.Probability.ParabolicSPDE.DalangRegularity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# One-Dimensional Heat-Kernel Bridges and Scaled Hermite Derivatives

This module bridges `TauCeti.heatKernel (E := ℝ)` with `ProbabilityTheory.gaussianConv`,
`ProbabilityTheory.heatPoly`, Schwartz Fourier transforms, and
`ProbabilityTheory.scaledHermite`:

1. **One-dimensional heat-kernel bridges (`namespace ProbabilityTheory`)**:
   real closed form `heatKernel_real_apply`, Schwartz embedding `heatKernelSchwartz`,
   Gaussian convolution integral and finite Taylor–heat polynomial identities, Fourier
   transform and Schwartz convolution multiplier, and shifted semigroup convolution via
   `ProbabilityTheory.integral_heatKernel_mul_heatKernel`.
2. **Scaled Hermite polynomials and shifted-Gaussian derivatives (`namespace Polynomial`)**:
   polynomial derivatives `iteratedDeriv_poly_eval`, monic scaled Hermite polynomials
   `scaledHermitePoly`, exact evaluation bridge `eval_scaledHermitePoly_eq_scaledHermite` to
   `ProbabilityTheory.scaledHermite`, relation to `Polynomial.hermite`, and shifted-Gaussian
   iterated derivative formulas `iteratedDeriv_exp_neg_mul_sq_sub`.

## Main declarations

* `ProbabilityTheory.heatKernel_real_apply`, `ProbabilityTheory.heatKernelSchwartz`,
  `ProbabilityTheory.heatKernelSchwartz_apply`,
  `ProbabilityTheory.gaussianConv_eq_integral_heatKernel`,
  `ProbabilityTheory.integrable_heatKernel_mul`,
  `ProbabilityTheory.gaussianConv_poly_eq_sum_iteratedDeriv`,
  `ProbabilityTheory.integral_heatKernel_mul_poly_eval`,
  `ProbabilityTheory.integral_heatKernel_mul_poly_eval_complex`,
  `ProbabilityTheory.integrable_heatKernel_mul_schwartz`,
  `ProbabilityTheory.fourier_heatKernel_complex`,
  `ProbabilityTheory.fourier_integral_heatKernel_mul_schwartz`,
  `ProbabilityTheory.integral_heatKernel_sub_mul_heatKernel_sub`.
* `Polynomial.iteratedDeriv_poly_eval`, `Polynomial.scaledHermitePoly`,
  `Polynomial.scaledHermitePoly_zero`, `Polynomial.scaledHermitePoly_succ`,
  `Polynomial.scaledHermitePoly_one`, `Polynomial.scaledHermitePoly_two`,
  `Polynomial.scaledHermitePoly_monic`, `Polynomial.natDegree_scaledHermitePoly`,
  `Polynomial.derivative_scaledHermitePoly`,
  `Polynomial.eval_scaledHermitePoly_eq_scaledHermite`,
  `Polynomial.scaledHermitePoly_eq_hermite_comp`,
  `Polynomial.scaledHermitePoly_one_eq_hermite`,
  `Polynomial.iteratedDeriv_exp_neg_mul_sq_sub`,
  `Polynomial.iteratedDeriv_exp_neg_mul_sq_sub_eq_scaledHermite`,
  `Polynomial.iteratedDeriv_exp_neg_mul_sq_sub_zero`,
  `Polynomial.iteratedDeriv_zero_exp_neg_mul_sq_sub_zero`,
  `Polynomial.iteratedDeriv_one_exp_neg_mul_sq_sub_zero`,
  `Polynomial.iteratedDeriv_two_exp_neg_mul_sq_sub_zero`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators Convolution ENNReal FourierTransform Nat NNReal SchwartzMap

namespace ProbabilityTheory

/-! ### Section 1: One-Dimensional Heat-Kernel Bridges -/

section HeatKernelBridges

/-- Explicit square-root formula for `TauCeti.heatKernel (E := ℝ)` at `0 < t`. -/
theorem heatKernel_real_apply {t : ℝ} (ht : 0 < t) (z : ℝ) :
    TauCeti.heatKernel (E := ℝ) t z =
      (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(z ^ 2) / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

/-- Complexified 1D heat kernel as a Schwartz function `𝓢(ℝ, ℂ)` for `0 < t`. -/
noncomputable def heatKernelSchwartz {t : ℝ} (ht : 0 < t) : 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (4 * Real.pi * t))⁻¹ : ℂ) •
    SchwartzMap.gaussian (V := ℝ) (b := ((4 * t : ℝ)⁻¹ : ℂ))
      (by rw [← Complex.ofReal_inv, Complex.ofReal_re]; positivity)

/-- Pointwise evaluation of `heatKernelSchwartz`. -/
@[simp, grind =]
theorem heatKernelSchwartz_apply {t : ℝ} (ht : 0 < t) (z : ℝ) :
    heatKernelSchwartz ht z = (TauCeti.heatKernel (E := ℝ) t z : ℂ) := by
  rw [heatKernelSchwartz, smul_apply, SchwartzMap.gaussian_apply, Real.norm_eq_abs,
    ← Complex.ofReal_pow, sq_abs, heatKernel_real_apply ht, smul_eq_mul]
  push_cast; congr 2; ring

private lemma heatKernel_sub_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    TauCeti.heatKernel (E := ℝ) t (x - y) =
      gaussianPDFReal x (⟨2 * t, mul_nonneg zero_le_two ht.le⟩ : ℝ≥0) y := by
  let v : ℝ≥0 := ⟨2 * t, mul_nonneg zero_le_two ht.le⟩
  have hdef := congrFun (gaussianPDFReal_def x v) y
  have hv : (v : ℝ) = 2 * t := rfl
  rw [heatKernel_real_apply ht]
  change _ = gaussianPDFReal x v y
  rw [hdef, hv, show 2 * Real.pi * (2 * t) = 4 * Real.pi * t by ring,
    show 2 * (2 * t) = 4 * t by ring, show (y - x) ^ 2 = (x - y) ^ 2 by ring,
    div_eq_inv_mul]

/-- Bridge to `gaussianConv`: for `0 < t` and continuous `f : ℝ → ℝ`,
`gaussianConv f x (2 * t) = ∫ y : ℝ, TauCeti.heatKernel (E := ℝ) t (x - y) * f y`. -/
theorem gaussianConv_eq_integral_heatKernel {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Continuous f) (x : ℝ) :
    gaussianConv f x (2 * t) =
      ∫ y : ℝ, TauCeti.heatKernel (E := ℝ) t (x - y) * f y := by
  rw [gaussianConv_eq_integral_gaussianPDFReal (by linarith) f x hf]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change f y * gaussianPDFReal x (⟨2 * t, mul_nonneg zero_le_two ht.le⟩ : ℝ≥0) y =
    TauCeti.heatKernel (E := ℝ) t (x - y) * f y
  rw [← heatKernel_sub_eq_gaussianPDFReal ht x y, mul_comm]

/-- Integrability of `y ↦ TauCeti.heatKernel (E := ℝ) t (x - y) * f y` for continuous `f`
of polynomial growth. -/
theorem integrable_heatKernel_mul {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    (hg : HasPolyGrowth f) (x : ℝ) :
    Integrable (fun y : ℝ ↦ TauCeti.heatKernel (E := ℝ) t (x - y) * f y) volume := by
  obtain ⟨c, _, q, hq, hbd⟩ := hg
  let K : ℕ := ⌈q⌉₊
  let v : ℝ≥0 := ⟨2 * t, mul_nonneg zero_le_two ht.le⟩
  have hv_coe : (v : ℝ) = 2 * t := rfl
  let p : Polynomial ℝ :=
    Polynomial.C (c * (Real.sqrt (4 * Real.pi * t))⁻¹) * (2 + Polynomial.X ^ (2 * K))
  have hv : v ≠ 0 := by
    intro h; have h1 : (v : ℝ) = 0 := congrArg NNReal.toReal h; rw [hv_coe] at h1; linarith
  have hcont : Continuous (fun y : ℝ ↦ TauCeti.heatKernel (E := ℝ) t (x - y) * f y) :=
    ((TauCeti.contDiff_heatKernel (E := ℝ) t (k := ⊤)).continuous.comp
      (continuous_const.sub continuous_id)).mul hf
  refine (TauCeti.integrable_eval_mul_gaussianEnvelope x p (w := v) hv).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hy_q : |y| ^ q ≤ 1 + y ^ (2 * K) := by
    have hy2K : 0 ≤ y ^ (2 * K) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) K
    rcases le_or_gt |y| 1 with hy1 | hy1
    · linarith [Real.rpow_le_one (abs_nonneg y) hy1 hq]
    · calc |y| ^ q ≤ |y| ^ (K : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hy1.le (Nat.le_ceil q)
        _ = |y| ^ K := Real.rpow_natCast _ _
        _ ≤ |y| ^ (2 * K) := pow_le_pow_right₀ hy1.le (by omega)
        _ = y ^ (2 * K) := by rw [pow_mul, sq_abs, ← pow_mul]
        _ ≤ 1 + y ^ (2 * K) := by linarith
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (TauCeti.heatKernel_pos (E := ℝ) ht (x - y)).le,
    heatKernel_real_apply ht,
    show -(x - y) ^ 2 / (4 * t) = -(y - x) ^ 2 / (2 * (v : ℝ)) by rw [hv_coe]; ring,
    show p.eval y = c * (Real.sqrt (4 * Real.pi * t))⁻¹ * (2 + y ^ (2 * K)) by simp [p]]
  calc (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * (v : ℝ))) * |f y|
      ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * (v : ℝ))) *
          (c * (1 + (1 + y ^ (2 * K)))) :=
        mul_le_mul_of_nonneg_left ((hbd y).trans (by gcongr)) (by positivity)
    _ = _ := by ring

private lemma two_mul_factorial_eq_doubleFactorial (k : ℕ) :
    (2 * k)! = (2 * k - 1)‼ * 2 ^ k * k ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ (2 * k), ih, Nat.doubleFactorial_add_one, Nat.factorial_succ,
      pow_succ]
    ring

private lemma iteratedDeriv_poly_eval_aux {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (P : Polynomial 𝕜) (k : ℕ) (x : 𝕜) :
    iteratedDeriv k (fun z : 𝕜 ↦ P.eval z) x = (Polynomial.derivative^[k] P).eval x := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun z : 𝕜 ↦ P.eval z) =
      fun z : 𝕜 ↦ P.derivative.eval z from funext fun z ↦ (P.hasDerivAt z).deriv,
      ih P.derivative, Function.iterate_succ_apply]

private lemma iteratedDeriv_pow_eq_descFactorial {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n k : ℕ) (x : 𝕜) :
    iteratedDeriv k (fun z : 𝕜 ↦ z ^ n) x = (Nat.descFactorial n k : 𝕜) * x ^ (n - k) := by
  rw [show (fun z : 𝕜 ↦ z ^ n) = fun z : 𝕜 ↦ (Polynomial.X ^ n : Polynomial 𝕜).eval z from
    funext fun z ↦ by simp, iteratedDeriv_poly_eval_aux]
  have hd : ∀ m : ℕ, (Polynomial.derivative^[m] (Polynomial.X ^ n : Polynomial 𝕜)) =
      (Nat.descFactorial n m : 𝕜) • Polynomial.X ^ (n - m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm, Polynomial.derivative_smul,
        Polynomial.derivative_X_pow]
      rcases le_or_gt (n - m) 0 with hm | hm
      · have hm0 : n - m = 0 := Nat.le_zero.mp hm
        have hnm : n ≤ m := Nat.sub_eq_zero_iff_le.mp hm0
        rw [Nat.descFactorial_of_lt (Nat.lt_succ_of_le hnm), hm0]; simp
      · rw [show n - (m + 1) = n - m - 1 by omega, ← Polynomial.smul_eq_C_mul, smul_smul,
          ← Nat.cast_mul, mul_comm (n.descFactorial m), ← Nat.descFactorial_succ]
  rw [hd k]; simp

private lemma heatPoly_eq_sum_iteratedDeriv (n : ℕ) (x t : ℝ) :
    heatPoly n x (2 * t) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (t ^ k / (k ! : ℝ)) * iteratedDeriv (2 * k) (fun z : ℝ ↦ z ^ n) x := by
  rw [heatPoly_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [iteratedDeriv_pow_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    two_mul_factorial_eq_doubleFactorial]
  have hk0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast; field_simp; ring

/-- Polynomial bridge for `gaussianConv`: for `P : Polynomial ℝ` and `0 ≤ t`,
`gaussianConv P.eval x (2 * t)` equals the finite Taylor–heat series of `P`. -/
theorem gaussianConv_poly_eq_sum_iteratedDeriv (P : Polynomial ℝ) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    gaussianConv (fun y ↦ P.eval y) x (2 * t) =
      ∑ k ∈ Finset.range (P.natDegree / 2 + 1),
        (t ^ k / (k ! : ℝ)) * iteratedDeriv (2 * k) (fun z : ℝ ↦ P.eval z) x := by
  rw [gaussianConv_polynomial_eval P x (by linarith)]
  have hpoly (k : ℕ) : iteratedDeriv (2 * k) (fun z : ℝ ↦ P.eval z) x =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * iteratedDeriv (2 * k) (fun z : ℝ ↦ z ^ i) x := by
    rw [show (fun z : ℝ ↦ P.eval z) = fun z ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * z ^ i from funext fun z ↦ Polynomial.eval_eq_sum_range z,
      iteratedDeriv_fun_sum fun i _ ↦ by fun_prop]
    simp only [iteratedDeriv_const_mul_field]
  simp_rw [hpoly, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [heatPoly_eq_sum_iteratedDeriv]
  have hi_le : i / 2 + 1 ≤ P.natDegree / 2 + 1 :=
    Nat.add_le_add_right
      (Nat.div_le_div_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) 1
  rw [Finset.sum_subset (Finset.range_mono hi_le) (fun k _ hk ↦ by
    simp only [Finset.mem_range, not_lt] at hk
    rw [iteratedDeriv_pow_eq_descFactorial, Nat.descFactorial_of_lt (by omega)]; simp),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact heat-kernel integral representation for real polynomials (`0 < t`). -/
theorem integral_heatKernel_mul_poly_eval (P : Polynomial ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ y : ℝ, TauCeti.heatKernel (E := ℝ) t (x - y) * P.eval y =
      ∑ k ∈ Finset.range (P.natDegree / 2 + 1),
        (t ^ k / (k ! : ℝ)) * iteratedDeriv (2 * k) (fun z : ℝ ↦ P.eval z) x := by
  rw [← gaussianConv_eq_integral_heatKernel ht P.continuous x]
  exact gaussianConv_poly_eq_sum_iteratedDeriv P x ht.le

/-- Exact heat-kernel integral representation for complex polynomials (`0 < t`). -/
theorem integral_heatKernel_mul_poly_eval_complex (P : Polynomial ℂ) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    ∫ y : ℝ, (TauCeti.heatKernel (E := ℝ) t (x - y) : ℂ) * P.eval (y : ℂ) =
      ∑ k ∈ Finset.range (P.natDegree / 2 + 1),
        ((t : ℂ) ^ k / (k ! : ℂ)) *
          iteratedDeriv (2 * k) (fun z : ℂ ↦ P.eval z) (x : ℂ) := by
  have hint (i : ℕ) :
      Integrable (fun y : ℝ ↦ TauCeti.heatKernel (E := ℝ) t (x - y) * y ^ i) volume :=
    integrable_heatKernel_mul ht (continuous_pow i) (hasPolyGrowth_pow i) x
  have heq :
      (fun y : ℝ ↦ (TauCeti.heatKernel (E := ℝ) t (x - y) : ℂ) * P.eval (y : ℂ)) =
        fun y ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
          P.coeff i * ((TauCeti.heatKernel (E := ℝ) t (x - y) * y ^ i : ℝ) : ℂ) :=
    funext fun y ↦ by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hint_sum : ∫ y : ℝ, ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * ((TauCeti.heatKernel (E := ℝ) t (x - y) * y ^ i : ℝ) : ℂ) =
      ∑ i ∈ Finset.range (P.natDegree + 1), ∫ y : ℝ,
        P.coeff i * ((TauCeti.heatKernel (E := ℝ) t (x - y) * y ^ i : ℝ) : ℂ) :=
    integral_finsetSum (Finset.range (P.natDegree + 1)) fun i _ ↦
      (hint i).ofReal.const_mul (P.coeff i)
  rw [heq, hint_sum]
  have hmono (i : ℕ) (hi : i ∈ Finset.range (P.natDegree + 1)) :
      ∫ y : ℝ, P.coeff i * ((TauCeti.heatKernel (E := ℝ) t (x - y) * y ^ i : ℝ) : ℂ) =
        P.coeff i * ∑ k ∈ Finset.range (P.natDegree / 2 + 1),
          ((t : ℂ) ^ k / (k ! : ℂ)) *
            iteratedDeriv (2 * k) (fun z : ℂ ↦ z ^ i) (x : ℂ) := by
    rw [integral_const_mul,
      show ∫ y : ℝ, ((TauCeti.heatKernel (E := ℝ) t (x - y) * y ^ i : ℝ) : ℂ) =
        ((∫ y : ℝ, TauCeti.heatKernel (E := ℝ) t (x - y) * y ^ i : ℝ) : ℂ) from
        integral_ofReal]
    have hr := integral_heatKernel_mul_poly_eval (Polynomial.X ^ i) x ht
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.natDegree_X_pow] at hr
    have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hr, Finset.sum_subset (Finset.range_mono
      (Nat.add_le_add_right (Nat.div_le_div_right hi_le) 1))
      (fun k _ hk ↦ by
        simp only [Finset.mem_range, not_lt] at hk
        rw [iteratedDeriv_pow_eq_descFactorial, Nat.descFactorial_of_lt (by omega)]; simp)]
    push_cast; refine congrArg (P.coeff i * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [iteratedDeriv_pow_eq_descFactorial, iteratedDeriv_pow_eq_descFactorial]
    push_cast; rfl
  rw [Finset.sum_congr rfl hmono]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpolyC : iteratedDeriv (2 * k) (fun z : ℂ ↦ P.eval z) (x : ℂ) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * iteratedDeriv (2 * k) (fun z : ℂ ↦ z ^ i) (x : ℂ) := by
    rw [show (fun z : ℂ ↦ P.eval z) = fun z ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * z ^ i from funext fun z ↦ Polynomial.eval_eq_sum_range z,
      iteratedDeriv_fun_sum fun i _ ↦ by fun_prop]
    simp only [iteratedDeriv_const_mul_field]
  rw [hpolyC, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Integrability of `y ↦ (TauCeti.heatKernel (E := ℝ) t (x - y) : ℂ) * F y` for Schwartz
`F : 𝓢(ℝ, ℂ)`. -/
theorem integrable_heatKernel_mul_schwartz {t : ℝ} (ht : 0 < t) (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (TauCeti.heatKernel (E := ℝ) t (x - y) : ℂ) * F y) volume := by
  have hcont : Continuous (fun y : ℝ ↦ (TauCeti.heatKernel (E := ℝ) t (x - y) : ℂ) * F y) :=
    (Complex.continuous_ofReal.comp
      ((TauCeti.contDiff_heatKernel (E := ℝ) t (k := ⊤)).continuous.comp
        (continuous_const.sub continuous_id))).mul F.continuous
  refine (F.integrable.norm.const_mul (Real.sqrt (4 * Real.pi * t))⁻¹).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (TauCeti.heatKernel_pos (E := ℝ) ht (x - y)).le,
    heatKernel_real_apply ht]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))) (norm_nonneg _)

/-- Fourier transform of `TauCeti.heatKernel (E := ℝ) t`:
`𝓕 (fun z ↦ (TauCeti.heatKernel (E := ℝ) t z : ℂ)) ξ = exp (-t * (2πξ)²)`. -/
theorem fourier_heatKernel_complex {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    𝓕 (fun z : ℝ ↦ (TauCeti.heatKernel (E := ℝ) t z : ℂ)) ξ =
      Complex.exp (-((t : ℂ) * (2 * Real.pi * (ξ : ℂ)) ^ 2)) := by
  rw [TauCeti.fourier_heatKernel (E := ℝ) ht ξ, Complex.ofReal_exp, Real.norm_eq_abs,
    sq_abs]
  congr 1; push_cast; ring

/-- Fourier transform of convolution of `TauCeti.heatKernel (E := ℝ) t` with a Schwartz
function `F`:
`𝓕 (fun x ↦ ∫ y, (heatKernel t (x - y) : ℂ) * F y) ξ = exp (-t(2πξ)²) 𝓕 F ξ`. -/
theorem fourier_integral_heatKernel_mul_schwartz {t : ℝ} (ht : 0 < t) (F : 𝓢(ℝ, ℂ))
    (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ∫ y : ℝ, (TauCeti.heatKernel (E := ℝ) t (x - y) : ℂ) * F y) ξ =
      Complex.exp (-((t : ℂ) * (2 * Real.pi * (ξ : ℂ)) ^ 2)) * 𝓕 F ξ := by
  have hconv : (fun x : ℝ ↦ ∫ y : ℝ, (TauCeti.heatKernel (E := ℝ) t (x - y) : ℂ) * F y) =
      (fun z : ℝ ↦ (TauCeti.heatKernel (E := ℝ) t z : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (F : ℝ → ℂ) := by
    ext x; rw [MeasureTheory.convolution_def]; simp only [ContinuousLinearMap.mul_apply']
    simpa only [sub_sub_cancel] using (MeasureTheory.integral_sub_left_eq_self
      (fun y : ℝ ↦ (TauCeti.heatKernel (E := ℝ) t y : ℂ) * F (x - y)) volume x)
  rw [hconv]
  have hfour := Real.fourier_mul_convolution_eq
    (TauCeti.integrable_heatKernel (E := ℝ) ht).ofReal F.integrable ξ
  have hfour' : 𝓕 ((fun z : ℝ ↦ (TauCeti.heatKernel (E := ℝ) t z : ℂ))
      ⋆[ContinuousLinearMap.mul ℂ ℂ] (F : ℝ → ℂ)) ξ =
      𝓕 (fun z : ℝ ↦ (TauCeti.heatKernel (E := ℝ) t z : ℂ)) ξ * 𝓕 (F : ℝ → ℂ) ξ := by
    convert hfour
  rw [hfour', fourier_heatKernel_complex ht ξ, SchwartzMap.fourier_coe]

/-- Shifted semigroup convolution law for `TauCeti.heatKernel (E := ℝ)`, derived directly
from `ProbabilityTheory.integral_heatKernel_mul_heatKernel`. -/
theorem integral_heatKernel_sub_mul_heatKernel_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) :
    ∫ z : ℝ,
        TauCeti.heatKernel (E := ℝ) s (x - z) * TauCeti.heatKernel (E := ℝ) t (z - y) =
      TauCeti.heatKernel (E := ℝ) (s + t) (x - y) := by
  have heq : (fun z : ℝ ↦
      TauCeti.heatKernel (E := ℝ) s (x - z) * TauCeti.heatKernel (E := ℝ) t (z - y)) =
      fun z : ℝ ↦ TauCeti.heatKernel (E := ℝ) s (x - z) *
        TauCeti.heatKernel (E := ℝ) t (y - z) :=
    funext fun z ↦ by rw [← TauCeti.heatKernel_neg (E := ℝ) t (y - z), neg_sub]
  rw [heq]
  exact integral_heatKernel_mul_heatKernel hs ht x y

end HeatKernelBridges

end ProbabilityTheory

/-! ### Section 2: Scaled Hermite Polynomials and Shifted-Gaussian Derivatives -/

namespace Polynomial

/-- Iterated derivative of polynomial evaluation equals evaluation of the iterated algebraic
derivative. -/
theorem iteratedDeriv_poly_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (P : Polynomial 𝕜) (k : ℕ) (x : 𝕜) :
    iteratedDeriv k (fun z : 𝕜 ↦ P.eval z) x = (derivative^[k] P).eval x := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun z : 𝕜 ↦ P.eval z) =
      fun z : 𝕜 ↦ P.derivative.eval z from _root_.funext fun z ↦ (P.hasDerivAt z).deriv,
      ih P.derivative, Function.iterate_succ_apply]

/-- Monic scaled Hermite polynomials `P_{c, n}` satisfying `P_{c, 0} = 1` and
`P_{c, n+1} = X * P_{c, n} - C c⁻¹ * P_{c, n}'`. -/
noncomputable def scaledHermitePoly (c : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => X * scaledHermitePoly c n - C c⁻¹ * derivative (scaledHermitePoly c n)

/-- Base case `scaledHermitePoly c 0 = 1`. -/
@[simp] theorem scaledHermitePoly_zero (c : ℝ) : scaledHermitePoly c 0 = 1 := rfl

/-- Recurrence relation for `scaledHermitePoly`. -/
theorem scaledHermitePoly_succ (c : ℝ) (n : ℕ) :
    scaledHermitePoly c (n + 1) =
      X * scaledHermitePoly c n - C c⁻¹ * derivative (scaledHermitePoly c n) := rfl

/-- Degree-`1` scaled Hermite polynomial: `scaledHermitePoly c 1 = X`. -/
@[simp] theorem scaledHermitePoly_one (c : ℝ) : scaledHermitePoly c 1 = X := by
  simp [scaledHermitePoly_succ]

/-- Degree-`2` scaled Hermite polynomial: `scaledHermitePoly c 2 = X ^ 2 - C c⁻¹`. -/
@[simp] theorem scaledHermitePoly_two (c : ℝ) : scaledHermitePoly c 2 = X ^ 2 - C c⁻¹ := by
  simp [scaledHermitePoly_succ, sq]

private lemma degree_C_mul_derivative_lt {p : Polynomial ℝ} (hp : p ≠ 0) (a : ℝ) :
    (C a * derivative p).degree < (X * p).degree := by
  have h1 : (C a * derivative p).degree ≤ (derivative p).degree :=
    (degree_mul_le _ _).trans (by simpa using add_le_add (degree_C_le (a := a)) le_rfl)
  have h2 : (derivative p).degree < p.degree := degree_derivative_lt hp
  have h3 : p.degree < (X * p).degree := by
    rw [mul_comm, degree_mul_X, degree_eq_natDegree hp]; exact_mod_cast Nat.lt_succ_self _
  exact (h1.trans_lt h2).trans h3

/-- `scaledHermitePoly c n` is monic for every `c : ℝ` and `n : ℕ`. -/
theorem scaledHermitePoly_monic (c : ℝ) (n : ℕ) : (scaledHermitePoly c n).Monic := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scaledHermitePoly_succ]
    exact (monic_X.mul ih).sub_of_left (degree_C_mul_derivative_lt ih.ne_zero c⁻¹)

/-- `scaledHermitePoly c n` has `natDegree = n` for every `c : ℝ` and `n : ℕ`. -/
@[simp]
theorem natDegree_scaledHermitePoly (c : ℝ) (n : ℕ) :
    (scaledHermitePoly c n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmon := scaledHermitePoly_monic c n
    have hnat : (C c⁻¹ * derivative (scaledHermitePoly c n)).natDegree <
        (X * scaledHermitePoly c n).natDegree := by
      by_cases hz : C c⁻¹ * derivative (scaledHermitePoly c n) = 0
      · rw [hz, natDegree_zero, mul_comm, natDegree_mul_X hmon.ne_zero]; omega
      · exact natDegree_lt_natDegree hz (degree_C_mul_derivative_lt hmon.ne_zero c⁻¹)
    rw [scaledHermitePoly_succ, natDegree_sub_eq_left_of_natDegree_lt hnat, mul_comm,
      natDegree_mul_X hmon.ne_zero, ih]

/-- Appell derivative identity for `scaledHermitePoly`:
`(scaledHermitePoly c (n + 1))' = (n + 1) • scaledHermitePoly c n`. -/
theorem derivative_scaledHermitePoly (c : ℝ) (n : ℕ) :
    derivative (scaledHermitePoly c (n + 1)) =
      ((n + 1 : ℕ) : ℝ) • scaledHermitePoly c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scaledHermitePoly_succ c (n + 1), derivative_sub, derivative_mul, derivative_X,
      one_mul, derivative_C_mul, ih]
    simp only [smul_eq_C_mul, Nat.cast_add, Nat.cast_one, C_add, C_1, derivative_mul,
      derivative_add, derivative_C, derivative_one, zero_mul, zero_add, add_zero]
    have hs : scaledHermitePoly c (n + 1) =
        X * scaledHermitePoly c n - C c⁻¹ * derivative (scaledHermitePoly c n) := rfl
    rw [hs]; ring

/-- Bridge identifying `scaledHermitePoly c n` at `x` with `ProbabilityTheory.scaledHermite`
at variance `c⁻¹` for all `c : ℝ`, `n : ℕ`, and `x : ℝ`. -/
theorem eval_scaledHermitePoly_eq_scaledHermite (c : ℝ) (n : ℕ) (x : ℝ) :
    (scaledHermitePoly c n).eval x = ProbabilityTheory.scaledHermite n c⁻¹ x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [scaledHermitePoly_succ, eval_sub, eval_mul, eval_mul, eval_X, eval_C,
        derivative_scaledHermitePoly, eval_smul, smul_eq_mul,
        ProbabilityTheory.scaledHermite_add_two, ih (n + 1) (by omega), ih n (by omega)]
      ring

/-- Relation between `scaledHermitePoly c n` and Mathlib's `Polynomial.hermite n`
for `0 < c`. -/
theorem scaledHermitePoly_eq_hermite_comp {c : ℝ} (hc : 0 < c) (n : ℕ) :
    scaledHermitePoly c n =
      C ((Real.sqrt c)⁻¹ ^ n) *
        ((hermite n).map (Int.castRingHom ℝ)).comp (C (Real.sqrt c) * X) := by
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scaledHermitePoly_succ, ih, hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_X, sub_comp, mul_comp, X_comp, derivative_mul, derivative_C, zero_mul,
      zero_add, derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, show derivative ((hermite n).map (Int.castRingHom ℝ)) =
        (derivative (hermite n)).map (Int.castRingHom ℝ) from by simp [derivative_map],
      pow_succ', mul_sub]
    have h1 : C (Real.sqrt c)⁻¹ * C (Real.sqrt c) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hsc, map_one]
    have h2 : C c⁻¹ = C (Real.sqrt c)⁻¹ * C (Real.sqrt c)⁻¹ := by
      conv_lhs => rw [← hsq]
      rw [mul_inv, C_mul]
    rw [C_mul]
    congr 1
    · calc X * (C ((Real.sqrt c)⁻¹ ^ n) * _)
          = (C (Real.sqrt c)⁻¹ * C (Real.sqrt c)) * X * (C ((Real.sqrt c)⁻¹ ^ n) * _) := by
              rw [h1, one_mul]
        _ = _ := by ring
    · rw [h2]
      calc C (Real.sqrt c)⁻¹ * C (Real.sqrt c)⁻¹ * (C ((Real.sqrt c)⁻¹ ^ n) *
              (C (Real.sqrt c) *
                ((derivative (hermite n)).map (Int.castRingHom ℝ)).comp
                  (C (Real.sqrt c) * X)))
          = C (Real.sqrt c)⁻¹ * (C (Real.sqrt c)⁻¹ * C (Real.sqrt c)) *
              C ((Real.sqrt c)⁻¹ ^ n) *
              ((derivative (hermite n)).map (Int.castRingHom ℝ)).comp
                (C (Real.sqrt c) * X) := by
              ring
        _ = _ := by rw [h1]; ring

/-- At `c = 1`, `scaledHermitePoly 1 n` is the real cast of `Polynomial.hermite n`. -/
theorem scaledHermitePoly_one_eq_hermite (n : ℕ) :
    scaledHermitePoly 1 n = (hermite n).map (Int.castRingHom ℝ) := by
  simpa using scaledHermitePoly_eq_hermite_comp zero_lt_one n

/-- Exact shifted-Gaussian derivative formula at any `x : ℝ`:
`iteratedDeriv n (fun u ↦ exp (-c * (u - y) ^ 2 / 2)) x =
  c ^ n * (scaledHermitePoly c n).eval (y - x) * exp (-c * (x - y) ^ 2 / 2)`. -/
theorem iteratedDeriv_exp_neg_mul_sq_sub (c : ℝ) (n : ℕ) (x y : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ Real.exp (-c * (u - y) ^ 2 / 2)) x =
      c ^ n * (scaledHermitePoly c n).eval (y - x) * Real.exp (-c * (x - y) ^ 2 / 2) := by
  rcases eq_or_ne c 0 with rfl | hc
  · cases n with
    | zero => simp
    | succ n =>
      have h0fun : (fun u : ℝ ↦ Real.exp (-0 * (u - y) ^ 2 / 2)) = fun _ ↦ 1 :=
        _root_.funext fun u ↦ by norm_num
      rw [h0fun, iteratedDeriv_const]; simp
  · induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have hih : iteratedDeriv n (fun u : ℝ ↦ Real.exp (-c * (u - y) ^ 2 / 2)) =
          fun u ↦ c ^ n * (scaledHermitePoly c n).eval (y - u) *
            Real.exp (-c * (u - y) ^ 2 / 2) := _root_.funext fun u ↦ ih u
      rw [iteratedDeriv_succ, hih]
      have hd1 : HasDerivAt (fun u : ℝ ↦ (scaledHermitePoly c n).eval (y - u))
          ((derivative (scaledHermitePoly c n)).eval (y - x) * (-1)) x :=
        ((scaledHermitePoly c n).hasDerivAt (y - x)).comp x ((hasDerivAt_id x).const_sub y)
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * (u - y) ^ 2 / 2))
          ((-c * (x - y)) * Real.exp (-c * (x - y) ^ 2 / 2)) x := by
        have harg : HasDerivAt (fun u : ℝ ↦ -c * (u - y) ^ 2 / 2) (-c * (x - y)) x := by
          have h3 := ((((hasDerivAt_id x).sub_const y).pow 2).const_mul (-c)).div_const 2
          simpa using h3.congr_deriv (by simp; ring)
        simpa [mul_comm] using harg.exp
      have hprod : deriv (fun u : ℝ ↦ c ^ n * (scaledHermitePoly c n).eval (y - u) *
          Real.exp (-c * (u - y) ^ 2 / 2)) x =
          c ^ n * ((derivative (scaledHermitePoly c n)).eval (y - x) * (-1)) *
            Real.exp (-c * (x - y) ^ 2 / 2) +
          c ^ n * (scaledHermitePoly c n).eval (y - x) *
            ((-c * (x - y)) * Real.exp (-c * (x - y) ^ 2 / 2)) := by
        simpa [Pi.mul_def] using ((hd1.const_mul (c ^ n)).mul hd2).deriv
      rw [hprod]
      simp only [scaledHermitePoly_succ, eval_sub, eval_mul, eval_X, eval_C]
      rw [pow_succ']
      have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
      calc _ = c ^ n * (c * (y - x) * (scaledHermitePoly c n).eval (y - x) -
              1 * (derivative (scaledHermitePoly c n)).eval (y - x)) *
                Real.exp (-c * (x - y) ^ 2 / 2) := by ring_nf
        _ = c ^ n * (c * (y - x) * (scaledHermitePoly c n).eval (y - x) -
              (c * c⁻¹) * (derivative (scaledHermitePoly c n)).eval (y - x)) *
                Real.exp (-c * (x - y) ^ 2 / 2) := by rw [hcc]
        _ = _ := by ring_nf

/-- Shifted-Gaussian derivative formula expressed directly via
`ProbabilityTheory.scaledHermite`. -/
theorem iteratedDeriv_exp_neg_mul_sq_sub_eq_scaledHermite (c : ℝ) (n : ℕ) (x y : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ Real.exp (-c * (u - y) ^ 2 / 2)) x =
      c ^ n * ProbabilityTheory.scaledHermite n c⁻¹ (y - x) *
        Real.exp (-c * (x - y) ^ 2 / 2) := by
  rw [iteratedDeriv_exp_neg_mul_sq_sub, eval_scaledHermitePoly_eq_scaledHermite]

/-- Shifted-Gaussian Hermite derivative identity at `x = 0`. -/
theorem iteratedDeriv_exp_neg_mul_sq_sub_zero (c : ℝ) (n : ℕ) (y : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ Real.exp (-c * (x - y) ^ 2 / 2)) 0 =
      c ^ n * (scaledHermitePoly c n).eval y * Real.exp (-c * y ^ 2 / 2) := by
  simpa using iteratedDeriv_exp_neg_mul_sq_sub c n 0 y

/-- Explicit `n = 0` shifted-Gaussian derivative at `0`. -/
theorem iteratedDeriv_zero_exp_neg_mul_sq_sub_zero (c y : ℝ) :
    iteratedDeriv 0 (fun x : ℝ ↦ Real.exp (-c * (x - y) ^ 2 / 2)) 0 =
      Real.exp (-c * y ^ 2 / 2) := by
  rw [iteratedDeriv_exp_neg_mul_sq_sub_zero]; simp

/-- Explicit `n = 1` shifted-Gaussian derivative at `0`. -/
theorem iteratedDeriv_one_exp_neg_mul_sq_sub_zero (c y : ℝ) :
    iteratedDeriv 1 (fun x : ℝ ↦ Real.exp (-c * (x - y) ^ 2 / 2)) 0 =
      c * y * Real.exp (-c * y ^ 2 / 2) := by
  rw [iteratedDeriv_exp_neg_mul_sq_sub_zero]; simp

/-- Explicit `n = 2` shifted-Gaussian derivative at `0`. -/
theorem iteratedDeriv_two_exp_neg_mul_sq_sub_zero (c y : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ Real.exp (-c * (x - y) ^ 2 / 2)) 0 =
      (c ^ 2 * y ^ 2 - c) * Real.exp (-c * y ^ 2 / 2) := by
  rw [iteratedDeriv_exp_neg_mul_sq_sub_zero]
  simp only [scaledHermitePoly_two, eval_sub, eval_pow, eval_X, eval_C]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [show c ^ 2 * (y ^ 2 - c⁻¹) = c ^ 2 * y ^ 2 - c by field_simp]

end Polynomial
