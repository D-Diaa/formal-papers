module

import Mathlib.Tactic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic

/-!
# Wigner Semicircle Density, Stieltjes Transform Concentration, and Extreme Eigenvalues

This core module formalizes foundational structures and theorems in random matrix theory:

1. **Hermite polynomial orthogonality and the Wigner semicircle density**:
   Probabilists' Hermite polynomials `Polynomial.hermite`, their derivative identity,
   three-term recurrence, Gaussian integration by parts, and orthogonality in
   `L²(gaussianReal 0 1)`; the Wigner semicircle density, its continuity, integrability,
   normalization, low-order moments, and the semicircle Stieltjes transform quadratic equation.
2. **Stieltjes transform variance and concentration bounds**:
   The empirical Stieltjes transform of an `m`-point spectrum, its upper-half-plane bounds
   and spectral Lipschitz stability, variance-based Chebyshev concentration, sub-Gaussian
   exponential concentration, and local-law bias-plus-fluctuation transfer.
3. **Extreme eigenvalue functionals**:
   Definitions and basic order bounds for `maxEigenvalue`, `minEigenvalue`, and
   `spectralRadius` of nonempty finite real spectra.
-/

public section

namespace PaperLib.Probability.RandomMatrix.WignerSemicircleRigidity

open scoped BigOperators Matrix ComplexConjugate NNReal ENNReal
open MeasureTheory ProbabilityTheory Polynomial

/-! ## Section 1: Hermite Polynomial Orthogonality and the Wigner Semicircle Density -/

/-- Derivative identity for probabilists' Hermite polynomials:
`derivative (hermite (n + 1)) = (n + 1) * hermite n`. -/
lemma derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : ℤ[X]) * Polynomial.hermite n := by
  induction n with
  | zero =>
    simp [Polynomial.hermite_succ]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_mul,
          Polynomial.derivative_natCast,
      zero_mul, zero_add]
    rw [Polynomial.hermite_succ n]
    push_cast
    ring

/-- Three-term recurrence for probabilists' Hermite polynomials:
`hermite (n + 2) = X * hermite (n + 1) - (n + 1) * hermite n`. -/
lemma hermite_succ_succ (n : ℕ) :
    Polynomial.hermite (n + 2) =
      Polynomial.X * Polynomial.hermite (n + 1) -
        ((n + 1 : ℕ) : ℤ[X]) * Polynomial.hermite n := by
  rw [Polynomial.hermite_succ (n + 1), derivative_hermite_succ]

/-- Gaussian integration by parts for a polynomial times a Hermite polynomial against the
standard Gaussian measure `gaussianReal 0 1`. -/
lemma integral_eval_mul_hermite_succ_gaussianReal (p : ℝ[X]) (n : ℕ) :
    ∫ x : ℝ, p.eval x * Polynomial.aeval x (Polynomial.hermite (n + 1)) ∂gaussianReal 0 1 =
      ∫ x : ℝ, (Polynomial.derivative p).eval x *
        Polynomial.aeval x (Polynomial.hermite n) ∂gaussianReal 0 1 := by
  have h_atTop : ∀ (k : ℕ),
      Filter.Tendsto (fun x : ℝ => x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
        Filter.atTop (nhds 0) := by
    intro k
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ k * Real.exp (-x)) Filter.atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hx0 : 0 ≤ x := by linarith
      have hsq : x ≤ (1 / 2 : ℝ) * x ^ 2 := by nlinarith
      gcongr
      linarith
  have h_atBot : ∀ (k : ℕ),
      Filter.Tendsto (fun x : ℝ => x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
        Filter.atBot (nhds 0) := by
    intro k
    have hcomp := (h_atTop k).comp Filter.tendsto_neg_atBot_atTop
    have heq : (fun x : ℝ => x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
        fun x => (-1 : ℝ) ^ k * ((-x) ^ k * Real.exp (-(1 / 2 : ℝ) * (-x) ^ 2)) := by
      ext x
      rw [neg_pow, neg_sq]
      ring_nf
      rw [mul_comm k 2, pow_mul]
      norm_num
    rw [heq]
    simpa using hcomp.const_mul ((-1 : ℝ) ^ k)
  have h_eval_top : ∀ q : ℝ[X],
      Filter.Tendsto (fun x : ℝ => q.eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
        Filter.atTop (nhds 0) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simpa [add_mul] using hp₁.add hp₂
    | monomial k a =>
      simpa [Polynomial.eval_monomial, mul_assoc] using (h_atTop k).const_mul a
  have h_eval_bot : ∀ q : ℝ[X],
      Filter.Tendsto (fun x : ℝ => q.eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
        Filter.atBot (nhds 0) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simpa [add_mul] using hp₁.add hp₂
    | monomial k a =>
      simpa [Polynomial.eval_monomial, mul_assoc] using (h_atBot k).const_mul a
  have h_int_eval : ∀ q : ℝ[X],
      Integrable (fun x : ℝ => q.eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      convert hp₁.add hp₂ using 1
      ext x
      simp [Polynomial.eval_add, add_mul]
    | monomial k a =>
      have hk : Integrable (fun x : ℝ => x ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
          (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        simpa [Real.rpow_natCast] using h
      simpa [Polynomial.eval_monomial, mul_assoc] using hk.const_mul a
  let hR : ℕ → ℝ[X] := fun k => (Polynomial.hermite k).map (algebraMap ℤ ℝ)
  have hR_eval : ∀ (k : ℕ) (x : ℝ), Polynomial.aeval x (Polynomial.hermite k) = (hR k).eval x := by
    intro k x
    simp [hR, Polynomial.aeval_def, Polynomial.eval_map]
  have hR_succ : hR (n + 1) = Polynomial.X * hR n - Polynomial.derivative (hR n) := by
    simp [hR, Polynomial.hermite_succ, Polynomial.derivative_map]
  have h_deriv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => (p * hR n).eval t * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
        (((Polynomial.derivative p * hR n).eval x - (p * hR (n + 1)).eval x) *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := by
    intro x
    have hp : HasDerivAt (fun t : ℝ => (p * hR n).eval t)
        ((Polynomial.derivative (p * hR n)).eval x) x := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using
        Polynomial.hasDerivAt_aeval (p * hR n) x
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2))
        (Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (-x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) (-x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ)) using 1
        ring
      simpa using h1.exp
    convert hp.mul hexp using 1
    rw [hR_succ]
    simp [Polynomial.derivative_mul]
    ring
  have h_int_zero :
      ∫ x : ℝ, ((Polynomial.derivative p * hR n).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) -
        (p * hR (n + 1)).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = 0 := by
    have h_eq : (fun x : ℝ =>
        ((Polynomial.derivative p * hR n).eval x - (p * hR (n + 1)).eval x) *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
      (fun x : ℝ =>
        (Polynomial.derivative p * hR n).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) -
        (p * hR (n + 1)).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      ext x; ring
    rw [← h_eq]
    have h_int : Integrable (fun x : ℝ =>
        ((Polynomial.derivative p * hR n).eval x - (p * hR (n + 1)).eval x) *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      rw [h_eq]
      exact (h_int_eval _).sub (h_int_eval _)
    simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto h_deriv h_int
      (h_eval_bot (p * hR n)) (h_eval_top (p * hR n))
  have h_int_eq :
      ∫ x : ℝ, (p * hR (n + 1)).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
        ∫ x : ℝ, (Polynomial.derivative p * hR n).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [MeasureTheory.integral_sub (h_int_eval _) (h_int_eval _)] at h_int_zero
    linarith
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have h_pdf : ∀ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    intro x
    simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  simp_rw [smul_eq_mul, h_pdf, hR_eval]
  have h_lhs : (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
      (p.eval x * (hR (n + 1)).eval x)) =
      fun x => (√(2 * Real.pi))⁻¹ *
        ((p * hR (n + 1)).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x; simp [Polynomial.eval_mul]; ring
  have h_rhs : (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
      ((Polynomial.derivative p).eval x * (hR n).eval x)) =
      fun x => (√(2 * Real.pi))⁻¹ *
        ((Polynomial.derivative p * hR n).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x; simp [Polynomial.eval_mul]; ring
  rw [h_lhs, h_rhs, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h_int_eq]

/-- Orthogonality of probabilists' Hermite polynomials in `L²(gaussianReal 0 1)`:
`∫ H_n(x) H_k(x) dN(0,1)(x) = n! δ_{n,k}`. -/
theorem hermite_orthogonal_gaussianReal (n k : ℕ) :
    ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite n) *
        Polynomial.aeval x (Polynomial.hermite k) ∂gaussianReal 0 1 =
      if n = k then (n.factorial : ℝ) else 0 := by
  wlog hnk : n ≤ k generalizing n k
  · have h := this k n (by omega)
    simpa only [mul_comm, show n ≠ k by omega, show k ≠ n by omega, ↓reduceIte] using h
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp [Polynomial.hermite_zero]
    | succ k =>
      have h1 := integral_eval_mul_hermite_succ_gaussianReal (1 : ℝ[X]) k
      simp only [Polynomial.eval_one, Polynomial.derivative_one, Polynomial.eval_zero, zero_mul,
        integral_zero] at h1
      simpa [Polynomial.hermite_zero] using h1
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let p : ℝ[X] := (Polynomial.hermite (n + 1)).map (algebraMap ℤ ℝ)
      have hpeval : ∀ x : ℝ, p.eval x = Polynomial.aeval x (Polynomial.hermite (n + 1)) := by
        intro x
        simp [p, Polynomial.eval_map, Polynomial.aeval_def]
      have hdp : ∀ x : ℝ, (Polynomial.derivative p).eval x =
          ((n + 1 : ℕ) : ℝ) * Polynomial.aeval x (Polynomial.hermite n) := by
        intro x
        dsimp only [p]
        rw [Polynomial.derivative_map, derivative_hermite_succ]
        simp [Polynomial.eval_map, Polynomial.aeval_def]
      have hstep := integral_eval_mul_hermite_succ_gaussianReal p k
      simp only [hpeval, hdp, mul_assoc, integral_const_mul] at hstep
      rw [hstep, ih k (by omega)]
      by_cases h : n = k
      · subst h
        simp [Nat.factorial_succ]
      · simp [h]

/-- The standard Wigner semicircle density supported on `[-2, 2]`:
`ρ_sc(x) = √(4 - x²) / (2π)` for `|x| ≤ 2`, and `0` otherwise. -/
noncomputable def wignerSemicircleDensity (x : ℝ) : ℝ :=
  if |x| ≤ 2 then Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0

lemma wignerSemicircleDensity_nonneg (x : ℝ) : 0 ≤ wignerSemicircleDensity x := by
  unfold wignerSemicircleDensity
  split_ifs
  · positivity
  · rfl

@[simp]
lemma wignerSemicircleDensity_neg (x : ℝ) :
    wignerSemicircleDensity (-x) = wignerSemicircleDensity x := by
  simp only [wignerSemicircleDensity, abs_neg, neg_sq]

lemma wignerSemicircleDensity_eq_of_abs_le {x : ℝ} (hx : |x| ≤ 2) :
    wignerSemicircleDensity x = Real.sqrt (4 - x ^ 2) / (2 * Real.pi) := by
  simp [wignerSemicircleDensity, hx]

lemma wignerSemicircleDensity_eq_zero_of_gt {x : ℝ} (hx : 2 < |x|) :
    wignerSemicircleDensity x = 0 := by
  simp [wignerSemicircleDensity, not_le.mpr hx]

lemma wignerSemicircleDensity_eq_zero_of_abs_ge {x : ℝ} (hx : 2 ≤ |x|) :
    wignerSemicircleDensity x = 0 := by
  rcases hx.eq_or_lt with h | h
  · rw [wignerSemicircleDensity_eq_of_abs_le h.symm.le]
    have hx2 : x ^ 2 = 4 := by nlinarith [sq_abs x]
    rw [hx2, sub_self, Real.sqrt_zero, zero_div]
  · exact wignerSemicircleDensity_eq_zero_of_gt h

lemma wignerSemicircleDensity_eq_sqrt_div (x : ℝ) :
    wignerSemicircleDensity x = Real.sqrt (4 - x ^ 2) / (2 * Real.pi) := by
  by_cases hx : |x| ≤ 2
  · exact wignerSemicircleDensity_eq_of_abs_le hx
  · rw [wignerSemicircleDensity_eq_zero_of_gt (not_le.mp hx)]
    have hle : 4 - x ^ 2 ≤ 0 := by nlinarith [sq_abs x, not_le.mp hx]
    rw [Real.sqrt_eq_zero_of_nonpos hle, zero_div]

@[fun_prop, continuity]
lemma continuous_wignerSemicircleDensity : Continuous wignerSemicircleDensity := by
  have heq : wignerSemicircleDensity = fun x => Real.sqrt (4 - x ^ 2) / (2 * Real.pi) :=
    funext wignerSemicircleDensity_eq_sqrt_div
  rw [heq]
  fun_prop

lemma wignerSemicircleDensity_le_inv_pi (x : ℝ) :
    wignerSemicircleDensity x ≤ (Real.pi)⁻¹ := by
  unfold wignerSemicircleDensity
  split_ifs
  · have hsqrt : Real.sqrt (4 - x ^ 2) ≤ 2 := by
      have h4 : 4 - x ^ 2 ≤ 4 := by nlinarith [sq_nonneg x]
      calc Real.sqrt (4 - x ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
        _ = 2 := by norm_num
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    calc Real.sqrt (4 - x ^ 2) / (2 * Real.pi)
        ≤ 2 / (2 * Real.pi) := by gcongr
      _ = Real.pi⁻¹ := by field_simp
  · positivity

/-- Normalization of the Wigner semicircle density: `∫_{-∞}^∞ ρ_sc(x) dx = 1`. -/
theorem integral_wignerSemicircleDensity :
    ∫ x : ℝ, wignerSemicircleDensity x = 1 := by
  have h_eq :
      wignerSemicircleDensity =
        Set.indicator (Set.Icc (-2 : ℝ) 2) (fun x => Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) := by
    funext x
    simp [wignerSemicircleDensity, Set.indicator, Set.mem_Icc, abs_le]
  rw [h_eq, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    intervalIntegral.integral_div]
  have h_int : ∫ x in (-2 : ℝ)..2, Real.sqrt (4 - x ^ 2) = 2 * Real.pi := by
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (f := fun θ => 2 * Real.sin θ) (f' := fun θ => 2 * Real.cos θ)
      (g := fun x => Real.sqrt (4 - x ^ 2))
      (fun θ _ => (Real.hasDerivAt_sin θ).const_mul 2)
      (by fun_prop)
      (by fun_prop)
    simp only [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one, Function.comp_apply] at hsub
    rw [← hsub]
    have hcongr :
        ∫ θ in -(Real.pi / 2)..(Real.pi / 2),
          Real.sqrt (4 - (2 * Real.sin θ) ^ 2) * (2 * Real.cos θ) =
        ∫ θ in -(Real.pi / 2)..(Real.pi / 2), (2 + 2 * Real.cos (2 * θ)) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
      have hsq : 4 - (2 * Real.sin θ) ^ 2 = (2 * Real.cos θ) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hsq, Real.sqrt_sq (by linarith)]
      have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
      linarith
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => 2 * θ + Real.sin (2 * θ))
      (f' := fun θ => 2 + 2 * Real.cos (2 * θ))
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (fun θ _ => by
        have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
          simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
          (Real.hasDerivAt_sin (2 * θ)).comp θ h1
        convert h1.add h2 using 1
        ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hftc]
    have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
    have h2 : 2 * -(Real.pi / 2) = -Real.pi := by ring
    rw [h1, h2, Real.sin_neg, Real.sin_pi]
    ring
  rw [h_int, div_self (by positivity)]

/-- The Wigner semicircle density is Lebesgue integrable on `ℝ`. -/
lemma integrable_wignerSemicircleDensity : Integrable wignerSemicircleDensity := by
  by_contra h
  have h0 : ∫ x : ℝ, wignerSemicircleDensity x = 0 := integral_undef h
  rw [integral_wignerSemicircleDensity] at h0
  norm_num at h0

/-- The Wigner semicircle distribution has mean `0`. -/
lemma integral_mul_wignerSemicircleDensity :
    ∫ x : ℝ, x * wignerSemicircleDensity x = 0 := by
  have h : ∫ x : ℝ, (-x) * wignerSemicircleDensity (-x) =
      ∫ x : ℝ, x * wignerSemicircleDensity x :=
    MeasureTheory.integral_neg_eq_self (fun y : ℝ => y * wignerSemicircleDensity y) volume
  simp only [wignerSemicircleDensity_neg, neg_mul, integral_neg] at h
  linarith

/-- The Wigner semicircle distribution has variance `1`: `∫ x² ρ_sc(x) dx = 1`. -/
lemma integral_sq_mul_wignerSemicircleDensity :
    ∫ x : ℝ, x ^ 2 * wignerSemicircleDensity x = 1 := by
  have h_eq : ∫ x : ℝ, x ^ 2 * wignerSemicircleDensity x =
      ∫ x in Set.Icc (-2 : ℝ) 2, x ^ 2 * (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      intro x hx
      simp only [wignerSemicircleDensity, abs_le.mpr ⟨hx.1, hx.2⟩, ite_true]
    · intro x hx
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      have hgt : 2 < |x| := by
        rcases hx with h | h
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl h)
      rw [wignerSemicircleDensity_eq_zero_of_gt hgt, mul_zero]
  rw [h_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have h_mul : ∫ x in (-2 : ℝ)..2, x ^ 2 * (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) =
      (∫ x in (-2 : ℝ)..2, x ^ 2 * Real.sqrt (4 - x ^ 2)) / (2 * Real.pi) := by
    simp_rw [← mul_div_assoc, intervalIntegral.integral_div]
  have h_sub : ∫ θ in -(Real.pi / 2)..(Real.pi / 2),
      ((2 * Real.sin θ) ^ 2 * Real.sqrt (4 - (2 * Real.sin θ) ^ 2)) * (2 * Real.cos θ) =
      ∫ x in (-2 : ℝ)..2, x ^ 2 * Real.sqrt (4 - x ^ 2) := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (f := fun θ : ℝ => 2 * Real.sin θ)
      (f' := fun θ : ℝ => 2 * Real.cos θ)
      (g := fun x : ℝ => x ^ 2 * Real.sqrt (4 - x ^ 2))
      (fun θ _ => (Real.hasDerivAt_sin θ).const_mul 2)
      (by fun_prop : Continuous fun θ : ℝ => 2 * Real.cos θ).continuousOn
      (by fun_prop : Continuous fun x : ℝ => x ^ 2 * Real.sqrt (4 - x ^ 2))
    norm_num [Real.sin_neg, Real.sin_pi_div_two] at h
    exact h
  have h_trig : ∫ θ in -(Real.pi / 2)..(Real.pi / 2),
      ((2 * Real.sin θ) ^ 2 * Real.sqrt (4 - (2 * Real.sin θ) ^ 2)) * (2 * Real.cos θ) =
      ∫ θ in -(Real.pi / 2)..(Real.pi / 2), (2 - 2 * Real.cos (4 * θ)) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have h4 : 4 - (2 * Real.sin θ) ^ 2 = (2 * Real.cos θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h4, Real.sqrt_sq (by linarith)]
    have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [mul_pow, hs2, hc4, hc2]
    ring
  have h_eval : ∫ θ in -(Real.pi / 2)..(Real.pi / 2), (2 - 2 * Real.cos (4 * θ)) = 2 * Real.pi := by
    let G : ℝ → ℝ := fun θ => 2 * θ - Real.sin (4 * θ) / 2
    have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt G (2 - 2 * Real.cos (4 * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul 2
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (4 * x) / 2) (2 * Real.cos (4 * θ)) θ := by
        have hmul : HasDerivAt (fun x : ℝ => 4 * x) 4 θ := by
          simpa using (hasDerivAt_id θ).const_mul 4
        have hsin : HasDerivAt (fun x : ℝ => Real.sin (4 * x)) (Real.cos (4 * θ) * 4) θ :=
          (Real.hasDerivAt_sin (4 * θ)).comp θ hmul
        convert hsin.div_const 2 using 1
        ring
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ => 2 - 2 * Real.cos (4 * θ)).intervalIntegrable _ _)]
    dsimp only [G]
    have hsin1 : Real.sin (4 * (Real.pi / 2)) = 0 := by
      rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]
    have hsin2 : Real.sin (4 * -(Real.pi / 2)) = 0 := by
      rw [show 4 * -(Real.pi / 2) = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
    rw [hsin1, hsin2]
    ring
  rw [h_mul, ← h_sub, h_trig, h_eval, div_self (by positivity : (2 * Real.pi) ≠ 0)]

/-- The Stieltjes transform of the standard Wigner semicircle law on the upper half-plane:
`m_sc(z) = ∫ (x - z)⁻¹ ρ_sc(x) dx`. -/
noncomputable def semicircleStieltjes (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)

/-- Imaginary part of the semicircle Stieltjes transform is strictly positive on the upper
half-plane `Im z > 0`. -/
lemma semicircleStieltjes_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < (semicircleStieltjes z).im := by
  have hρ_int : Integrable wignerSemicircleDensity := by
    by_contra h
    have h0 : ∫ x : ℝ, wignerSemicircleDensity x = 0 := integral_undef h
    linarith [integral_wignerSemicircleDensity]
  have h_ne : ∀ x : ℝ, (x : ℂ) - z ≠ 0 := by
    intro x hx
    have him := congr_arg Complex.im hx
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
    linarith
  have hf_meas : AEStronglyMeasurable
      (fun x : ℝ => ((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)) volume := by
    have h1 : Continuous (fun x : ℝ => ((x : ℂ) - z)⁻¹) :=
      (Complex.continuous_ofReal.sub continuous_const).inv₀ h_ne
    exact h1.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hρ_int.aestronglyMeasurable)
  have hf_int : Integrable (fun x : ℝ => ((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)) := by
    refine (hρ_int.const_mul (z.im)⁻¹).mono' hf_meas (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (wignerSemicircleDensity_nonneg x)]
    refine mul_le_mul_of_nonneg_right ?_ (wignerSemicircleDensity_nonneg x)
    refine inv_anti₀ hz ?_
    have hle := Complex.abs_im_le_norm ((x : ℂ) - z)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at hle
    exact le_trans (le_abs_self z.im) hle
  have him_eq : (semicircleStieltjes z).im =
      ∫ x : ℝ, (((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)).im := by
    unfold semicircleStieltjes
    exact (Complex.imCLM.integral_comp_comm hf_int).symm
  set C : ℝ := (2 + |z.re|) ^ 2 + z.im ^ 2
  have hC_pos : 0 < C := by positivity
  have hle : ∫ x : ℝ, (z.im / C) * wignerSemicircleDensity x ≤
      ∫ x : ℝ, (((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)).im := by
    refine integral_mono (hρ_int.const_mul (z.im / C)) (Complex.imCLM.integrable_comp hf_int) ?_
    intro x
    dsimp only
    have him_x : (((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)).im =
        (z.im / Complex.normSq ((x : ℂ) - z)) * wignerSemicircleDensity x := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.inv_im, Complex.sub_im, zero_sub, neg_neg]
    rw [him_x]
    by_cases hx : |x| ≤ 2
    · refine mul_le_mul_of_nonneg_right ?_ (wignerSemicircleDensity_nonneg x)
      refine div_le_div_of_nonneg_left hz.le (Complex.normSq_pos.mpr (h_ne x)) ?_
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        zero_sub, mul_neg, neg_mul, neg_neg]
      have h1 : |x - z.re| ≤ 2 + |z.re| := by
        calc |x - z.re| ≤ |x| + |z.re| := abs_sub x z.re
          _ ≤ 2 + |z.re| := by linarith
      have h2 : (x - z.re) * (x - z.re) ≤ (2 + |z.re|) ^ 2 := by
        rw [← sq, ← sq_abs (x - z.re)]
        exact sq_le_sq' (by linarith [abs_nonneg (x - z.re), abs_nonneg z.re]) h1
      nlinarith
    · rw [wignerSemicircleDensity_eq_zero_of_gt (not_le.mp hx), mul_zero, mul_zero]
  rw [him_eq]
  have hpos : 0 < ∫ x : ℝ, (z.im / C) * wignerSemicircleDensity x := by
    rw [integral_const_mul, integral_wignerSemicircleDensity, mul_one]
    exact div_pos hz hC_pos
  exact lt_of_lt_of_le hpos hle

/-- Upper-half-plane modulus bound `‖m_sc(z)‖ ≤ (Im z)⁻¹` for `Im z > 0`. -/
lemma norm_semicircleStieltjes_le {z : ℂ} (hz : 0 < z.im) :
    ‖semicircleStieltjes z‖ ≤ (z.im)⁻¹ := by
  have hw : Integrable wignerSemicircleDensity := by
    by_contra h
    have h0 := integral_undef h
    rw [integral_wignerSemicircleDensity] at h0
    norm_num at h0
  have hne : ∀ x : ℝ, (x : ℂ) - z ≠ 0 := by
    intro x hx
    have := congrArg Complex.im hx
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    linarith
  have hnorm : ∀ x : ℝ, ‖((x : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := by
    intro x
    rw [norm_inv]
    apply inv_anti₀ hz
    have h1 := Complex.abs_im_le_norm ((x : ℂ) - z)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h1
    exact le_trans (le_abs_self z.im) h1
  have hpt : ∀ x : ℝ,
      ‖((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)‖ ≤
        z.im⁻¹ * wignerSemicircleDensity x := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wignerSemicircleDensity_nonneg x)]
    exact mul_le_mul_of_nonneg_right (hnorm x) (wignerSemicircleDensity_nonneg x)
  have hint : Integrable (fun x : ℝ => ‖((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)‖) := by
    refine (hw.const_mul z.im⁻¹).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (((Complex.continuous_ofReal.sub continuous_const).inv₀ hne).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable)).norm
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpt x
  calc ‖semicircleStieltjes z‖
      ≤ ∫ x : ℝ, ‖((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, z.im⁻¹ * wignerSemicircleDensity x :=
        integral_mono hint (hw.const_mul z.im⁻¹) hpt
    _ = z.im⁻¹ * ∫ x : ℝ, wignerSemicircleDensity x :=
        integral_const_mul _ _
    _ = z.im⁻¹ := by rw [integral_wignerSemicircleDensity, mul_one]


private lemma exists_sq_eq (c : ℂ) : ∃ d : ℂ, d ^ 2 = c := by
  set r := ‖c‖
  have hre : |c.re| ≤ r := Complex.abs_re_le_norm c
  have h1 : 0 ≤ (r + c.re) / 2 := by linarith [neg_abs_le c.re]
  have h2 : 0 ≤ (r - c.re) / 2 := by linarith [le_abs_self c.re]
  set a := Real.sqrt ((r + c.re) / 2)
  set b := Real.sqrt ((r - c.re) / 2)
  have ha2 : a ^ 2 = (r + c.re) / 2 := Real.sq_sqrt h1
  have hb2 : b ^ 2 = (r - c.re) / 2 := Real.sq_sqrt h2
  have hab : 2 * a * b = |c.im| := by
    have hmul : (a * b) ^ 2 = (c.im / 2) ^ 2 := by
      rw [mul_pow, ha2, hb2]
      have hr2 : r ^ 2 = c.re ^ 2 + c.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      nlinarith
    have hab_nn : 0 ≤ a * b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : a * b = |c.im| / 2 := by
      have : (a * b) ^ 2 = (|c.im| / 2) ^ 2 := by rw [hmul]; simp [div_pow, sq_abs]
      nlinarith [abs_nonneg c.im]
    linarith
  refine ⟨⟨a, if 0 ≤ c.im then b else -b⟩, ?_⟩
  apply Complex.ext
  · simp only [sq, Complex.mul_re]
    split_ifs <;> linarith
  · simp only [sq, Complex.mul_im]
    split_ifs with him
    · rw [abs_of_nonneg him] at hab; linarith
    · rw [abs_of_neg (not_le.mp him)] at hab; linarith

private lemma exists_quadratic_root_norm_lt_one {z : ℂ} (hz : 0 < z.im) :
    ∃ w : ℂ, w ^ 2 + z * w + 1 = 0 ∧ ‖w‖ < 1 := by
  obtain ⟨d, hd⟩ := exists_sq_eq (z ^ 2 - 4)
  set w₁ : ℂ := (-z + d) / 2
  set w₂ : ℂ := (-z - d) / 2
  have h1 : w₁ ^ 2 + z * w₁ + 1 = 0 := by
    have : (2 * w₁ + z) ^ 2 = z ^ 2 - 4 := by
      rw [← hd]; simp [w₁]; ring
    linear_combination this / 4
  have h2 : w₂ ^ 2 + z * w₂ + 1 = 0 := by
    have : (2 * w₂ + z) ^ 2 = z ^ 2 - 4 := by
      rw [← hd]; simp [w₂]; ring
    linear_combination this / 4
  have hmul : w₁ * w₂ = 1 := by
    have : 4 * (w₁ * w₂) = z ^ 2 - d ^ 2 := by simp [w₁, w₂]; ring
    rw [hd] at this
    linear_combination this / 4
  have hadd : w₁ + w₂ = -z := by simp [w₁, w₂]; ring
  have hnorm_mul : ‖w₁‖ * ‖w₂‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have hne : ‖w₁‖ ≠ 1 := by
    intro h1norm
    have hconj : w₂ = starRingEnd ℂ w₁ := by
      have hw1_ne : w₁ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1norm; norm_num at h1norm
      have hsq : w₁ * starRingEnd ℂ w₁ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1norm]; norm_num
      exact mul_left_cancel₀ hw1_ne (hmul.trans hsq.symm)
    have hzim : z.im = 0 := by
      have : z = -(w₁ + starRingEnd ℂ w₁) := by rw [← hconj, hadd, neg_neg]
      rw [this]
      simp
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨w₁, h1, hlt⟩
  · refine ⟨w₂, h2, ?_⟩
    nlinarith [norm_nonneg w₂]

private lemma one_add_mul_exp_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    1 + w * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h1 : w * Complex.exp ((θ : ℂ) * Complex.I) = -1 := eq_neg_of_add_eq_zero_right h
  have h2 : ‖w * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h2
  linarith

private lemma integral_inv_one_add_mul_exp {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ θ in (-Real.pi)..Real.pi, (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      2 * (Real.pi : ℂ) := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  set μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let F : ℕ → ℝ → ℂ := fun n θ => (-w * Complex.exp ((θ : ℂ) * Complex.I)) ^ n
  have hgeom : ∀ θ : ℝ,
      (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = ∑' n : ℕ, F n θ := by
    intro θ
    have hnorm : ‖-w * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hw
    have hs := (tsum_geometric_of_norm_lt_one hnorm).symm
    convert hs using 2
    ring
  simp_rw [hgeom]
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := by
    intro n
    have hcont : Continuous (F n) := by
      fun_prop
    exact hcont.integrableOn_Ioc
  have hF_norm : ∀ n : ℕ, ∫ θ, ‖F n θ‖ ∂μ = (2 * Real.pi) * ‖w‖ ^ n := by
    intro n
    have hpt : ∀ θ : ℝ, ‖F n θ‖ = ‖w‖ ^ n := by
      intro θ
      simp [F, norm_pow, Complex.norm_exp_ofReal_mul_I]
    simp_rw [hpt]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos])]
    ring
  have hF_sum : Summable (fun n : ℕ => ∫ θ, ‖F n θ‖ ∂μ) := by
    simp_rw [hF_norm]
    exact (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left (2 * Real.pi)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ n : ℕ, n ≠ 0 → ∫ θ, F n θ ∂μ = 0 := by
    intro n hn
    have hrew : ∀ θ : ℝ, F n θ = (-w) ^ n * Complex.exp (((n : ℂ) * Complex.I) * (θ : ℂ)) := by
      intro θ
      simp only [F, mul_pow, ← Complex.exp_nat_mul]
      ring_nf
    simp_rw [hrew]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hexp_eq :
        Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℂ)) =
          Complex.exp ((n : ℂ) * Complex.I * (-(Real.pi : ℂ))) := by
      have h1 : Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℂ)) = (-1 : ℂ) ^ n := by
        rw [show (n : ℂ) * Complex.I * (Real.pi : ℂ) = (n : ℂ) * (Real.pi * Complex.I) by ring,
          Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      have h2 : Complex.exp ((n : ℂ) * Complex.I * (-(Real.pi : ℂ))) = (-1 : ℂ) ^ n := by
        rw [show (n : ℂ) * Complex.I * (-(Real.pi : ℂ))
            = (n : ℂ) * (-(Real.pi * Complex.I)) by ring,
          Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        simp
      rw [h1, h2]
    rw [Complex.ofReal_neg, hexp_eq, sub_self, zero_div, mul_zero]
  rw [tsum_eq_single 0 hterm]
  simp only [F, pow_zero]
  rw [setIntegral_const, Complex.real_smul, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos])]
  push_cast
  ring

private lemma integral_poisson_half {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (1 - w ^ 2) / ((1 + w * Complex.exp ((θ : ℂ) * Complex.I)) *
        (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))) = (Real.pi : ℂ) := by
  have hpt : ∀ θ : ℝ,
      (1 - w ^ 2) / ((1 + w * Complex.exp ((θ : ℂ) * Complex.I)) *
        (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))) =
      (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ +
        (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹ - 1 := by
    intro θ
    have h1 : 1 + w * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := one_add_mul_exp_ne_zero hw θ
    have h2 : 1 + w * Complex.exp (-((θ : ℂ) * Complex.I)) ≠ 0 := by
      simpa [neg_mul] using one_add_mul_exp_ne_zero hw (-θ)
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    field_simp [h1, h2]
    linear_combination w ^ 2 * hexp
  simp_rw [hpt]
  have hint1 : IntervalIntegrable
      (fun θ : ℝ => (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact Continuous.inv₀ (by fun_prop) (one_add_mul_exp_ne_zero hw)
  have hint2 : IntervalIntegrable
      (fun θ : ℝ => (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact Continuous.inv₀ (by fun_prop) (fun θ => by
      simpa [neg_mul] using one_add_mul_exp_ne_zero hw (-θ))
  have hint3 : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume 0 Real.pi :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_sub (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2]
  have hcomp :
      ∫ θ in (0 : ℝ)..Real.pi, (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹ =
        ∫ θ in (-Real.pi)..(0 : ℝ), (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun θ : ℝ => (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) (a := 0) (b := Real.pi)
    simpa [neg_zero, neg_mul] using h
  rw [hcomp, add_comm]
  have hint_neg : IntervalIntegrable
      (fun θ : ℝ => (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) volume (-Real.pi) 0 := by
    apply Continuous.intervalIntegrable
    exact Continuous.inv₀ (by fun_prop) (one_add_mul_exp_ne_zero hw)
  rw [intervalIntegral.integral_add_adjacent_intervals hint_neg hint1,
    integral_inv_one_add_mul_exp hw, intervalIntegral.integral_const]
  simp only [sub_zero, Complex.real_smul, mul_one]
  ring

private lemma intervalIntegral_comp_mul_deriv_complex {a b : ℝ} {f f' : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Set.uIcc a b))
    (hg : Continuous g) :
    (∫ x in a..b, g (f x) * (f' x : ℂ)) = ∫ u in f a..f b, g u := by
  have hintL : IntervalIntegrable (fun x => g (f x) * (f' x : ℂ)) volume a b := by
    have hfc : ContinuousOn f (Set.uIcc a b)
        := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    exact ((hg.comp_continuousOn hfc).mul
      (Complex.continuous_ofReal.comp_continuousOn hf')).intervalIntegrable
  have hintR : IntervalIntegrable g volume (f a) (f b) := hg.intervalIntegrable _ _
  apply Complex.ext
  · have hL : (∫ x in a..b, g (f x) * (f' x : ℂ)).re =
        ∫ x in a..b, (g (f x)).re * f' x := by
      have := Complex.reCLM.intervalIntegral_comp_comm hintL
      simpa [Complex.reCLM_apply] using this.symm
    have hR : (∫ u in f a..f b, g u).re = ∫ u in f a..f b, (g u).re := by
      have := Complex.reCLM.intervalIntegral_comp_comm hintR
      simpa [Complex.reCLM_apply] using this.symm
    rw [hL, hR]
    exact intervalIntegral.integral_comp_mul_deriv hf hf' (Complex.continuous_re.comp hg)
  · have hL : (∫ x in a..b, g (f x) * (f' x : ℂ)).im =
        ∫ x in a..b, (g (f x)).im * f' x := by
      have := Complex.imCLM.intervalIntegral_comp_comm hintL
      simpa [Complex.imCLM_apply] using this.symm
    have hR : (∫ u in f a..f b, g u).im = ∫ u in f a..f b, (g u).im := by
      have := Complex.imCLM.intervalIntegral_comp_comm hintR
      simpa [Complex.imCLM_apply] using this.symm
    rw [hL, hR]
    exact intervalIntegral.integral_comp_mul_deriv hf hf' (Complex.continuous_im.comp hg)

private lemma semicircleStieltjes_eq_trig_integral {z : ℂ} (hz : 0 < z.im) :
    semicircleStieltjes z =
      ∫ θ in (0 : ℝ)..Real.pi,
        (2 / (Real.pi : ℂ)) * ((Real.sin θ : ℂ) ^ 2 / (2 * (Real.cos θ : ℂ) - z)) := by
  unfold semicircleStieltjes
  have hcompl : ∀ x ∉ Set.Icc (-2 : ℝ) 2,
      ((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ) = 0 := by
    intro x hx
    have hgt : 2 < |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [wignerSemicircleDensity_eq_zero_of_gt hgt, Complex.ofReal_zero, mul_zero]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  let g : ℝ → ℂ := fun x =>
    ((x : ℂ) - z)⁻¹ * ((Real.sqrt (4 - x ^ 2) / (2 * Real.pi) : ℝ) : ℂ)
  have heq_Ioc : Set.EqOn
      (fun x : ℝ => ((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)) g (Set.Ioc (-2 : ℝ) 2) := by
    intro x hx
    have habs : |x| ≤ 2 := abs_le.mpr ⟨le_of_lt hx.1, hx.2⟩
    simp only [g, wignerSemicircleDensity, ite_eq_left habs]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have hg_cont : Continuous g := by
    have hne : ∀ x : ℝ, (x : ℂ) - z ≠ 0 := by
      intro x h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    exact (Continuous.inv₀ (by fun_prop) hne).mul (by fun_prop)
  have hsub := intervalIntegral_comp_mul_deriv_complex
    (a := 0) (b := Real.pi)
    (f := fun θ => 2 * Real.cos θ)
    (f' := fun θ => -2 * Real.sin θ)
    (g := g)
    (fun θ _ => by
      have := (Real.hasDerivAt_cos θ).const_mul (2 : ℝ)
      convert this using 1; ring)
    (by fun_prop)
    hg_cont
  simp only [Real.cos_zero, mul_one, Real.cos_pi, mul_neg_one] at hsub
  rw [intervalIntegral.integral_symm (-2 : ℝ) 2] at hsub
  have hneg : ∫ u in (-2 : ℝ)..2, g u =
      ∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * ((2 * Real.sin θ : ℝ) : ℂ) := by
    have h1 : -(∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * ((-2 * Real.sin θ : ℝ) : ℂ)) =
        ∫ u in (-2 : ℝ)..2, g u := by
      rw [hsub, neg_neg]
    rw [← h1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    push_cast
    ring
  rw [hneg]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hsqrt : Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
    have h4 : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h4, Real.sqrt_sq (by linarith)]
  simp only [g, hsqrt]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Quadratic self-consistent equation for the Wigner semicircle Stieltjes transform:
`m_sc(z)² + z m_sc(z) + 1 = 0` for all `z ∈ ℂ` with `Im z > 0`. -/
theorem semicircleStieltjes_quadratic {z : ℂ} (hz : 0 < z.im) :
    semicircleStieltjes z ^ 2 + z * semicircleStieltjes z + 1 = 0 := by
  obtain ⟨w, hw_root, hw_norm⟩ := exists_quadratic_root_norm_lt_one hz
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0] at hw_root; norm_num at hw_root
  have hz_eq : z = -(w + w⁻¹) := by
    have hzw : z * w = -(w ^ 2 + 1) := by linear_combination hw_root
    calc z = (z * w) * w⁻¹ := by rw [mul_inv_cancel_right₀ hw_ne]
      _ = -(w ^ 2 + 1) * w⁻¹ := by rw [hzw]
      _ = -(w + w⁻¹) := by field_simp [hw_ne]
  have hms_eq : semicircleStieltjes z = w := by
    rw [semicircleStieltjes_eq_trig_integral hz]
    have hpt : ∀ θ : ℝ,
        (2 / (Real.pi : ℂ)) * ((Real.sin θ : ℂ) ^ 2 / (2 * (Real.cos θ : ℂ) - z)) =
        ((w - w⁻¹) / (2 * (Real.pi : ℂ))) *
          ((1 - w ^ 2) / ((1 + w * Complex.exp ((θ : ℂ) * Complex.I)) *
            (1 + w * Complex.exp (-((θ : ℂ) * Complex.I))))) -
        ((1 / (Real.pi : ℂ)) * (Real.cos θ : ℂ) - (w + w⁻¹) / (2 * (Real.pi : ℂ))) := by
      intro θ
      have hden : 2 * (Real.cos θ : ℂ) - z ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        simp at this
        linarith
      have h1 : 1 + w * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        one_add_mul_exp_ne_zero hw_norm θ
      have h2 : 1 + w * Complex.exp (-((θ : ℂ) * Complex.I)) ≠ 0 := by
        simpa [neg_mul] using one_add_mul_exp_ne_zero hw_norm (-θ)
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hcos : 2 * (Real.cos θ : ℂ) =
          Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [Complex.ofReal_cos, Complex.cos, neg_mul]
        ring
      have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq θ
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hfac : 2 * (Real.cos θ : ℂ) - z =
          w⁻¹ * ((1 + w * Complex.exp ((θ : ℂ) * Complex.I)) *
            (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))) := by
        rw [hz_eq, hcos]
        field_simp [hw_ne]
        linear_combination -w ^ 2 * hexp
      have hnum : 4 * (Real.sin θ : ℂ) ^ 2 =
          -(w - w⁻¹) ^ 2 - (2 * (Real.cos θ : ℂ) - z) * (2 * (Real.cos θ : ℂ) + z) := by
        have hsin2 : (Real.sin θ : ℂ) ^ 2 = 1 - (Real.cos θ : ℂ) ^ 2 := by
          linear_combination hsc
        rw [hsin2, hz_eq]
        field_simp [hw_ne]
        ring
      calc (2 / (Real.pi : ℂ)) * ((Real.sin θ : ℂ) ^ 2 / (2 * (Real.cos θ : ℂ) - z))
          = (4 * (Real.sin θ : ℂ) ^ 2) / (2 * (Real.pi : ℂ) * (2 * (Real.cos θ : ℂ) - z)) := by
            field_simp [hpi, hden]; ring
        _ = (-(w - w⁻¹) ^ 2 - (2 * (Real.cos θ : ℂ) - z) * (2 * (Real.cos θ : ℂ) + z)) /
              (2 * (Real.pi : ℂ) * (2 * (Real.cos θ : ℂ) - z)) := by rw [hnum]
        _ = -(w - w⁻¹) ^ 2 / (2 * (Real.pi : ℂ) * (2 * (Real.cos θ : ℂ) - z)) -
              (2 * (Real.cos θ : ℂ) + z) / (2 * (Real.pi : ℂ)) := by
            field_simp [hpi, hden]
        _ = ((w - w⁻¹) / (2 * (Real.pi : ℂ))) *
              ((1 - w ^ 2) / ((1 + w * Complex.exp ((θ : ℂ) * Complex.I)) *
                (1 + w * Complex.exp (-((θ : ℂ) * Complex.I))))) -
            ((1 / (Real.pi : ℂ)) * (Real.cos θ : ℂ) - (w + w⁻¹) / (2 * (Real.pi : ℂ))) := by
            rw [hfac, hz_eq]
            field_simp [hw_ne, h1, h2, hpi]
            ring
    simp_rw [hpt]
    have hint1 : IntervalIntegrable (fun θ : ℝ =>
        ((w - w⁻¹) / (2 * (Real.pi : ℂ))) *
          ((1 - w ^ 2) / ((1 + w * Complex.exp ((θ : ℂ) * Complex.I)) *
            (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))))) volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      refine continuous_const.mul (continuous_const.div ?_ (fun θ => mul_ne_zero
        (one_add_mul_exp_ne_zero hw_norm θ)
        (by simpa [neg_mul] using one_add_mul_exp_ne_zero hw_norm (-θ))))
      fun_prop
    have hint2 : IntervalIntegrable (fun θ : ℝ =>
        (1 / (Real.pi : ℂ)) * (Real.cos θ : ℂ) - (w + w⁻¹) / (2 * (Real.pi : ℂ)))
        volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul,
      integral_poisson_half hw_norm,
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul]
    have hcos_int : ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ : ℂ) = 0 := by
      have h := Complex.ofRealCLM.intervalIntegral_comp_comm
        (μ := volume) (f := Real.cos) (a := 0) (b := Real.pi)
        (Real.continuous_cos.intervalIntegrable _ _)
      rw [Complex.ofRealCLM_apply] at h
      have hreal : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ = 0 := by simp
      simpa [hreal] using h
    rw [hcos_int, mul_zero, zero_sub, intervalIntegral.integral_const, Complex.real_smul,
      sub_zero]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, hw_ne]
    ring
  rw [hms_eq]
  exact hw_root

/-! ## Section 2: Stieltjes Transform Variance and Concentration Bounds -/

/-- The empirical Stieltjes transform of an `m`-point real spectrum `lam : Fin m → ℝ`
at `z ∈ ℂ`: `s_m(z) = (1 / m) ∑_{i=1}^m (λ_i - z)⁻¹`. -/
noncomputable def empiricalStieltjes {m : ℕ} (lam : Fin m → ℝ) (z : ℂ) : ℂ :=
  ((m : ℂ)⁻¹) * ∑ i : Fin m, ((lam i : ℂ) - z)⁻¹

lemma norm_inv_real_sub_complex_le {x : ℝ} {z : ℂ} (hz : 0 < z.im) :
    ‖((x : ℂ) - z)⁻¹‖ ≤ (z.im)⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ hz
  have h := Complex.abs_im_le_norm ((x : ℂ) - z)
  simpa [abs_of_pos hz] using h

lemma im_inv_real_sub_complex_eq (x : ℝ) (z : ℂ) :
    (((x : ℂ) - z)⁻¹).im = z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Upper-half-plane modulus bound for the empirical Stieltjes transform:
`‖s_m(z)‖ ≤ (Im z)⁻¹` whenever `Im z > 0`. -/
lemma norm_empiricalStieltjes_le {m : ℕ} (lam : Fin m → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖empiricalStieltjes lam z‖ ≤ (z.im)⁻¹ := by
  by_cases hm : m = 0
  · subst hm
    simp only [empiricalStieltjes, Nat.cast_zero, inv_zero, zero_mul, norm_zero]
    positivity
  · unfold empiricalStieltjes
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      (m : ℝ)⁻¹ * ‖∑ i : Fin m, ((lam i : ℂ) - z)⁻¹‖
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖((lam i : ℂ) - z)⁻¹‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, z.im⁻¹ := by
          gcongr
          exact norm_inv_real_sub_complex_le hz
      _ = z.im⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
          field_simp

/-- Formula for the imaginary part of the empirical Stieltjes transform. -/
lemma im_empiricalStieltjes_eq {m : ℕ} (lam : Fin m → ℝ) (z : ℂ) :
    (empiricalStieltjes lam z).im =
      (m : ℝ)⁻¹ * ∑ j : Fin m, z.im / ((lam j - z.re) ^ 2 + z.im ^ 2) := by
  unfold empiricalStieltjes
  rw [show (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum,
    im_inv_real_sub_complex_eq]

/-- Strict positivity of the imaginary part of the empirical Stieltjes transform on the
upper half-plane for nonempty spectra (`0 < m`). -/
lemma im_empiricalStieltjes_pos {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    0 < (empiricalStieltjes lam z).im := by
  rw [im_empiricalStieltjes_eq]
  apply mul_pos
  · positivity
  · apply Finset.sum_pos
    · intro i _
      positivity
    · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- Spectral Lipschitz bound for the empirical Stieltjes transform:
`‖s_m(λ; z) - s_m(μ; z)‖ ≤ (Im z)⁻² * (1 / m) * ∑_i |λ_i - μ_i|`. -/
lemma norm_empiricalStieltjes_sub_le {m : ℕ} (lam mu : Fin m → ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    ‖empiricalStieltjes lam z - empiricalStieltjes mu z‖ ≤
      (z.im)⁻¹ ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, |lam i - mu i|) := by
  have hne : ∀ x : ℝ, (x : ℂ) - z ≠ 0 := fun x h => by
    have := congr_arg Complex.im h
    simp at this
    linarith
  have hterm : ∀ i : Fin m,
      ‖((lam i : ℂ) - z)⁻¹ - ((mu i : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ ^ 2 * |lam i - mu i| := by
    intro i
    have h1 := hne (lam i)
    have h2 := hne (mu i)
    have heq : ((lam i : ℂ) - z)⁻¹ - ((mu i : ℂ) - z)⁻¹ =
        (((mu i - lam i : ℝ) : ℂ)) * ((lam i : ℂ) - z)⁻¹ * ((mu i : ℂ) - z)⁻¹ := by
      push_cast
      field_simp [h1, h2]
      ring
    rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hb1 := norm_inv_real_sub_complex_le (x := lam i) hz
    have hb2 := norm_inv_real_sub_complex_le (x := mu i) hz
    calc |lam i - mu i| * ‖((lam i : ℂ) - z)⁻¹‖ * ‖((mu i : ℂ) - z)⁻¹‖
        ≤ |lam i - mu i| * z.im⁻¹ * z.im⁻¹ := by gcongr
      _ = z.im⁻¹ ^ 2 * |lam i - mu i| := by ring
  unfold empiricalStieltjes
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, (((lam i : ℂ) - z)⁻¹ - ((mu i : ℂ) - z)⁻¹)‖
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖((lam i : ℂ) - z)⁻¹ - ((mu i : ℂ) - z)⁻¹‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (z.im⁻¹ ^ 2 * |lam i - mu i|) := by
        gcongr
        exact hterm _
    _ = z.im⁻¹ ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, |lam i - mu i|) := by
        rw [← Finset.mul_sum]
        ring

/-- `L²` (Hoffman–Wielandt style) spectral Lipschitz bound for the empirical Stieltjes
transform: `‖s_m(λ; z) - s_m(μ; z)‖ ≤ (Im z)⁻² * m⁻¹/² * √(∑_i (λ_i - μ_i)²)`. -/
lemma norm_empiricalStieltjes_sub_le_l2 {m : ℕ} (lam mu : Fin m → ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    ‖empiricalStieltjes lam z - empiricalStieltjes mu z‖ ≤
      (z.im)⁻¹ ^ 2 * (Real.sqrt (m : ℝ))⁻¹ * Real.sqrt (∑ i : Fin m, (lam i - mu i) ^ 2) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [empiricalStieltjes]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1 : ℝ)) (fun i => |lam i - mu i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hsum_le : ∑ i : Fin m, |lam i - mu i| ≤
      Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, (lam i - mu i) ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
    exact Real.le_sqrt_of_sq_le hcs
  have hsqrt : (m : ℝ)⁻¹ * Real.sqrt (m : ℝ) = (Real.sqrt (m : ℝ))⁻¹ := by
    have hsq_pos : (0 : ℝ) < Real.sqrt (m : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
    conv_lhs => lhs; rw [← Real.mul_self_sqrt (Nat.cast_nonneg m)]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hsq_pos.ne', mul_one]
  calc ‖empiricalStieltjes lam z - empiricalStieltjes mu z‖
      ≤ (z.im)⁻¹ ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, |lam i - mu i|) :=
        norm_empiricalStieltjes_sub_le lam mu hz
    _ ≤ (z.im)⁻¹ ^ 2 * ((m : ℝ)⁻¹ *
          (Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, (lam i - mu i) ^ 2))) := by
        gcongr
    _ = (z.im)⁻¹ ^ 2 * (Real.sqrt (m : ℝ))⁻¹ * Real.sqrt (∑ i : Fin m, (lam i - mu i) ^ 2) := by
        rw [← mul_assoc ((m : ℝ)⁻¹), hsqrt, ← mul_assoc]

/-- Chebyshev-type concentration bound for a complex random Stieltjes transform on the
upper half-plane from variance bounds on its real and imaginary parts. -/
lemma empiricalStieltjes_chebyshev_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (lam : Ω → Fin m → ℝ) {z : ℂ} (hz : 0 < z.im) {v t : ℝ} (ht : 0 < t)
    (hmeas : AEStronglyMeasurable (fun ω => empiricalStieltjes (lam ω) z) P)
    (hvar : variance (fun ω => (empiricalStieltjes (lam ω) z).re) P +
        variance (fun ω => (empiricalStieltjes (lam ω) z).im) P ≤ v) :
    P.real {ω | t ≤ ‖empiricalStieltjes (lam ω) z -
        ∫ ω', empiricalStieltjes (lam ω') z ∂P‖} ≤ v / t ^ 2 := by
  set f : Ω → ℂ := fun ω => empiricalStieltjes (lam ω) z
  set μ : ℂ := ∫ ω', f ω' ∂P
  set f_re : Ω → ℝ := fun ω => (f ω).re
  set f_im : Ω → ℝ := fun ω => (f ω).im
  have hf_int : Integrable f P :=
    Integrable.of_bound hmeas (z.im)⁻¹
      (Filter.Eventually.of_forall fun ω => norm_empiricalStieltjes_le (lam ω) hz)
  have hf_re_meas : AEStronglyMeasurable f_re P :=
    Complex.continuous_re.comp_aestronglyMeasurable hmeas
  have hf_im_meas : AEStronglyMeasurable f_im P :=
    Complex.continuous_im.comp_aestronglyMeasurable hmeas
  have hf_re_lp : MemLp f_re 2 P :=
    MemLp.of_bound hf_re_meas (z.im)⁻¹ (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (f ω)).trans (norm_empiricalStieltjes_le (lam ω) hz))
  have hf_im_lp : MemLp f_im 2 P :=
    MemLp.of_bound hf_im_meas (z.im)⁻¹ (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm (f ω)).trans (norm_empiricalStieltjes_le (lam ω) hz))
  have hμ_re : ∫ ω', f_re ω' ∂P = μ.re := Complex.reCLM.integral_comp_comm hf_int
  have hμ_im : ∫ ω', f_im ω' ∂P = μ.im := Complex.imCLM.integral_comp_comm hf_int
  have hsq_eq : ∀ ω, ‖f ω - μ‖ ^ 2 =
      (f_re ω - ∫ ω', f_re ω' ∂P) ^ 2 + (f_im ω - ∫ ω', f_im ω' ∂P) ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hμ_re, hμ_im]
    ring
  have hre_sq_int : Integrable (fun ω => (f_re ω - ∫ ω', f_re ω' ∂P) ^ 2) P :=
    (hf_re_lp.sub (memLp_const _)).integrable_sq
  have him_sq_int : Integrable (fun ω => (f_im ω - ∫ ω', f_im ω' ∂P) ^ 2) P :=
    (hf_im_lp.sub (memLp_const _)).integrable_sq
  have hnorm_sq_int : Integrable (fun ω => ‖f ω - μ‖ ^ 2) P := by
    simp_rw [hsq_eq]
    exact hre_sq_int.add him_sq_int
  have hint_eq : ∫ ω, ‖f ω - μ‖ ^ 2 ∂P = variance f_re P + variance f_im P := by
    simp_rw [hsq_eq]
    rw [integral_add hre_sq_int him_sq_int,
      variance_eq_integral hf_re_meas.aemeasurable,
      variance_eq_integral hf_im_meas.aemeasurable]
  have hsub : {ω | t ≤ ‖f ω - μ‖} ⊆ {ω | t ^ 2 ≤ ‖f ω - μ‖ ^ 2} := fun ω hω => by
    exact pow_le_pow_left₀ ht.le hω 2
  have hmarkov : t ^ 2 * P.real {ω | t ^ 2 ≤ ‖f ω - μ‖ ^ 2} ≤ ∫ ω, ‖f ω - μ‖ ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω => sq_nonneg _) hnorm_sq_int (t ^ 2)
  have hmono : P.real {ω | t ≤ ‖f ω - μ‖} ≤ P.real {ω | t ^ 2 ≤ ‖f ω - μ‖ ^ 2} :=
    measureReal_mono hsub
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  calc
    P.real {ω | t ≤ ‖f ω - μ‖} * t ^ 2
        = t ^ 2 * P.real {ω | t ≤ ‖f ω - μ‖} := mul_comm _ _
    _ ≤ t ^ 2 * P.real {ω | t ^ 2 ≤ ‖f ω - μ‖ ^ 2} := by gcongr
    _ ≤ ∫ ω, ‖f ω - μ‖ ^ 2 ∂P := hmarkov
    _ = variance f_re P + variance f_im P := hint_eq
    _ ≤ v := hvar

/-- Exponential sub-Gaussian concentration for the empirical Stieltjes transform:
if the centered real and imaginary parts of `s_m(z)` have sub-Gaussian MGF with variance
proxy `c > 0`, then `P(‖s_m(z) - 𝔼[s_m(z)]‖ ≥ t) ≤ 4 exp(-t² / (4c))`. -/
theorem empiricalStieltjes_subgaussian_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (lam : Ω → Fin m → ℝ) (z : ℂ) {c : ℝ≥0} (_hc : 0 < c) {t : ℝ} (ht : 0 ≤ t)
    (hre : HasSubgaussianMGF
      (fun ω => (empiricalStieltjes (lam ω) z).re -
        ∫ ω', (empiricalStieltjes (lam ω') z).re ∂P) c P)
    (him : HasSubgaussianMGF
      (fun ω => (empiricalStieltjes (lam ω) z).im -
        ∫ ω', (empiricalStieltjes (lam ω') z).im ∂P) c P) :
    P.real {ω | t ≤ ‖empiricalStieltjes (lam ω) z -
        ∫ ω', empiricalStieltjes (lam ω') z ∂P‖} ≤
      4 * Real.exp (-t ^ 2 / (4 * (c : ℝ))) := by
  let f : Ω → ℂ := fun ω => empiricalStieltjes (lam ω) z
  let X : Ω → ℝ := fun ω => (f ω).re - ∫ ω', (f ω').re ∂P
  let Y : Ω → ℝ := fun ω => (f ω).im - ∫ ω', (f ω').im ∂P
  have hre_int : Integrable (fun ω => (f ω).re) P := by
    convert hre.integrable.add (integrable_const (∫ ω', (f ω').re ∂P)) using 1
    ext ω
    simp [f]
  have him_int : Integrable (fun ω => (f ω).im) P := by
    convert him.integrable.add (integrable_const (∫ ω', (f ω').im ∂P)) using 1
    ext ω
    simp [f]
  have hf : Integrable f P := by
    have h := (Complex.ofRealCLM.integrable_comp hre_int).add
      ((Complex.ofRealCLM.integrable_comp him_int).mul_const Complex.I)
    convert h using 1
    ext ω
    exact (Complex.re_add_im (f ω)).symm
  have hint_re : (∫ ω', f ω' ∂P).re = ∫ ω', (f ω').re ∂P :=
    (Complex.reCLM.integral_comp_comm hf).symm
  have hint_im : (∫ ω', f ω' ∂P).im = ∫ ω', (f ω').im ∂P :=
    (Complex.imCLM.integral_comp_comm hf).symm
  set s : ℝ := t / Real.sqrt 2
  have hs : 0 ≤ s := by positivity
  have hs_sq : s ^ 2 = t ^ 2 / 2 := by
    simp only [s, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsub : {ω | t ≤ ‖f ω - ∫ ω', f ω' ∂P‖} ⊆
      ({ω | s ≤ X ω} ∪ {ω | s ≤ -X ω}) ∪ ({ω | s ≤ Y ω} ∪ {ω | s ≤ -Y ω}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcontra
    push Not at hcontra
    rcases hcontra with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hnorm : t ^ 2 ≤ ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 := by nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at hnorm
    have hwre : (f ω - ∫ ω', f ω' ∂P).re = X ω := by
      simp only [Complex.sub_re, hint_re, X]
    have hwim : (f ω - ∫ ω', f ω' ∂P).im = Y ω := by
      simp only [Complex.sub_im, hint_im, Y]
    rw [hwre, hwim] at hnorm
    nlinarith [hs_sq]
  have h1 : P.real {ω | s ≤ X ω} ≤ Real.exp (-s ^ 2 / (2 * (c : ℝ))) :=
    hre.measure_ge_le hs
  have h2 : P.real {ω | s ≤ -X ω} ≤ Real.exp (-s ^ 2 / (2 * (c : ℝ))) :=
    hre.neg.measure_ge_le hs
  have h3 : P.real {ω | s ≤ Y ω} ≤ Real.exp (-s ^ 2 / (2 * (c : ℝ))) :=
    him.measure_ge_le hs
  have h4 : P.real {ω | s ≤ -Y ω} ≤ Real.exp (-s ^ 2 / (2 * (c : ℝ))) :=
    him.neg.measure_ge_le hs
  have hexp : -s ^ 2 / (2 * (c : ℝ)) = -t ^ 2 / (4 * (c : ℝ)) := by
    rw [hs_sq]
    ring
  calc P.real {ω | t ≤ ‖f ω - ∫ ω', f ω' ∂P‖}
      ≤ P.real (({ω | s ≤ X ω} ∪ {ω | s ≤ -X ω}) ∪ ({ω | s ≤ Y ω} ∪ {ω | s ≤ -Y ω})) :=
        measureReal_mono hsub
    _ ≤ P.real ({ω | s ≤ X ω} ∪ {ω | s ≤ -X ω}) + P.real ({ω | s ≤ Y ω} ∪ {ω | s ≤ -Y ω}) :=
        measureReal_union_le _ _
    _ ≤ (P.real {ω | s ≤ X ω} + P.real {ω | s ≤ -X ω}) +
          (P.real {ω | s ≤ Y ω} + P.real {ω | s ≤ -Y ω}) :=
        add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    _ ≤ 4 * Real.exp (-t ^ 2 / (4 * (c : ℝ))) := by
        rw [← hexp]
        linarith

/-- Local-law transfer combining a deterministic expectation bias bound
`‖𝔼[s_m(z)] - m_sc(z)‖ ≤ δ` with sub-Gaussian concentration of `s_m(z)`. -/
lemma empiricalStieltjes_local_law_transfer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (lam : Ω → Fin m → ℝ) (z : ℂ) {c : ℝ≥0} (_hc : 0 < c)
    {t δ : ℝ} (_ht : 0 ≤ t)
    (hbias : ‖(∫ ω', empiricalStieltjes (lam ω') z ∂P) - semicircleStieltjes z‖ ≤ δ)
    (hconc : P.real {ω | t ≤ ‖empiricalStieltjes (lam ω) z -
        ∫ ω', empiricalStieltjes (lam ω') z ∂P‖} ≤
      4 * Real.exp (-t ^ 2 / (4 * (c : ℝ)))) :
    P.real {ω | t + δ ≤ ‖empiricalStieltjes (lam ω) z - semicircleStieltjes z‖} ≤
      4 * Real.exp (-t ^ 2 / (4 * (c : ℝ))) := by
  refine le_trans (measureReal_mono ?_) hconc
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have htri :
      ‖empiricalStieltjes (lam ω) z - semicircleStieltjes z‖ ≤
        ‖empiricalStieltjes (lam ω) z - ∫ ω', empiricalStieltjes (lam ω') z ∂P‖ +
          ‖(∫ ω', empiricalStieltjes (lam ω') z ∂P) - semicircleStieltjes z‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-! ## Section 3: Exponential Exterior Tail Bounds for Extreme Eigenvalues -/

/-- The largest eigenvalue of a nonempty finite real spectrum `lam : Fin m → ℝ`. -/
noncomputable def maxEigenvalue {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) lam

/-- The smallest eigenvalue of a nonempty finite real spectrum `lam : Fin m → ℝ`. -/
noncomputable def minEigenvalue {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) lam

/-- The spectral radius `max_i |λ_i|` of a nonempty finite real spectrum `lam : Fin m → ℝ`. -/
noncomputable def spectralRadius {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
    (fun i => |lam i|)

lemma le_maxEigenvalue {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) (i : Fin m) :
    lam i ≤ maxEigenvalue hm lam :=
  Finset.le_sup' lam (Finset.mem_univ i)

lemma minEigenvalue_le {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) (i : Fin m) :
    minEigenvalue hm lam ≤ lam i :=
  Finset.inf'_le lam (Finset.mem_univ i)

lemma maxEigenvalue_le {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) {b : ℝ}
    (h : ∀ i : Fin m, lam i ≤ b) :
    maxEigenvalue hm lam ≤ b :=
  Finset.sup'_le _ _ fun i _ => h i

lemma le_minEigenvalue {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) {b : ℝ}
    (h : ∀ i : Fin m, b ≤ lam i) :
    b ≤ minEigenvalue hm lam :=
  Finset.le_inf' _ _ fun i _ => h i

lemma spectralRadius_eq_max {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) :
    spectralRadius hm lam = max (maxEigenvalue hm lam) (-minEigenvalue hm lam) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    rw [abs_le]
    constructor
    · have h := minEigenvalue_le hm lam i
      have h2 : -minEigenvalue hm lam ≤ max (maxEigenvalue hm lam) (-minEigenvalue hm lam) :=
        le_max_right _ _
      linarith
    · exact (le_maxEigenvalue hm lam i).trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ => ?_
      exact (le_abs_self (lam i)).trans (Finset.le_sup' (fun j => |lam j|) (Finset.mem_univ i))
    · rw [neg_le]
      refine Finset.le_inf' _ _ fun i _ => ?_
      have h1 : -lam i ≤ |lam i| := neg_le_abs (lam i)
      have h2 : |lam i| ≤ spectralRadius hm lam :=
        Finset.le_sup' (fun j => |lam j|) (Finset.mem_univ i)
      linarith

end PaperLib.Probability.RandomMatrix.WignerSemicircleRigidity
