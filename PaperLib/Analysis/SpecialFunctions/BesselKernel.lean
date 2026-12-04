/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselZero

import PaperLib.Analysis.SpecialFunctions.Airy
import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Bessel Subflow and Positive Kernel Family

This module develops the real and complex Bessel subflow `X(y) = √y J_1(2 √y)` and its derivative
`a(y) = X'(y) = J_0(2 √y)`, the critical thresholds `y₀ = j_{0, 1}^2 / 4` and `x_c = X(y₀)`,
strict monotonicity, concavity, and convexity properties on `[0, π² / 4]`, and the entire kernel
family `(K_Y, H_Y)` with Beta-integral power-series expansions, the differential identity
`K_Y = H_Y + (2 / 3) z H_Y'`, closed form `K_0(z) = sin(√(2 z)) / √(2 z)`, positivity for `z ≤ 0`,
and the partial derivative relation `∂_Y K_Y = 2 ∂_z K_Y + (K_Y - a) / z`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Real Topology ContDiff Interval

/-! ### Bessel subflow `X` and derivative `a` -/

namespace Complex

/-- Complex Bessel subflow `X(z) = z * ₀F̃₁(; 2; -z)`. -/
@[expose] def besselSubflowX (z : ℂ) : ℂ := z * regularizedHGFun 0 {2} (-z)

/-- Unfolding formula for `Complex.besselSubflowX`. -/
lemma besselSubflowX_def (z : ℂ) : besselSubflowX z = z * regularizedHGFun 0 {2} (-z) := rfl

/-- Value of `Complex.besselSubflowX` at the origin: `X(0) = 0`. -/
@[simp, grind =] theorem besselSubflowX_zero : besselSubflowX 0 = 0 := by simp [besselSubflowX]

/-- Complex Bessel subflow derivative `a(z) = ₀F̃₁(; 1; -z)`. -/
@[expose] def besselSubflowDeriv (z : ℂ) : ℂ := regularizedHGFun 0 {1} (-z)

/-- Unfolding formula for `Complex.besselSubflowDeriv`. -/
lemma besselSubflowDeriv_def (z : ℂ) : besselSubflowDeriv z = regularizedHGFun 0 {1} (-z) := rfl

/-- Value of `Complex.besselSubflowDeriv` at the origin: `a(0) = 1`. -/
@[simp, grind =] theorem besselSubflowDeriv_zero : besselSubflowDeriv 0 = 1 := by
  simp [besselSubflowDeriv]

/-- Power-series expansion of `Complex.besselSubflowX` everywhere on `ℂ`. -/
theorem hasSum_besselSubflowX (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * z ^ (n + 1) / ((n ! : ℂ) * ((n + 1)! : ℂ)))
      (besselSubflowX z) := by
  rw [besselSubflowX]
  refine ((hasSum_regularizedHGFun (a := 0) (b := {2}) (by simp) (-z)).mul_left z).congr_fun
    fun n ↦ ?_
  rw [regularizedHGFunCoeff_zero_singleton,
    show Gamma ((2 : ℂ) + n) = ((n + 1)! : ℂ) by
      rw [show (2 : ℂ) + n = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial],
    show (-z) ^ n = (-1 : ℂ) ^ n * z ^ n by rw [← mul_pow]; congr 1; ring, pow_succ]
  ring

/-- Power-series expansion of `Complex.besselSubflowDeriv` everywhere on `ℂ`. -/
theorem hasSum_besselSubflowDeriv (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * z ^ n / ((n ! : ℂ) ^ 2)) (besselSubflowDeriv z) := by
  rw [besselSubflowDeriv]
  refine (hasSum_regularizedHGFun (a := 0) (b := {1}) (by simp) (-z)).congr_fun fun n ↦ ?_
  rw [regularizedHGFunCoeff_zero_singleton,
    show Gamma ((1 : ℂ) + n) = (n ! : ℂ) by
      rw [show (1 : ℂ) + n = (n : ℂ) + 1 by ring, Gamma_nat_eq_factorial],
    show (-z) ^ n = (-1 : ℂ) ^ n * z ^ n by rw [← mul_pow]; congr 1; ring]
  ring

/-- Complex analyticity of `Complex.besselSubflowX` everywhere on `ℂ`. -/
theorem analyticAt_besselSubflowX (z : ℂ) : AnalyticAt ℂ besselSubflowX z :=
  analyticAt_id.mul ((analyticAt_regularizedHGFun_zero (-z)).comp analyticAt_id.neg)

/-- Complex analyticity of `Complex.besselSubflowDeriv` everywhere on `ℂ`. -/
theorem analyticAt_besselSubflowDeriv (z : ℂ) : AnalyticAt ℂ besselSubflowDeriv z :=
  (analyticAt_regularizedHGFun_zero (-z)).comp analyticAt_id.neg

/-- Smoothness (`C^∞`) of `Complex.besselSubflowX` on `ℂ`. -/
@[fun_prop] theorem contDiff_besselSubflowX : ContDiff ℂ ∞ besselSubflowX :=
  AnalyticOnNhd.contDiff fun z _ ↦ analyticAt_besselSubflowX z

/-- Smoothness (`C^∞`) of `Complex.besselSubflowDeriv` on `ℂ`. -/
@[fun_prop] theorem contDiff_besselSubflowDeriv : ContDiff ℂ ∞ besselSubflowDeriv :=
  AnalyticOnNhd.contDiff fun z _ ↦ analyticAt_besselSubflowDeriv z

private lemma hasDerivAt_regZeroNeg (b z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ regularizedHGFun 0 {b} (-w)) (-regularizedHGFun 0 {b + 1} (-z)) z :=
  ((hasDerivAt_regularizedHGFun_zero_singleton b (-z)).comp z (hasDerivAt_id' z).neg).congr_deriv
    (by ring)

/-- Complex derivative `X'(z) = a(z)` everywhere on `ℂ`. -/
theorem hasDerivAt_besselSubflowX (z : ℂ) :
    HasDerivAt besselSubflowX (besselSubflowDeriv z) z := by
  refine ((hasDerivAt_id' z).mul (hasDerivAt_regZeroNeg 2 z)).congr_deriv ?_
  have hc := regularizedHGFun_zero_singleton_eq_mul_add_mul (1 : ℂ) (-z)
  rw [show (1 : ℂ) + 1 = 2 by ring, show (1 : ℂ) + 2 = 3 by ring] at hc
  rw [show (2 : ℂ) + 1 = 3 by ring, besselSubflowDeriv_def, hc]; ring

/-- Complex derivative `deriv Complex.besselSubflowX = Complex.besselSubflowDeriv`. -/
@[simp] theorem deriv_besselSubflowX : deriv besselSubflowX = besselSubflowDeriv :=
  funext fun z ↦ (hasDerivAt_besselSubflowX z).deriv

/-- Complex derivative `a'(z) = -₀F̃₁(; 2; -z)` everywhere on `ℂ`. -/
theorem hasDerivAt_besselSubflowDeriv (z : ℂ) :
    HasDerivAt besselSubflowDeriv (-regularizedHGFun 0 {2} (-z)) z := by
  have h := (hasDerivAt_regZeroNeg 1 z).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (besselSubflowDeriv_def w).symm)
  rwa [show (1 : ℂ) + 1 = 2 by ring] at h

/-- Complex derivative `deriv Complex.besselSubflowDeriv z = -₀F̃₁(; 2; -z)`. -/
theorem deriv_besselSubflowDeriv (z : ℂ) :
    deriv besselSubflowDeriv z = -regularizedHGFun 0 {2} (-z) :=
  (hasDerivAt_besselSubflowDeriv z).deriv

/-- Complex second-order ODE `z * X''(z) = -X(z)` everywhere on `ℂ`. -/
theorem mul_deriv_deriv_besselSubflowX (z : ℂ) :
    z * deriv (deriv besselSubflowX) z = -besselSubflowX z := by
  rw [deriv_besselSubflowX, deriv_besselSubflowDeriv, besselSubflowX]; ring

/-- Exact `(n + 1)`-st complex derivative of `Complex.besselSubflowX`:
`iteratedDeriv (n + 1) besselSubflowX z = (-1)^n ₀F̃₁(; n + 1; -z)`. -/
theorem iteratedDeriv_succ_besselSubflowX (n : ℕ) (z : ℂ) :
    iteratedDeriv (n + 1) besselSubflowX z =
      (-1 : ℂ) ^ n * regularizedHGFun 0 {(n : ℂ) + 1} (-z) := by
  have hi : ∀ m : ℕ, ∀ w : ℂ, iteratedDeriv m besselSubflowDeriv w =
      (-1 : ℂ) ^ m * regularizedHGFun 0 {(m : ℂ) + 1} (-w) := by
    intro m; induction m with
    | zero => intro w; simp [besselSubflowDeriv]
    | succ m ih =>
      intro w; rw [iteratedDeriv_succ, funext ih,
        ((hasDerivAt_regZeroNeg ((m : ℂ) + 1) w).const_mul ((-1 : ℂ) ^ m)).deriv, pow_succ]
      push_cast; ring_nf
  rw [iteratedDeriv_succ', deriv_besselSubflowX]; exact hi n z

/-- Origin value of `(n + 1)`-st complex derivative:
`iteratedDeriv (n + 1) Complex.besselSubflowX 0 = (-1)^n / n!`. -/
@[simp] theorem iteratedDeriv_succ_besselSubflowX_zero (n : ℕ) :
    iteratedDeriv (n + 1) besselSubflowX 0 = (-1 : ℂ) ^ n / (n ! : ℂ) := by
  rw [iteratedDeriv_succ_besselSubflowX, neg_zero]
  have hz : regularizedHGFun 0 {(n : ℂ) + 1} 0 = (n ! : ℂ)⁻¹ := by
    have hs := (hasSum_regularizedHGFun (a := 0) (b := {(n : ℂ) + 1}) (by simp) 0).tsum_eq
    rw [← hs, tsum_eq_single 0]
    · simp [Gamma_nat_eq_factorial]
    · intro k hk; simp [hk]
  rw [hz, div_eq_mul_inv]

end Complex

namespace Real

private lemma neg_four_mul_div_four (z : ℂ) : -(4 * z) / 4 = -z := by
  rw [neg_div, mul_div_cancel_left₀ _ (by norm_num)]

private lemma regularizedHGFun_ofReal (n : ℕ) (y : ℝ) :
    Complex.regularizedHGFun 0 {(n : ℂ) + 1} (-(y : ℂ)) = (besselJReduced n (4 * y) : ℂ) := by
  have him : (Complex.regularizedHGFun 0 {(((n : ℝ) + 1 : ℝ) : ℂ)} ((-y : ℝ) : ℂ)).im = 0 :=
    Complex.regularizedHGFun_zero_singleton_ofReal_im ((n : ℝ) + 1) (-y)
  have heq : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [besselJReduced_def, show -((4 * y : ℝ) : ℂ) / 4 = -(y : ℂ) by
    push_cast; exact neg_four_mul_div_four _]
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im, heq]; simpa using him

/-- Real Bessel subflow `X(y) = y * Real.besselJReduced 1 (4 * y)`. -/
@[expose] def besselSubflowX (y : ℝ) : ℝ := y * besselJReduced 1 (4 * y)

/-- Unfolding formula for `Real.besselSubflowX`. -/
lemma besselSubflowX_def (y : ℝ) : besselSubflowX y = y * besselJReduced 1 (4 * y) := rfl

/-- Real Bessel subflow derivative `a(y) = Real.besselJReduced 0 (4 * y)`. -/
@[expose] def besselSubflowDeriv (y : ℝ) : ℝ := besselJReduced 0 (4 * y)

/-- Unfolding formula for `Real.besselSubflowDeriv`. -/
lemma besselSubflowDeriv_def (y : ℝ) : besselSubflowDeriv y = besselJReduced 0 (4 * y) := rfl

/-- Compatibility between `Real.besselSubflowX` and `Complex.besselSubflowX` on `ℝ`. -/
theorem ofReal_besselSubflowX (y : ℝ) : (besselSubflowX y : ℂ) = Complex.besselSubflowX y := by
  rw [besselSubflowX_def, Complex.besselSubflowX_def, Complex.ofReal_mul,
    ← regularizedHGFun_ofReal 1 y]
  norm_num

/-- Compatibility between `Real.besselSubflowDeriv` and `Complex.besselSubflowDeriv` on `ℝ`. -/
theorem ofReal_besselSubflowDeriv (y : ℝ) :
    (besselSubflowDeriv y : ℂ) = Complex.besselSubflowDeriv y := by
  rw [besselSubflowDeriv_def, Complex.besselSubflowDeriv_def, ← regularizedHGFun_ofReal 0 y]
  simp

/-- Real-part characterization `Real.besselSubflowX y = (Complex.besselSubflowX y).re`. -/
theorem besselSubflowX_eq_re (y : ℝ) : besselSubflowX y = (Complex.besselSubflowX y).re := by
  rw [← ofReal_besselSubflowX, Complex.ofReal_re]

/-- Real-part characterization `Real.besselSubflowDeriv y = (Complex.besselSubflowDeriv y).re`. -/
theorem besselSubflowDeriv_eq_re (y : ℝ) :
    besselSubflowDeriv y = (Complex.besselSubflowDeriv y).re := by
  rw [← ofReal_besselSubflowDeriv, Complex.ofReal_re]

/-- Value of `Real.besselSubflowX` at the origin: `X(0) = 0`. -/
@[simp, grind =] theorem besselSubflowX_zero : besselSubflowX 0 = 0 := by simp [besselSubflowX]

/-- Value of `Real.besselSubflowDeriv` at the origin: `a(0) = 1`. -/
@[simp, grind =] theorem besselSubflowDeriv_zero : besselSubflowDeriv 0 = 1 := by
  simp [besselSubflowDeriv]

/-- Power-series expansion of `Real.besselSubflowX` on `ℝ`. -/
theorem hasSum_besselSubflowX (y : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * y ^ (n + 1) / ((n ! : ℝ) * ((n + 1)! : ℝ)))
      (besselSubflowX y) := by
  have h := Complex.hasSum_re (Complex.hasSum_besselSubflowX y)
  rw [← besselSubflowX_eq_re] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← Complex.ofReal_re (((-1 : ℝ) ^ n * y ^ (n + 1) / ((n ! : ℝ) * ((n + 1)! : ℝ))))]
  congr 1; push_cast; ring

/-- Power-series expansion of `Real.besselSubflowDeriv` on `ℝ`. -/
theorem hasSum_besselSubflowDeriv (y : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * y ^ n / ((n ! : ℝ) ^ 2)) (besselSubflowDeriv y) := by
  have h := Complex.hasSum_re (Complex.hasSum_besselSubflowDeriv y)
  rw [← besselSubflowDeriv_eq_re] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← Complex.ofReal_re (((-1 : ℝ) ^ n * y ^ n / ((n ! : ℝ) ^ 2)))]
  congr 1; push_cast; ring

/-- Bessel representation `X(y) = √y * J_1(2 √y)` for `y ≥ 0`. -/
theorem besselSubflowX_eq_sqrt_mul_besselJ {y : ℝ} (hy : 0 ≤ y) :
    besselSubflowX y = √y * besselJ 1 (2 * √y) := by
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, besselJ_natCast_eq_pow_mul_besselJReduced,
    show (2 * √y) / 2 = √y by ring, pow_one,
    show (2 * √y) ^ 2 = 4 * y by rw [mul_pow, sq_sqrt hy]; ring,
    ← mul_assoc, mul_self_sqrt hy, besselSubflowX]

/-- Bessel representation `a(y) = J_0(2 √y)` for `y ≥ 0`. -/
theorem besselSubflowDeriv_eq_besselJ {y : ℝ} (hy : 0 ≤ y) :
    besselSubflowDeriv y = besselJ 0 (2 * √y) := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, besselJ_natCast_eq_pow_mul_besselJReduced,
    pow_zero, one_mul, show (2 * √y) ^ 2 = 4 * y by rw [mul_pow, sq_sqrt hy]; ring,
    besselSubflowDeriv]

/-- Real analyticity of `Real.besselSubflowX` everywhere on `ℝ`. -/
theorem analyticAt_besselSubflowX (y : ℝ) : AnalyticAt ℝ besselSubflowX y :=
  analyticAt_id.mul
    ((analyticAt_besselJReduced 1 (4 * y)).comp (analyticAt_const.mul analyticAt_id))

/-- Real analyticity of `Real.besselSubflowDeriv` everywhere on `ℝ`. -/
theorem analyticAt_besselSubflowDeriv (y : ℝ) : AnalyticAt ℝ besselSubflowDeriv y :=
  (analyticAt_besselJReduced 0 (4 * y)).comp (analyticAt_const.mul analyticAt_id)

/-- Smoothness (`C^∞`) of `Real.besselSubflowX` on `ℝ`. -/
@[fun_prop] theorem contDiff_besselSubflowX : ContDiff ℝ ∞ besselSubflowX :=
  AnalyticOnNhd.contDiff fun y _ ↦ analyticAt_besselSubflowX y

/-- Smoothness (`C^∞`) of `Real.besselSubflowDeriv` on `ℝ`. -/
@[fun_prop] theorem contDiff_besselSubflowDeriv : ContDiff ℝ ∞ besselSubflowDeriv :=
  AnalyticOnNhd.contDiff fun y _ ↦ analyticAt_besselSubflowDeriv y

private lemma hasDerivAt_ofReal_comp {f : ℂ → ℂ} {g : ℝ → ℝ} {f' : ℂ} {g' : ℝ} {x : ℝ}
    (hfg : ∀ y : ℝ, (g y : ℂ) = f y) (hfg' : (g' : ℂ) = f') (hf : HasDerivAt f f' (x : ℂ)) :
    HasDerivAt g g' x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (f (y : ℂ)).re) f'.re x :=
    (Complex.reCLM.hasFDerivAt.comp x hf.comp_ofReal.hasFDerivAt).hasDerivAt.congr_deriv
      (by simp)
  exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [← hfg y])).congr_deriv
    (by simp [← hfg'])

/-- Real derivative `X'(y) = a(y)` everywhere on `ℝ`. -/
theorem hasDerivAt_besselSubflowX (y : ℝ) : HasDerivAt besselSubflowX (besselSubflowDeriv y) y :=
  hasDerivAt_ofReal_comp ofReal_besselSubflowX (ofReal_besselSubflowDeriv y)
    (Complex.hasDerivAt_besselSubflowX y)

/-- Real derivative `deriv Real.besselSubflowX = Real.besselSubflowDeriv`. -/
@[simp] theorem deriv_besselSubflowX : deriv besselSubflowX = besselSubflowDeriv :=
  funext fun y ↦ (hasDerivAt_besselSubflowX y).deriv

/-- Real derivative `a'(y) = -Real.besselJReduced 1 (4 * y)` everywhere on `ℝ`. -/
theorem hasDerivAt_besselSubflowDeriv (y : ℝ) :
    HasDerivAt besselSubflowDeriv (-besselJReduced 1 (4 * y)) y :=
  hasDerivAt_ofReal_comp ofReal_besselSubflowDeriv
    (by rw [Complex.ofReal_neg, ← regularizedHGFun_ofReal 1 y]; norm_num)
    (Complex.hasDerivAt_besselSubflowDeriv y)

/-- Real derivative `deriv Real.besselSubflowDeriv y = -Real.besselJReduced 1 (4 * y)`. -/
theorem deriv_besselSubflowDeriv (y : ℝ) :
    deriv besselSubflowDeriv y = -besselJReduced 1 (4 * y) :=
  (hasDerivAt_besselSubflowDeriv y).deriv

/-- Real second-order ODE `y * X''(y) = -X(y)` everywhere on `ℝ`. -/
theorem mul_deriv_deriv_besselSubflowX (y : ℝ) :
    y * deriv (deriv besselSubflowX) y = -besselSubflowX y := by
  rw [deriv_besselSubflowX, deriv_besselSubflowDeriv, besselSubflowX]; ring

/-- Real second-order ODE `y * iteratedDeriv 2 X y = -X(y)` everywhere on `ℝ`. -/
theorem mul_iteratedDeriv_two_besselSubflowX (y : ℝ) :
    y * iteratedDeriv 2 besselSubflowX y = -besselSubflowX y := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact mul_deriv_deriv_besselSubflowX y

private lemma hasDerivAt_besselJReduced_four_mul (m : ℕ) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ besselJReduced m (4 * x)) (-besselJReduced (m + 1) (4 * y)) y := by
  refine hasDerivAt_ofReal_comp
    (f := fun z : ℂ ↦ Complex.regularizedHGFun 0 {(m : ℂ) + 1} (-z))
    (fun x ↦ (regularizedHGFun_ofReal m x).symm)
    (by rw [Complex.ofReal_neg, ← regularizedHGFun_ofReal (m + 1) y]) ?_
  have h := (Complex.hasDerivAt_regularizedHGFun_zero_singleton ((m : ℂ) + 1) (-(y : ℂ))).comp
    (y : ℂ) (hasDerivAt_id' (y : ℂ)).neg
  refine h.congr_deriv ?_; push_cast; ring

/-- Exact `(n + 1)`-st real derivative
`iteratedDeriv (n + 1) X y = (-1)^n besselJReduced n (4 y)`. -/
theorem iteratedDeriv_succ_besselSubflowX (n : ℕ) (y : ℝ) :
    iteratedDeriv (n + 1) besselSubflowX y = (-1 : ℝ) ^ n * besselJReduced n (4 * y) := by
  have hi : ∀ m : ℕ, ∀ x : ℝ,
      iteratedDeriv m besselSubflowDeriv x = (-1 : ℝ) ^ m * besselJReduced m (4 * x) := by
    intro m; induction m with
    | zero => intro x; simp [besselSubflowDeriv]
    | succ m ih =>
      intro x; rw [iteratedDeriv_succ, funext ih,
        ((hasDerivAt_besselJReduced_four_mul m x).const_mul ((-1 : ℝ) ^ m)).deriv, pow_succ]; ring
  rw [iteratedDeriv_succ', deriv_besselSubflowX]; exact hi n y

/-- Origin value of `(n + 1)`-st derivative: `iteratedDeriv (n + 1) X 0 = (-1)^n / n!`. -/
@[simp] theorem iteratedDeriv_succ_besselSubflowX_zero (n : ℕ) :
    iteratedDeriv (n + 1) besselSubflowX 0 = (-1 : ℝ) ^ n / (n ! : ℝ) := by
  rw [iteratedDeriv_succ_besselSubflowX, mul_zero, besselJReduced_zero, div_eq_mul_inv]

/-! ### Critical threshold `y₀`, `x_c`, and calculus bounds on `[0, π² / 4]` -/

/-- Critical subflow parameter `y₀ = j_{0, 1}^2 / 4`, the first positive zero of `a = X'`. -/
@[expose] def besselSubflowCriticalY : ℝ := besselJZero 1 ^ 2 / 4

/-- Unfolding formula for `Real.besselSubflowCriticalY`. -/
lemma besselSubflowCriticalY_def : besselSubflowCriticalY = besselJZero 1 ^ 2 / 4 := rfl

/-- Critical subflow value `x_c = X(y₀)`. -/
@[expose] def besselSubflowCriticalX : ℝ := besselSubflowX besselSubflowCriticalY

/-- Unfolding formula for `Real.besselSubflowCriticalX`. -/
lemma besselSubflowCriticalX_def :
    besselSubflowCriticalX = besselSubflowX besselSubflowCriticalY := rfl

/-- Strict positivity `0 < Real.besselSubflowCriticalY`. -/
theorem zero_lt_besselSubflowCriticalY : 0 < besselSubflowCriticalY :=
  div_pos (sq_pos_of_pos (besselJZero_pos (k := 1) le_rfl)) four_pos

/-- Lower bound `1 < Real.besselSubflowCriticalY` (from `2 < j_{0, 1}`). -/
theorem one_lt_besselSubflowCriticalY : 1 < besselSubflowCriticalY := by
  have h2 : 2 < besselJZero 1 :=
    besselJOrderZero_zero_one_eq_besselJZero ▸ two_lt_besselJOrderZero_zero_one
  rw [besselSubflowCriticalY]; nlinarith

/-- Vanishing `a(y₀) = 0` at the critical parameter `y₀`. -/
@[simp] theorem besselSubflowDeriv_besselSubflowCriticalY :
    besselSubflowDeriv besselSubflowCriticalY = 0 := by
  rw [besselSubflowDeriv_eq_besselJ zero_lt_besselSubflowCriticalY.le, besselSubflowCriticalY,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (besselJZero_pos (k := 1) le_rfl).le,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), mul_div_cancel₀ _ two_ne_zero]
  exact besselJ_besselJZero le_rfl

private lemma alternating_tail_nonneg {c : ℕ → ℝ} {S : ℝ}
    (hsum : HasSum (fun j ↦ (-1 : ℝ) ^ j * c j) S) (m : ℕ)
    (hpair : ∀ k : ℕ, 0 ≤ c (m + 2 * k) - c (m + 2 * k + 1)) :
    0 ≤ (-1 : ℝ) ^ m * (S - ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * c j) := by
  let g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (k + m) * c (k + m))
  have hg := ((hasSum_nat_add_iff' m).mpr hsum).mul_left ((-1 : ℝ) ^ m)
  have hge : Summable fun k ↦ g (2 * k) := hg.summable.comp_injective fun _ _ h ↦ by omega
  have hgo : Summable fun k ↦ g (2 * k + 1) := hg.summable.comp_injective fun _ _ h ↦ by omega
  have hp (k : ℕ) : 0 ≤ g (2 * k) + g (2 * k + 1) := by
    have hs1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (2 * k + m) = 1 := by
      rw [← pow_add, show m + (2 * k + m) = 2 * (k + m) by omega, pow_mul]; norm_num
    have hs2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (2 * k + 1 + m) = -1 := by
      rw [← pow_add, show m + (2 * k + 1 + m) = 2 * (k + m) + 1 by omega, pow_succ, pow_mul]
      norm_num
    dsimp only [g]; rw [← mul_assoc, hs1, one_mul, ← mul_assoc, hs2, neg_one_mul, ← sub_eq_add_neg,
      show 2 * k + m = m + 2 * k by omega, show 2 * k + 1 + m = m + 2 * k + 1 by omega]
    exact hpair k
  have hn : 0 ≤ ∑' k : ℕ, (g (2 * k) + g (2 * k + 1)) := tsum_nonneg hp
  rwa [hge.tsum_add hgo, tsum_even_add_odd hge hgo, hg.tsum_eq] at hn

/-- Negative sign `a(3 / 2) < 0` proved via alternating Taylor remainder bounds. -/
theorem besselSubflowDeriv_three_div_two_neg : besselSubflowDeriv (3 / 2) < 0 := by
  have hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * ((3 / 2 : ℝ) ^ j / (j ! : ℝ) ^ 2))
      (besselSubflowDeriv (3 / 2)) := by
    convert hasSum_besselSubflowDeriv (3 / 2) using 2 with j; ring
  have htail := alternating_tail_nonneg hsum 5 fun k ↦ by
    have hfac : ((5 + 2 * k + 1)! : ℝ) = ((6 + 2 * k : ℕ) : ℝ) * ((5 + 2 * k)! : ℝ) := by
      exact_mod_cast (show (5 + 2 * k + 1)! = (6 + 2 * k) * (5 + 2 * k)! by
        rw [Nat.factorial_succ]; ring_nf)
    have hm6 : (6 : ℝ) ≤ (6 + 2 * k : ℕ) := by exact_mod_cast (by omega : 6 ≤ 6 + 2 * k)
    rw [pow_succ ((3 / 2 : ℝ)), hfac]
    have hpos : 0 ≤ (3 / 2 : ℝ) ^ (5 + 2 * k) / ((5 + 2 * k)! : ℝ) ^ 2 := by positivity
    have hle : (3 / 2 : ℝ) / ((6 + 2 * k : ℕ) : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have heq : (3 / 2 : ℝ) ^ (5 + 2 * k) / ((5 + 2 * k)! : ℝ) ^ 2 -
        (3 / 2 : ℝ) ^ (5 + 2 * k) * (3 / 2) /
          (((6 + 2 * k : ℕ) : ℝ) * ((5 + 2 * k)! : ℝ)) ^ 2 =
        ((3 / 2 : ℝ) ^ (5 + 2 * k) / ((5 + 2 * k)! : ℝ) ^ 2) *
          (1 - (3 / 2 : ℝ) / ((6 + 2 * k : ℕ) : ℝ) ^ 2) := by
      have h1 : ((5 + 2 * k)! : ℝ) ≠ 0 := by positivity
      have h2 : ((6 + 2 * k : ℕ) : ℝ) ≠ 0 := by linarith
      field_simp [h1, h2]
    rw [heq]; exact mul_nonneg hpos (sub_nonneg.mpr hle)
  have h04 : (∑ j ∈ Finset.range 5, (-1 : ℝ) ^ j * ((3 / 2 : ℝ) ^ j / (j ! : ℝ) ^ 2)) =
      -(23 : ℝ) / 1024 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  norm_num at htail; linarith

private lemma criticalY_le_of_besselSubflowDeriv_eq_zero {c : ℝ} (hc0 : 0 < c)
    (hfc : besselSubflowDeriv c = 0) : besselSubflowCriticalY ≤ c := by
  have hJ : besselJ 0 (2 * √c) = 0 := by rwa [← besselSubflowDeriv_eq_besselJ hc0.le]
  obtain ⟨m, hm, hm_eq⟩ := (besselJ_zero_eq_zero_iff_exists_besselJZero
    (mul_pos two_pos (sqrt_pos.mpr hc0))).mp hJ
  have hsq : besselJZero 1 ^ 2 ≤ (2 * √c) ^ 2 :=
    pow_le_pow_left₀ (besselJZero_pos (k := 1) le_rfl).le
      (hm_eq ▸ strictMono_besselJZero.monotone hm) 2
  rw [mul_pow, sq_sqrt hc0.le] at hsq
  rw [besselSubflowCriticalY]; linarith

/-- Sharp upper bound `Real.besselSubflowCriticalY < 3 / 2`. -/
theorem besselSubflowCriticalY_lt_three_div_two : besselSubflowCriticalY < 3 / 2 := by
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 3 / 2)
    contDiff_besselSubflowDeriv.continuous.continuousOn
    ⟨besselSubflowDeriv_three_div_two_neg.le, by simp⟩
  have hc0 : 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by subst h; simp at hfc
  have hc32 : c < 3 / 2 := lt_of_le_of_ne hc.2 fun h ↦ by
    subst h; linarith [besselSubflowDeriv_three_div_two_neg]
  exact (criticalY_le_of_besselSubflowDeriv_eq_zero hc0 hfc).trans_lt hc32

/-- Strict upper bound `y₀ < π² / 4`. -/
theorem besselSubflowCriticalY_lt_pi_sq_div_four : besselSubflowCriticalY < π ^ 2 / 4 := by
  have hpi : (3 / 2 : ℝ) ≤ π ^ 2 / 4 := by nlinarith [pi_gt_three]
  exact besselSubflowCriticalY_lt_three_div_two.trans_le hpi

/-- Strict positivity `a(y) > 0` for `y ∈ [0, y₀)`. -/
theorem besselSubflowDeriv_pos_of_mem_Ico {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y < besselSubflowCriticalY) : 0 < besselSubflowDeriv y := by
  by_contra! hle
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hy0
    contDiff_besselSubflowDeriv.continuous.continuousOn ⟨hle, by simp⟩
  have hc0 : 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by subst h; simp at hfc
  linarith [criticalY_le_of_besselSubflowDeriv_eq_zero hc0 hfc, hc.2]

/-- Lower bound `1 ≤ a(y)` for all `y ≤ 0`. -/
theorem one_le_besselSubflowDeriv_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    1 ≤ besselSubflowDeriv y := by
  have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_besselSubflowDeriv y)
  rw [Finset.sum_range_one] at h1; norm_num at h1
  have ht : 0 ≤ besselSubflowDeriv y - 1 := by
    rw [← h1.tsum_eq]
    refine tsum_nonneg fun k ↦ ?_
    rw [← mul_pow, show (-1 : ℝ) * y = -y by ring]
    exact div_nonneg (pow_nonneg (neg_nonneg.mpr hy) _) (sq_nonneg _)
  linarith

/-- Strict positivity `a(y) > 0` for every `y < y₀`. -/
theorem besselSubflowDeriv_pos_of_lt {y : ℝ} (hy : y < besselSubflowCriticalY) :
    0 < besselSubflowDeriv y :=
  (le_or_gt 0 y).elim (fun hy0 ↦ besselSubflowDeriv_pos_of_mem_Ico hy0 hy)
    fun hy0 ↦ by linarith [one_le_besselSubflowDeriv_of_nonpos hy0.le]

private lemma hasSum_besselJReduced_four_mul (n : ℕ) (y : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (y ^ j / ((j ! : ℝ) * ((j + n)! : ℝ))))
      (besselJReduced n (4 * y)) := by
  have h0 := Complex.hasSum_re
    ((Complex.hasSum_regularizedHGFun (a := 0) (b := {(n : ℂ) + 1}) (by simp) (-y : ℂ)))
  rw [regularizedHGFun_ofReal, Complex.ofReal_re] at h0
  refine h0.congr_fun fun j ↦ ?_
  rw [Complex.regularizedHGFunCoeff_zero_singleton,
    show (n : ℂ) + 1 + j = ((j + n : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, ← Complex.ofReal_re
      (((-1 : ℝ) ^ j * (y ^ j / ((j ! : ℝ) * ((j + n)! : ℝ)))))]
  congr 1; push_cast
  rw [show (-y : ℂ) ^ j = (-1 : ℂ) ^ j * (y : ℂ) ^ j by rw [← mul_pow]; congr 1; ring]
  ring

private lemma besselJReduced_pair_nonneg (n m : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ ((m + 1 : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ)) :
    0 ≤ y ^ m / ((m ! : ℝ) * ((m + n)! : ℝ)) -
      y ^ (m + 1) / (((m + 1)! : ℝ) * ((m + 1 + n)! : ℝ)) := by
  have hf1 : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have hf2 : ((m + 1 + n)! : ℝ) = ((m + n + 1 : ℕ) : ℝ) * ((m + n)! : ℝ) := by
    exact_mod_cast (show (m + 1 + n)! = (m + n + 1) * ((m + n)!) by
      rw [show m + 1 + n = (m + n) + 1 by omega, Nat.factorial_succ])
  have h1 : (m ! : ℝ) ≠ 0 := by positivity
  have h2 : ((m + n)! : ℝ) ≠ 0 := by positivity
  have h3 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4 : ((m + n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcomb : y ^ m / ((m ! : ℝ) * ((m + n)! : ℝ)) -
      y ^ (m + 1) / (((m + 1)! : ℝ) * ((m + 1 + n)! : ℝ)) =
      (y ^ m / ((m ! : ℝ) * ((m + n)! : ℝ))) *
        (1 - y / (((m + 1 : ℕ) : ℝ) * ((m + n + 1 : ℕ) : ℝ))) := by
    rw [pow_succ, hf1, hf2]; field_simp [h1, h2, h3, h4]
  rw [hcomb]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hy))

private lemma besselJReduced_one_four_mul_pos {y : ℝ} (hy : y ≤ 5 / 2) :
    0 < besselJReduced 1 (4 * y) := by
  rcases le_or_gt y 0 with hy0 | hy0
  · have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_besselJReduced_four_mul 1 y)
    rw [Finset.sum_range_one] at h1; norm_num at h1
    have ht : 0 ≤ besselJReduced 1 (4 * y) - 1 := by
      rw [← h1.tsum_eq]; refine tsum_nonneg fun k ↦ ?_
      rw [← mul_div_assoc, ← mul_pow, show (-1 : ℝ) * y = -y by ring]
      exact div_nonneg (pow_nonneg (neg_nonneg.mpr hy0) _) (by positivity)
    linarith
  have htail := alternating_tail_nonneg (hasSum_besselJReduced_four_mul 1 y) 4 fun k ↦ by
    have ha : (5 : ℝ) ≤ (4 + 2 * k + 1 : ℕ) := by exact_mod_cast (by omega : 5 ≤ 4 + 2 * k + 1)
    have hb : (6 : ℝ) ≤ (4 + 2 * k + 1 + 1 : ℕ) := by
      exact_mod_cast (by omega : 6 ≤ 4 + 2 * k + 1 + 1)
    exact besselJReduced_pair_nonneg 1 (4 + 2 * k) hy0.le (by nlinarith)
  have h03 : (∑ j ∈ Finset.range 4, (-1 : ℝ) ^ j * (y ^ j / ((j ! : ℝ) * ((j + 1)! : ℝ)))) =
      (1 - y / 4) ^ 2 + y ^ 2 * (3 - y) / 144 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]; ring
  norm_num at htail; rw [h03] at htail; nlinarith [sq_nonneg (1 - y / 4), sq_nonneg y]

private lemma besselJReduced_four_mul_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hy0 : 0 ≤ y) (hy : y ≤ 5 / 2) : 0 < besselJReduced n (4 * y) := by
  have htail := alternating_tail_nonneg (hasSum_besselJReduced_four_mul n y) 2 fun k ↦ by
    have ha : (3 : ℝ) ≤ (2 + 2 * k + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 + 2 * k + 1)
    have hb : (5 : ℝ) ≤ (2 + 2 * k + n + 1 : ℕ) := by
      exact_mod_cast (by omega : 5 ≤ 2 + 2 * k + n + 1)
    exact besselJReduced_pair_nonneg n (2 + 2 * k) hy0 (by nlinarith)
  have hfn : ((1 + n)! : ℝ) = ((1 + n : ℕ) : ℝ) * (n ! : ℝ) := by
    exact_mod_cast (show (1 + n)! = (1 + n) * (n !) by rw [Nat.add_comm 1 n, Nat.factorial_succ])
  have hn3 : (3 : ℝ) ≤ ((1 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 1 + n)
  have hfnz : (n ! : ℝ) ≠ 0 := by positivity
  have h1nz : ((1 + n : ℕ) : ℝ) ≠ 0 := by positivity
  have h01 : 0 < ∑ j ∈ Finset.range 2, (-1 : ℝ) ^ j * (y ^ j / ((j ! : ℝ) * ((j + n)! : ℝ))) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one,
      Nat.factorial_one, neg_one_mul, hfn]
    rw [show 1 / (n ! : ℝ) + -(y / (((1 + n : ℕ) : ℝ) * (n ! : ℝ))) =
        (((1 + n : ℕ) : ℝ) - y) / (((1 + n : ℕ) : ℝ) * (n ! : ℝ)) by
        field_simp [hfnz, h1nz]; ring]
    exact div_pos (by linarith) (by positivity)
  norm_num at htail; linarith

private lemma pi_sq_div_four_lt_five_div_two : π ^ 2 / 4 < 5 / 2 := by
  have hpi : π < 3.15 := pi_lt_d2; have h0 : 0 < π := pi_pos; nlinarith

/-- Strict positivity `X(y) > 0` for `y ∈ (0, π² / 4]`. -/
theorem besselSubflowX_pos_of_mem_Ioc {y : ℝ} (hy : y ∈ Set.Ioc 0 (π ^ 2 / 4)) :
    0 < besselSubflowX y :=
  mul_pos hy.1 (besselJReduced_one_four_mul_pos (hy.2.trans pi_sq_div_four_lt_five_div_two.le))

/-- Strict concavity `X''(y) < 0` on `(-∞, π² / 4]`. -/
theorem deriv_deriv_besselSubflowX_neg_of_le {y : ℝ} (hy : y ≤ π ^ 2 / 4) :
    deriv (deriv besselSubflowX) y < 0 := by
  rw [deriv_besselSubflowX, deriv_besselSubflowDeriv]
  exact neg_neg_iff_pos.mpr
    (besselJReduced_one_four_mul_pos (hy.trans pi_sq_div_four_lt_five_div_two.le))

/-- Strict concavity `X''(y) < 0` on `[0, π² / 4]`. -/
theorem deriv_deriv_besselSubflowX_neg_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc 0 (π ^ 2 / 4)) :
    deriv (deriv besselSubflowX) y < 0 :=
  deriv_deriv_besselSubflowX_neg_of_le hy.2

/-- Strict antitonicity of `Real.besselSubflowDeriv` on `(-∞, π² / 4]`. -/
theorem strictAntiOn_besselSubflowDeriv :
    StrictAntiOn besselSubflowDeriv (Set.Iic (π ^ 2 / 4)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _)
    contDiff_besselSubflowDeriv.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Iic] at hy
  rw [← deriv_besselSubflowX]
  exact deriv_deriv_besselSubflowX_neg_of_le hy.le

/-- Strict negativity `a(y) < 0` for `y ∈ (y₀, π² / 4]`. -/
theorem besselSubflowDeriv_neg_of_mem_Ioc {y : ℝ}
    (hy : y ∈ Set.Ioc besselSubflowCriticalY (π ^ 2 / 4)) : besselSubflowDeriv y < 0 := by
  rw [← besselSubflowDeriv_besselSubflowCriticalY]
  exact strictAntiOn_besselSubflowDeriv besselSubflowCriticalY_lt_pi_sq_div_four.le hy.2 hy.1

/-- Strict third-derivative positivity `X'''(y) > 0` on `[0, π² / 4]`. -/
theorem iteratedDeriv_three_besselSubflowX_pos_of_mem_Icc {y : ℝ}
    (hy : y ∈ Set.Icc 0 (π ^ 2 / 4)) : 0 < iteratedDeriv 3 besselSubflowX y := by
  have h3 := iteratedDeriv_succ_besselSubflowX 2 y
  norm_num at h3; rw [h3]
  exact besselJReduced_four_mul_pos_of_two_le le_rfl hy.1
    (hy.2.trans pi_sq_div_four_lt_five_div_two.le)

/-- Strict fourth-derivative negativity `X''''(y) < 0` on `[0, π² / 4]`. -/
theorem iteratedDeriv_four_besselSubflowX_neg_of_mem_Icc {y : ℝ}
    (hy : y ∈ Set.Icc 0 (π ^ 2 / 4)) : iteratedDeriv 4 besselSubflowX y < 0 := by
  have h4 := iteratedDeriv_succ_besselSubflowX 3 y
  norm_num at h4; rw [h4]
  exact neg_neg_iff_pos.mpr (besselJReduced_four_mul_pos_of_two_le (by omega) hy.1
    (hy.2.trans pi_sq_div_four_lt_five_div_two.le))

/-- Strict monotonicity of `Real.besselSubflowX` on `[0, y₀]`. -/
theorem strictMonoOn_besselSubflowX :
    StrictMonoOn besselSubflowX (Set.Icc 0 besselSubflowCriticalY) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 besselSubflowCriticalY)
    contDiff_besselSubflowX.continuous.continuousOn fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [deriv_besselSubflowX]
  exact besselSubflowDeriv_pos_of_mem_Ico hy.1.le hy.2

/-- Upper bound `X(y) ≤ y` on `[0, π² / 4]`. -/
theorem besselSubflowX_le_self_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc 0 (π ^ 2 / 4)) :
    besselSubflowX y ≤ y := by
  rcases hy.1.eq_or_lt with rfl | hy_pos
  · simp
  have hsub : besselSubflowX y - besselSubflowX 0 ≤ 1 * (y - 0) :=
    Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 y)
      contDiff_besselSubflowX.continuous.continuousOn
      (fun _ _ ↦ contDiff_besselSubflowX.differentiable (by simp) _ |>.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [deriv_besselSubflowX, ← besselSubflowDeriv_zero]
        exact (strictAntiOn_besselSubflowDeriv.antitoneOn
          (by positivity : (0 : ℝ) ≤ π ^ 2 / 4) (ht.2.le.trans hy.2) ht.1.le))
      0 ⟨le_rfl, hy_pos.le⟩ y ⟨hy_pos.le, le_rfl⟩ hy_pos.le
  linarith [besselSubflowX_zero]

/-- Strict positivity `0 < x_c`. -/
theorem zero_lt_besselSubflowCriticalX : 0 < besselSubflowCriticalX :=
  besselSubflowX_zero ▸ strictMonoOn_besselSubflowX ⟨le_rfl, zero_lt_besselSubflowCriticalY.le⟩
    ⟨zero_lt_besselSubflowCriticalY.le, le_rfl⟩ zero_lt_besselSubflowCriticalY

/-- Upper bound `x_c < 3 / 2`. -/
theorem besselSubflowCriticalX_lt_three_div_two : besselSubflowCriticalX < 3 / 2 :=
  (besselSubflowX_le_self_of_mem_Icc
    ⟨zero_lt_besselSubflowCriticalY.le, besselSubflowCriticalY_lt_pi_sq_div_four.le⟩).trans_lt
    besselSubflowCriticalY_lt_three_div_two

end Real

/-! ### Entire kernel family `K_Y` and `H_Y` -/

private lemma hasDerivAt_intervalIntegral_zero_one {𝕜 : Type*} [RCLike 𝕜]
    (F F' : 𝕜 → ℝ → 𝕜) (x₀ : 𝕜)
    (hFc : Continuous (fun p : 𝕜 × ℝ ↦ F p.1 p.2))
    (hF'c : Continuous (fun p : 𝕜 × ℝ ↦ F' p.1 p.2))
    (hd : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun w ↦ F w t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, F x t) (∫ t in (0 : ℝ)..1, F' x₀ t) x₀ := by
  have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  have hne : (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(x₀, 0), Metric.mem_closedBall_self zero_le_one, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨⟨xm, tm⟩, _, hmax⟩ := hcomp.exists_isMaxOn hne hF'c.norm.continuousOn
  have hmeas : ∀ x, AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := fun x ↦
    (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hint : IntervalIntegrable (F x₀) volume 0 1 :=
    (hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hmeas' : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    (hF'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := Metric.ball x₀ 1) (bound := fun _ ↦ ‖F' xm tm‖)
    (Metric.ball_mem_nhds x₀ zero_lt_one) (Eventually.of_forall hmeas) hint hmeas'
    (ae_of_all _ fun t ht x hx ↦ by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc ht
      exact hmax (Set.mk_mem_prod (Metric.ball_subset_closedBall hx) ht'))
    intervalIntegrable_const
    (ae_of_all _ fun t ht x _ ↦
      hd x t (by simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc ht))).2

private lemma integral_one_sub_sq_pow (ℓ : ℕ) :
    ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ ℓ =
      ((2 ^ ℓ * ℓ ! : ℕ) : ℝ) / (((2 * ℓ + 1)‼ : ℕ) : ℝ) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hd (s : ℝ) (_ : s ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (ℓ + 1))
          ((2 * (ℓ : ℝ) + 3) * (1 - s ^ 2) ^ (ℓ + 1) -
            (2 * (ℓ : ℝ) + 2) * (1 - s ^ 2) ^ ℓ) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * s) s := by
        simpa using (((hasDerivAt_id' s).fun_pow 2).const_sub (1 : ℝ))
      refine ((hasDerivAt_id' s).mul (h1.fun_pow (ℓ + 1))).congr_deriv ?_
      have hs : s ^ 2 = 1 - (1 - s ^ 2) := by ring
      calc 1 * (1 - s ^ 2) ^ (ℓ + 1) +
            s * (((ℓ + 1 : ℕ) : ℝ) * (1 - s ^ 2) ^ (ℓ + 1 - 1) * (-2 * s))
          = (1 - s ^ 2) ^ (ℓ + 1) - 2 * ((ℓ : ℝ) + 1) * s ^ 2 * (1 - s ^ 2) ^ ℓ := by
              rw [Nat.add_sub_cancel]; push_cast; ring
        _ = (2 * (ℓ : ℝ) + 3) * (1 - s ^ 2) ^ (ℓ + 1) -
              (2 * (ℓ : ℝ) + 2) * (1 - s ^ 2) ^ ℓ := by rw [hs]; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by continuity) _ _)
    norm_num at hint
    rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by continuity) _ _)
        (Continuous.intervalIntegrable (by continuity) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_eq_zero] at hint
    have heq : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (ℓ + 1) =
        ((2 * (ℓ : ℝ) + 2) / (2 * (ℓ : ℝ) + 3)) * ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ ℓ := by
      have hne : (2 * (ℓ : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hne]; linarith
    rw [heq, ih, show 2 * (ℓ + 1) + 1 = (2 * ℓ + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      Nat.factorial_succ, pow_succ]
    push_cast
    have h1 : (((2 * ℓ + 1)‼ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.doubleFactorial_pos _ |>.ne'
    have h2 : (2 * (ℓ : ℝ) + 3) ≠ 0 := by positivity
    field_simp [h1, h2]; ring

private lemma integral_sq_mul_one_sub_sq_pow (ℓ : ℕ) :
    ∫ s in (0 : ℝ)..1, s ^ 2 * (1 - s ^ 2) ^ ℓ =
      ((2 ^ ℓ * ℓ ! : ℕ) : ℝ) / (((2 * ℓ + 3)‼ : ℕ) : ℝ) := by
  have hs : (fun s : ℝ ↦ s ^ 2 * (1 - s ^ 2) ^ ℓ) =
      fun s ↦ (1 - s ^ 2) ^ ℓ - (1 - s ^ 2) ^ (ℓ + 1) := by ext s; ring
  rw [hs, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by continuity) _ _)
      (Continuous.intervalIntegrable (by continuity) _ _),
    integral_one_sub_sq_pow ℓ, integral_one_sub_sq_pow (ℓ + 1),
    show 2 * (ℓ + 1) + 1 = 2 * ℓ + 3 by omega,
    show 2 * ℓ + 3 = (2 * ℓ + 1) + 2 by omega, Nat.doubleFactorial_add_two, Nat.factorial_succ,
    pow_succ]
  push_cast
  have h1 : (((2 * ℓ + 1)‼ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.doubleFactorial_pos _ |>.ne'
  have h2 : (2 * (ℓ : ℝ) + 3) ≠ 0 := by positivity
  field_simp [h1, h2]; ring

namespace Complex

/-- Complex Bessel kernel `K_Y(z) = ∫_0^1 a(Y + z/2 (1 - s^2)) ds`. -/
@[expose] def besselKernelK (Y z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))

/-- Unfolding formula for `Complex.besselKernelK`. -/
lemma besselKernelK_def (Y z : ℂ) :
    besselKernelK Y z = ∫ s in (0 : ℝ)..1, besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2)) :=
  rfl

/-- Complex auxiliary kernel `H_Y(z) = 3 ∫_0^1 s^2 a(Y + z/2 (1 - s^2)) ds`. -/
@[expose] def besselKernelH (Y z : ℂ) : ℂ :=
  3 * ∫ s in (0 : ℝ)..1, (s : ℂ) ^ 2 * besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))

/-- Unfolding formula for `Complex.besselKernelH`. -/
lemma besselKernelH_def (Y z : ℂ) :
    besselKernelH Y z =
      3 * ∫ s in (0 : ℝ)..1, (s : ℂ) ^ 2 * besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2)) :=
  rfl

/-- Origin value `Complex.besselKernelK Y 0 = a(Y)`. -/
@[simp] theorem besselKernelK_zero (Y : ℂ) : besselKernelK Y 0 = besselSubflowDeriv Y := by
  simp [besselKernelK_def]

/-- Origin value `Complex.besselKernelH Y 0 = a(Y)`. -/
@[simp] theorem besselKernelH_zero (Y : ℂ) : besselKernelH Y 0 = besselSubflowDeriv Y := by
  rw [besselKernelH_def]
  have hsq : ∫ s in (0 : ℝ)..1, (s : ℂ) ^ 2 = (1 / 3 : ℂ) := by
    have hr := intervalIntegral.integral_ofReal (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ s ^ 2)
    rw [integral_pow] at hr
    push_cast at hr; norm_num at hr; exact hr
  simp_rw [zero_div, zero_mul, add_zero, intervalIntegral.integral_mul_const, hsq]
  ring

private lemma hasDerivAt_besselKernelK_aux (Y z : ℂ) :
    HasDerivAt (besselKernelK Y)
      (∫ s in (0 : ℝ)..1, ((1 - (s : ℂ) ^ 2) / 2) *
        deriv besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) z := by
  have hc : Continuous besselSubflowDeriv := contDiff_besselSubflowDeriv.continuous
  have hdc : Continuous (deriv besselSubflowDeriv) :=
    contDiff_besselSubflowDeriv.continuous_deriv (by simp)
  have harg : Continuous (fun p : ℂ × ℝ ↦ Y + p.1 / 2 * (1 - (p.2 : ℂ) ^ 2)) := by fun_prop
  refine (hasDerivAt_intervalIntegral_zero_one
    (fun w s ↦ besselSubflowDeriv (Y + w / 2 * (1 - (s : ℂ) ^ 2)))
    (fun w s ↦ ((1 - (s : ℂ) ^ 2) / 2) *
      deriv besselSubflowDeriv (Y + w / 2 * (1 - (s : ℂ) ^ 2))) z
    (hc.comp harg)
    ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ (1 - (p.2 : ℂ) ^ 2) / 2).mul (hdc.comp harg))
    fun w t _ ↦ ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (besselKernelK_def Y w).symm)
  have hd : HasDerivAt besselSubflowDeriv
      (deriv besselSubflowDeriv (Y + w / 2 * (1 - (t : ℂ) ^ 2)))
      (Y + w / 2 * (1 - (t : ℂ) ^ 2)) :=
    (analyticAt_besselSubflowDeriv _).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun u : ℂ ↦ Y + u / 2 * (1 - (t : ℂ) ^ 2))
      ((1 - (t : ℂ) ^ 2) / 2) w := by
    refine ((((hasDerivAt_id' w).div_const 2).mul_const (1 - (t : ℂ) ^ 2)).const_add Y).congr_deriv
      ?_
    ring
  exact (hd.comp w hlin).congr_deriv (mul_comm _ _)

/-- Complex differentiability and analyticity of `Complex.besselKernelK Y`. -/
theorem analyticAt_besselKernelK (Y z : ℂ) : AnalyticAt ℂ (besselKernelK Y) z :=
  (analyticOnNhd_univ_iff_differentiable.mpr fun w ↦
    (hasDerivAt_besselKernelK_aux Y w).differentiableAt) z trivial

private lemma hasDerivAt_besselKernelH_aux (Y z : ℂ) :
    HasDerivAt (besselKernelH Y)
      (3 * ∫ s in (0 : ℝ)..1, (s : ℂ) ^ 2 * ((1 - (s : ℂ) ^ 2) / 2) *
        deriv besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) z := by
  have hc : Continuous besselSubflowDeriv := contDiff_besselSubflowDeriv.continuous
  have hdc : Continuous (deriv besselSubflowDeriv) :=
    contDiff_besselSubflowDeriv.continuous_deriv (by simp)
  have harg : Continuous (fun p : ℂ × ℝ ↦ Y + p.1 / 2 * (1 - (p.2 : ℂ) ^ 2)) := by fun_prop
  have h0 := (hasDerivAt_intervalIntegral_zero_one
    (fun w s ↦ (s : ℂ) ^ 2 * besselSubflowDeriv (Y + w / 2 * (1 - (s : ℂ) ^ 2)))
    (fun w s ↦ (s : ℂ) ^ 2 * ((1 - (s : ℂ) ^ 2) / 2) *
      deriv besselSubflowDeriv (Y + w / 2 * (1 - (s : ℂ) ^ 2))) z
    ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ (p.2 : ℂ) ^ 2).mul (hc.comp harg))
    ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ (p.2 : ℂ) ^ 2 * ((1 - (p.2 : ℂ) ^ 2) / 2)).mul
      (hdc.comp harg))
    fun w t _ ↦ ?_).const_mul (3 : ℂ)
  · exact h0.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (besselKernelH_def Y w).symm)
  have hd : HasDerivAt besselSubflowDeriv
      (deriv besselSubflowDeriv (Y + w / 2 * (1 - (t : ℂ) ^ 2)))
      (Y + w / 2 * (1 - (t : ℂ) ^ 2)) :=
    (analyticAt_besselSubflowDeriv _).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun u : ℂ ↦ Y + u / 2 * (1 - (t : ℂ) ^ 2))
      ((1 - (t : ℂ) ^ 2) / 2) w := by
    refine ((((hasDerivAt_id' w).div_const 2).mul_const (1 - (t : ℂ) ^ 2)).const_add Y).congr_deriv
      ?_
    ring
  refine ((hd.comp w hlin).const_mul ((t : ℂ) ^ 2)).congr_deriv ?_; ring

/-- Complex differentiability and analyticity of `Complex.besselKernelH Y`. -/
theorem analyticAt_besselKernelH (Y z : ℂ) : AnalyticAt ℂ (besselKernelH Y) z :=
  (analyticOnNhd_univ_iff_differentiable.mpr fun w ↦
    (hasDerivAt_besselKernelH_aux Y w).differentiableAt) z trivial

/-- Complex differential relation `K_Y(z) = H_Y(z) + (2 / 3) * z * H_Y'(z)`. -/
theorem besselKernelK_eq_add_deriv_besselKernelH (Y z : ℂ) :
    besselKernelK Y z = besselKernelH Y z + (2 / 3 : ℂ) * z * deriv (besselKernelH Y) z := by
  have hd (s : ℝ) (_ : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - (t : ℂ) ^ 3) *
          besselSubflowDeriv (Y + z / 2 * (1 - (t : ℂ) ^ 2)))
        ((1 - 3 * (s : ℂ) ^ 2) * besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2)) -
          z * ((s : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2)) *
            deriv besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) s := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - (t : ℂ) ^ 3) (1 - 3 * (s : ℂ) ^ 2) s := by
      have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa using hid.fun_sub (hid.fun_pow 3)
    have harg : HasDerivAt (fun t : ℝ ↦ Y + z / 2 * (1 - (t : ℂ) ^ 2)) (-z * (s : ℂ)) s := by
      have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      refine (((hid.fun_pow 2).const_sub (1 : ℂ)).const_mul (z / 2)
        |>.const_add Y).congr_deriv ?_
      ring
    have ha := (analyticAt_besselSubflowDeriv _).differentiableAt.hasDerivAt.comp s harg
    refine (hpoly.mul ha).congr_deriv ?_; simp only [Function.comp_apply]; ring
  have hc : Continuous besselSubflowDeriv := contDiff_besselSubflowDeriv.continuous
  have hdc : Continuous (deriv besselSubflowDeriv) :=
    contDiff_besselSubflowDeriv.continuous_deriv (by simp)
  have hargC : Continuous (fun s : ℝ ↦ Y + z / 2 * (1 - (s : ℂ) ^ 2)) := by fun_prop
  have h1c : Continuous (fun s : ℝ ↦ (1 - 3 * (s : ℂ) ^ 2) *
      besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) :=
    (by fun_prop : Continuous fun s : ℝ ↦ 1 - 3 * (s : ℂ) ^ 2).mul (hc.comp hargC)
  have h2c : Continuous (fun s : ℝ ↦ z * ((s : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2)) *
      deriv besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) :=
    (by fun_prop : Continuous fun s : ℝ ↦ z * ((s : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2))).mul
      (hdc.comp hargC)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((h1c.sub h2c).intervalIntegrable _ _)
  norm_num at hint
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (1 - 3 * (s : ℂ) ^ 2) *
      besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) volume 0 1 := h1c.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s : ℝ ↦ z * ((s : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2)) *
      deriv besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) volume 0 1 :=
    h2c.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, sub_eq_zero] at hint
  have hK : ∫ s in (0 : ℝ)..1, (1 - 3 * (s : ℂ) ^ 2) *
      besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2)) =
      besselKernelK Y z - besselKernelH Y z := by
    have hb : (fun s : ℝ ↦ (1 - 3 * (s : ℂ) ^ 2) *
        besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) =
        fun s : ℝ ↦ besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2)) -
          3 * ((s : ℂ) ^ 2 * besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) := by
      ext s; ring
    have hK1 : Continuous (fun s : ℝ ↦ besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) :=
      hc.comp hargC
    have hK2 : Continuous (fun s : ℝ ↦
        3 * ((s : ℂ) ^ 2 * besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2)))) :=
      continuous_const.mul ((by fun_prop : Continuous fun s : ℝ ↦ (s : ℂ) ^ 2).mul hK1)
    rw [hb, intervalIntegral.integral_sub (hK1.intervalIntegrable _ _) (hK2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, besselKernelK_def, besselKernelH_def]
  have hH' : ∫ s in (0 : ℝ)..1, z * ((s : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2)) *
      deriv besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2)) =
      (2 / 3 : ℂ) * z * deriv (besselKernelH Y) z := by
    rw [(hasDerivAt_besselKernelH_aux Y z).deriv]
    have hfac : (fun s : ℝ ↦ z * ((s : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2)) *
        deriv besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) =
        fun s : ℝ ↦ (2 * z) * ((s : ℂ) ^ 2 * ((1 - (s : ℂ) ^ 2) / 2) *
          deriv besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2))) := by
      ext s; ring
    rw [hfac, intervalIntegral.integral_const_mul]; ring
  rw [hK, hH'] at hint; linear_combination hint

private lemma hasSum_besselSubflowDeriv_shift (Y w : ℂ) :
    HasSum (fun ℓ : ℕ ↦
        (iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ)) * w ^ ℓ)
      (besselSubflowDeriv (Y + w)) := by
  have hp := (contDiff_besselSubflowDeriv.differentiable (by simp)).hasFPowerSeriesOnBall
    Y zero_lt_one
  refine (hp.hasSum_iteratedFDeriv (y := w) (by simp)).congr_fun fun ℓ ↦ ?_
  rw [show (fun _ : Fin ℓ ↦ w) = fun _ ↦ w • (1 : ℂ) by ext; simp,
    ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv,
    ← deriv_besselSubflowX, ← iteratedDeriv_succ']
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

private lemma summable_norm_besselSubflowDeriv_shift (Y z : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ℓ : ℕ,
      ‖iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ) * (z / 2) ^ ℓ‖ ≤
        M * (1 / 2 : ℝ) ^ ℓ := by
  let R : ℝ := ‖z‖ + 1
  have hs := (hasSum_besselSubflowDeriv_shift Y R).summable.tendsto_atTop_zero.norm
  rw [norm_zero] at hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs 1 zero_lt_one
  let M : ℝ := max 1 (∑ i ∈ Finset.range N,
    ‖iteratedDeriv (i + 1) besselSubflowX Y / (i ! : ℂ) * (R : ℂ) ^ i‖)
  refine ⟨M, le_trans zero_le_one (le_max_left _ _), fun ℓ ↦ ?_⟩
  have hM : ‖iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ) * (R : ℂ) ^ ℓ‖ ≤ M := by
    by_cases hℓ : ℓ < N
    · exact le_trans (Finset.single_le_sum
        (f := fun i ↦ ‖iteratedDeriv (i + 1) besselSubflowX Y / (i ! : ℂ) * (R : ℂ) ^ i‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hℓ)) (le_max_right 1 _)
    · have := hN ℓ (Nat.le_of_not_lt hℓ); simp only [Real.dist_eq, sub_zero, abs_norm] at this
      exact le_trans this.le (le_max_left 1 _)
  have hR : 0 < R := by positivity
  have hle : ‖z / 2‖ ≤ R / 2 := by
    rw [norm_div, Complex.norm_ofNat]; linarith [norm_nonneg z]
  calc ‖iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ) * (z / 2) ^ ℓ‖
      = ‖iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ)‖ * ‖z / 2‖ ^ ℓ := by
        rw [norm_mul, norm_pow]
    _ ≤ ‖iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ)‖ * (R / 2) ^ ℓ := by
        gcongr
    _ = ‖iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ) * (R : ℂ) ^ ℓ‖ *
          (1 / 2 : ℝ) ^ ℓ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
        rw [show R / 2 = R * (1 / 2) by ring, mul_pow]; ring
    _ ≤ M * (1 / 2 : ℝ) ^ ℓ := by gcongr

/-- Beta-integral power-series expansion for `Complex.besselKernelK`. -/
theorem hasSum_besselKernelK (Y z : ℂ) :
    HasSum (fun ℓ : ℕ ↦
        iteratedDeriv (ℓ + 1) besselSubflowX Y / (((2 * ℓ + 1)‼ : ℕ) : ℂ) * z ^ ℓ)
      (besselKernelK Y z) := by
  obtain ⟨M, hM, hbound⟩ := summable_norm_besselSubflowDeriv_shift Y z
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun (ℓ : ℕ) (s : ℝ) ↦
      (iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ)) * (z / 2 * (1 - (s : ℂ) ^ 2)) ^ ℓ)
    (f := fun s : ℝ ↦ besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2)))
    (fun ℓ _ ↦ M * (1 / 2 : ℝ) ^ ℓ)
    (fun ℓ ↦ (by continuity : Continuous fun s : ℝ ↦
      (iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ)) *
        (z / 2 * (1 - (s : ℂ) ^ 2)) ^ ℓ).aestronglyMeasurable)
    (fun ℓ ↦ ae_of_all _ fun s hs ↦ by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hs
      have h1s : ‖1 - (s : ℂ) ^ 2‖ ≤ 1 := by
        rw [show 1 - (s : ℂ) ^ 2 = ((1 - s ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hs'.1 hs'.2))]
        linarith [sq_nonneg s]
      calc ‖(iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ)) *
              (z / 2 * (1 - (s : ℂ) ^ 2)) ^ ℓ‖
          = ‖iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ) * (z / 2) ^ ℓ‖ *
              ‖1 - (s : ℂ) ^ 2‖ ^ ℓ := by rw [mul_pow, ← mul_assoc, norm_mul, norm_pow]
        _ ≤ (M * (1 / 2 : ℝ) ^ ℓ) * 1 :=
            mul_le_mul (hbound ℓ) (pow_le_one₀ (norm_nonneg _) h1s) (by positivity) (by positivity)
        _ = M * (1 / 2 : ℝ) ^ ℓ := mul_one _)
    (ae_of_all _ fun _ _ ↦ summable_geometric_two.mul_left M)
    intervalIntegrable_const
    (ae_of_all _ fun s _ ↦ hasSum_besselSubflowDeriv_shift Y _)
  rw [← besselKernelK_def] at hsum
  refine hsum.congr_fun fun ℓ ↦ ?_
  have hint : ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ ℓ =
      ((2 ^ ℓ * ℓ ! : ℕ) : ℂ) / (((2 * ℓ + 1)‼ : ℕ) : ℂ) := by
    have hr := intervalIntegral.integral_ofReal (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ (1 - s ^ 2) ^ ℓ)
    rw [integral_one_sub_sq_pow ℓ] at hr
    simpa using hr
  simp_rw [mul_pow, ← mul_assoc, intervalIntegral.integral_const_mul, hint]
  have h1 : (ℓ ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ℓ
  have h2 : (2 : ℂ) ^ ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast; rw [div_pow]; field_simp [h1, h2]

/-- Beta-integral power-series expansion for `Complex.besselKernelH`. -/
theorem hasSum_besselKernelH (Y z : ℂ) :
    HasSum (fun ℓ : ℕ ↦
        3 * iteratedDeriv (ℓ + 1) besselSubflowX Y / (((2 * ℓ + 3)‼ : ℕ) : ℂ) * z ^ ℓ)
      (besselKernelH Y z) := by
  obtain ⟨M, hM, hbound⟩ := summable_norm_besselSubflowDeriv_shift Y z
  have hsum := (intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun (ℓ : ℕ) (s : ℝ) ↦ (s : ℂ) ^ 2 *
      ((iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ)) * (z / 2 * (1 - (s : ℂ) ^ 2)) ^ ℓ))
    (f := fun s : ℝ ↦ (s : ℂ) ^ 2 * besselSubflowDeriv (Y + z / 2 * (1 - (s : ℂ) ^ 2)))
    (fun ℓ _ ↦ M * (1 / 2 : ℝ) ^ ℓ)
    (fun ℓ ↦ (by continuity : Continuous fun s : ℝ ↦ (s : ℂ) ^ 2 *
      ((iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ)) *
        (z / 2 * (1 - (s : ℂ) ^ 2)) ^ ℓ)).aestronglyMeasurable)
    (fun ℓ ↦ ae_of_all _ fun s hs ↦ by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hs
      have hs2 : ‖(s : ℂ) ^ 2‖ ≤ 1 := by
        rw [show (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg s)]
        exact pow_le_one₀ hs'.1 hs'.2
      have h1s : ‖1 - (s : ℂ) ^ 2‖ ≤ 1 := by
        rw [show 1 - (s : ℂ) ^ 2 = ((1 - s ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hs'.1 hs'.2))]
        linarith [sq_nonneg s]
      calc ‖(s : ℂ) ^ 2 * ((iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ)) *
              (z / 2 * (1 - (s : ℂ) ^ 2)) ^ ℓ)‖
          = ‖(s : ℂ) ^ 2‖ * (‖iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ) * (z / 2) ^ ℓ‖ *
              ‖1 - (s : ℂ) ^ 2‖ ^ ℓ) := by
            rw [norm_mul, mul_pow, ← mul_assoc, norm_mul, norm_pow (1 - (s : ℂ) ^ 2)]
        _ ≤ 1 * ((M * (1 / 2 : ℝ) ^ ℓ) * 1) :=
            mul_le_mul hs2
              (mul_le_mul (hbound ℓ) (pow_le_one₀ (norm_nonneg _) h1s) (by positivity)
                (by positivity))
              (by positivity) zero_le_one
        _ = M * (1 / 2 : ℝ) ^ ℓ := by ring)
    (ae_of_all _ fun _ _ ↦ summable_geometric_two.mul_left M)
    intervalIntegrable_const
    (ae_of_all _ fun s _ ↦ (hasSum_besselSubflowDeriv_shift Y _).mul_left _)).mul_left 3
  rw [← besselKernelH_def] at hsum
  refine hsum.congr_fun fun ℓ ↦ ?_
  have hint : ∫ s in (0 : ℝ)..1, (s : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2) ^ ℓ =
      ((2 ^ ℓ * ℓ ! : ℕ) : ℂ) / (((2 * ℓ + 3)‼ : ℕ) : ℂ) := by
    have hr := intervalIntegral.integral_ofReal (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ ↦ s ^ 2 * (1 - s ^ 2) ^ ℓ)
    rw [integral_sq_mul_one_sub_sq_pow ℓ] at hr
    simpa using hr
  have hrw : (fun s : ℝ ↦ (s : ℂ) ^ 2 *
      ((iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ)) * (z / 2 * (1 - (s : ℂ) ^ 2)) ^ ℓ)) =
      fun s : ℝ ↦ (iteratedDeriv (ℓ + 1) besselSubflowX Y / (ℓ ! : ℂ) * (z / 2) ^ ℓ) *
        ((s : ℂ) ^ 2 * (1 - (s : ℂ) ^ 2) ^ ℓ) := by ext s; rw [mul_pow]; ring
  rw [hrw, intervalIntegral.integral_const_mul, hint]
  have h1 : (ℓ ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ℓ
  have h2 : (2 : ℂ) ^ ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast; rw [div_pow]; field_simp [h1, h2]

end Complex

namespace Real

/-- Real Bessel kernel `K_Y(z) = ∫_0^1 a(Y + z/2 (1 - s^2)) ds`. -/
@[expose] def besselKernelK (Y z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))

/-- Unfolding formula for `Real.besselKernelK`. -/
lemma besselKernelK_def (Y z : ℝ) :
    besselKernelK Y z = ∫ s in (0 : ℝ)..1, besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2)) := rfl

/-- Real auxiliary kernel `H_Y(z) = 3 ∫_0^1 s^2 a(Y + z/2 (1 - s^2)) ds`. -/
@[expose] def besselKernelH (Y z : ℝ) : ℝ :=
  3 * ∫ s in (0 : ℝ)..1, s ^ 2 * besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))

/-- Unfolding formula for `Real.besselKernelH`. -/
lemma besselKernelH_def (Y z : ℝ) :
    besselKernelH Y z =
      3 * ∫ s in (0 : ℝ)..1, s ^ 2 * besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2)) := rfl

/-- Real-complex compatibility for `besselKernelK`. -/
theorem ofReal_besselKernelK (Y z : ℝ) :
    (besselKernelK Y z : ℂ) = Complex.besselKernelK Y z := by
  rw [besselKernelK_def, Complex.besselKernelK_def, ← intervalIntegral.integral_ofReal]
  congr 1; ext s; rw [ofReal_besselSubflowDeriv]; congr 1; push_cast; ring

/-- Real-complex compatibility for `besselKernelH`. -/
theorem ofReal_besselKernelH (Y z : ℝ) :
    (besselKernelH Y z : ℂ) = Complex.besselKernelH Y z := by
  rw [besselKernelH_def, Complex.besselKernelH_def, Complex.ofReal_mul,
    ← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_ofNat]; congr 2; ext s
  rw [Complex.ofReal_mul, ofReal_besselSubflowDeriv]
  congr 1
  · push_cast; rfl
  · congr 1; push_cast; ring

/-- Origin value `Real.besselKernelK Y 0 = a(Y)`. -/
@[simp] theorem besselKernelK_zero (Y : ℝ) : besselKernelK Y 0 = besselSubflowDeriv Y := by
  simp [besselKernelK_def]

/-- Origin value `Real.besselKernelH Y 0 = a(Y)`. -/
@[simp] theorem besselKernelH_zero (Y : ℝ) : besselKernelH Y 0 = besselSubflowDeriv Y := by
  rw [besselKernelH_def]
  simp_rw [zero_div, zero_mul, add_zero, intervalIntegral.integral_mul_const, integral_pow]
  norm_num; ring

private lemma contDiff_besselKernel_arg :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 + q.1.2 / 2 * (1 - q.2 ^ 2)) :=
  (contDiff_fst.comp contDiff_fst).add
    (((contDiff_snd.comp contDiff_fst).div_const 2).mul (contDiff_const.sub (contDiff_snd.pow 2)))

/-- Joint smoothness (`C^∞`) of `Real.besselKernelK` in `(Y, z)`. -/
theorem contDiff_besselKernelK : ContDiff ℝ ∞ (Function.uncurry besselKernelK) := by
  have h : Function.uncurry besselKernelK =
      fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, besselSubflowDeriv (p.1 + p.2 / 2 * (1 - s ^ 2)) := rfl
  rw [h]
  exact ContDiff.parametric_intervalIntegral
    (contDiff_besselSubflowDeriv.comp contDiff_besselKernel_arg)

/-- Joint smoothness (`C^∞`) of `Real.besselKernelH` in `(Y, z)`. -/
theorem contDiff_besselKernelH : ContDiff ℝ ∞ (Function.uncurry besselKernelH) := by
  have h : Function.uncurry besselKernelH =
      fun p : ℝ × ℝ ↦ 3 * ∫ s in (0 : ℝ)..1,
        s ^ 2 * besselSubflowDeriv (p.1 + p.2 / 2 * (1 - s ^ 2)) := rfl
  rw [h]
  exact ContDiff.const_smul (3 : ℝ) (ContDiff.parametric_intervalIntegral
    ((contDiff_snd.pow 2).mul (contDiff_besselSubflowDeriv.comp contDiff_besselKernel_arg)))

private lemma ofReal_iteratedDeriv_succ_besselSubflowX (n : ℕ) (y : ℝ) :
    ((iteratedDeriv (n + 1) Real.besselSubflowX y : ℝ) : ℂ) =
      iteratedDeriv (n + 1) Complex.besselSubflowX y := by
  rw [iteratedDeriv_succ_besselSubflowX, Complex.iteratedDeriv_succ_besselSubflowX,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    ← regularizedHGFun_ofReal n y]

/-- Beta-integral power-series expansion for `Real.besselKernelK`. -/
theorem hasSum_besselKernelK (Y z : ℝ) :
    HasSum (fun ℓ : ℕ ↦
        iteratedDeriv (ℓ + 1) besselSubflowX Y / (((2 * ℓ + 1)‼ : ℕ) : ℝ) * z ^ ℓ)
      (besselKernelK Y z) := by
  have h := Complex.hasSum_re (Complex.hasSum_besselKernelK Y z)
  rw [← ofReal_besselKernelK, Complex.ofReal_re] at h
  refine h.congr_fun fun ℓ ↦ ?_
  rw [← ofReal_iteratedDeriv_succ_besselSubflowX]
  have hc : Complex.ofReal (iteratedDeriv (ℓ + 1) Real.besselSubflowX Y /
      (((2 * ℓ + 1)‼ : ℕ) : ℝ) * z ^ ℓ) =
      Complex.ofReal (iteratedDeriv (ℓ + 1) Real.besselSubflowX Y) /
        (((2 * ℓ + 1)‼ : ℕ) : ℂ) * (z : ℂ) ^ ℓ := by
    push_cast; ring
  rw [← hc, Complex.ofReal_re]

/-- Beta-integral power-series expansion for `Real.besselKernelH`. -/
theorem hasSum_besselKernelH (Y z : ℝ) :
    HasSum (fun ℓ : ℕ ↦
        3 * iteratedDeriv (ℓ + 1) besselSubflowX Y / (((2 * ℓ + 3)‼ : ℕ) : ℝ) * z ^ ℓ)
      (besselKernelH Y z) := by
  have h := Complex.hasSum_re (Complex.hasSum_besselKernelH Y z)
  rw [← ofReal_besselKernelH, Complex.ofReal_re] at h
  refine h.congr_fun fun ℓ ↦ ?_
  rw [← ofReal_iteratedDeriv_succ_besselSubflowX]
  have hc : Complex.ofReal (3 * iteratedDeriv (ℓ + 1) Real.besselSubflowX Y /
      (((2 * ℓ + 3)‼ : ℕ) : ℝ) * z ^ ℓ) =
      3 * Complex.ofReal (iteratedDeriv (ℓ + 1) Real.besselSubflowX Y) /
        (((2 * ℓ + 3)‼ : ℕ) : ℂ) * (z : ℂ) ^ ℓ := by
    push_cast; ring
  rw [← hc, Complex.ofReal_re]

/-- Real differential relation `K_Y(z) = H_Y(z) + (2 / 3) * z * H_Y'(z)`. -/
theorem besselKernelK_eq_add_deriv_besselKernelH (Y z : ℝ) :
    besselKernelK Y z = besselKernelH Y z + (2 / 3) * z * deriv (besselKernelH Y) z := by
  have hC := Complex.besselKernelK_eq_add_deriv_besselKernelH Y z
  have hdC : HasDerivAt (Complex.besselKernelH Y) (deriv (Complex.besselKernelH Y) z) z :=
    (Complex.analyticAt_besselKernelH Y z).differentiableAt.hasDerivAt
  have hr : deriv (besselKernelH Y) z = (deriv (Complex.besselKernelH Y) z).re := by
    have hre : HasDerivAt (fun w : ℝ ↦ (Complex.besselKernelH (Y : ℂ) (w : ℂ)).re)
        (deriv (Complex.besselKernelH Y) z).re z :=
      (Complex.reCLM.hasFDerivAt.comp z hdC.comp_ofReal.hasFDerivAt).hasDerivAt.congr_deriv
        (by simp)
    rw [(hre.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp [← ofReal_besselKernelH])).deriv]
  have h0 := congr_arg Complex.re hC
  rw [← ofReal_besselKernelK, Complex.ofReal_re, Complex.add_re, ← ofReal_besselKernelH,
    Complex.ofReal_re] at h0
  rw [h0, hr]; congr 1
  rw [show (2 / 3 : ℂ) * (z : ℂ) = (((2 / 3 * z : ℝ) : ℂ)) by push_cast; ring, Complex.mul_re]
  simp

/-- Closed form `K_0(z) = sin(√(2z)) / √(2z)` for `z > 0`. -/
theorem besselKernelK_zero_eq_sin_div_sqrt {z : ℝ} (hz : 0 < z) :
    besselKernelK 0 z = sin (√(2 * z)) / √(2 * z) := by
  have hsin := (Real.hasSum_sin (√(2 * z))).div_const (√(2 * z))
  refine (hasSum_besselKernelK 0 z).unique (hsin.congr_fun fun ℓ ↦ ?_)
  rw [iteratedDeriv_succ_besselSubflowX_zero, Nat.factorial_eq_mul_doubleFactorial (2 * ℓ),
    Nat.doubleFactorial_two_mul ℓ, pow_add, pow_one, pow_mul, sq_sqrt (by positivity), mul_pow]
  push_cast
  have h1 : (ℓ ! : ℝ) ≠ 0 := by positivity
  have h2 : (((2 * ℓ + 1)‼ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.doubleFactorial_pos _ |>.ne'
  have h3 : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have h4 : √(2 * z) ≠ 0 := sqrt_ne_zero'.mpr (by positivity)
  field_simp [h1, h2, h3, h4]

/-- First root of `K_0`: `K_0(π² / 2) = 0`. -/
theorem besselKernelK_zero_pi_sq_div_two : besselKernelK 0 (π ^ 2 / 2) = 0 := by
  rw [besselKernelK_zero_eq_sin_div_sqrt (by positivity),
    show 2 * (π ^ 2 / 2) = π ^ 2 by ring, sqrt_sq pi_pos.le, sin_pi, zero_div]

/-- Positivity `K_0(z) > 0` for `z ∈ [0, π² / 2)`. -/
theorem besselKernelK_zero_pos_of_mem_Ico {z : ℝ} (hz0 : 0 ≤ z) (hz : z < π ^ 2 / 2) :
    0 < besselKernelK 0 z := by
  rcases hz0.eq_or_lt with rfl | hzp
  · simp
  rw [besselKernelK_zero_eq_sin_div_sqrt hzp]
  have hlt : √(2 * z) < π := by
    rw [← sqrt_sq pi_pos.le]; exact sqrt_lt_sqrt (by positivity) (by linarith)
  exact div_pos (sin_pos_of_pos_of_lt_pi (sqrt_pos.mpr (by positivity)) hlt)
    (sqrt_pos.mpr (by positivity))

/-- Positivity `K_Y(z) > 0` for `Y < y₀` and `z ≤ 0`. -/
theorem besselKernelK_pos_of_nonpos {Y z : ℝ} (hY : Y < besselSubflowCriticalY) (hz : z ≤ 0) :
    0 < besselKernelK Y z := by
  rw [besselKernelK_def]
  refine intervalIntegral.integral_pos zero_lt_one
    (contDiff_besselSubflowDeriv.continuous.comp (by continuity)).continuousOn
    (fun s hs ↦ (besselSubflowDeriv_pos_of_lt ?_).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, besselSubflowDeriv_pos_of_lt ?_⟩
  · have : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (pow_le_one₀ hs.1.le hs.2)
    nlinarith
  · nlinarith

/-- Partial derivative relation
`∂_Y K_Y(z) = 2 ∂_z K_Y(z) + (K_Y(z) - a(Y)) / z` for `z ≠ 0`. -/
theorem deriv_besselKernelK_fst (Y : ℝ) {z : ℝ} (hz : z ≠ 0) :
    deriv (fun y ↦ besselKernelK y z) Y =
      2 * deriv (besselKernelK Y) z + (besselKernelK Y z - besselSubflowDeriv Y) / z := by
  have hc := contDiff_besselSubflowDeriv.continuous
  have hdc : Continuous (deriv besselSubflowDeriv) :=
    contDiff_besselSubflowDeriv.continuous_deriv (by simp)
  have harg1 : Continuous (fun p : ℝ × ℝ ↦ p.1 + z / 2 * (1 - p.2 ^ 2)) := by fun_prop
  have harg2 : Continuous (fun p : ℝ × ℝ ↦ Y + p.1 / 2 * (1 - p.2 ^ 2)) := by fun_prop
  have hargS : Continuous (fun s : ℝ ↦ Y + z / 2 * (1 - s ^ 2)) := by fun_prop
  have hdY : HasDerivAt (fun y ↦ besselKernelK y z)
      (∫ s in (0 : ℝ)..1, deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))) Y := by
    refine (hasDerivAt_intervalIntegral_zero_one
      (fun w s ↦ besselSubflowDeriv (w + z / 2 * (1 - s ^ 2)))
      (fun w s ↦ deriv besselSubflowDeriv (w + z / 2 * (1 - s ^ 2))) Y
      (hc.comp harg1) (hdc.comp harg1) fun w t _ ↦ ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (besselKernelK_def w z).symm)
    exact ((analyticAt_besselSubflowDeriv _).differentiableAt.hasDerivAt.comp w
      ((hasDerivAt_id' w).add_const (z / 2 * (1 - t ^ 2)))).congr_deriv (mul_one _)
  have hdz : HasDerivAt (besselKernelK Y)
      (∫ s in (0 : ℝ)..1, ((1 - s ^ 2) / 2) *
        deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))) z := by
    refine (hasDerivAt_intervalIntegral_zero_one
      (fun w s ↦ besselSubflowDeriv (Y + w / 2 * (1 - s ^ 2)))
      (fun w s ↦ ((1 - s ^ 2) / 2) * deriv besselSubflowDeriv (Y + w / 2 * (1 - s ^ 2))) z
      (hc.comp harg2)
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 - p.2 ^ 2) / 2).mul (hdc.comp harg2))
      fun w t _ ↦ ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (besselKernelK_def Y w).symm)
    have hlin : HasDerivAt (fun u : ℝ ↦ Y + u / 2 * (1 - t ^ 2)) ((1 - t ^ 2) / 2) w := by
      refine ((((hasDerivAt_id' w).div_const 2).mul_const (1 - t ^ 2)).const_add Y).congr_deriv ?_
      ring
    exact ((analyticAt_besselSubflowDeriv _).differentiableAt.hasDerivAt.comp w
      hlin).congr_deriv (mul_comm _ _)
  have hd_ibp (s : ℝ) (_ : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ t * besselSubflowDeriv (Y + z / 2 * (1 - t ^ 2)))
        (besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2)) -
          z * s ^ 2 * deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))) s := by
    have harg : HasDerivAt (fun t : ℝ ↦ Y + z / 2 * (1 - t ^ 2)) (-z * s) s := by
      refine ((((hasDerivAt_id' s).fun_pow 2).const_sub (1 : ℝ)).const_mul
        (z / 2) |>.const_add Y).congr_deriv ?_
      ring
    refine ((hasDerivAt_id' s).mul
      ((analyticAt_besselSubflowDeriv _).differentiableAt.hasDerivAt.comp s harg)).congr_deriv ?_
    simp only [Function.comp_apply]; ring
  have h1c : Continuous (fun s : ℝ ↦ besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))) :=
    hc.comp hargS
  have h2c : Continuous (fun s : ℝ ↦
      z * s ^ 2 * deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))) :=
    (by fun_prop : Continuous fun s : ℝ ↦ z * s ^ 2).mul (hdc.comp hargS)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ibp
    ((h1c.sub h2c).intervalIntegrable _ _)
  norm_num at hint
  rw [intervalIntegral.integral_sub (h1c.intervalIntegrable _ _) (h2c.intervalIntegrable _ _),
    ← besselKernelK_def] at hint
  have hs2 : z * ∫ s in (0 : ℝ)..1, s ^ 2 * deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2)) =
      besselKernelK Y z - besselSubflowDeriv Y := by
    have hr : (fun s : ℝ ↦ z * s ^ 2 * deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))) =
        fun s : ℝ ↦ z * (s ^ 2 * deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))) := by
      ext s; ring
    rw [hr, intervalIntegral.integral_const_mul] at hint
    linarith
  rw [hdY.deriv, hdz.deriv]
  have hsplit : (∫ s in (0 : ℝ)..1, deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))) -
      2 * ∫ s in (0 : ℝ)..1, ((1 - s ^ 2) / 2) *
        deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2)) =
      ∫ s in (0 : ℝ)..1, s ^ 2 * deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2)) := by
    have ha : IntervalIntegrable
        (fun s : ℝ ↦ deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2))) volume 0 1 :=
      (hdc.comp hargS).intervalIntegrable _ _
    have hb : IntervalIntegrable
        (fun s : ℝ ↦ 2 * (((1 - s ^ 2) / 2) *
          deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2)))) volume 0 1 :=
      ((by fun_prop : Continuous fun s : ℝ ↦ 2 * ((1 - s ^ 2) / 2)).mul (hdc.comp hargS)
        |>.congr fun s ↦ by dsimp; ring).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ha hb]
    congr 1; ext s; ring
  have hdiv : ∫ s in (0 : ℝ)..1, s ^ 2 * deriv besselSubflowDeriv (Y + z / 2 * (1 - s ^ 2)) =
      (besselKernelK Y z - besselSubflowDeriv Y) / z := (eq_div_iff hz).mpr (by linarith)
  linarith [hsplit, hdiv]

end Real

end
