module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Karhunen–Loève Smooth Brownian Bridges

This module formalizes the Karhunen–Loève sine-series representation of the Brownian bridge on an
interval of duration `ΔT > 0`, together with its pathwise smooth finite-mode truncations, exact
covariance kernel identity via Bernoulli Fourier series, and quantitative $L^2$/$L^1$ truncation
error bounds under the canonical i.i.d. standard Gaussian sequence measure:

1. **Pathwise truncated Karhunen–Loève Brownian bridge (`ProbabilityTheory.klBridgeTerm`,
   `ProbabilityTheory.klBridgePartial`, `ProbabilityTheory.klSmoothBridge`,
   `ProbabilityTheory.klBridgeDeriv`, `ProbabilityTheory.klSmoothBridgeDeriv`)**:
   finite-mode sine expansions on `[0, ΔT]` and affine-shifted bridges on `[t₀, t₀ + ΔT]` from `Y₀`
   to `Y₁`, with exact endpoint pinning, `ContDiff ℝ ⊤` smoothness, exact derivatives `HasDerivAt`
   and `deriv`, and `L²([0, ΔT])` orthogonality of the sine eigenmodes
   `sin ((j + 1) * π * t / ΔT)` with squared norm `ΔT / 2`.
2. **Exact Karhunen–Loève covariance kernel identity**:
   for every `ΔT > 0` and `s, t ∈ [0, ΔT]`, `klKernelTerm ΔT s t` has exact sum
   `min s t - s * t / ΔT` (derived from `Real.two_mul_sin_mul_sin` and
   `hasSum_one_div_nat_pow_mul_cos` at `k = 1`), yielding the variance identity `t * (1 - t / ΔT)`
   at `s = t`.
3. **Canonical i.i.d. Gaussian sequence space and quantitative $L^2$/$L^1$ truncation bounds
   (`ProbabilityTheory.klStdGaussianMeasure`, `ProbabilityTheory.klTailVariance`,
   `ProbabilityTheory.klBridgePartialLp`, `ProbabilityTheory.klBridgeLimitLp`,
   `ProbabilityTheory.klBridgeLimit`)**:
   under `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)`, the truncated bridge has zero mean
   and exact mode-sum variance, the increments between levels `J₁ ≤ J₂` have exact $L^2$ error,
   the sequence converges in $L^2$ to the canonical bridge limit `klBridgeLimit ΔT t` with exact
   covariance `min s t - s * t / ΔT`, and for `0 < J` the tail satisfies the explicit quantitative
   bounds `∑' k, 1 / (J + k + 1) ^ 2 ≤ 1 / J`,
   `∫ ω, (klBridgeLimit ΔT t ω - klBridgePartial ΔT J ω t) ^ 2 ∂P ≤ 2 * ΔT / (π ^ 2 * J)`, and
   `∫ ω, |klBridgeLimit ΔT t ω - klBridgePartial ΔT J ω t| ∂P ≤ √(2 * ΔT / (π ^ 2 * J))`.

## Main declarations

* `ProbabilityTheory.klBridgeTerm`, `ProbabilityTheory.klBridgeTerm_def`,
  `ProbabilityTheory.klBridgePartial`, `ProbabilityTheory.klBridgePartial_def`,
  `ProbabilityTheory.klBridgePartial_zero_modes`,
  `ProbabilityTheory.klBridgePartial_zero`, `ProbabilityTheory.klBridgePartial_self`,
  `ProbabilityTheory.klSmoothBridge`, `ProbabilityTheory.klSmoothBridge_def`,
  `ProbabilityTheory.klSmoothBridge_left`, `ProbabilityTheory.klSmoothBridge_right`.
* `ProbabilityTheory.klBridgeDeriv`, `ProbabilityTheory.klBridgeDeriv_def`,
  `ProbabilityTheory.klSmoothBridgeDeriv`, `ProbabilityTheory.klSmoothBridgeDeriv_def`,
  `ProbabilityTheory.hasDerivAt_klBridgePartial`, `ProbabilityTheory.deriv_klBridgePartial`,
  `ProbabilityTheory.hasDerivAt_klSmoothBridge`, `ProbabilityTheory.deriv_klSmoothBridge`,
  `ProbabilityTheory.contDiff_klBridgePartial`, `ProbabilityTheory.contDiff_klSmoothBridge`.
* `ProbabilityTheory.integral_sin_klMode_mul_sin_klMode_of_ne`,
  `ProbabilityTheory.integral_sin_klMode_sq`.
* `ProbabilityTheory.klKernelTerm`, `ProbabilityTheory.klKernelTerm_def`,
  `ProbabilityTheory.hasSum_klKernelTerm`, `ProbabilityTheory.tsum_klKernelTerm`,
  `ProbabilityTheory.hasSum_klKernelTerm_diag`, `ProbabilityTheory.tsum_klKernelTerm_diag`.
* `ProbabilityTheory.klStdGaussianMeasure`, `ProbabilityTheory.klStdGaussianMeasure_def`,
  `ProbabilityTheory.klTailVariance`, `ProbabilityTheory.klTailVariance_def`,
  `ProbabilityTheory.tsum_one_div_add_sq_le_inv`, `ProbabilityTheory.klTailVariance_le`.
* `ProbabilityTheory.integral_klBridgePartial`, `ProbabilityTheory.integral_klBridgePartial_mul`,
  `ProbabilityTheory.integral_klBridgePartial_sq`,
  `ProbabilityTheory.integral_klBridgePartial_sub_sq`,
  `ProbabilityTheory.integral_klBridgePartial_sub_sq_le`.
* `ProbabilityTheory.klBridgePartialLp`, `ProbabilityTheory.klBridgePartialLp_def`,
  `ProbabilityTheory.klBridgeLimitLp`, `ProbabilityTheory.klBridgeLimit`,
  `ProbabilityTheory.klBridgeLimit_def`,
  `ProbabilityTheory.tendsto_klBridgePartialLp_klBridgeLimitLp`,
  `ProbabilityTheory.integral_klBridgeLimit`,
  `ProbabilityTheory.integral_klBridgeLimit_mul`,
  `ProbabilityTheory.covariance_klBridgeLimit`,
  `ProbabilityTheory.integral_klBridgeLimit_sub_klBridgePartial_sq`,
  `ProbabilityTheory.integral_klBridgeLimit_sub_klBridgePartial_sq_le`,
  `ProbabilityTheory.integral_abs_klBridgeLimit_sub_klBridgePartial_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Real
open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory

/-! ### Pathwise truncated Karhunen–Loève Brownian bridges and smooth calculus -/

section PathwiseBridge

/-- The `j`-th Karhunen–Loève sine-mode contribution
`(√(2 * ΔT) / π) * (sin ((j + 1) * π * t / ΔT) / (j + 1)) * η j` for a bridge of horizon `ΔT`. -/
def klBridgeTerm (ΔT : ℝ) (η : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (√(2 * ΔT) / π) * (sin (((j : ℝ) + 1) * π * t / ΔT) / ((j : ℝ) + 1)) * η j

/-- Definitional unfolding of `klBridgeTerm`. -/
theorem klBridgeTerm_def (ΔT : ℝ) (η : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    klBridgeTerm ΔT η j t =
      (√(2 * ΔT) / π) * (sin (((j : ℝ) + 1) * π * t / ΔT) / ((j : ℝ) + 1)) * η j := by
  rfl

/-- The `J`-mode truncated Karhunen–Loève Brownian bridge on `[0, ΔT]` driven by
coefficients `η`. -/
def klBridgePartial (ΔT : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) : ℝ :=
  (√(2 * ΔT) / π) *
    ∑ j ∈ Finset.range J, sin (((j : ℝ) + 1) * π * t / ΔT) / ((j : ℝ) + 1) * η j

/-- Definitional unfolding of `klBridgePartial`. -/
theorem klBridgePartial_def (ΔT : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) :
    klBridgePartial ΔT J η t =
      (√(2 * ΔT) / π) *
        ∑ j ∈ Finset.range J, sin (((j : ℝ) + 1) * π * t / ΔT) / ((j : ℝ) + 1) * η j := by
  rfl

/-- `klBridgePartial` expressed as the finite sum of `klBridgeTerm` over `Finset.range J`. -/
theorem klBridgePartial_eq_sum_klBridgeTerm (ΔT : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) :
    klBridgePartial ΔT J η t = ∑ j ∈ Finset.range J, klBridgeTerm ΔT η j t := by
  rw [klBridgePartial_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [klBridgeTerm_def]; ring

/-- With `J = 0` modes, `klBridgePartial` vanishes identically. -/
@[simp, grind =]
theorem klBridgePartial_zero_modes (ΔT : ℝ) (η : ℕ → ℝ) (t : ℝ) :
    klBridgePartial ΔT 0 η t = 0 := by
  simp [klBridgePartial_def]

/-- Mode-increment recurrence for `klBridgePartial`. -/
@[simp, grind =]
theorem klBridgePartial_succ (ΔT : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) :
    klBridgePartial ΔT (J + 1) η t = klBridgePartial ΔT J η t + klBridgeTerm ΔT η J t := by
  simp only [klBridgePartial_eq_sum_klBridgeTerm, Finset.sum_range_succ]

/-- At the left endpoint `t = 0`, `klBridgePartial` vanishes identically. -/
@[simp, grind =]
theorem klBridgePartial_zero (ΔT : ℝ) (J : ℕ) (η : ℕ → ℝ) :
    klBridgePartial ΔT J η 0 = 0 := by
  simp [klBridgePartial_def]

/-- At the right endpoint `t = ΔT` (for `ΔT ≠ 0`), `klBridgePartial` vanishes identically. -/
@[simp, grind =]
theorem klBridgePartial_self {ΔT : ℝ} (hΔT : ΔT ≠ 0) (J : ℕ) (η : ℕ → ℝ) :
    klBridgePartial ΔT J η ΔT = 0 := by
  rw [klBridgePartial_def]
  have hsum :
      ∑ j ∈ Finset.range J, sin (((j : ℝ) + 1) * π * ΔT / ΔT) / ((j : ℝ) + 1) * η j = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [mul_div_cancel_right₀ _ hΔT]
    have hsin : sin (((j : ℝ) + 1) * π) = 0 := by
      rw [show ((j : ℝ) + 1) * π = ((j + 1 : ℕ) : ℝ) * π by push_cast; ring]
      exact sin_nat_mul_pi (j + 1)
    simp [hsin]
  rw [hsum, mul_zero]

/-- **Smooth endpoint-pinned Karhunen–Loève Brownian bridge** on `[t₀, t₀ + ΔT]` from `Y₀` to `Y₁`
using `J` sine modes with coefficients `η`. -/
def klSmoothBridge (t₀ ΔT Y₀ Y₁ : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) : ℝ :=
  Y₀ + ((t - t₀) / ΔT) * (Y₁ - Y₀) + klBridgePartial ΔT J η (t - t₀)

/-- Definitional unfolding of `klSmoothBridge`. -/
theorem klSmoothBridge_def (t₀ ΔT Y₀ Y₁ : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) :
    klSmoothBridge t₀ ΔT Y₀ Y₁ J η t =
      Y₀ + ((t - t₀) / ΔT) * (Y₁ - Y₀) + klBridgePartial ΔT J η (t - t₀) := by
  rfl

/-- At the left endpoint `t = t₀`, `klSmoothBridge` evaluates to `Y₀`. -/
@[simp, grind =]
theorem klSmoothBridge_left (t₀ ΔT Y₀ Y₁ : ℝ) (J : ℕ) (η : ℕ → ℝ) :
    klSmoothBridge t₀ ΔT Y₀ Y₁ J η t₀ = Y₀ := by
  simp [klSmoothBridge_def]

/-- At the right endpoint `t = t₀ + ΔT` (with `ΔT ≠ 0`), `klSmoothBridge` evaluates to `Y₁`. -/
@[simp, grind =]
theorem klSmoothBridge_right {ΔT : ℝ} (hΔT : ΔT ≠ 0) (t₀ Y₀ Y₁ : ℝ) (J : ℕ) (η : ℕ → ℝ) :
    klSmoothBridge t₀ ΔT Y₀ Y₁ J η (t₀ + ΔT) = Y₁ := by
  rw [klSmoothBridge_def, add_sub_cancel_left, div_self hΔT, one_mul,
    klBridgePartial_self hΔT, add_zero]
  ring

/-- Exact time derivative of the `J`-mode truncated Karhunen–Loève bridge on `[0, ΔT]`:
`√(2 / ΔT) * ∑ j ∈ Finset.range J, cos ((j + 1) * π * t / ΔT) * η j`. -/
def klBridgeDeriv (ΔT : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) : ℝ :=
  √(2 / ΔT) * ∑ j ∈ Finset.range J, cos (((j : ℝ) + 1) * π * t / ΔT) * η j

/-- Definitional unfolding of `klBridgeDeriv`. -/
theorem klBridgeDeriv_def (ΔT : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) :
    klBridgeDeriv ΔT J η t =
      √(2 / ΔT) * ∑ j ∈ Finset.range J, cos (((j : ℝ) + 1) * π * t / ΔT) * η j := by
  rfl

/-- Exact time derivative of `klSmoothBridge t₀ ΔT Y₀ Y₁ J η` at time `t`. -/
def klSmoothBridgeDeriv (t₀ ΔT Y₀ Y₁ : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) : ℝ :=
  (Y₁ - Y₀) / ΔT + klBridgeDeriv ΔT J η (t - t₀)

/-- Definitional unfolding of `klSmoothBridgeDeriv`. -/
theorem klSmoothBridgeDeriv_def (t₀ ΔT Y₀ Y₁ : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) :
    klSmoothBridgeDeriv t₀ ΔT Y₀ Y₁ J η t =
      (Y₁ - Y₀) / ΔT + klBridgeDeriv ΔT J η (t - t₀) := by
  rfl

/-- For `0 < ΔT`, the derivative of `klBridgePartial ΔT J η` at any `t : ℝ` is
`klBridgeDeriv ΔT J η t`. -/
theorem hasDerivAt_klBridgePartial {ΔT : ℝ} (hΔT : 0 < ΔT) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (klBridgePartial ΔT J η) (klBridgeDeriv ΔT J η t) t := by
  have hpi : π ≠ 0 := pi_ne_zero
  have hΔT_ne : ΔT ≠ 0 := hΔT.ne'
  have hsqrt : √(2 * ΔT) / ΔT = √(2 / ΔT) := by
    rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2), sqrt_div (by positivity : (0 : ℝ) ≤ 2)]
    have hsq : √ΔT ≠ 0 := (sqrt_pos.mpr hΔT).ne'
    field_simp [hsq, hΔT_ne]; rw [sq_sqrt hΔT.le]
  have hterm : ∀ j ∈ Finset.range J,
      HasDerivAt (fun s : ℝ ↦ sin (((j : ℝ) + 1) * π * s / ΔT) / ((j : ℝ) + 1) * η j)
        ((π / ΔT) * (cos (((j : ℝ) + 1) * π * t / ΔT) * η j)) t := by
    intro j _
    have hj_ne : (j : ℝ) + 1 ≠ 0 := by positivity
    have hlin : HasDerivAt (fun s : ℝ ↦ (((j : ℝ) + 1) * π / ΔT) * s)
        (((j : ℝ) + 1) * π / ΔT) t := by
      simpa using (hasDerivAt_id t).const_mul (((j : ℝ) + 1) * π / ΔT)
    have hsin : HasDerivAt (fun s : ℝ ↦ sin (((j : ℝ) + 1) * π * s / ΔT))
        (cos (((j : ℝ) + 1) * π * t / ΔT) * (((j : ℝ) + 1) * π / ΔT)) t := by
      have harg : (fun s : ℝ ↦ sin (((j : ℝ) + 1) * π * s / ΔT)) =
          fun s : ℝ ↦ sin ((((j : ℝ) + 1) * π / ΔT) * s) := by ext s; congr 1; ring
      rw [harg]
      exact ((hasDerivAt_sin _).comp t hlin).congr_deriv (by congr 2; ring)
    exact ((hsin.div_const ((j : ℝ) + 1)).mul_const (η j)).congr_deriv
      (by field_simp [hj_ne, hΔT_ne])
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ j ∈ Finset.range J, sin (((j : ℝ) + 1) * π * s / ΔT) / ((j : ℝ) + 1) * η j)
      (∑ j ∈ Finset.range J, (π / ΔT) * (cos (((j : ℝ) + 1) * π * t / ΔT) * η j)) t := by
    simpa using HasDerivAt.fun_sum hterm
  have hcoef : (√(2 * ΔT) / π) * (π / ΔT) = √(2 / ΔT) := by rw [← hsqrt]; field_simp [hpi, hΔT_ne]
  refine (hsum.const_mul (√(2 * ΔT) / π)).congr_deriv ?_
  rw [klBridgeDeriv_def, ← Finset.mul_sum, ← mul_assoc, hcoef]

/-- Pointwise `deriv` formula for `klBridgePartial` when `0 < ΔT`. -/
@[simp]
theorem deriv_klBridgePartial {ΔT : ℝ} (hΔT : 0 < ΔT) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) :
    deriv (klBridgePartial ΔT J η) t = klBridgeDeriv ΔT J η t :=
  (hasDerivAt_klBridgePartial hΔT J η t).deriv

/-- For `0 < ΔT`, the derivative of `klSmoothBridge t₀ ΔT Y₀ Y₁ J η` at any `t : ℝ` is
`klSmoothBridgeDeriv t₀ ΔT Y₀ Y₁ J η t`. -/
theorem hasDerivAt_klSmoothBridge {ΔT : ℝ} (hΔT : 0 < ΔT) (t₀ Y₀ Y₁ : ℝ) (J : ℕ) (η : ℕ → ℝ)
    (t : ℝ) :
    HasDerivAt (klSmoothBridge t₀ ΔT Y₀ Y₁ J η) (klSmoothBridgeDeriv t₀ ΔT Y₀ Y₁ J η t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Y₀ + ((s - t₀) / ΔT) * (Y₁ - Y₀)) ((Y₁ - Y₀) / ΔT) t := by
    exact ((((hasDerivAt_id' t).sub_const t₀).div_const ΔT).mul_const (Y₁ - Y₀)).const_add Y₀
      |>.congr_deriv (by ring)
  have hpart : HasDerivAt (fun s : ℝ ↦ klBridgePartial ΔT J η (s - t₀))
      (klBridgeDeriv ΔT J η (t - t₀)) t := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_klBridgePartial hΔT J η (t - t₀)).comp t ((hasDerivAt_id' t).sub_const t₀)
  exact hlin.add hpart

/-- Pointwise `deriv` formula for `klSmoothBridge` when `0 < ΔT`. -/
@[simp]
theorem deriv_klSmoothBridge {ΔT : ℝ} (hΔT : 0 < ΔT) (t₀ Y₀ Y₁ : ℝ) (J : ℕ) (η : ℕ → ℝ) (t : ℝ) :
    deriv (klSmoothBridge t₀ ΔT Y₀ Y₁ J η) t = klSmoothBridgeDeriv t₀ ΔT Y₀ Y₁ J η t :=
  (hasDerivAt_klSmoothBridge hΔT t₀ Y₀ Y₁ J η t).deriv

/-- Every finite-mode truncation `klBridgePartial ΔT J η` is `C^∞` on `ℝ`. -/
theorem contDiff_klBridgePartial (ΔT : ℝ) (J : ℕ) (η : ℕ → ℝ) :
    ContDiff ℝ ⊤ (klBridgePartial ΔT J η) := by
  unfold klBridgePartial
  refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
  have harg : ContDiff ℝ ⊤ (fun t : ℝ ↦ ((j : ℝ) + 1) * π * t / ΔT) :=
    (contDiff_const.mul contDiff_id).div_const ΔT
  exact ((contDiff_sin.comp harg).div_const ((j : ℝ) + 1)).mul contDiff_const

/-- Every finite-mode smooth bridge `klSmoothBridge t₀ ΔT Y₀ Y₁ J η` is `C^∞` on `ℝ`. -/
theorem contDiff_klSmoothBridge (t₀ ΔT Y₀ Y₁ : ℝ) (J : ℕ) (η : ℕ → ℝ) :
    ContDiff ℝ ⊤ (klSmoothBridge t₀ ΔT Y₀ Y₁ J η) := by
  unfold klSmoothBridge
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ Y₀ + ((t - t₀) / ΔT) * (Y₁ - Y₀)) :=
    contDiff_const.add (((contDiff_id.sub contDiff_const).div_const ΔT).mul contDiff_const)
  exact hlin.add ((contDiff_klBridgePartial ΔT J η).comp (contDiff_id.sub contDiff_const))

private lemma intervalIntegral_cos_int_mul_pi_div {ΔT : ℝ} (hΔT : ΔT ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..ΔT, cos ((m : ℝ) * π * t / ΔT) = 0 := by
  have hc : (m : ℝ) * π / ΔT ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) pi_ne_zero) hΔT
  have hrew : (fun t : ℝ ↦ cos ((m : ℝ) * π * t / ΔT)) =
      fun t : ℝ ↦ cos (((m : ℝ) * π / ΔT) * t) := by ext t; ring_nf
  rw [hrew, intervalIntegral.integral_comp_mul_left (fun x ↦ cos x) hc, integral_cos,
    div_mul_cancel₀ _ hΔT, mul_zero, sin_zero, sin_int_mul_pi, sub_self, smul_zero]

/-- **`L²([0, ΔT])` orthogonality of distinct Karhunen–Loève sine eigenmodes**: for `ΔT ≠ 0` and
`j ≠ k`, `∫ t in 0..ΔT, sin ((j + 1) * π * t / ΔT) * sin ((k + 1) * π * t / ΔT) = 0`. -/
theorem integral_sin_klMode_mul_sin_klMode_of_ne {ΔT : ℝ} (hΔT : ΔT ≠ 0) {j k : ℕ} (hjk : j ≠ k) :
    ∫ t in (0 : ℝ)..ΔT,
      sin (((j : ℝ) + 1) * π * t / ΔT) * sin (((k : ℝ) + 1) * π * t / ΔT) = 0 := by
  have hrew : ∀ t : ℝ,
      sin (((j : ℝ) + 1) * π * t / ΔT) * sin (((k : ℝ) + 1) * π * t / ΔT) =
        (1 / 2 : ℝ) * (cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * π * t / ΔT) -
          cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * π * t / ΔT)) := by
    intro t
    have hprod := two_mul_sin_mul_sin (((j : ℝ) + 1) * π * t / ΔT) (((k : ℝ) + 1) * π * t / ΔT)
    have hsub : ((j : ℝ) + 1) * π * t / ΔT - ((k : ℝ) + 1) * π * t / ΔT =
        (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * π * t / ΔT := by push_cast; ring
    have hadd : ((j : ℝ) + 1) * π * t / ΔT + ((k : ℝ) + 1) * π * t / ΔT =
        (((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * π * t / ΔT := by push_cast; ring
    rw [hsub, hadd] at hprod; linarith
  simp_rw [hrew]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * π * t / ΔT))
      volume 0 ΔT :=
    (continuous_cos.comp (by fun_prop : Continuous fun t : ℝ ↦
      ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * π * t / ΔT))).intervalIntegrable _ _
  have hint2 :
      IntervalIntegrable (fun t : ℝ ↦ cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * π * t / ΔT))
        volume 0 ΔT :=
    (continuous_cos.comp (by fun_prop : Continuous fun t : ℝ ↦
      ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * π * t / ΔT))).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral_cos_int_mul_pi_div hΔT (by omega),
    intervalIntegral_cos_int_mul_pi_div hΔT (by omega), sub_self, mul_zero]

/-- **Exact `L²([0, ΔT])` squared norm of each Karhunen–Loève sine eigenmode**: for `ΔT ≠ 0` and
every `j : ℕ`, `∫ t in 0..ΔT, sin ((j + 1) * π * t / ΔT) ^ 2 = ΔT / 2`. -/
theorem integral_sin_klMode_sq {ΔT : ℝ} (hΔT : ΔT ≠ 0) (j : ℕ) :
    ∫ t in (0 : ℝ)..ΔT, sin (((j : ℝ) + 1) * π * t / ΔT) ^ 2 = ΔT / 2 := by
  have hrew : ∀ t : ℝ,
      sin (((j : ℝ) + 1) * π * t / ΔT) ^ 2 =
        (1 / 2 : ℝ) * (1 - cos ((((2 * j + 2 : ℕ) : ℤ) : ℝ) * π * t / ΔT)) := by
    intro t
    have hprod := two_mul_sin_mul_sin (((j : ℝ) + 1) * π * t / ΔT) (((j : ℝ) + 1) * π * t / ΔT)
    have hadd : ((j : ℝ) + 1) * π * t / ΔT + ((j : ℝ) + 1) * π * t / ΔT =
        (((2 * j + 2 : ℕ) : ℤ) : ℝ) * π * t / ΔT := by push_cast; ring
    rw [sub_self, cos_zero, hadd] at hprod
    linarith [sq (sin (((j : ℝ) + 1) * π * t / ΔT))]
  simp_rw [hrew]
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ cos ((((2 * j + 2 : ℕ) : ℤ) : ℝ) * π * t / ΔT))
        volume 0 ΔT :=
    (continuous_cos.comp (by fun_prop : Continuous fun t : ℝ ↦
      ((((2 * j + 2 : ℕ) : ℤ) : ℝ) * π * t / ΔT))).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral_cos_int_mul_pi_div hΔT (by omega : ((2 * j + 2 : ℕ) : ℤ) ≠ 0), sub_zero]
  ring

end PathwiseBridge

/-! ### Exact Karhunen–Loève covariance kernel identity -/

section CovarianceKernel

/-- The `j`-th term of the Karhunen–Loève covariance expansion for a Brownian bridge on `[0, ΔT]`:
`(2 * ΔT / π ^ 2) * (sin ((j + 1) * π * s / ΔT) * sin ((j + 1) * π * t / ΔT) / (j + 1) ^ 2)`. -/
def klKernelTerm (ΔT s t : ℝ) (j : ℕ) : ℝ :=
  (2 * ΔT / π ^ 2) *
    (sin (((j : ℝ) + 1) * π * s / ΔT) * sin (((j : ℝ) + 1) * π * t / ΔT) / ((j : ℝ) + 1) ^ 2)

/-- Definitional unfolding of `klKernelTerm`. -/
theorem klKernelTerm_def (ΔT s t : ℝ) (j : ℕ) :
    klKernelTerm ΔT s t j =
      (2 * ΔT / π ^ 2) *
        (sin (((j : ℝ) + 1) * π * s / ΔT) * sin (((j : ℝ) + 1) * π * t / ΔT) /
          ((j : ℝ) + 1) ^ 2) := by
  rfl

/-- Symmetry of `klKernelTerm` in `(s, t)`. -/
theorem klKernelTerm_comm (ΔT s t : ℝ) (j : ℕ) :
    klKernelTerm ΔT s t j = klKernelTerm ΔT t s j := by
  simp only [klKernelTerm_def, mul_comm (sin (((j : ℝ) + 1) * π * s / ΔT))]

/-- Nonnegativity of diagonal kernel terms when `0 ≤ ΔT`. -/
theorem klKernelTerm_diag_nonneg {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (t : ℝ) (j : ℕ) :
    0 ≤ klKernelTerm ΔT t t j := by
  rw [klKernelTerm_def, ← sq]; positivity

private lemma summable_one_div_add_sq (J : ℕ) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (((J : ℝ) + (k : ℝ) + 1) ^ 2)) := by
  have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (J + 1)).mpr hp).congr
    fun k ↦ ?_
  push_cast; ring_nf

private lemma hasSum_cos_two_pi_div_succ_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ cos (2 * π * ((j : ℝ) + 1) * x) / ((j : ℝ) + 1) ^ 2)
      (π ^ 2 * (x ^ 2 - x + 6⁻¹)) := by
  have hcos := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hval : (-1 : ℝ) ^ (1 + 1) * (2 * π) ^ (2 * 1) / 2 / (Nat.factorial (2 * 1) : ℝ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x =
      π ^ 2 * (x ^ 2 - x + 6⁻¹) := by
    have hb2 : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x =
        x ^ 2 - x + 6⁻¹ := bernoulliFun_two x
    rw [show (2 * 1 : ℕ) = 2 by rfl, hb2]
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac]; ring
  rw [hval] at hcos
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      1 / (n : ℝ) ^ (2 * 1) * cos (2 * π * (n : ℝ) * x)) 1).mpr hcos
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_one, zero_pow (by decide : 2 ≠ 0),
    div_zero, zero_mul, sub_zero] at hshift
  exact hshift.congr_fun fun j ↦ by push_cast; ring

/-- **Exact Karhunen–Loève covariance kernel identity for the Brownian bridge**: for `0 < ΔT` and
`s, t ∈ [0, ΔT]`, `HasSum (klKernelTerm ΔT s t) (min s t - s * t / ΔT)`. -/
theorem hasSum_klKernelTerm {ΔT s t : ℝ} (hΔT : 0 < ΔT)
    (hs0 : 0 ≤ s) (hsT : s ≤ ΔT) (ht0 : 0 ≤ t) (htT : t ≤ ΔT) :
    HasSum (klKernelTerm ΔT s t) (min s t - s * t / ΔT) := by
  have hΔT_ne : ΔT ≠ 0 := hΔT.ne'
  have hpi_ne : π ≠ 0 := pi_ne_zero
  let x₁ : ℝ := |s - t| / (2 * ΔT)
  let x₂ : ℝ := (s + t) / (2 * ΔT)
  have hx₁ : x₁ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (abs_nonneg _) (by positivity),
    (div_le_one (by positivity)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
  have hx₂ : x₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have hdiff := ((hasSum_cos_two_pi_div_succ_sq hx₁).sub
    (hasSum_cos_two_pi_div_succ_sq hx₂)).mul_left (ΔT / π ^ 2)
  have hsum_val :
      (ΔT / π ^ 2) * (π ^ 2 * (x₁ ^ 2 - x₁ + 6⁻¹) - π ^ 2 * (x₂ ^ 2 - x₂ + 6⁻¹)) =
        min s t - s * t / ΔT := by
    have hcancel :
        (ΔT / π ^ 2) * (π ^ 2 * (x₁ ^ 2 - x₁ + 6⁻¹) - π ^ 2 * (x₂ ^ 2 - x₂ + 6⁻¹)) =
          ΔT * ((x₁ ^ 2 - x₂ ^ 2) + (x₂ - x₁)) := by field_simp [hpi_ne]; ring
    have hsq : x₁ ^ 2 - x₂ ^ 2 = -(s * t) / ΔT ^ 2 := by
      dsimp only [x₁, x₂]; rw [div_pow, div_pow, sq_abs]; field_simp [hΔT_ne]; ring
    have hlin : x₂ - x₁ = min s t / ΔT := by
      dsimp only [x₁, x₂]
      rcases le_total s t with hst | hts
      · rw [min_eq_left hst, abs_of_nonpos (sub_nonpos.mpr hst)]; field_simp [hΔT_ne]; ring
      · rw [min_eq_right hts, abs_of_nonneg (sub_nonneg.mpr hts)]; field_simp [hΔT_ne]; ring
    rw [hcancel, hsq, hlin]; field_simp [hΔT_ne]; ring
  rw [hsum_val] at hdiff
  refine hdiff.congr_fun fun j ↦ ?_
  rw [klKernelTerm_def]
  have hprod := two_mul_sin_mul_sin (((j : ℝ) + 1) * π * s / ΔT) (((j : ℝ) + 1) * π * t / ΔT)
  have hcos₁ : cos (2 * π * ((j : ℝ) + 1) * x₁) =
      cos (((j : ℝ) + 1) * π * s / ΔT - ((j : ℝ) + 1) * π * t / ΔT) := by
    dsimp only [x₁]
    rcases le_total s t with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      rw [show 2 * π * ((j : ℝ) + 1) * (-(s - t) / (2 * ΔT)) =
          -(((j : ℝ) + 1) * π * s / ΔT - ((j : ℝ) + 1) * π * t / ΔT) by field_simp [hΔT_ne],
        cos_neg]
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; congr 1; field_simp [hΔT_ne]
  have hcos₂ : cos (2 * π * ((j : ℝ) + 1) * x₂) =
      cos (((j : ℝ) + 1) * π * s / ΔT + ((j : ℝ) + 1) * π * t / ΔT) := by
    dsimp only [x₂]; congr 1; field_simp [hΔT_ne]
  rw [hcos₁, hcos₂, ← sub_div, ← hprod]; ring

/-- `tsum` form of the Karhunen–Loève Brownian bridge covariance kernel identity. -/
theorem tsum_klKernelTerm {ΔT s t : ℝ} (hΔT : 0 < ΔT)
    (hs0 : 0 ≤ s) (hsT : s ≤ ΔT) (ht0 : 0 ≤ t) (htT : t ≤ ΔT) :
    ∑' j : ℕ, klKernelTerm ΔT s t j = min s t - s * t / ΔT :=
  (hasSum_klKernelTerm hΔT hs0 hsT ht0 htT).tsum_eq

/-- Diagonal (`s = t`) Karhunen–Loève variance `HasSum` identity:
`HasSum (fun j ↦ klKernelTerm ΔT t t j) (t * (1 - t / ΔT))`. -/
theorem hasSum_klKernelTerm_diag {ΔT t : ℝ} (hΔT : 0 < ΔT) (ht0 : 0 ≤ t) (htT : t ≤ ΔT) :
    HasSum (fun j : ℕ ↦ klKernelTerm ΔT t t j) (t * (1 - t / ΔT)) := by
  have h := hasSum_klKernelTerm hΔT ht0 htT ht0 htT
  rw [min_self, show t - t * t / ΔT = t * (1 - t / ΔT) by ring] at h
  exact h

/-- Diagonal (`s = t`) Karhunen–Loève variance `tsum` identity:
`∑' j : ℕ, klKernelTerm ΔT t t j = t * (1 - t / ΔT)`. -/
theorem tsum_klKernelTerm_diag {ΔT t : ℝ} (hΔT : 0 < ΔT) (ht0 : 0 ≤ t) (htT : t ≤ ΔT) :
    ∑' j : ℕ, klKernelTerm ΔT t t j = t * (1 - t / ΔT) :=
  (hasSum_klKernelTerm_diag hΔT ht0 htT).tsum_eq

/-- Summability of `klKernelTerm ΔT s t` for every `ΔT, s, t : ℝ` (via `1 / (j + 1)^2`
domination). -/
theorem summable_klKernelTerm (ΔT s t : ℝ) : Summable (klKernelTerm ΔT s t) := by
  have hbase : Summable (fun j : ℕ ↦ |2 * ΔT / π ^ 2| * (1 / ((j : ℝ) + 1) ^ 2)) := by
    simpa [zero_add] using (summable_one_div_add_sq 0).mul_left |2 * ΔT / π ^ 2|
  refine Summable.of_norm_bounded hbase fun j ↦ ?_
  rw [klKernelTerm_def, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ((j : ℝ) + 1))]
  have hsin : |sin (((j : ℝ) + 1) * π * s / ΔT)| * |sin (((j : ℝ) + 1) * π * t / ΔT)| ≤ 1 := by
    simpa using mul_le_mul (abs_sin_le_one _) (abs_sin_le_one _) (abs_nonneg _) zero_le_one
  exact div_le_div_of_nonneg_right hsin (sq_nonneg _)

end CovarianceKernel

/-! ### Canonical Gaussian sequence space, tail bounds, and $L^2$/$L^1$ convergence -/

section GaussianConvergence

/-- Canonical probability measure `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` on `ℕ → ℝ`,
modeling an i.i.d. sequence of standard normal Karhunen–Loève coefficients. -/
def klStdGaussianMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- Definitional unfolding of `klStdGaussianMeasure`. -/
theorem klStdGaussianMeasure_def :
    klStdGaussianMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by
  rfl

/-- `klStdGaussianMeasure` is a probability measure on `ℕ → ℝ`. -/
instance isProbabilityMeasure_klStdGaussianMeasure :
    IsProbabilityMeasure klStdGaussianMeasure := by
  rw [klStdGaussianMeasure_def]; infer_instance

/-- The `J`-mode tail variance of the Karhunen–Loève Brownian bridge on `[0, ΔT]` at time `t`:
`∑' k : ℕ, klKernelTerm ΔT t t (J + k)`. -/
def klTailVariance (ΔT : ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, klKernelTerm ΔT t t (J + k)

/-- Definitional unfolding of `klTailVariance`. -/
theorem klTailVariance_def (ΔT : ℝ) (J : ℕ) (t : ℝ) :
    klTailVariance ΔT J t = ∑' k : ℕ, klKernelTerm ΔT t t (J + k) := by
  rfl

/-- Elementary telescoping tail bound for the inverse-squares series: for every `0 < J`,
`∑' k : ℕ, 1 / ((J + k + 1 : ℝ) ^ 2) ≤ 1 / (J : ℝ)`. -/
theorem tsum_one_div_add_sq_le_inv {J : ℕ} (hJ : 0 < J) :
    (∑' k : ℕ, (1 : ℝ) / (((J : ℝ) + (k : ℝ) + 1) ^ 2)) ≤ 1 / (J : ℝ) := by
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (1 : ℝ) / (((J : ℝ) + (k : ℝ) + 1) ^ 2) ≤ 1 / (J : ℝ) := by
    intro N
    have hstep : ∀ k : ℕ,
        (1 : ℝ) / (((J : ℝ) + (k : ℝ) + 1) ^ 2) ≤
          1 / ((J : ℝ) + (k : ℝ)) - 1 / ((J : ℝ) + (k : ℝ) + 1) := by
      intro k
      have hpos1 : (0 : ℝ) < (J : ℝ) + (k : ℝ) := by
        linarith [Nat.cast_pos (α := ℝ).mpr hJ, Nat.cast_nonneg (α := ℝ) k]
      have hpos2 : (0 : ℝ) < (J : ℝ) + (k : ℝ) + 1 := by linarith
      rw [div_sub_div _ _ hpos1.ne' hpos2.ne',
        show 1 * ((J : ℝ) + (k : ℝ) + 1) - ((J : ℝ) + (k : ℝ)) * 1 = 1 by ring]
      exact one_div_le_one_div_of_le (mul_pos hpos1 hpos2) (by nlinarith)
    calc
      ∑ k ∈ Finset.range N, (1 : ℝ) / (((J : ℝ) + (k : ℝ) + 1) ^ 2)
          ≤ ∑ k ∈ Finset.range N, (1 / ((J : ℝ) + (k : ℝ)) - 1 / ((J : ℝ) + (k : ℝ) + 1)) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
      _ = 1 / ((J : ℝ) + (0 : ℝ)) - 1 / ((J : ℝ) + (N : ℝ)) := by
        simpa [add_assoc] using
          Finset.sum_range_sub' (fun n : ℕ ↦ (1 : ℝ) / ((J : ℝ) + (n : ℝ))) N
      _ ≤ 1 / (J : ℝ) := by
        rw [add_zero]; linarith [show (0 : ℝ) ≤ 1 / ((J : ℝ) + (N : ℝ)) by positivity]
  exact le_of_tendsto (summable_one_div_add_sq J).hasSum.tendsto_sum_nat
    (Eventually.of_forall hpartial)

/-- Explicit upper bound on the Karhunen–Loève tail variance: for `0 ≤ ΔT`, `0 < J`, and all `t`,
`klTailVariance ΔT J t ≤ 2 * ΔT / (π ^ 2 * J)`. -/
theorem klTailVariance_le {ΔT : ℝ} (hΔT : 0 ≤ ΔT) {J : ℕ} (hJ : 0 < J) (t : ℝ) :
    klTailVariance ΔT J t ≤ 2 * ΔT / (π ^ 2 * (J : ℝ)) := by
  have hker_sum : Summable (fun k : ℕ ↦ klKernelTerm ΔT t t (J + k)) := by
    simpa [add_comm] using (summable_nat_add_iff (f := klKernelTerm ΔT t t) J).mpr
      (summable_klKernelTerm ΔT t t)
  have hpt : ∀ k : ℕ,
      klKernelTerm ΔT t t (J + k) ≤ (2 * ΔT / π ^ 2) * (1 / (((J : ℝ) + (k : ℝ) + 1) ^ 2)) := by
    intro k
    rw [klKernelTerm_def, ← sq, show (((J + k : ℕ) : ℝ) + 1) = (J : ℝ) + (k : ℝ) + 1 by
      push_cast; ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sin_sq_le_one _) (sq_nonneg _)) (by positivity)
  calc
    klTailVariance ΔT J t
        = ∑' k : ℕ, klKernelTerm ΔT t t (J + k) := klTailVariance_def ΔT J t
    _ ≤ ∑' k : ℕ, (2 * ΔT / π ^ 2) * (1 / (((J : ℝ) + (k : ℝ) + 1) ^ 2)) :=
      hker_sum.tsum_le_tsum hpt ((summable_one_div_add_sq J).mul_left _)
    _ = (2 * ΔT / π ^ 2) * ∑' k : ℕ, (1 : ℝ) / (((J : ℝ) + (k : ℝ) + 1) ^ 2) := tsum_mul_left
    _ ≤ (2 * ΔT / π ^ 2) * (1 / (J : ℝ)) :=
      mul_le_mul_of_nonneg_left (tsum_one_div_add_sq_le_inv hJ) (by positivity)
    _ = 2 * ΔT / (π ^ 2 * (J : ℝ)) := by ring

/-- Exact identity expressing `klTailVariance ΔT J t` as total variance minus the first `J`
modes. -/
theorem klTailVariance_eq_sub {ΔT t : ℝ} (hΔT : 0 < ΔT) (ht0 : 0 ≤ t) (htT : t ≤ ΔT) (J : ℕ) :
    klTailVariance ΔT J t =
      t * (1 - t / ΔT) - ∑ j ∈ Finset.range J, klKernelTerm ΔT t t j := by
  have hsplit := (summable_klKernelTerm ΔT t t).sum_add_tsum_nat_add J
  rw [tsum_klKernelTerm_diag hΔT ht0 htT,
    show (∑' k : ℕ, klKernelTerm ΔT t t (k + J)) = klTailVariance ΔT J t by
      rw [klTailVariance_def]; congr 1; ext k; rw [add_comm]] at hsplit
  linarith

private lemma hasLaw_eval_klStdGaussianMeasure (j : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω j) (gaussianReal 0 1) klStdGaussianMeasure :=
  ⟨(measurable_pi_apply j).aemeasurable, by
    rw [klStdGaussianMeasure_def, Measure.infinitePi_map_eval]⟩

private lemma integral_eval_klStdGaussianMeasure (j : ℕ) :
    ∫ ω : ℕ → ℝ, ω j ∂klStdGaussianMeasure = 0 := by
  rw [(hasLaw_eval_klStdGaussianMeasure j).integral_eq, integral_id_gaussianReal]

private lemma integral_eval_mul_eval_klStdGaussianMeasure (i j : ℕ) :
    ∫ ω : ℕ → ℝ, ω i * ω j ∂klStdGaussianMeasure = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hsq : (fun ω : ℕ → ℝ ↦ ω i * ω i) = (fun x : ℝ ↦ x ^ 2) ∘ fun ω ↦ ω i := by
      ext ω; simp [sq]
    rw [hsq, (hasLaw_eval_klStdGaussianMeasure i).integral_comp (by fun_prop),
      TauCeti.Probability.integral_sq_gaussianReal]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    have hind : IndepFun (fun ω : ℕ → ℝ ↦ ω i) (fun ω : ℕ → ℝ ↦ ω j) klStdGaussianMeasure := by
      rw [klStdGaussianMeasure_def]
      exact (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ gaussianReal 0 1)).indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      integral_eval_klStdGaussianMeasure i, zero_mul]

private def klCoordLp (j : ℕ) : Lp ℝ 2 klStdGaussianMeasure :=
  (hasLaw_eval_klStdGaussianMeasure j).hasGaussianLaw.memLp_two.toLp fun ω : ℕ → ℝ ↦ ω j

private lemma coeFn_klCoordLp (j : ℕ) :
    (klCoordLp j : (ℕ → ℝ) → ℝ) =ᵐ[klStdGaussianMeasure] fun ω : ℕ → ℝ ↦ ω j :=
  (hasLaw_eval_klStdGaussianMeasure j).hasGaussianLaw.memLp_two.coeFn_toLp

private lemma orthonormal_klCoordLp : Orthonormal ℝ klCoordLp := by
  rw [orthonormal_iff_ite]; intro i j; rw [L2.inner_def]
  have hc : ∫ ω, inner ℝ (klCoordLp i ω) (klCoordLp j ω) ∂klStdGaussianMeasure =
      ∫ ω, ω i * ω j ∂klStdGaussianMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_klCoordLp i, coeFn_klCoordLp j] with ω hi hj; simp [hi, hj, mul_comm]
  rw [hc, integral_eval_mul_eval_klStdGaussianMeasure]

private def klModeCoeff (ΔT t : ℝ) (j : ℕ) : ℝ :=
  (√(2 * ΔT) / π) * (sin (((j : ℝ) + 1) * π * t / ΔT) / ((j : ℝ) + 1))

private lemma klModeCoeff_mul_klModeCoeff {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (s t : ℝ) (j : ℕ) :
    klModeCoeff ΔT s j * klModeCoeff ΔT t j = klKernelTerm ΔT s t j := by
  rw [klModeCoeff, klModeCoeff, klKernelTerm_def]
  have hpi : π ≠ 0 := pi_ne_zero
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpi, hj]; rw [sq_sqrt (by positivity)]

private lemma memLp_klBridgeTerm (ΔT : ℝ) (j : ℕ) (t : ℝ) :
    MemLp (fun ω : ℕ → ℝ ↦ klBridgeTerm ΔT ω j t) 2 klStdGaussianMeasure :=
  (hasLaw_eval_klStdGaussianMeasure j).hasGaussianLaw.memLp_two.const_mul (klModeCoeff ΔT t j)

/-- Every truncated Karhunen–Loève bridge evaluation belongs to `L²(klStdGaussianMeasure)`. -/
theorem memLp_klBridgePartial (ΔT : ℝ) (J : ℕ) (t : ℝ) :
    MemLp (fun ω : ℕ → ℝ ↦ klBridgePartial ΔT J ω t) 2 klStdGaussianMeasure := by
  have heq : (fun ω : ℕ → ℝ ↦ klBridgePartial ΔT J ω t) =
      fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range J, klBridgeTerm ΔT ω j t := by
    ext ω; exact klBridgePartial_eq_sum_klBridgeTerm ΔT J ω t
  rw [heq]; exact memLp_finsetSum (Finset.range J) fun j _ ↦ memLp_klBridgeTerm ΔT j t

/-- Under `klStdGaussianMeasure`, every truncated Karhunen–Loève bridge evaluation has zero mean. -/
@[simp]
theorem integral_klBridgePartial (ΔT : ℝ) (J : ℕ) (t : ℝ) :
    ∫ ω : ℕ → ℝ, klBridgePartial ΔT J ω t ∂klStdGaussianMeasure = 0 := by
  simp_rw [klBridgePartial_eq_sum_klBridgeTerm]
  rw [integral_finsetSum _ fun j _ ↦ (memLp_klBridgeTerm ΔT j t).integrable one_le_two]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change ∫ ω : ℕ → ℝ, klModeCoeff ΔT t j * ω j ∂klStdGaussianMeasure = 0
  rw [integral_const_mul, integral_eval_klStdGaussianMeasure, mul_zero]

/-- The `J`-mode truncated Karhunen–Loève bridge as an element of `Lp ℝ 2 klStdGaussianMeasure`. -/
def klBridgePartialLp (ΔT : ℝ) (J : ℕ) (t : ℝ) : Lp ℝ 2 klStdGaussianMeasure :=
  (memLp_klBridgePartial ΔT J t).toLp (fun ω : ℕ → ℝ ↦ klBridgePartial ΔT J ω t)

/-- Definitional unfolding of `klBridgePartialLp`. -/
theorem klBridgePartialLp_def (ΔT : ℝ) (J : ℕ) (t : ℝ) :
    klBridgePartialLp ΔT J t =
      (memLp_klBridgePartial ΔT J t).toLp (fun ω : ℕ → ℝ ↦ klBridgePartial ΔT J ω t) := by
  rfl

/-- Almost-everywhere evaluation representative of `klBridgePartialLp ΔT J t`. -/
theorem coeFn_klBridgePartialLp (ΔT : ℝ) (J : ℕ) (t : ℝ) :
    (klBridgePartialLp ΔT J t : (ℕ → ℝ) → ℝ) =ᵐ[klStdGaussianMeasure]
      fun ω : ℕ → ℝ ↦ klBridgePartial ΔT J ω t :=
  (memLp_klBridgePartial ΔT J t).coeFn_toLp

private lemma klBridgePartialLp_eq_sum (ΔT : ℝ) (J : ℕ) (t : ℝ) :
    klBridgePartialLp ΔT J t = ∑ j ∈ Finset.range J, klModeCoeff ΔT t j • klCoordLp j := by
  apply Lp.ext
  have hterm : ∀ j ∈ Finset.range J,
      ((klModeCoeff ΔT t j • klCoordLp j : Lp ℝ 2 klStdGaussianMeasure) : (ℕ → ℝ) → ℝ) =ᵐ[
        klStdGaussianMeasure] fun ω : ℕ → ℝ ↦ klBridgeTerm ΔT ω j t := fun j _ ↦ by
    filter_upwards [Lp.coeFn_smul (klModeCoeff ΔT t j) (klCoordLp j), coeFn_klCoordLp j] with
      ω hs hc
    rw [hs, Pi.smul_apply, smul_eq_mul, hc]; rfl
  have hrhs :
      ((∑ j ∈ Finset.range J, klModeCoeff ΔT t j • klCoordLp j :
          Lp ℝ 2 klStdGaussianMeasure) : (ℕ → ℝ) → ℝ) =ᵐ[klStdGaussianMeasure]
        fun ω : ℕ → ℝ ↦ klBridgePartial ΔT J ω t :=
    (Lp.coeFn_finsetSum (Finset.range J) (fun j ↦ klModeCoeff ΔT t j • klCoordLp j)).trans
      ((eventuallyEq_sum hterm).trans
        (.of_forall fun ω ↦ by simp [klBridgePartial_eq_sum_klBridgeTerm]))
  exact (coeFn_klBridgePartialLp ΔT J t).trans hrhs.symm

private lemma inner_finset_sum_klCoordLp {S : Finset ℕ} (a b : ℕ → ℝ) :
    inner ℝ (∑ j ∈ S, a j • klCoordLp j) (∑ k ∈ S, b k • klCoordLp k) =
      ∑ j ∈ S, a j * b j := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp orthonormal_klCoordLp j j,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    simp
  · intro k _ hkj
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp orthonormal_klCoordLp j k,
      ite_eq_right_iff.mpr fun h ↦ (hkj h.symm).elim]
    simp
  · intro hj'; exact (hj' hj).elim

/-- Exact cross-moment of truncated Karhunen–Loève bridges at times `s` and `t`: for `0 ≤ ΔT`,
the `klStdGaussianMeasure`-integral of `klBridgePartial ΔT J ω s * klBridgePartial ΔT J ω t`
equals `∑ j ∈ Finset.range J, klKernelTerm ΔT s t j`. -/
theorem integral_klBridgePartial_mul {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (J : ℕ) (s t : ℝ) :
    ∫ ω : ℕ → ℝ, klBridgePartial ΔT J ω s * klBridgePartial ΔT J ω t ∂klStdGaussianMeasure =
      ∑ j ∈ Finset.range J, klKernelTerm ΔT s t j := by
  have hinner :
      ∫ ω : ℕ → ℝ, klBridgePartial ΔT J ω s * klBridgePartial ΔT J ω t ∂klStdGaussianMeasure =
        inner ℝ (klBridgePartialLp ΔT J s) (klBridgePartialLp ΔT J t) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_klBridgePartialLp ΔT J s, coeFn_klBridgePartialLp ΔT J t] with ω hs ht
    simp [hs, ht, mul_comm]
  rw [hinner, klBridgePartialLp_eq_sum, klBridgePartialLp_eq_sum, inner_finset_sum_klCoordLp]
  exact Finset.sum_congr rfl fun j _ ↦ klModeCoeff_mul_klModeCoeff hΔT s t j

/-- Exact finite-mode second moment (variance) of `klBridgePartial ΔT J ω t` for `0 ≤ ΔT`. -/
theorem integral_klBridgePartial_sq {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (J : ℕ) (t : ℝ) :
    ∫ ω : ℕ → ℝ, klBridgePartial ΔT J ω t ^ 2 ∂klStdGaussianMeasure =
      ∑ j ∈ Finset.range J, klKernelTerm ΔT t t j := by
  simpa only [sq] using integral_klBridgePartial_mul hΔT J t t

/-- Exact $L^2$ squared distance between truncation levels `J₁ ≤ J₂` for `0 ≤ ΔT`:
the `klStdGaussianMeasure`-integral of `(klBridgePartial ΔT J₂ ω t - klBridgePartial ΔT J₁ ω t) ^ 2`
equals `∑ j ∈ Finset.Ico J₁ J₂, klKernelTerm ΔT t t j`. -/
theorem integral_klBridgePartial_sub_sq {ΔT : ℝ} (hΔT : 0 ≤ ΔT) {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂)
    (t : ℝ) :
    ∫ ω : ℕ → ℝ,
        (klBridgePartial ΔT J₂ ω t - klBridgePartial ΔT J₁ ω t) ^ 2 ∂klStdGaussianMeasure =
      ∑ j ∈ Finset.Ico J₁ J₂, klKernelTerm ΔT t t j := by
  have hsub :
      klBridgePartialLp ΔT J₂ t - klBridgePartialLp ΔT J₁ t =
        ∑ j ∈ Finset.Ico J₁ J₂, klModeCoeff ΔT t j • klCoordLp j := by
    rw [klBridgePartialLp_eq_sum, klBridgePartialLp_eq_sum, ← Finset.sum_range_add_sum_Ico _ hJ,
      add_sub_cancel_left]
  have hinner :
      ∫ ω : ℕ → ℝ,
          (klBridgePartial ΔT J₂ ω t - klBridgePartial ΔT J₁ ω t) ^ 2 ∂klStdGaussianMeasure =
        inner ℝ (klBridgePartialLp ΔT J₂ t - klBridgePartialLp ΔT J₁ t)
          (klBridgePartialLp ΔT J₂ t - klBridgePartialLp ΔT J₁ t) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (klBridgePartialLp ΔT J₂ t) (klBridgePartialLp ΔT J₁ t),
      coeFn_klBridgePartialLp ΔT J₂ t, coeFn_klBridgePartialLp ΔT J₁ t] with ω hsub' h2 h1
    change (klBridgePartial ΔT J₂ ω t - klBridgePartial ΔT J₁ ω t) ^ 2 =
      ((klBridgePartialLp ΔT J₂ t - klBridgePartialLp ΔT J₁ t : Lp ℝ 2 klStdGaussianMeasure) ω) *
        ((klBridgePartialLp ΔT J₂ t - klBridgePartialLp ΔT J₁ t : Lp ℝ 2 klStdGaussianMeasure) ω)
    rw [hsub', Pi.sub_apply, h2, h1, sq]
  rw [hinner, hsub, inner_finset_sum_klCoordLp]
  exact Finset.sum_congr rfl fun j _ ↦ klModeCoeff_mul_klModeCoeff hΔT t t j

/-- Quantitative $L^2$ Cauchy bound between truncation levels `0 < J₁ ≤ J₂`:
the squared `L²` increment from `J₁` to `J₂` is bounded above by `2 * ΔT / (π ^ 2 * J₁)`. -/
theorem integral_klBridgePartial_sub_sq_le {ΔT : ℝ} (hΔT : 0 ≤ ΔT) {J₁ J₂ : ℕ}
    (hJ₁ : 0 < J₁) (hJ : J₁ ≤ J₂) (t : ℝ) :
    ∫ ω : ℕ → ℝ,
        (klBridgePartial ΔT J₂ ω t - klBridgePartial ΔT J₁ ω t) ^ 2 ∂klStdGaussianMeasure ≤
      2 * ΔT / (π ^ 2 * (J₁ : ℝ)) := by
  rw [integral_klBridgePartial_sub_sq hΔT hJ t, Finset.sum_Ico_eq_sum_range]
  have hker_sum : Summable (fun k : ℕ ↦ klKernelTerm ΔT t t (J₁ + k)) := by
    simpa [add_comm] using (summable_nat_add_iff (f := klKernelTerm ΔT t t) J₁).mpr
      (summable_klKernelTerm ΔT t t)
  calc
    ∑ k ∈ Finset.range (J₂ - J₁), klKernelTerm ΔT t t (J₁ + k)
        ≤ ∑' k : ℕ, klKernelTerm ΔT t t (J₁ + k) :=
      hker_sum.sum_le_tsum (Finset.range (J₂ - J₁)) (fun k _ ↦ klKernelTerm_diag_nonneg hΔT t _)
    _ = klTailVariance ΔT J₁ t := (klTailVariance_def ΔT J₁ t).symm
    _ ≤ 2 * ΔT / (π ^ 2 * (J₁ : ℝ)) := klTailVariance_le hΔT hJ₁ t

private lemma memℓp_klModeCoeff (ΔT t : ℝ) : Memℓp (klModeCoeff ΔT t) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hbase : Summable (fun j : ℕ ↦ (√(2 * ΔT) / π) ^ 2 * (1 / ((j : ℝ) + 1) ^ 2)) := by
    simpa [zero_add] using (summable_one_div_add_sq 0).mul_left ((√(2 * ΔT) / π) ^ 2)
  have hsum : Summable (fun j : ℕ ↦ |klModeCoeff ΔT t j| ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hbase
    rw [klModeCoeff, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (by rw [div_pow]; exact div_le_div_of_nonneg_right (sin_sq_le_one _) (sq_nonneg _))
      (sq_nonneg _)
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using hsum

private def klModeCoeffLp (ΔT t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨klModeCoeff ΔT t, memℓp_klModeCoeff ΔT t⟩

/-- Canonical `L²(klStdGaussianMeasure)` limit of the Karhunen–Loève Brownian bridge at time `t`,
constructed via the orthogonal-family linear isometry `lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2`. -/
def klBridgeLimitLp (ΔT t : ℝ) : Lp ℝ 2 klStdGaussianMeasure :=
  orthonormal_klCoordLp.orthogonalFamily.linearIsometry (klModeCoeffLp ΔT t)

/-- Concrete measurable representative `(ℕ → ℝ) → ℝ` of `klBridgeLimitLp ΔT t`. -/
def klBridgeLimit (ΔT t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  (klBridgeLimitLp ΔT t : (ℕ → ℝ) → ℝ) ω

/-- Definitional unfolding of `klBridgeLimit`. -/
theorem klBridgeLimit_def (ΔT t : ℝ) (ω : ℕ → ℝ) :
    klBridgeLimit ΔT t ω = (klBridgeLimitLp ΔT t : (ℕ → ℝ) → ℝ) ω := by
  rfl

/-- `klBridgeLimit ΔT t` belongs to `L²(klStdGaussianMeasure)`. -/
theorem memLp_klBridgeLimit (ΔT t : ℝ) :
    MemLp (klBridgeLimit ΔT t) 2 klStdGaussianMeasure :=
  Lp.memLp (klBridgeLimitLp ΔT t)

/-- **`L²` convergence of the truncated Karhunen–Loève bridge**: as `J → ∞`,
`klBridgePartialLp ΔT J t` converges in `Lp ℝ 2 klStdGaussianMeasure` to `klBridgeLimitLp ΔT t`. -/
theorem tendsto_klBridgePartialLp_klBridgeLimitLp (ΔT t : ℝ) :
    Tendsto (fun J : ℕ ↦ klBridgePartialLp ΔT J t) atTop (𝓝 (klBridgeLimitLp ΔT t)) := by
  have hsum := orthonormal_klCoordLp.orthogonalFamily.hasSum_linearIsometry (klModeCoeffLp ΔT t)
  exact hsum.tendsto_sum_nat.congr fun J ↦ by rw [klBridgePartialLp_eq_sum]; rfl

private lemma integral_sq_eq_norm_sq_Lp (f : Lp ℝ 2 klStdGaussianMeasure) :
    ∫ ω, (f ω) ^ 2 ∂klStdGaussianMeasure = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun ω ↦ by simp [sq])

private def klConstOneLp : Lp ℝ 2 klStdGaussianMeasure :=
  (memLp_const (1 : ℝ)).toLp (fun _ : ℕ → ℝ ↦ (1 : ℝ))

private lemma coeFn_klConstOneLp :
    (klConstOneLp : (ℕ → ℝ) → ℝ) =ᵐ[klStdGaussianMeasure] fun _ : ℕ → ℝ ↦ (1 : ℝ) :=
  (memLp_const (1 : ℝ)).coeFn_toLp

private lemma inner_klConstOneLp (f : Lp ℝ 2 klStdGaussianMeasure) :
    inner ℝ klConstOneLp f = ∫ ω, f ω ∂klStdGaussianMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_klConstOneLp] with ω h1
  change f ω * klConstOneLp ω = f ω; rw [h1, mul_one]

/-- Exact $L^2$ tail error identity between the full Karhunen–Loève limit and the `J`-mode
truncation: for `0 ≤ ΔT`, the squared `L²` tail error equals `klTailVariance ΔT J t`. -/
theorem integral_klBridgeLimit_sub_klBridgePartial_sq {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (J : ℕ) (t : ℝ) :
    ∫ ω : ℕ → ℝ, (klBridgeLimit ΔT t ω - klBridgePartial ΔT J ω t) ^ 2 ∂klStdGaussianMeasure =
      klTailVariance ΔT J t := by
  have hlim_norm :
      Tendsto (fun N : ℕ ↦ ‖klBridgePartialLp ΔT N t - klBridgePartialLp ΔT J t‖ ^ 2)
        atTop (𝓝 (‖klBridgeLimitLp ΔT t - klBridgePartialLp ΔT J t‖ ^ 2)) :=
    ((tendsto_klBridgePartialLp_klBridgeLimitLp ΔT t).sub tendsto_const_nhds).norm.pow 2
  have hev : ∀ᶠ N : ℕ in atTop,
      ‖klBridgePartialLp ΔT N t - klBridgePartialLp ΔT J t‖ ^ 2 =
        ∑ k ∈ Finset.range (N - J), klKernelTerm ΔT t t (J + k) := by
    filter_upwards [eventually_ge_atTop J] with N hJN
    rw [← integral_sq_eq_norm_sq_Lp, ← Finset.sum_Ico_eq_sum_range,
      ← integral_klBridgePartial_sub_sq hΔT hJN t]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (klBridgePartialLp ΔT N t) (klBridgePartialLp ΔT J t),
      coeFn_klBridgePartialLp ΔT N t, coeFn_klBridgePartialLp ΔT J t] with ω hs hN hJ
    rw [hs, Pi.sub_apply, hN, hJ]
  have hker_sum : Summable (fun k : ℕ ↦ klKernelTerm ΔT t t (J + k)) := by
    simpa [add_comm] using (summable_nat_add_iff (f := klKernelTerm ΔT t t) J).mpr
      (summable_klKernelTerm ΔT t t)
  have hlim_rhs :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N - J), klKernelTerm ΔT t t (J + k))
        atTop (𝓝 (klTailVariance ΔT J t)) := by
    rw [klTailVariance_def]
    exact hker_sum.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat J)
  have hnorm_eq : ‖klBridgeLimitLp ΔT t - klBridgePartialLp ΔT J t‖ ^ 2 = klTailVariance ΔT J t :=
    tendsto_nhds_unique (hlim_norm.congr' hev) hlim_rhs
  rw [← hnorm_eq, ← integral_sq_eq_norm_sq_Lp]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (klBridgeLimitLp ΔT t) (klBridgePartialLp ΔT J t),
    coeFn_klBridgePartialLp ΔT J t] with ω hs hJ
  rw [hs, Pi.sub_apply, hJ, klBridgeLimit_def]

/-- **Quantitative $L^2$ tail error bound for `klBridgeLimit`**: for `0 ≤ ΔT`, `0 < J`, and all `t`,
the squared `L²` tail error is bounded above by `2 * ΔT / (π ^ 2 * J)`. -/
theorem integral_klBridgeLimit_sub_klBridgePartial_sq_le {ΔT : ℝ} (hΔT : 0 ≤ ΔT)
    {J : ℕ} (hJ : 0 < J) (t : ℝ) :
    ∫ ω : ℕ → ℝ, (klBridgeLimit ΔT t ω - klBridgePartial ΔT J ω t) ^ 2 ∂klStdGaussianMeasure ≤
      2 * ΔT / (π ^ 2 * (J : ℝ)) := by
  rw [integral_klBridgeLimit_sub_klBridgePartial_sq hΔT J t]
  exact klTailVariance_le hΔT hJ t

/-- **Quantitative $L^1$ (Jensen / Cauchy–Schwarz) tail error bound for `klBridgeLimit`**:
for `0 ≤ ΔT`, `0 < J`, and all `t`, the `L¹` tail error is bounded above by
`√(2 * ΔT / (π ^ 2 * J))`. -/
theorem integral_abs_klBridgeLimit_sub_klBridgePartial_le {ΔT : ℝ} (hΔT : 0 ≤ ΔT)
    {J : ℕ} (hJ : 0 < J) (t : ℝ) :
    ∫ ω : ℕ → ℝ, |klBridgeLimit ΔT t ω - klBridgePartial ΔT J ω t| ∂klStdGaussianMeasure ≤
      √(2 * ΔT / (π ^ 2 * (J : ℝ))) := by
  let g : (ℕ → ℝ) → ℝ := fun ω ↦ klBridgeLimit ΔT t ω - klBridgePartial ΔT J ω t
  have habs2 : MemLp (fun ω : ℕ → ℝ ↦ |g ω|) 2 klStdGaussianMeasure :=
    ((memLp_klBridgeLimit ΔT t).sub (memLp_klBridgePartial ΔT J t)).norm
  let f2 : Lp ℝ 2 klStdGaussianMeasure := habs2.toLp (fun ω ↦ |g ω|)
  have hinner := abs_real_inner_le_norm klConstOneLp f2
  have hlhs : inner ℝ klConstOneLp f2 = ∫ ω, |g ω| ∂klStdGaussianMeasure :=
    (inner_klConstOneLp f2).trans (integral_congr_ae habs2.coeFn_toLp)
  have hn1 : ‖klConstOneLp‖ = 1 := by
    have hsq : ‖klConstOneLp‖ ^ 2 = 1 := by
      have heq : ∫ ω, (klConstOneLp ω) ^ 2 ∂klStdGaussianMeasure =
          ∫ _ : ℕ → ℝ, (1 : ℝ) ∂klStdGaussianMeasure :=
        integral_congr_ae (coeFn_klConstOneLp.mono fun ω h ↦ by simp [h])
      rw [← integral_sq_eq_norm_sq_Lp, heq, integral_const, probReal_univ, smul_eq_mul, mul_one]
    nlinarith [norm_nonneg klConstOneLp]
  have hn2 : ‖f2‖ = √(∫ ω, (g ω) ^ 2 ∂klStdGaussianMeasure) := by
    have hsq : ‖f2‖ ^ 2 = ∫ ω, (g ω) ^ 2 ∂klStdGaussianMeasure := by
      rw [← integral_sq_eq_norm_sq_Lp]
      refine integral_congr_ae ?_
      filter_upwards [habs2.coeFn_toLp] with ω h
      rw [h, sq_abs]
    rw [← hsq, sqrt_sq (norm_nonneg f2)]
  rw [hlhs, hn1, hn2, one_mul] at hinner
  exact (le_trans (le_abs_self _) hinner).trans
    (sqrt_le_sqrt (integral_klBridgeLimit_sub_klBridgePartial_sq_le hΔT hJ t))

/-- Under `klStdGaussianMeasure`, the Karhunen–Loève limit `klBridgeLimit ΔT t` has zero mean. -/
@[simp]
theorem integral_klBridgeLimit (ΔT t : ℝ) :
    ∫ ω : ℕ → ℝ, klBridgeLimit ΔT t ω ∂klStdGaussianMeasure = 0 := by
  have hlim : Tendsto (fun J : ℕ ↦ inner ℝ klConstOneLp (klBridgePartialLp ΔT J t))
      atTop (𝓝 (inner ℝ klConstOneLp (klBridgeLimitLp ΔT t))) :=
    ((continuous_const.inner continuous_id).tendsto _).comp
      (tendsto_klBridgePartialLp_klBridgeLimitLp ΔT t)
  have hzero : ∀ J : ℕ, inner ℝ klConstOneLp (klBridgePartialLp ΔT J t) = 0 := fun J ↦ by
    rw [inner_klConstOneLp, integral_congr_ae (coeFn_klBridgePartialLp ΔT J t),
      integral_klBridgePartial]
  rw [show ∫ ω, klBridgeLimit ΔT t ω ∂klStdGaussianMeasure =
      inner ℝ klConstOneLp (klBridgeLimitLp ΔT t) from (inner_klConstOneLp _).symm]
  exact tendsto_nhds_unique hlim (by simp_rw [hzero]; exact tendsto_const_nhds)

/-- Exact second cross-moment of `klBridgeLimit`: for `0 < ΔT` and `s, t ∈ [0, ΔT]`,
`∫ ω, klBridgeLimit ΔT s ω * klBridgeLimit ΔT t ω ∂klStdGaussianMeasure = min s t - s * t / ΔT`. -/
theorem integral_klBridgeLimit_mul {ΔT s t : ℝ} (hΔT : 0 < ΔT)
    (hs0 : 0 ≤ s) (hsT : s ≤ ΔT) (ht0 : 0 ≤ t) (htT : t ≤ ΔT) :
    ∫ ω : ℕ → ℝ, klBridgeLimit ΔT s ω * klBridgeLimit ΔT t ω ∂klStdGaussianMeasure =
      min s t - s * t / ΔT := by
  have hlim_lhs :
      Tendsto (fun J : ℕ ↦ inner ℝ (klBridgePartialLp ΔT J s) (klBridgePartialLp ΔT J t))
        atTop (𝓝 (inner ℝ (klBridgeLimitLp ΔT s) (klBridgeLimitLp ΔT t))) :=
    (tendsto_klBridgePartialLp_klBridgeLimitLp ΔT s).inner
      (tendsto_klBridgePartialLp_klBridgeLimitLp ΔT t)
  have hstep : ∀ J : ℕ,
      inner ℝ (klBridgePartialLp ΔT J s) (klBridgePartialLp ΔT J t) =
        ∑ j ∈ Finset.range J, klKernelTerm ΔT s t j := fun J ↦ by
    rw [← integral_klBridgePartial_mul hΔT.le J s t, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_klBridgePartialLp ΔT J s, coeFn_klBridgePartialLp ΔT J t] with ω hs ht
    simp [hs, ht, mul_comm]
  rw [show ∫ ω, klBridgeLimit ΔT s ω * klBridgeLimit ΔT t ω ∂klStdGaussianMeasure =
      inner ℝ (klBridgeLimitLp ΔT s) (klBridgeLimitLp ΔT t) by
        rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun ω ↦ by
          simp [klBridgeLimit_def, mul_comm])]
  exact tendsto_nhds_unique (by simpa only [hstep] using hlim_lhs)
    (hasSum_klKernelTerm hΔT hs0 hsT ht0 htT).tendsto_sum_nat

/-- **Exact Brownian bridge covariance of `klBridgeLimit`**: for `0 < ΔT` and `s, t ∈ [0, ΔT]`,
`cov[klBridgeLimit ΔT s, klBridgeLimit ΔT t; klStdGaussianMeasure] = min s t - s * t / ΔT`. -/
theorem covariance_klBridgeLimit {ΔT s t : ℝ} (hΔT : 0 < ΔT)
    (hs0 : 0 ≤ s) (hsT : s ≤ ΔT) (ht0 : 0 ≤ t) (htT : t ≤ ΔT) :
    cov[klBridgeLimit ΔT s, klBridgeLimit ΔT t; klStdGaussianMeasure] =
      min s t - s * t / ΔT := by
  rw [covariance_eq_sub (memLp_klBridgeLimit ΔT s) (memLp_klBridgeLimit ΔT t),
    integral_klBridgeLimit, integral_klBridgeLimit, mul_zero, sub_zero]
  exact integral_klBridgeLimit_mul hΔT hs0 hsT ht0 htT

end GaussianConvergence

end ProbabilityTheory
