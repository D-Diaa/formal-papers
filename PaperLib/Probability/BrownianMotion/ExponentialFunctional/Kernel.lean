module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Basic
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Dufresne's Hypergeometric Moment Kernel, Specializations, and Threshold Sharpness

This module defines Dufresne's hypergeometric moment kernel `dufresneKernel` and its real
specialization `realDufresneKernel` for Yor's exponential functional of drifted Brownian motion in
Lean with standard axioms, establishes its removable singularity across `r = -1` and closed-form
evaluations at special parameters, proves unconditional moment checks at `r = 0` (for all drifts
`μ : ℝ`) and `(μ, r) = (0, 1)`, and establishes the sharpness of the `Re(r) > -3 / 2` integrability
threshold together with a concrete Wiener-space witness.

## Main declarations

* `ProbabilityTheory.dufresneKernel`, `ProbabilityTheory.realDufresneKernel`,
  `ProbabilityTheory.ofReal_realDufresneKernel`, `ProbabilityTheory.im_dufresneKernel_ofReal`,
  `ProbabilityTheory.realDufresneKernel_of_ne_neg_one`.
* `ProbabilityTheory.dufresneKernel_zero_neg_one`,
  `ProbabilityTheory.realDufresneKernel_zero_neg_one`,
  `ProbabilityTheory.dufresneKernel_zero_neg_half`,
  `ProbabilityTheory.realDufresneKernel_zero_neg_half`,
  `ProbabilityTheory.realDufresneKernel_zero_zero`,
  `ProbabilityTheory.dufresneKernel_zero_zero`,
  `ProbabilityTheory.realDufresneKernel_zero_exp_of_ne_zero`,
  `ProbabilityTheory.dufresneKernel_zero_exp_of_ne_zero`,
  `ProbabilityTheory.realDufresneKernel_zero_one`,
  `ProbabilityTheory.dufresneKernel_zero_one`,
  `ProbabilityTheory.tendsto_dufresneKernel_neg_one`,
  `ProbabilityTheory.continuousAt_dufresneKernel_neg_one`.
* `ProbabilityTheory.IsBrownianReal.dufresne_moment_formula_at_zero`,
  `ProbabilityTheory.IsBrownianReal.dufresne_moment_formula_at_zero_exp`,
  `ProbabilityTheory.IsBrownianReal.dufresne_moment_formula_zero_drift_at_one`.
* `ProbabilityTheory.not_integrableOn_dufresneIntegrand_of_le_neg_three_halves`,
  `ProbabilityTheory.not_integrableOn_dufresneIntegrand_of_mem_Ioo`,
  `ProbabilityTheory.dufresneKernel_zero_neg_three_halves`,
  `ProbabilityTheory.IsBrownianReal.dufresne_moment_formula_ne_at_neg_three_halves`,
  `ProbabilityTheory.exists_gluedWiener_expBrownianFunctional_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Nat

namespace ProbabilityTheory

/-! ### Dufresne's hypergeometric kernel and closed-form specializations -/

section DufresneKernel

/-- **Dufresne's hypergeometric moment kernel** `K(μ, r, y)` for complex moment order `r : ℂ`,
drift `μ : ℝ`, and radial variable `y : ℝ`:
`cosh ((μ - 1) y) / sinh y` at `r = -1`, and
`(Γ(r + 1) / Γ(2r + 2)) * exp(-μ y) * (1 - exp(-2 y))^(1 + 2r) *`
`₂F₁(μ + 2r + 1, 1 + r; 2 + 2r; 1 - exp(-2 y))` for `r ≠ -1`. -/
def dufresneKernel (μ : ℝ) (r : ℂ) (y : ℝ) : ℂ :=
  if r = -1 then
    Complex.cosh (((μ - 1 : ℝ) : ℂ) * y) / Complex.sinh y
  else
    (Complex.Gamma (r + 1) / Complex.Gamma (2 * r + 2)) *
      Complex.exp (-((μ : ℂ) * y)) *
      ((1 - Real.exp (-2 * y) : ℝ) : ℂ) ^ (1 + 2 * r) *
      ordinaryHypergeometric ((μ : ℂ) + 2 * r + 1) (1 + r) (2 + 2 * r)
        ((1 - Real.exp (-2 * y) : ℝ) : ℂ)

theorem dufresneKernel_def (μ : ℝ) (r : ℂ) (y : ℝ) :
    dufresneKernel μ r y =
      if r = -1 then
        Complex.cosh (((μ - 1 : ℝ) : ℂ) * y) / Complex.sinh y
      else
        (Complex.Gamma (r + 1) / Complex.Gamma (2 * r + 2)) *
          Complex.exp (-((μ : ℂ) * y)) *
          ((1 - Real.exp (-2 * y) : ℝ) : ℂ) ^ (1 + 2 * r) *
          ordinaryHypergeometric ((μ : ℂ) + 2 * r + 1) (1 + r) (2 + 2 * r)
            ((1 - Real.exp (-2 * y) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem dufresneKernel_neg_one (μ y : ℝ) :
    dufresneKernel μ (-1) y = Complex.cosh (((μ - 1 : ℝ) : ℂ) * y) / Complex.sinh y := by
  simp [dufresneKernel]

theorem dufresneKernel_of_ne_neg_one (μ : ℝ) {r : ℂ} (hr : r ≠ -1) (y : ℝ) :
    dufresneKernel μ r y =
      (Complex.Gamma (r + 1) / Complex.Gamma (2 * r + 2)) *
        Complex.exp (-((μ : ℂ) * y)) *
        ((1 - Real.exp (-2 * y) : ℝ) : ℂ) ^ (1 + 2 * r) *
        ordinaryHypergeometric ((μ : ℂ) + 2 * r + 1) (1 + r) (2 + 2 * r)
          ((1 - Real.exp (-2 * y) : ℝ) : ℂ) := by simp [dufresneKernel, hr]

/-- Real specialization of Dufresne's moment kernel for real moment order `p : ℝ`. -/
def realDufresneKernel (μ p y : ℝ) : ℝ := (dufresneKernel μ (p : ℂ) y).re

theorem realDufresneKernel_def (μ p y : ℝ) :
    realDufresneKernel μ p y = (dufresneKernel μ (p : ℂ) y).re := rfl

private lemma ofReal_ascPochhammer_eval (n : ℕ) (a : ℝ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma ofReal_ordinaryHypergeometric (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  have hxR : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  refine ((Complex.ofRealCLM.hasSum (hasSum_ordinaryHypergeometric a b c hxR)).congr_fun
    fun n ↦ ?_).unique (hasSum_ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) hxC)
  simp only [Complex.ofRealCLM_apply, ordinaryHypergeometricCoefficient, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow, ofReal_ascPochhammer_eval]

private lemma one_sub_exp_neg_two_mul_mem_Ico {y : ℝ} (hy : 0 ≤ y) :
    1 - Real.exp (-2 * y) ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-2 * y)]⟩

private lemma dufresneKernel_ofReal_eq_of_ne_neg_one (μ : ℝ) {p : ℝ} (hp : p ≠ -1)
    {y : ℝ} (hy : 0 ≤ y) :
    dufresneKernel μ (p : ℂ) y =
      (((Real.Gamma (p + 1) / Real.Gamma (2 * p + 2)) * Real.exp (-(μ * y)) *
        (1 - Real.exp (-2 * y)) ^ (1 + 2 * p) *
        ordinaryHypergeometric (μ + 2 * p + 1) (1 + p) (2 + 2 * p)
          (1 - Real.exp (-2 * y)) : ℝ) : ℂ) := by
  have hpC : (p : ℂ) ≠ -1 := fun h ↦ hp (by exact_mod_cast h)
  have hmem := one_sub_exp_neg_two_mul_mem_Ico hy
  have habs : |1 - Real.exp (-2 * y)| < 1 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
  rw [dufresneKernel_of_ne_neg_one μ hpC y]; push_cast
  rw [← Complex.Gamma_ofReal (p + 1), ← Complex.Gamma_ofReal (2 * p + 2),
    Complex.ofReal_cpow hmem.1, ofReal_ordinaryHypergeometric _ _ _ habs]
  push_cast; rfl

/-- For real moment order `p : ℝ` and `0 ≤ y`, `(realDufresneKernel μ p y : ℂ)` equals
`dufresneKernel μ (p : ℂ) y`. -/
theorem ofReal_realDufresneKernel (μ p : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (realDufresneKernel μ p y : ℂ) = dufresneKernel μ (p : ℂ) y := by
  rcases eq_or_ne p (-1) with rfl | hp
  · have h : dufresneKernel μ ((-1 : ℝ) : ℂ) y =
        ((Real.cosh ((μ - 1) * y) / Real.sinh y : ℝ) : ℂ) := by
      simp [dufresneKernel, Complex.ofReal_cosh, Complex.ofReal_sinh]
    rw [realDufresneKernel_def, h, Complex.ofReal_re]
  · rw [realDufresneKernel_def, dufresneKernel_ofReal_eq_of_ne_neg_one μ hp hy, Complex.ofReal_re]

/-- For real moment order `p : ℝ` and `0 ≤ y`, `(dufresneKernel μ (p : ℂ) y).im = 0`. -/
theorem im_dufresneKernel_ofReal (μ p : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (dufresneKernel μ (p : ℂ) y).im = 0 := by
  rw [← ofReal_realDufresneKernel μ p hy, Complex.ofReal_im]

@[simp, grind =]
theorem realDufresneKernel_neg_one (μ y : ℝ) :
    realDufresneKernel μ (-1) y = Real.cosh ((μ - 1) * y) / Real.sinh y := by
  have h : dufresneKernel μ ((-1 : ℝ) : ℂ) y =
      ((Real.cosh ((μ - 1) * y) / Real.sinh y : ℝ) : ℂ) := by
    simp [dufresneKernel, Complex.ofReal_cosh, Complex.ofReal_sinh]
  rw [realDufresneKernel_def, h, Complex.ofReal_re]

/-- Explicit real formula for `realDufresneKernel μ p y` when `p ≠ -1` and `0 ≤ y`. -/
theorem realDufresneKernel_of_ne_neg_one (μ : ℝ) {p : ℝ} (hp : p ≠ -1) {y : ℝ} (hy : 0 ≤ y) :
    realDufresneKernel μ p y =
      (Real.Gamma (p + 1) / Real.Gamma (2 * p + 2)) * Real.exp (-(μ * y)) *
        (1 - Real.exp (-2 * y)) ^ (1 + 2 * p) *
        ordinaryHypergeometric (μ + 2 * p + 1) (1 + p) (2 + 2 * p) (1 - Real.exp (-2 * y)) := by
  rw [realDufresneKernel_def, dufresneKernel_ofReal_eq_of_ne_neg_one μ hp hy, Complex.ofReal_re]

/-- **Closed-form Dufresne kernel at `(μ, r) = (0, -1)`**: `K(0, -1, y) = coth y`. -/
theorem dufresneKernel_zero_neg_one (y : ℝ) :
    dufresneKernel 0 (-1) y = (Real.coth y : ℂ) := by
  rw [dufresneKernel_neg_one]
  have harg : ((0 - 1 : ℝ) : ℂ) * (y : ℂ) = -(y : ℂ) := by push_cast; ring
  rw [harg, Complex.cosh_neg, Real.coth_def, Complex.ofReal_div, Complex.ofReal_cosh,
    Complex.ofReal_sinh]

/-- Real Dufresne kernel at `(μ, p) = (0, -1)`: `realDufresneKernel 0 (-1) y = Real.coth y`. -/
theorem realDufresneKernel_zero_neg_one (y : ℝ) :
    realDufresneKernel 0 (-1) y = Real.coth y := by
  have h : ((-1 : ℝ) : ℂ) = -1 := by norm_num
  rw [realDufresneKernel_def, h, dufresneKernel_zero_neg_one, Complex.ofReal_re]

private lemma ordinaryHypergeometric_zero_left {𝕂 𝔸 : Type*} [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] (b c : 𝕂) (z : 𝔸) :
    ordinaryHypergeometric 0 b c z = 1 := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_single 0]
  · simp
  · rintro (_ | k) hn
    · exact (hn rfl).elim
    · have h0 : (ascPochhammer 𝕂 (k + 1)).eval (0 : 𝕂) = 0 := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
      simp [h0]

/-- **Closed-form Dufresne kernel at `(μ, r) = (0, -1 / 2)`**: `K(0, -1 / 2, y) = √π`. -/
theorem dufresneKernel_zero_neg_half (y : ℝ) :
    dufresneKernel 0 (-1 / 2 : ℂ) y = (Real.sqrt Real.pi : ℂ) := by
  rw [dufresneKernel_of_ne_neg_one 0 (by norm_num : (-1 / 2 : ℂ) ≠ -1) y]
  have hr1 : (-1 / 2 : ℂ) + 1 = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  have hr2 : 2 * (-1 / 2 : ℂ) + 2 = 1 := by norm_num
  have hr3 : 1 + 2 * (-1 / 2 : ℂ) = 0 := by norm_num
  have hr4 : (0 : ℝ) + 2 * (-1 / 2 : ℂ) + 1 = 0 := by push_cast; norm_num
  rw [hr1, hr2, hr3, hr4, Complex.Gamma_ofReal, Real.Gamma_one_half_eq, Complex.Gamma_one,
    div_one, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, Complex.cpow_zero,
    mul_one, ordinaryHypergeometric_zero_left, mul_one]

/-- Real Dufresne kernel at `(μ, p) = (0, -1 / 2)`:
`realDufresneKernel 0 (-1 / 2) y = Real.sqrt Real.pi`. -/
theorem realDufresneKernel_zero_neg_half (y : ℝ) :
    realDufresneKernel 0 (-1 / 2) y = Real.sqrt Real.pi := by
  have h : ((-1 / 2 : ℝ) : ℂ) = -1 / 2 := by push_cast; ring
  rw [realDufresneKernel_def, h, dufresneKernel_zero_neg_half, Complex.ofReal_re]

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (Polynomial.X + 1 : Polynomial R) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
    ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_one_real (n : ℕ) : (ascPochhammer ℝ n).eval 1 = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma ascPochhammer_eval_two_real (n : ℕ) :
    (ascPochhammer ℝ n).eval 2 = ((n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1), Nat.cast_mul]; push_cast; ring

private lemma ascPochhammer_eval_three_real (n : ℕ) :
    (ascPochhammer ℝ n).eval 3 = ((n : ℝ) + 2) * ((n + 1)! : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1), Nat.cast_mul]; push_cast; ring

private lemma ascPochhammer_eval_four_real (n : ℕ) :
    (ascPochhammer ℝ n).eval 4 = ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n + 1)! : ℝ) / 6 := by
  induction n with
  | zero => simp; norm_num
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1), Nat.cast_mul]; push_cast; ring

private lemma neg_one_pow_mul_ringChoose_neg (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg (b : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * z ^ n) ((1 - z) ^ (-b)) := by
  have hz_ball : -z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hz
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hz_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma mul_ordinaryHypergeometric_one_one_two {z : ℝ} (hz : |z| < 1) :
    z * ordinaryHypergeometric (1 : ℝ) 1 2 z = -Real.log (1 - z) := by
  have hz_norm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs]
  refine ((hasSum_ordinaryHypergeometric (1 : ℝ) 1 2 hz_norm).mul_left z |>.congr_fun
    fun n ↦ ?_).unique (Real.hasSum_pow_div_log_of_abs_lt_one hz)
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one_real,
    ascPochhammer_eval_two_real, Nat.factorial_succ, Nat.cast_mul]
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [pow_succ']; field_simp [hn_ne, hn1_ne]; push_cast; ring

/-- Real Dufresne kernel at `(μ, p) = (0, 0)` for `0 ≤ y`: `realDufresneKernel 0 0 y = 2 * y`. -/
theorem realDufresneKernel_zero_zero {y : ℝ} (hy : 0 ≤ y) :
    realDufresneKernel 0 0 y = 2 * y := by
  rw [realDufresneKernel_of_ne_neg_one 0 (by norm_num : (0 : ℝ) ≠ -1) hy]
  have hmem := one_sub_exp_neg_two_mul_mem_Ico hy
  have habs : |1 - Real.exp (-2 * y)| < 1 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
  norm_num [Real.Gamma_one]
  have hneg : -(2 * y) = -2 * y := by ring
  rw [hneg, mul_ordinaryHypergeometric_one_one_two habs]
  have hsub : 1 - (1 - Real.exp (-2 * y)) = Real.exp (-2 * y) := by ring
  rw [hsub, Real.log_exp]; ring

/-- **Closed-form Dufresne kernel at `(μ, r) = (0, 0)`** for `0 ≤ y`:
`dufresneKernel 0 0 y = 2 * y`. -/
theorem dufresneKernel_zero_zero {y : ℝ} (hy : 0 ≤ y) :
    dufresneKernel 0 0 y = (2 * y : ℂ) := by
  have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  rw [← h0, ← ofReal_realDufresneKernel 0 0 hy, realDufresneKernel_zero_zero hy]
  push_cast; rfl

private lemma mul_ordinaryHypergeometric_add_one_one_two {μ : ℝ} (hμ : μ ≠ 0) {z : ℝ}
    (hz : |z| < 1) :
    z * ordinaryHypergeometric (μ + 1) 1 2 z = ((1 - z) ^ (-μ) - 1) / μ := by
  have hz_norm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs]
  have hbin := (hasSum_nat_add_iff' 1).mpr (hasSum_one_sub_rpow_neg μ hz)
  simp only [Finset.range_one, Finset.sum_singleton, ascPochhammer_zero, Polynomial.eval_one,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one] at hbin
  have hhg := ((hasSum_ordinaryHypergeometric (μ + 1) (1 : ℝ) 2 hz_norm).mul_left z).mul_left μ
  have heq : μ * (z * ordinaryHypergeometric (μ + 1) 1 2 z) = (1 - z) ^ (-μ) - 1 := by
    refine (hhg.congr_fun fun n ↦ ?_).unique hbin
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one_real,
      ascPochhammer_eval_two_real]
    have hpoch := eval_ascPochhammer_succ_left n μ
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_ne : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
    rw [pow_succ', hpoch]
    field_simp [hn_ne, hn1_ne]
  exact (eq_div_iff hμ).mpr (by linarith)

/-- **Real Dufresne kernel at `p = 0` for nonzero drift `μ ≠ 0`** and `0 ≤ y`:
`realDufresneKernel μ 0 y = 2 * Real.sinh (μ * y) / μ`. -/
theorem realDufresneKernel_zero_exp_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    realDufresneKernel μ 0 y = 2 * Real.sinh (μ * y) / μ := by
  rw [realDufresneKernel_of_ne_neg_one μ (by norm_num : (0 : ℝ) ≠ -1) hy]
  have hmem := one_sub_exp_neg_two_mul_mem_Ico hy
  have habs : |1 - Real.exp (-2 * y)| < 1 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
  have hpar1 : (0 : ℝ) + 1 = 1 := by ring
  have hpar2 : 2 * (0 : ℝ) + 2 = 2 := by ring
  have hpar3 : 1 + 2 * (0 : ℝ) = 1 := by ring
  have hpar4 : μ + 2 * (0 : ℝ) + 1 = μ + 1 := by ring
  have hpar5 : 1 + (0 : ℝ) = 1 := by ring
  have hpar6 : 2 + 2 * (0 : ℝ) = 2 := by ring
  rw [hpar1, hpar2, hpar3, hpar4, hpar5, hpar6, Real.Gamma_one,
    show Real.Gamma 2 = 1 by norm_num, div_one, one_mul, Real.rpow_one, mul_assoc,
    mul_ordinaryHypergeometric_add_one_one_two hμ habs]
  have hsub : 1 - (1 - Real.exp (-2 * y)) = Real.exp (-2 * y) := by ring
  have hrpow : Real.exp (-2 * y) ^ (-μ) = Real.exp (2 * μ * y) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hexp_prod : Real.exp (-(μ * y)) * Real.exp (2 * μ * y) = Real.exp (μ * y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsub, hrpow, Real.sinh_eq]
  have hexp_sub : Real.exp (-(μ * y)) * ((Real.exp (2 * μ * y) - 1) / μ) =
      (Real.exp (-(μ * y)) * Real.exp (2 * μ * y) - Real.exp (-(μ * y))) / μ := by ring
  rw [hexp_sub, hexp_prod]; ring

/-- **Closed-form Dufresne kernel at `r = 0` for nonzero drift `μ ≠ 0`** and `0 ≤ y`:
`dufresneKernel μ 0 y = 2 * Complex.sinh (μ * y) / μ`. -/
theorem dufresneKernel_zero_exp_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    dufresneKernel μ 0 y = 2 * Complex.sinh ((μ : ℂ) * y) / (μ : ℂ) := by
  have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  rw [← h0, ← ofReal_realDufresneKernel μ 0 hy, realDufresneKernel_zero_exp_of_ne_zero hμ hy]
  push_cast; rfl

private lemma pow_three_div_six_mul_ordinaryHypergeometric_three_two_four {z : ℝ} (hz : |z| < 1) :
    (z ^ 3 / 6) * ordinaryHypergeometric (3 : ℝ) 2 4 z =
      ((1 - z)⁻¹ - (1 - z) + 2 * Real.log (1 - z)) / 2 := by
  have hz_norm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs]
  have hgeom := (hasSum_nat_add_iff' 3).mpr (hasSum_geometric_of_abs_lt_one hz)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one] at hgeom
  have hlog := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hz)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
    Nat.cast_one, pow_one, div_one] at hlog
  have hrhs := (hgeom.sub (hlog.mul_left 2)).mul_left (1 / 2)
  have hlhs := (hasSum_ordinaryHypergeometric (3 : ℝ) 2 4 hz_norm).mul_left (z ^ 3 / 6)
  have heq := (hlhs.congr_fun fun n ↦ ?_).unique hrhs
  · linear_combination heq
  · simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_three_real,
      ascPochhammer_eval_two_real, ascPochhammer_eval_four_real]
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2_ne : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hn3_ne : ((n : ℝ) + 3) ≠ 0 := by positivity
    have hfact : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hpow : z ^ (n + 3) = z ^ 3 * z ^ n := by rw [pow_add, mul_comm]
    have hcast : ((n + 2 : ℕ) : ℝ) + 1 = (n : ℝ) + 3 := by push_cast; ring
    rw [hcast, hfact, hpow]
    field_simp [hn_ne, hn1_ne, hn2_ne, hn3_ne]
    ring

/-- **Real Dufresne kernel at `(μ, p) = (0, 1)`** for `0 ≤ y`:
`realDufresneKernel 0 1 y = Real.sinh (2 * y) - 2 * y`. -/
theorem realDufresneKernel_zero_one {y : ℝ} (hy : 0 ≤ y) :
    realDufresneKernel 0 1 y = Real.sinh (2 * y) - 2 * y := by
  rw [realDufresneKernel_of_ne_neg_one 0 (by norm_num : (1 : ℝ) ≠ -1) hy]
  have hmem := one_sub_exp_neg_two_mul_mem_Ico hy
  have habs : |1 - Real.exp (-2 * y)| < 1 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
  have hG4 : Real.Gamma 4 = 6 := by
    have h4 : (4 : ℝ) = (3 : ℕ) + 1 := by norm_num
    rw [h4, Real.Gamma_nat_eq_factorial]; norm_num
  norm_num [hG4]
  have hneg2 : -(2 * y) = -2 * y := by ring
  have hrew : (1 / 6 : ℝ) * (1 - Real.exp (-(2 * y))) ^ 3 *
      ordinaryHypergeometric (3 : ℝ) 2 4 (1 - Real.exp (-(2 * y))) =
      ((1 - Real.exp (-2 * y)) ^ 3 / 6) *
        ordinaryHypergeometric (3 : ℝ) 2 4 (1 - Real.exp (-2 * y)) := by
    rw [hneg2]; ring
  rw [hrew, pow_three_div_six_mul_ordinaryHypergeometric_three_two_four habs]
  have hsub : 1 - (1 - Real.exp (-2 * y)) = Real.exp (-2 * y) := by ring
  have hinv : (Real.exp (-2 * y))⁻¹ = Real.exp (2 * y) := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hsub, hinv, Real.log_exp, Real.sinh_eq, hneg2]; ring

/-- **Closed-form Dufresne kernel at `(μ, r) = (0, 1)`** for `0 ≤ y`:
`dufresneKernel 0 1 y = Complex.sinh (2 * y) - 2 * y`. -/
theorem dufresneKernel_zero_one {y : ℝ} (hy : 0 ≤ y) :
    dufresneKernel 0 1 y = Complex.sinh (2 * (y : ℂ)) - 2 * (y : ℂ) := by
  have h1 : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  rw [← h1, ← ofReal_realDufresneKernel 0 1 hy, realDufresneKernel_zero_one hy]
  push_cast; rfl

private lemma norm_ascPochhammer_eval_le (m : ℕ) {w : ℂ} {B : ℝ}
    (hw : ∀ k : ℕ, ‖w + (k : ℂ)‖ ≤ B + (k : ℝ)) :
    ‖(ascPochhammer ℂ m).eval w‖ ≤ (ascPochhammer ℝ m).eval B := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpos : 0 ≤ (ascPochhammer ℝ k).eval B := (norm_nonneg _).trans ih
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    exact mul_le_mul ih (hw k) (norm_nonneg _) hpos

private lemma ascPochhammer_eval_pos_and_le_norm (m : ℕ) {w : ℂ} {B : ℝ}
    (hB : 0 < B) (hw : ∀ k : ℕ, B + (k : ℝ) ≤ ‖w + (k : ℂ)‖) :
    0 < (ascPochhammer ℝ m).eval B ∧
      (ascPochhammer ℝ m).eval B ≤ ‖(ascPochhammer ℂ m).eval w‖ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    refine ⟨mul_pos ih.1 (by positivity),
      mul_le_mul ih.2 (hw k) (by positivity) (ih.1.le.trans ih.2)⟩

private lemma summable_norm_ordinaryHypergeometric_real (a b c : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n‖ * r ^ n) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c
  have hmem : r ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((ordinaryHypergeometricSeries ℝ a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
    Real.norm_of_nonneg hr0]

private lemma tendsto_ordinaryHypergeometric_at_neg_one (μ : ℝ) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto
      (fun ε : ℂ ↦ ordinaryHypergeometric ((μ : ℂ) - 1 + 2 * ε) ε (2 * ε) (z : ℂ))
      (𝓝[≠] 0) (𝓝 (((1 + (1 - z) ^ (1 - μ)) / 2 : ℝ) : ℂ)) := by
  have hz_abs : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have hzC : ‖(z : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs] using hz_abs
  let f : ℕ → ℂ → ℂ := fun n ε ↦
    ordinaryHypergeometricCoefficient ((μ : ℂ) - 1 + 2 * ε) ε (2 * ε) n * (z : ℂ) ^ n
  let g : ℕ → ℂ := fun n ↦ match n with
    | 0 => 1
    | m + 1 => ((1 / 2 * ((ascPochhammer ℝ (m + 1)).eval (μ - 1) /
        ((m + 1)! : ℝ) * z ^ (m + 1)) : ℝ) : ℂ)
  let A : ℝ := |μ - 1| + 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let bound : ℕ → ℝ := fun n ↦ match n with
    | 0 => 1
    | m + 1 => (1 / 2 * A * z) *
        (‖ordinaryHypergeometricCoefficient (A + 1) (2 : ℝ) (1 / 2) m‖ * z ^ m)
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    exact (summable_norm_ordinaryHypergeometric_real (A + 1) 2 (1 / 2) hz0 hz1).mul_left _
  have hU : Metric.ball (0 : ℂ) (1 / 4) \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 (by positivity)) {0}
  have hf_succ (m : ℕ) {ε : ℂ} (hε_mem : ε ∈ Metric.ball (0 : ℂ) (1 / 4) \ {0}) :
      f (m + 1) ε = (1 / 2 : ℂ) * (((m + 1)! : ℂ)⁻¹ *
        (ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) - 1 + 2 * ε) *
        ((ascPochhammer ℂ m).eval (ε + 1) * ((ascPochhammer ℂ m).eval (2 * ε + 1))⁻¹)) *
        (z : ℂ) ^ (m + 1) := by
    have hε0 : ε ≠ 0 := hε_mem.2
    dsimp only [f, ordinaryHypergeometricCoefficient]
    rw [eval_ascPochhammer_succ_left m ε, eval_ascPochhammer_succ_left m (2 * ε), mul_inv]
    field_simp [hε0]
  have h_dom : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ n : ℕ, ‖f n ε‖ ≤ bound n := by
    filter_upwards [hU] with ε hε_mem
    intro n
    cases n with
    | zero => simp [f, bound, ordinaryHypergeometricCoefficient]
    | succ m =>
      have hε_norm : ‖ε‖ < 1 / 4 := by simpa [Metric.mem_ball] using hε_mem.1
      rw [hf_succ m hε_mem]
      have hpoch1 : ‖(ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) - 1 + 2 * ε)‖ ≤
          A * (ascPochhammer ℝ m).eval (A + 1) := by
        rw [← eval_ascPochhammer_succ_left m A]
        refine norm_ascPochhammer_eval_le (m + 1) fun k ↦ ?_
        have hsplit : (μ : ℂ) - 1 + 2 * ε + (k : ℂ) = (((μ - 1 + k : ℝ) : ℂ) + 2 * ε) := by
          push_cast; ring
        rw [hsplit]
        calc
          ‖((μ - 1 + k : ℝ) : ℂ) + 2 * ε‖ ≤ ‖((μ - 1 + k : ℝ) : ℂ)‖ + ‖2 * ε‖ := norm_add_le _ _
          _ = |μ - 1 + (k : ℝ)| + 2 * ‖ε‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat]
          _ ≤ (|μ - 1| + (k : ℝ)) + 2 * (1 / 4) := by
            have hk1 := abs_add_le (μ - 1) (k : ℝ)
            have hk2 : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
            linarith
          _ ≤ A + (k : ℝ) := by dsimp [A]; linarith
      have hpoch2 : ‖(ascPochhammer ℂ m).eval (ε + 1)‖ ≤ (ascPochhammer ℝ m).eval 2 :=
        norm_ascPochhammer_eval_le m fun k ↦ by
          have hsplit : ε + 1 + (k : ℂ) = ((1 + k : ℝ) : ℂ) + ε := by push_cast; ring
          rw [hsplit]
          calc
            ‖((1 + k : ℝ) : ℂ) + ε‖ ≤ ‖((1 + k : ℝ) : ℂ)‖ + ‖ε‖ := norm_add_le _ _
            _ = (1 + (k : ℝ)) + ‖ε‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            _ ≤ 2 + (k : ℝ) := by linarith
      have hpoch3 := ascPochhammer_eval_pos_and_le_norm m (B := 1 / 2) (by norm_num)
        (w := 2 * ε + 1) fun k ↦ by
          have hsplit : 2 * ε + 1 + (k : ℂ) = ((1 + k : ℝ) : ℂ) - ((-2 : ℂ) * ε) := by
            push_cast; ring
          rw [hsplit]
          have hrev := norm_sub_norm_le (((1 + k : ℝ) : ℂ)) ((-2 : ℂ) * ε)
          have h1k : ‖((1 + k : ℝ) : ℂ)‖ = 1 + (k : ℝ) := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h2e : ‖(-2 : ℂ) * ε‖ = 2 * ‖ε‖ := by rw [norm_mul]; norm_num
          linarith
      have hpoch3_inv : ‖(ascPochhammer ℂ m).eval (2 * ε + 1)‖⁻¹ ≤
          ((ascPochhammer ℝ m).eval (1 / 2))⁻¹ :=
        inv_anti₀ hpoch3.1 hpoch3.2
      have hfact_inv : (((m + 1)! : ℝ))⁻¹ ≤ ((m ! : ℝ))⁻¹ :=
        inv_anti₀ (Nat.cast_pos.mpr m.factorial_pos)
          (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ m)))
      have hpA : 0 < (ascPochhammer ℝ m).eval (A + 1) :=
        (ascPochhammer_eval_pos_and_le_norm m (B := A + 1)
          (w := ((A + 1 : ℝ) : ℂ)) (by positivity) fun k ↦ by
            have hs : ((A + 1 : ℝ) : ℂ) + (k : ℂ) = ((A + 1 + k : ℝ) : ℂ) := by push_cast; ring
            rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]).1
      have hp2 : 0 < (ascPochhammer ℝ m).eval 2 := by
        rw [ascPochhammer_eval_two_real]; exact Nat.cast_pos.mpr (m + 1).factorial_pos
      have hcoeff_pos : 0 ≤ ordinaryHypergeometricCoefficient (A + 1) (2 : ℝ) (1 / 2) m := by
        dsimp [ordinaryHypergeometricCoefficient]
        exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hpA.le)
          hp2.le) (inv_nonneg.mpr hpoch3.1.le)
      dsimp only [bound]
      rw [Real.norm_of_nonneg hcoeff_pos]
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_inv, Complex.norm_natCast,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz0]
      dsimp only [ordinaryHypergeometricCoefficient]
      calc
        1 / 2 * (((m + 1)! : ℝ)⁻¹ * ‖(ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) - 1 + 2 * ε)‖ *
            (‖(ascPochhammer ℂ m).eval (ε + 1)‖ *
              ‖(ascPochhammer ℂ m).eval (2 * ε + 1)‖⁻¹)) * z ^ (m + 1)
            ≤ 1 / 2 * ((m ! : ℝ)⁻¹ * (A * (ascPochhammer ℝ m).eval (A + 1)) *
                ((ascPochhammer ℝ m).eval 2 * ((ascPochhammer ℝ m).eval (1 / 2))⁻¹)) *
                z ^ (m + 1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (pow_nonneg hz0 _)
          refine mul_le_mul (mul_le_mul hfact_inv hpoch1 (norm_nonneg _) (by positivity))
            (mul_le_mul hpoch2 hpoch3_inv (inv_nonneg.mpr (norm_nonneg _)) hp2.le)
            (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (mul_nonneg hA_pos.le hpA.le))
        _ = 1 / 2 * A * z * ((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (A + 1) *
              (ascPochhammer ℝ m).eval 2 * ((ascPochhammer ℝ m).eval (1 / 2))⁻¹ * z ^ m) := by
          rw [pow_succ']; ring
  have h_lim (n : ℕ) : Tendsto (f n) (𝓝[≠] 0) (𝓝 (g n)) := by
    cases n with
    | zero =>
      simp [f, g, ordinaryHypergeometricCoefficient]
    | succ m =>
      have hcont : ContinuousAt
          (fun ε : ℂ ↦ (1 / 2 : ℂ) * (((m + 1)! : ℂ)⁻¹ *
            (ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) - 1 + 2 * ε) *
            ((ascPochhammer ℂ m).eval (ε + 1) *
              ((ascPochhammer ℂ m).eval (2 * ε + 1))⁻¹)) * (z : ℂ) ^ (m + 1)) 0 := by
        have hm_ne : (ascPochhammer ℂ m).eval (2 * (0 : ℂ) + 1) ≠ 0 := by
          have h1 : (2 * (0 : ℂ) + 1) = ((1 : ℝ) : ℂ) := by norm_num
          rw [h1, ← ofReal_ascPochhammer_eval, ascPochhammer_eval_one_real]
          exact_mod_cast m.factorial_ne_zero
        have hp1 : Continuous (fun ε : ℂ ↦
            (ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) - 1 + 2 * ε)) :=
          (ascPochhammer ℂ (m + 1)).continuous.comp (by fun_prop)
        have hp2 : Continuous (fun ε : ℂ ↦ (ascPochhammer ℂ m).eval (ε + 1)) :=
          (ascPochhammer ℂ m).continuous.comp (by fun_prop)
        have hp3 : Continuous (fun ε : ℂ ↦ (ascPochhammer ℂ m).eval (2 * ε + 1)) :=
          (ascPochhammer ℂ m).continuous.comp (by fun_prop)
        exact ((continuousAt_const.mul ((continuousAt_const.mul hp1.continuousAt).mul
          (hp2.continuousAt.mul (hp3.continuousAt.inv₀ hm_ne)))).mul continuousAt_const)
      have hval0 : (1 / 2 : ℂ) * (((m + 1)! : ℂ)⁻¹ *
          (ascPochhammer ℂ (m + 1)).eval ((μ : ℂ) - 1 + 2 * (0 : ℂ)) *
          ((ascPochhammer ℂ m).eval ((0 : ℂ) + 1) *
            ((ascPochhammer ℂ m).eval (2 * (0 : ℂ) + 1))⁻¹)) * (z : ℂ) ^ (m + 1) = g (m + 1) := by
        dsimp only [g]
        have hm1 : (ascPochhammer ℂ m).eval ((0 : ℂ) + 1) = (m ! : ℂ) := by
          rw [zero_add, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← ofReal_ascPochhammer_eval,
            ascPochhammer_eval_one_real]; norm_cast
        have hm2 : (ascPochhammer ℂ m).eval (2 * (0 : ℂ) + 1) = (m ! : ℂ) := by
          rw [mul_zero]; exact hm1
        have hmu : (μ : ℂ) - 1 + 2 * (0 : ℂ) = ((μ - 1 : ℝ) : ℂ) := by push_cast; ring
        have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        rw [hm1, hm2, mul_inv_cancel₀ hm_ne, mul_one, hmu, ← ofReal_ascPochhammer_eval]
        push_cast; ring
      refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by rw [hval0])
      filter_upwards [hU] with ε hε_mem using (hf_succ m hε_mem).symm
  have htsum := tendsto_tsum_of_dominated_convergence (f := fun ε n ↦ f n ε) hbound_sum h_lim h_dom
  have hg_sum : HasSum g (((1 + (1 - z) ^ (1 - μ)) / 2 : ℝ) : ℂ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, g]
    have hbin := (hasSum_nat_add_iff' 1).mpr (hasSum_one_sub_rpow_neg (μ - 1) hz_abs)
    simp only [Finset.range_one, Finset.sum_singleton, ascPochhammer_zero, Polynomial.eval_one,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one] at hbin
    have hexp_eq : -(μ - 1) = 1 - μ := by ring
    rw [hexp_eq] at hbin
    have hbinC := Complex.ofRealCLM.hasSum (hbin.mul_left (1 / 2))
    have hsum_real : (1 / 2 * ((1 - z) ^ (1 - μ) - 1) : ℝ) =
        (1 + (1 - z) ^ (1 - μ)) / 2 - 1 := by ring
    refine hbinC.congr_fun ?_ |>.trans_eq ?_
    · intro m; rfl
    · simp only [Complex.ofRealCLM_apply, hsum_real, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hg_sum.tsum_eq] at htsum
  refine htsum.congr fun ε ↦ ?_
  exact (hasSum_ordinaryHypergeometric ((μ : ℂ) - 1 + 2 * ε) ε (2 * ε) hzC).tsum_eq

/-- **Removable singularity of Dufresne's kernel across `r = -1`**: for every drift `μ : ℝ` and
`0 < y`, `dufresneKernel μ r y → dufresneKernel μ (-1) y` as `r → -1` in `ℂ`. -/
theorem tendsto_dufresneKernel_neg_one (μ : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun r : ℂ ↦ dufresneKernel μ r y) (𝓝 (-1)) (𝓝 (dufresneKernel μ (-1) y)) := by
  let z : ℝ := 1 - Real.exp (-2 * y)
  have hz_pos : 0 < z := by
    dsimp [z]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * y < 0)]
  have hz_lt : z < 1 := by dsimp [z]; linarith [Real.exp_pos (-2 * y)]
  have hzC_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
  have hgamma : Tendsto
      (fun ε : ℂ ↦ Complex.Gamma ((-1 + ε) + 1) / Complex.Gamma (2 * (-1 + ε) + 2))
      (𝓝[≠] 0) (𝓝 (2 : ℂ)) := by
    let invG : ℂ → ℂ := fun s ↦ (Complex.Gamma s)⁻¹
    have hinvG_cont : Continuous invG := Complex.differentiable_one_div_Gamma.continuous
    have hinvG1 : invG 1 = 1 := by simp [invG]
    have ht1 : Tendsto (fun ε : ℂ ↦ invG (ε + 1)) (𝓝 0) (𝓝 1) := by
      simpa [hinvG1, Function.comp_def] using
        (hinvG_cont.comp (by fun_prop : Continuous fun ε : ℂ ↦ ε + 1)).tendsto 0
    have ht2 : Tendsto (fun ε : ℂ ↦ invG (2 * ε + 1)) (𝓝 0) (𝓝 1) := by
      simpa [hinvG1, Function.comp_def] using
        (hinvG_cont.comp (by fun_prop : Continuous fun ε : ℂ ↦ 2 * ε + 1)).tendsto 0
    have hquot : Tendsto (fun ε : ℂ ↦ 2 * (invG (2 * ε + 1) / invG (ε + 1)))
        (𝓝[≠] 0) (𝓝 (2 : ℂ)) := by
      simpa using ((ht2.div ht1 one_ne_zero).const_mul (2 : ℂ)).mono_left nhdsWithin_le_nhds
    refine hquot.congr' ?_
    have hne1 : ∀ᶠ ε : ℂ in 𝓝 0, invG (ε + 1) ≠ 0 := ht1.eventually_ne one_ne_zero
    have hne2 : ∀ᶠ ε : ℂ in 𝓝 0, invG (2 * ε + 1) ≠ 0 := ht2.eventually_ne one_ne_zero
    filter_upwards [nhdsWithin_le_nhds (hne1.and hne2), self_mem_nhdsWithin] with ε hne hε0
    rw [mem_compl_singleton_iff] at hε0
    have hG1_ne : Complex.Gamma (ε + 1) ≠ 0 := fun h ↦ hne.1 (by simp [invG, h])
    have hG2_ne : Complex.Gamma (2 * ε + 1) ≠ 0 := fun h ↦ hne.2 (by simp [invG, h])
    have he1 : (-1 + ε) + 1 = ε := by ring
    have he2 : 2 * (-1 + ε) + 2 = 2 * ε := by ring
    have hrec1 := Complex.Gamma_add_one ε hε0
    have hrec2 := Complex.Gamma_add_one (2 * ε) (mul_ne_zero two_ne_zero hε0)
    have hGe_ne : Complex.Gamma ε ≠ 0 := fun h ↦ hG1_ne (by rw [hrec1, h, mul_zero])
    have hG2e_ne : Complex.Gamma (2 * ε) ≠ 0 := fun h ↦ hG2_ne (by rw [hrec2, h, mul_zero])
    rw [he1, he2]
    dsimp only [invG]
    rw [hrec1, hrec2]
    field_simp [hε0, hGe_ne, hG2e_ne]
  have hcpow : Tendsto (fun ε : ℂ ↦ (z : ℂ) ^ (1 + 2 * (-1 + ε))) (𝓝[≠] 0) (𝓝 ((z : ℂ)⁻¹)) := by
    have hc : Continuous (fun ε : ℂ ↦ Complex.exp (Complex.log (z : ℂ) * (1 + 2 * (-1 + ε)))) := by
      fun_prop
    have h0 : Complex.exp (Complex.log (z : ℂ) * (1 + 2 * (-1 + (0 : ℂ)))) = (z : ℂ)⁻¹ := by
      rw [← Complex.cpow_def_of_ne_zero hzC_ne]
      have hneg1 : (1 : ℂ) + 2 * (-1 + (0 : ℂ)) = -1 := by ring
      rw [hneg1, Complex.cpow_neg_one]
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr
      (fun ε ↦ (Complex.cpow_def_of_ne_zero hzC_ne _).symm) |>.trans (by rw [h0])
  have hhg : Tendsto
      (fun ε : ℂ ↦ ordinaryHypergeometric ((μ : ℂ) + 2 * (-1 + ε) + 1) (1 + (-1 + ε))
        (2 + 2 * (-1 + ε)) (z : ℂ))
      (𝓝[≠] 0) (𝓝 (((1 + (1 - z) ^ (1 - μ)) / 2 : ℝ) : ℂ)) := by
    refine (tendsto_ordinaryHypergeometric_at_neg_one μ hz_pos.le hz_lt).congr fun ε ↦ ?_
    congr 1 <;> ring
  have hprod : Tendsto (fun ε : ℂ ↦ dufresneKernel μ (-1 + ε) y) (𝓝[≠] 0)
      (𝓝 ((2 : ℂ) * Complex.exp (-((μ : ℂ) * (y : ℂ))) * (z : ℂ)⁻¹ *
        (((1 + (1 - z) ^ (1 - μ)) / 2 : ℝ) : ℂ))) := by
    refine (((hgamma.mul (tendsto_const_nhds (x := Complex.exp (-((μ : ℂ) * (y : ℂ)))))).mul
      hcpow).mul hhg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε0
    rw [mem_compl_singleton_iff] at hε0
    have hr_ne : (-1 : ℂ) + ε ≠ -1 := fun h ↦ hε0 (by linear_combination h)
    exact (dufresneKernel_of_ne_neg_one μ hr_ne y).symm
  have hlim_eq : (2 : ℂ) * Complex.exp (-((μ : ℂ) * (y : ℂ))) * (z : ℂ)⁻¹ *
      (((1 + (1 - z) ^ (1 - μ)) / 2 : ℝ) : ℂ) = dufresneKernel μ (-1) y := by
    have h1z : 1 - z = Real.exp (-2 * y) := by dsimp [z]; ring
    have hrpow : Real.exp (-2 * y) ^ (1 - μ) = Real.exp (-2 * y * (1 - μ)) :=
      (Real.exp_mul (-2 * y) (1 - μ)).symm
    have hsinh_ne : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
    have hreal : 2 * Real.exp (-(μ * y)) * z⁻¹ * ((1 + Real.exp (-2 * y * (1 - μ))) / 2) =
        Real.cosh ((μ - 1) * y) / Real.sinh y := by
      have hnum : Real.exp (-(μ * y)) * (1 + Real.exp (-2 * y * (1 - μ))) * Real.exp y =
          2 * Real.cosh ((μ - 1) * y) := by
        have h1 : Real.exp (-(μ * y)) * Real.exp y = Real.exp (-((μ - 1) * y)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-(μ * y)) * Real.exp (-2 * y * (1 - μ)) * Real.exp y =
            Real.exp ((μ - 1) * y) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [Real.cosh_eq]; linear_combination h1 + h2
      have hden : z * Real.exp y = 2 * Real.sinh y := by
        dsimp [z]
        have h1 : Real.exp (-2 * y) * Real.exp y = Real.exp (-y) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [Real.sinh_eq]; linear_combination -h1
      have hey_ne : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
      calc
        2 * Real.exp (-(μ * y)) * z⁻¹ * ((1 + Real.exp (-2 * y * (1 - μ))) / 2)
            = (Real.exp (-(μ * y)) * (1 + Real.exp (-2 * y * (1 - μ))) * Real.exp y) /
                (z * Real.exp y) := by field_simp [hz_pos.ne', hey_ne]
        _ = (2 * Real.cosh ((μ - 1) * y)) / (2 * Real.sinh y) := by rw [hnum, hden]
        _ = Real.cosh ((μ - 1) * y) / Real.sinh y := by field_simp [hsinh_ne]
    rw [h1z, hrpow, dufresneKernel_neg_one]
    have hlhs : (2 : ℂ) * Complex.exp (-((μ : ℂ) * (y : ℂ))) * (z : ℂ)⁻¹ *
        (((1 + Real.exp (-2 * y * (1 - μ))) / 2 : ℝ) : ℂ) =
        ((2 * Real.exp (-(μ * y)) * z⁻¹ * ((1 + Real.exp (-2 * y * (1 - μ))) / 2) : ℝ) : ℂ) := by
      push_cast; rfl
    have hrhs : Complex.cosh (((μ - 1 : ℝ) : ℂ) * (y : ℂ)) / Complex.sinh (y : ℂ) =
        ((Real.cosh ((μ - 1) * y) / Real.sinh y : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hlhs, hrhs, hreal]
  rw [hlim_eq] at hprod
  rw [Metric.tendsto_nhdsWithin_nhds] at hprod
  rw [Metric.tendsto_nhds_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := hprod η hη
  refine ⟨δ, hδ_pos, fun r hr ↦ ?_⟩
  rcases eq_or_ne r (-1) with rfl | hr_ne
  · simpa using hη
  · have hε_ne : r + 1 ≠ 0 := fun h ↦ hr_ne (by linear_combination h)
    have hε_dist : dist (r + 1) 0 < δ := by
      have hd : dist (r + 1) 0 = dist r (-1) := by
        rw [Complex.dist_eq, Complex.dist_eq]; congr 1; ring
      rwa [hd]
    have hstep := hδ hε_ne hε_dist
    have hr_eq : -1 + (r + 1) = r := by ring
    rwa [hr_eq] at hstep

/-- Continuity of `r ↦ dufresneKernel μ r y` across the removable singularity `r = -1` (`0 < y`). -/
theorem continuousAt_dufresneKernel_neg_one (μ : ℝ) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (fun r : ℂ ↦ dufresneKernel μ r y) (-1) :=
  tendsto_dufresneKernel_neg_one μ hy

end DufresneKernel

/-! ### Unconditional moment checks at `r = 0`, `r = 1`, and threshold sharpness -/

section UnconditionalChecksAndSharpness

private lemma integrableOn_and_dufresne_integral_zero_zero {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel 0 0 y)
        (Ioi 0) volume ∧
      (Real.exp 0 / Real.sqrt (2 * Real.pi * t ^ 3)) *
        (∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel 0 0 y) = 1 := by
  let b : ℝ := 1 / (2 * t)
  have hb : 0 < b := by positivity
  have hint : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel 0 0 y)
      (Ioi 0) volume := by
    have hbase : IntegrableOn (fun y : ℝ ↦ 2 * (y ^ (2 : ℝ) * Real.exp (-b * y ^ 2)))
        (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).const_mul 2
    refine hbase.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    rw [mem_Ioi] at hy; dsimp only
    have hdiv : -y ^ 2 / (2 * t) = -b * y ^ 2 := by dsimp [b]; ring
    rw [realDufresneKernel_zero_zero hy.le, Real.rpow_two, hdiv]; ring
  refine ⟨hint, ?_⟩
  have hcongr : (∫ y in Ioi (0 : ℝ),
      y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel 0 0 y) =
      ∫ y in Ioi (0 : ℝ), (2 * y ^ ((2 : ℝ) - 1)) •
        ((y ^ (2 : ℝ)) ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(b * y ^ (2 : ℝ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [mem_Ioi] at hy
    have hy1 : y ^ ((2 : ℝ) - 1) = y := by norm_num
    have hy2 : (y ^ (2 : ℝ)) ^ ((3 / 2 : ℝ) - 1) = y := by rw [← Real.rpow_mul hy.le]; norm_num
    have hdiv : -y ^ 2 / (2 * t) = -(b * y ^ 2) := by dsimp [b]; ring
    rw [realDufresneKernel_zero_zero hy.le, smul_eq_mul, hy1, hy2, Real.rpow_two, hdiv]; ring
  rw [hcongr, integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(b * u))) zero_lt_two,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num) hb]
  have h1b : 1 / b = 2 * t := by dsimp [b]; field_simp [ht.ne']
  have hG32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    have hstep : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [hstep, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hpow : (2 * t) ^ (3 / 2 : ℝ) = 2 * Real.sqrt (2 * t ^ 3) := by
    have hsq1 : ((2 * t) ^ (3 / 2 : ℝ)) ^ 2 = 8 * t ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * t)]; norm_num; ring
    have hsq2 : (2 * Real.sqrt (2 * t ^ 3)) ^ 2 = 8 * t ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (hsq1.trans hsq2.symm)
  have hsqrt_split : Real.sqrt (2 * Real.pi * t ^ 3) =
      Real.sqrt (2 * t ^ 3) * Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [h1b, hG32, hpow, hsqrt_split, Real.exp_zero]
  have hs1 : Real.sqrt (2 * t ^ 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hs1, hs2]

/-- **Probabilistic Dufresne moment identity at `(μ, r) = (0, 0)`**: for any Brownian motion `B`
under `P` and `0 < t`, `E[(2 A_t^(0))⁰]` equals Dufresne's Gaussian-weighted kernel integral at
`r = 0`. -/
theorem IsBrownianReal.dufresne_moment_formula_at_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, (2 * expBrownianFunctional 0 B t ω) ^ (0 : ℝ) ∂P =
      (Real.exp 0 / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
        ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 0 0 y := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [(integrableOn_and_dufresne_integral_zero_zero (NNReal.coe_pos.mpr ht)).2]; simp

private lemma integrable_and_integral_mul_exp_quad (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t) + μ * y)) volume ∧
      ∫ y : ℝ, y * Real.exp (-y ^ 2 / (2 * t) + μ * y) =
        Real.exp (μ ^ 2 * t / 2) * (μ * t * Real.sqrt (2 * Real.pi * t)) := by
  let b : ℝ := 1 / (2 * t)
  let c : ℝ := μ * t
  have hb : 0 < b := by positivity
  let g : ℝ → ℝ := fun u ↦ Real.exp (μ ^ 2 * t / 2) * ((u + c) * Real.exp (-b * u ^ 2))
  have hg_int : Integrable g volume :=
    ((integrable_mul_exp_neg_mul_sq hb).add
      ((integrable_exp_neg_mul_sq hb).const_mul c) |>.congr
      (Eventually.of_forall fun u ↦ by simp [add_mul])).const_mul _
  have hshift_eq (y : ℝ) : y * Real.exp (-y ^ 2 / (2 * t) + μ * y) = g (y - c) := by
    dsimp only [g, b, c]
    have hexp : -y ^ 2 / (2 * t) + μ * y =
        μ ^ 2 * t / 2 + -(1 / (2 * t)) * (y - μ * t) ^ 2 := by
      field_simp [ht.ne']; ring
    rw [hexp, Real.exp_add]; ring
  have hint : Integrable (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t) + μ * y)) volume := by
    simp_rw [hshift_eq]; exact hg_int.comp_sub_right c
  refine ⟨hint, ?_⟩
  simp_rw [hshift_eq]
  rw [integral_sub_right_eq_self g c]
  dsimp only [g]
  rw [integral_const_mul]
  have hsplit : (fun u : ℝ ↦ (u + c) * Real.exp (-b * u ^ 2)) =
      fun u ↦ u * Real.exp (-b * u ^ 2) + c * Real.exp (-b * u ^ 2) :=
    funext fun _ ↦ add_mul _ _ _
  rw [hsplit, integral_add (integrable_mul_exp_neg_mul_sq hb)
    ((integrable_exp_neg_mul_sq hb).const_mul c), integral_const_mul, integral_gaussian b]
  have hodd : ∫ u : ℝ, u * Real.exp (-b * u ^ 2) = 0 := by
    have hneg := integral_neg_eq_self (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2)) volume
    have hlhs : (∫ u : ℝ, (-u) * Real.exp (-b * (-u) ^ 2)) =
        -(∫ u : ℝ, u * Real.exp (-b * u ^ 2)) := by
      simp_rw [neg_sq, neg_mul]; exact integral_neg _
    linarith
  have hpi_b : Real.pi / b = 2 * Real.pi * t := by dsimp [b]; field_simp [ht.ne']
  rw [hodd, zero_add, hpi_b]

private lemma integrableOn_and_dufresne_integral_zero_exp (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ 0 y)
        (Ioi 0) volume ∧
      (Real.exp (-μ ^ 2 * t / 2) / Real.sqrt (2 * Real.pi * t ^ 3)) *
        (∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ 0 y) = 1 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simpa using integrableOn_and_dufresne_integral_zero_zero ht
  let f : ℝ → ℝ := fun y ↦ y * Real.exp (-y ^ 2 / (2 * t)) * (2 * Real.sinh (μ * y) / μ)
  have hf_eq : f = fun y ↦ μ⁻¹ * (y * Real.exp (-y ^ 2 / (2 * t) + μ * y) -
      y * Real.exp (-y ^ 2 / (2 * t) + (-μ) * y)) := by
    ext y; dsimp only [f]
    rw [Real.sinh_eq, Real.exp_add, Real.exp_add]
    have hneg : (-μ) * y = -(μ * y) := by ring
    rw [hneg]; field_simp [hμ]
  have hp := integrable_and_integral_mul_exp_quad μ ht
  have hm := integrable_and_integral_mul_exp_quad (-μ) ht
  have hf_int : Integrable f volume := by
    rw [hf_eq]; exact (hp.1.sub hm.1).const_mul μ⁻¹
  have hf_even (y : ℝ) : f (-y) = f y := by
    dsimp only [f]; rw [neg_sq, mul_neg, Real.sinh_neg]; ring
  have hcongr_Ioi : EqOn
      (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ 0 y) f (Ioi 0) :=
    fun y hy ↦ by dsimp only [f]; rw [realDufresneKernel_zero_exp_of_ne_zero hμ (mem_Ioi.mp hy).le]
  have hint_Ioi : IntegrableOn
      (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel μ 0 y) (Ioi 0) volume :=
    hf_int.integrableOn.congr_fun hcongr_Ioi.symm measurableSet_Ioi
  refine ⟨hint_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_Ioi]
  have hhalf : ∫ y in Ioi (0 : ℝ), f y = (∫ y : ℝ, f y) / 2 := by
    have hfull := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf_int
    have hIic : ∫ y in (Ioi (0 : ℝ))ᶜ, f y = ∫ y in Ioi (0 : ℝ), f y := by
      have hneg0 : ∫ y in Iic (0 : ℝ), f y = ∫ y in Ioi (0 : ℝ), f (-y) := by
        have h := (integral_comp_neg_Ioi (0 : ℝ) f).symm
        rwa [neg_zero] at h
      rw [compl_Ioi, hneg0]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ hf_even y
    linarith
  have hfull_val : ∫ y : ℝ, f y =
      2 * Real.exp (μ ^ 2 * t / 2) * (t * Real.sqrt (2 * Real.pi * t)) := by
    rw [hf_eq, integral_const_mul, integral_sub hp.1 hm.1, hp.2, hm.2, neg_sq]
    field_simp [hμ]; ring
  have hsqrt_t3 : Real.sqrt (2 * Real.pi * t ^ 3) = t * Real.sqrt (2 * Real.pi * t) := by
    have hsq1 : (Real.sqrt (2 * Real.pi * t ^ 3)) ^ 2 = 2 * Real.pi * t ^ 3 :=
      Real.sq_sqrt (by positivity)
    have hsq2 : (t * Real.sqrt (2 * Real.pi * t)) ^ 2 = 2 * Real.pi * t ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (hsq1.trans hsq2.symm)
  have hneg_exp : -μ ^ 2 * t / 2 = -(μ ^ 2 * t / 2) := by ring
  have hden_ne : t * Real.sqrt (2 * Real.pi * t) ≠ 0 :=
    mul_ne_zero ht.ne' (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_ne : Real.exp (μ ^ 2 * t / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [hhalf, hfull_val, hsqrt_t3, hneg_exp, Real.exp_neg]
  field_simp [hden_ne, hexp_ne]

/-- **Unconditional verification of Dufresne's moment formula at `r = 0` for all drifts `μ : ℝ`**:
without invoking Dufresne's theorem, `E[(2 A_t^(μ))⁰] = 1` agrees with Dufresne's Gaussian integral
representation for every `μ : ℝ` and `0 < t`. -/
theorem IsBrownianReal.dufresne_moment_formula_at_zero_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, (2 * expBrownianFunctional μ B t ω) ^ (0 : ℝ) ∂P =
      (Real.exp (-μ ^ 2 * (t : ℝ) / 2) / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
        ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel μ 0 y := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [(integrableOn_and_dufresne_integral_zero_exp μ (NNReal.coe_pos.mpr ht)).2]; simp

/-- **Unconditional verification of Dufresne's moment formula at `(μ, r) = (0, 1)`**: without
invoking Dufresne's theorem, `E[2 A_t^(0)] = exp(2 t) - 1` agrees with Dufresne's Gaussian integral
against `realDufresneKernel 0 1 y = sinh(2 y) - 2 y` for every `0 < t`. -/
theorem IsBrownianReal.dufresne_moment_formula_zero_drift_at_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, 2 * expBrownianFunctional 0 B t ω ∂P =
      (1 / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
        ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 0 1 y := by
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have h2 := integrableOn_and_dufresne_integral_zero_exp 2 htR
  have h0 := integrableOn_and_dufresne_integral_zero_zero htR
  have hs_ne : Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcongr : EqOn
      (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 0 1 y)
      (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 2 0 y -
        y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 0 0 y) (Ioi 0) := by
    intro y hy
    have hy0 : 0 ≤ y := (mem_Ioi.mp hy).le
    dsimp only
    rw [realDufresneKernel_zero_one hy0,
      realDufresneKernel_zero_exp_of_ne_zero two_ne_zero hy0,
      realDufresneKernel_zero_zero hy0]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub h2.1 h0.1,
    integral_const_mul, hB.integral_expBrownianFunctional_zero_drift t]
  set I₂ : ℝ := ∫ y in Ioi (0 : ℝ),
    y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 2 0 y
  set I₀ : ℝ := ∫ y in Ioi (0 : ℝ),
    y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 0 0 y
  have h2_eq : (Real.exp (-(2 : ℝ) ^ 2 * (t : ℝ) / 2) / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
      I₂ = 1 := h2.2
  have h0_eq : (1 / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) * I₀ = 1 := by
    simpa [Real.exp_zero] using h0.2
  have hmul : Real.exp (-(2 : ℝ) ^ 2 * (t : ℝ) / 2) * Real.exp (2 * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  have hint2 : I₂ = Real.exp (2 * (t : ℝ)) * Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) := by
    have hstep : Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) *
        ((Real.exp (-(2 : ℝ) ^ 2 * (t : ℝ) / 2) / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) * I₂) =
        Real.exp (-(2 : ℝ) ^ 2 * (t : ℝ) / 2) * I₂ := by field_simp [hs_ne]
    rw [h2_eq, mul_one] at hstep
    linear_combination -Real.exp (2 * (t : ℝ)) * hstep - I₂ * hmul
  have hint0 : I₀ = Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) := by
    have hstep : Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) *
        ((1 / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) * I₀) = I₀ := by field_simp [hs_ne]
    rw [h0_eq, mul_one] at hstep
    exact hstep.symm
  rw [hint2, hint0]
  field_simp [hs_ne]

private lemma not_integrableOn_inv_Ioc {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioc 0 δ) volume := by
  intro hint
  let M : ℝ := ∫ y in Ioc 0 δ, y⁻¹
  let ε : ℝ := δ * Real.exp (-(max M 0 + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < δ := by
    dsimp [ε]
    nlinarith [Real.exp_lt_one_iff.mpr (by linarith [le_max_right M 0] : -(max M 0 + 1) < 0)]
  have hftc : ∫ y in ε..δ, y⁻¹ = Real.log δ - Real.log ε :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ by
        rw [uIcc_of_le hε_lt.le] at hy; exact Real.hasDerivAt_log (hε_pos.trans_le hy.1).ne')
      ((continuousOn_inv₀.mono fun y hy ↦ by
        rw [uIcc_of_le hε_lt.le] at hy
        exact (hε_pos.trans_le hy.1).ne').intervalIntegrable)
  have hlog_diff : Real.log δ - Real.log ε = max M 0 + 1 := by
    dsimp [ε]; rw [Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hle_M : ∫ y in ε..δ, y⁻¹ ≤ M := by
    rw [intervalIntegral.integral_of_le hε_lt.le]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ inv_nonneg.mpr hy.1.le)
      (Eventually.of_forall (Ioc_subset_Ioc_left hε_pos.le))
  linarith [le_max_left M 0]

private lemma not_integrableOn_realDufresneIntegrand_of_le_neg_three_halves (t : ℝ)
    {p : ℝ} (hp : p ≤ -3 / 2) (hc : ∀ k : ℕ, 2 + 2 * p ≠ -(k : ℝ))
    (hb : ∀ k : ℕ, p + 1 ≠ -(k : ℝ)) :
    ¬ IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel 0 p y)
      (Ioi 0) volume := by
  intro hint
  have hp_ne : p ≠ -1 := by linarith
  let γ : ℝ := Real.Gamma (p + 1) / Real.Gamma (2 * p + 2)
  have hγ_pos : 0 < |γ| := abs_pos.mpr (div_ne_zero (Real.Gamma_ne_zero hb)
    (Real.Gamma_ne_zero fun k ↦ by simpa [add_comm] using hc k))
  let G : ℝ → ℝ := fun y ↦ Real.exp (-y ^ 2 / (2 * t)) *
    ordinaryHypergeometric (2 * p + 1) (1 + p) (2 + 2 * p) (1 - Real.exp (-2 * y))
  have hG0 : G 0 = 1 := by simp [G]
  have hG_cont0 : ContinuousAt G 0 := by
    have hhg_an := TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (2 * p + 1) (1 + p) (2 + 2 * p)
      0 (Metric.mem_ball_self zero_lt_one)
    have hinner_cont : Continuous (fun y : ℝ ↦ 1 - Real.exp (-2 * y)) := by fun_prop
    have h2 : ContinuousAt (fun y : ℝ ↦
        ordinaryHypergeometric (2 * p + 1) (1 + p) (2 + 2 * p) (1 - Real.exp (-2 * y))) 0 := by
      refine ContinuousAt.comp (g := ordinaryHypergeometric (2 * p + 1) (1 + p) (2 + 2 * p))
        (f := fun y : ℝ ↦ 1 - Real.exp (-2 * y)) ?_ hinner_cont.continuousAt
      simp [hhg_an.continuousAt]
    exact (Continuous.continuousAt (by fun_prop)).mul h2
  rw [Metric.continuousAt_iff] at hG_cont0
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hG_cont0 (1 / 2) (by norm_num)
  let δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let C : ℝ := |γ| * (2 : ℝ) ^ (1 + 2 * p) / 2
  have hC_pos : 0 < C := by positivity
  have hinv_int : IntegrableOn (fun y : ℝ ↦ C * y⁻¹) (Ioc 0 δ) volume := by
    refine ((hint.mono_set Ioc_subset_Ioi_self).norm).mono'
      ((measurable_const.mul measurable_inv).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
    have hy_pos : 0 < y := hy.1
    have hy_le_one : y ≤ 1 := hy.2.trans (hδ_le_half.trans (by norm_num))
    have hG_half : 1 / 2 ≤ |G y| := by
      have hd : dist y 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]; exact hy.2.trans_lt hδ_lt
      have hdist := hδ₀ hd; rw [Real.dist_eq, hG0] at hdist
      linarith [abs_lt.mp hdist, le_abs_self (G y)]
    have hz_pos : 0 < 1 - Real.exp (-2 * y) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * y < 0)]
    have hz_le : 1 - Real.exp (-2 * y) ≤ 2 * y := by linarith [Real.add_one_le_exp (-2 * y)]
    have hrpow_z : (2 * y) ^ (1 + 2 * p) ≤ (1 - Real.exp (-2 * y)) ^ (1 + 2 * p) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hz_pos]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_right (Real.log_le_log hz_pos hz_le) (by linarith))
    have hy_pow_eq : y * (2 * y) ^ (1 + 2 * p) = (2 : ℝ) ^ (1 + 2 * p) * y ^ (2 + 2 * p) := by
      rw [Real.mul_rpow zero_le_two hy_pos.le, mul_left_comm, ← Real.rpow_one_add' hy_pos.le]
      · congr 2; ring
      · linarith
    have hy_inv_le : y⁻¹ ≤ y ^ (2 + 2 * p) := by
      rw [← Real.rpow_neg_one, Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hy_pos]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (by linarith) (Real.log_nonpos hy_pos.le hy_le_one))
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ C * y⁻¹),
      realDufresneKernel_of_ne_neg_one 0 hp_ne hy_pos.le]
    have hval : ‖y * Real.exp (-y ^ 2 / (2 * t)) *
        ((Real.Gamma (p + 1) / Real.Gamma (2 * p + 2)) * Real.exp (-(0 * y)) *
          (1 - Real.exp (-2 * y)) ^ (1 + 2 * p) *
          ordinaryHypergeometric (0 + 2 * p + 1) (1 + p) (2 + 2 * p) (1 - Real.exp (-2 * y)))‖ =
        |γ| * (y * (1 - Real.exp (-2 * y)) ^ (1 + 2 * p)) * |G y| := by
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, zero_add, Real.norm_eq_abs]
      dsimp [γ, G]
      have hfactor : y * Real.exp (-y ^ 2 / (2 * t)) *
          (Real.Gamma (p + 1) / Real.Gamma (2 * p + 2) * (1 - Real.exp (-2 * y)) ^ (1 + 2 * p) *
            ordinaryHypergeometric (2 * p + 1) (1 + p) (2 + 2 * p) (1 - Real.exp (-2 * y))) =
          (Real.Gamma (p + 1) / Real.Gamma (2 * p + 2)) *
            (y * (1 - Real.exp (-2 * y)) ^ (1 + 2 * p)) *
            (Real.exp (-y ^ 2 / (2 * t)) *
              ordinaryHypergeometric (2 * p + 1) (1 + p) (2 + 2 * p) (1 - Real.exp (-2 * y))) := by
        ring
      rw [hfactor, abs_mul, abs_mul, abs_of_pos (mul_pos hy_pos (Real.rpow_pos_of_pos hz_pos _))]
    rw [hval]
    calc
      C * y⁻¹ = |γ| * ((2 : ℝ) ^ (1 + 2 * p) * y⁻¹) * (1 / 2) := by dsimp [C]; ring
      _ ≤ |γ| * ((2 : ℝ) ^ (1 + 2 * p) * y ^ (2 + 2 * p)) * (1 / 2) := by gcongr
      _ = |γ| * (y * (2 * y) ^ (1 + 2 * p)) * (1 / 2) := by rw [hy_pow_eq]
      _ ≤ |γ| * (y * (1 - Real.exp (-2 * y)) ^ (1 + 2 * p)) * |G y| :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrpow_z hy_pos.le) hγ_pos.le) hG_half (by positivity)
          (by positivity)
  have hinv_c : IntegrableOn (fun y : ℝ ↦ C⁻¹ * (C * y⁻¹)) (Ioc 0 δ) volume :=
    Integrable.const_mul hinv_int C⁻¹
  exact not_integrableOn_inv_Ioc hδ_pos
    (hinv_c.congr_fun (fun y _ ↦ inv_mul_cancel_left₀ hC_pos.ne' y⁻¹) measurableSet_Ioc)

/-- **Sharpness of the `Re(r) > -3 / 2` integrability threshold**: for every `t : ℝ` and real
`p ≤ -3 / 2` avoiding the nonpositive-integer poles of `Γ(p + 1)` and `Γ(2p + 2)`,
`y ↦ y * exp(-y² / (2 t)) * dufresneKernel 0 p y` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_dufresneIntegrand_of_le_neg_three_halves (t : ℝ)
    {p : ℝ} (hp : p ≤ -3 / 2) (hc : ∀ k : ℕ, 2 + 2 * p ≠ -(k : ℝ))
    (hb : ∀ k : ℕ, p + 1 ≠ -(k : ℝ)) :
    ¬ IntegrableOn (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * (t : ℂ))) *
        dufresneKernel 0 (p : ℂ) y) (Ioi 0) volume := by
  intro hint
  have hre : IntegrableOn (fun y : ℝ ↦ Complex.reCLM ((y : ℂ) *
      Complex.exp (-(y : ℂ) ^ 2 / (2 * (t : ℂ))) * dufresneKernel 0 (p : ℂ) y)) (Ioi 0) volume :=
    Complex.reCLM.integrable_comp hint
  refine not_integrableOn_realDufresneIntegrand_of_le_neg_three_halves t hp hc hb
    (hre.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi)
  rw [mem_Ioi] at hy; dsimp only
  have hcast : (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * (t : ℂ))) *
      dufresneKernel 0 (p : ℂ) y =
      ((y * Real.exp (-y ^ 2 / (2 * t)) * realDufresneKernel 0 p y : ℝ) : ℂ) := by
    rw [← ofReal_realDufresneKernel 0 p hy.le]; push_cast; rfl
  rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]

/-- **Unconditional non-integrability across `(-2, -3 / 2)`**: for every `t : ℝ` and every
`p ∈ (-2, -3 / 2)`, neither `p + 1` nor `2p + 2` is a nonpositive integer and Dufresne's moment
integrand fails `IntegrableOn` on `(0, ∞)`. -/
theorem not_integrableOn_dufresneIntegrand_of_mem_Ioo (t : ℝ)
    {p : ℝ} (hp : p ∈ Ioo (-2 : ℝ) (-3 / 2)) :
    ¬ IntegrableOn (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * (t : ℂ))) *
        dufresneKernel 0 (p : ℂ) y) (Ioi 0) volume := by
  refine not_integrableOn_dufresneIntegrand_of_le_neg_three_halves t hp.2.le (fun k hk ↦ ?_)
    (fun k hk ↦ ?_)
  · rcases k with _ | _ | k <;> { push_cast at hk; linarith [hp.1, hp.2] }
  · rcases k with _ | k <;> { push_cast at hk; linarith [hp.1, hp.2] }

/-- At the critical boundary `r = -3 / 2`, `Γ(2r + 2) = Γ(-1) = 0` under Mathlib's totalized Gamma
convention, so `dufresneKernel 0 (-3 / 2) y = 0` identically. -/
theorem dufresneKernel_zero_neg_three_halves (y : ℝ) :
    dufresneKernel 0 (-3 / 2 : ℂ) y = 0 := by
  rw [dufresneKernel_of_ne_neg_one 0 (by norm_num : (-3 / 2 : ℂ) ≠ -1) y]
  have hpole : 2 * (-3 / 2 : ℂ) + 2 = -(1 : ℕ) := by norm_num
  rw [hpole, Complex.Gamma_neg_nat_eq_zero 1, div_zero, zero_mul, zero_mul, zero_mul]

/-- **Failure of Dufresne's moment identity at the boundary `r = -3 / 2`**: for any Brownian motion
`B` under `P` and `0 < t`, `E[(2 A_t^(0))^(-3 / 2)] > 0` is strictly positive and finite, whereas
the right-hand side of Dufresne's integral formula at `p = -3 / 2` vanishes. -/
theorem IsBrownianReal.dufresne_moment_formula_ne_at_neg_three_halves
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, (2 * expBrownianFunctional 0 B t ω) ^ (-3 / 2 : ℝ) ∂P ≠
      (Real.exp 0 / Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3)) *
        ∫ y in Ioi (0 : ℝ),
          y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 0 (-3 / 2) y := by
  have hae : (fun ω ↦ (2 * expBrownianFunctional 0 B t ω) ^ (-3 / 2 : ℝ)) =ᵐ[P]
      fun ω ↦ (2 : ℝ) ^ (-3 / 2 : ℝ) * (expBrownianFunctional 0 B t ω) ^ (-3 / 2 : ℝ) := by
    filter_upwards [hB.ae_pos_expBrownianFunctional 0 ht] with ω hω
    exact Real.mul_rpow zero_le_two hω.le
  have hlhs_pos : 0 < ∫ ω, (2 * expBrownianFunctional 0 B t ω) ^ (-3 / 2 : ℝ) ∂P := by
    rw [integral_congr_ae hae, integral_const_mul]
    exact mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (hB.integral_rpow_expBrownianFunctional_pos 0 ht (-3 / 2))
  have hk0 (y : ℝ) : realDufresneKernel 0 (-3 / 2) y = 0 := by
    have hc : ((-3 / 2 : ℝ) : ℂ) = -3 / 2 := by push_cast; ring
    rw [realDufresneKernel_def, hc, dufresneKernel_zero_neg_three_halves, Complex.zero_re]
  simp [hk0, hlhs_pos.ne']

end UnconditionalChecksAndSharpness

/-! ### Domain-authentic Wiener-space witness -/

section Witness

/-- **Wiener-space witness for Yor's exponential functional and Dufresne's kernel**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with `gluedWienerProcess`, sample paths of
`expBrownianFunctional` are everywhere strictly increasing, the first and second zero-drift moments
satisfy `E[A_t] = (exp(2 t) - 1) / 2` and `E[A_t²] = (exp(8 t) - 4 exp(2 t) + 3) / 24` with
`√t · E[A_t²] → +∞`, Dufresne's moment identity holds at `(μ, r) = (0, 0)`, and the Dufresne
integrand fails `IntegrableOn` on `(0, ∞)` at `p = -7 / 4 < -3 / 2`. -/
theorem exists_gluedWiener_expBrownianFunctional_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
      (∀ μ ω, StrictMono (fun t ↦ expBrownianFunctional μ gluedWienerProcess t ω)) ∧
      (∀ t : ℝ≥0, ∫ ω, expBrownianFunctional 0 gluedWienerProcess t ω ∂stdWienerInfinitePi =
        (Real.exp (2 * (t : ℝ)) - 1) / 2) ∧
      (∀ t : ℝ≥0, ∫ ω, (expBrownianFunctional 0 gluedWienerProcess t ω) ^ 2 ∂stdWienerInfinitePi =
        (Real.exp (8 * (t : ℝ)) - 4 * Real.exp (2 * (t : ℝ)) + 3) / 24) ∧
      Tendsto (fun t : ℝ≥0 ↦ Real.sqrt (t : ℝ) *
        ∫ ω, (expBrownianFunctional 0 gluedWienerProcess t ω) ^ 2 ∂stdWienerInfinitePi)
        atTop atTop ∧
      (∫ ω, (2 * expBrownianFunctional 0 gluedWienerProcess 1 ω) ^ (0 : ℝ) ∂stdWienerInfinitePi =
        (Real.exp 0 / Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ) ^ 3)) *
          ∫ y in Ioi (0 : ℝ),
            y * Real.exp (-y ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * realDufresneKernel 0 0 y) ∧
      ¬ IntegrableOn (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / (2 * (1 : ℂ))) *
          dufresneKernel 0 ((-7 / 4 : ℝ) : ℂ) y) (Ioi 0) volume :=
  ⟨inferInstance,
    isBrownianReal_gluedWienerProcess,
    fun _ ω ↦ strictMono_expBrownianFunctional (continuous_gluedWienerProcess ω),
    isBrownianReal_gluedWienerProcess.integral_expBrownianFunctional_zero_drift,
    isBrownianReal_gluedWienerProcess.integral_sq_expBrownianFunctional_zero_drift,
    isBrownianReal_gluedWienerProcess.tendsto_sqrt_mul_integral_sq_expBrownianFunctional_atTop,
    isBrownianReal_gluedWienerProcess.dufresne_moment_formula_at_zero zero_lt_one,
    not_integrableOn_dufresneIntegrand_of_mem_Ioo 1 ⟨by norm_num, by norm_num⟩⟩

end Witness

end ProbabilityTheory
