/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sigmoid Primitive Activation and Global Regularity Bounds

This module defines and studies the sigmoid primitive activation
$$\varphi_m(z) = \int_0^z \sigma(m u)\,\mathrm{d}u \qquad (m, z \in \mathbb{R}),$$
built on the logistic sigmoid `Real.sigmoid` and linked to `Real.rescaledSoftplus` and
`Real.relu`:

1. **Definition, special values, and softplus relation**: `Real.sigmoidPrimitive`, vanishing at the
   origin (`Real.sigmoidPrimitive_zero`), linear behavior at zero scale
   (`Real.sigmoidPrimitive_zero_scale`), and exact shift identity
   $\varphi_m(z) = \mathrm{sp}_m(z) - (\ln 2)/m$ for $m \ne 0$
   (`Real.sigmoidPrimitive_eq_rescaledSoftplus`).
2. **Differential calculus, smoothness, and strict monotonicity**: exact first and second
   derivatives (`Real.hasDerivAt_sigmoidPrimitive`, `Real.deriv_sigmoidPrimitive`,
   `Real.hasDerivAt_deriv_sigmoidPrimitive`, `Real.deriv_deriv_sigmoidPrimitive`), global
   differentiability and continuity, $C^n$ regularity for all `n : WithTop ℕ∞`
   (`Real.contDiff_sigmoidPrimitive`), strict monotonicity (`Real.strictMono_sigmoidPrimitive`),
   and injectivity for nonzero scale (`Real.sigmoidPrimitive_injective`).
3. **Lipschitz regularity and uniform rectified-linear approximation**: global $1$-Lipschitz
   continuity (`Real.lipschitzWith_one_sigmoidPrimitive`), uniform error bounds
   $|\varphi_m(z) - \mathrm{ReLU}(z)| \le (\ln 2)/m \le m^{-1}$ for $m > 0$
   (`Real.abs_sigmoidPrimitive_sub_relu_le`, `Real.abs_sigmoidPrimitive_sub_relu_le_inv`), and the
   linear envelope $|\varphi_m(z)| \le |z|$ (`Real.abs_sigmoidPrimitive_le`).
4. **Global derivative bounds and exponential tail estimates**: $|\varphi_m'(z)| \le 1$
   (`Real.abs_deriv_sigmoidPrimitive_le_one`), $|\varphi_m''(z)| \le |m|/4$
   (`Real.abs_deriv_deriv_sigmoidPrimitive_le`), the uniform product bound
   $|\varphi_m''(z)\,\varphi_m(z)| \le 1$ for $m > 0$
   (`Real.abs_deriv_deriv_mul_sigmoidPrimitive_le`), and quadratic sigmoid indicator tail bounds
   (`Real.one_sub_sigmoid_mul_sq_le`, `Real.abs_sigmoid_mul_sq_sub_indicator_le`).
5. **Separation witnesses**: strict separation from `Real.relu` and `Real.rescaledSoftplus`
   (`Real.exists_sigmoidPrimitive_strictPos_ne_relu`,
   `Real.exists_sigmoidPrimitive_ne_rescaledSoftplus`).

## Main declarations

* `Real.sigmoidPrimitive`, `Real.sigmoidPrimitive_def`, `Real.sigmoidPrimitive_zero`,
  `Real.sigmoidPrimitive_zero_scale`, `Real.sigmoidPrimitive_eq_rescaledSoftplus`.
* `Real.hasDerivAt_sigmoidPrimitive`, `Real.deriv_sigmoidPrimitive`,
  `Real.differentiable_sigmoidPrimitive`, `Real.continuous_sigmoidPrimitive`,
  `Real.hasDerivAt_deriv_sigmoidPrimitive`, `Real.deriv_deriv_sigmoidPrimitive`,
  `Real.contDiff_sigmoidPrimitive`, `Real.strictMono_sigmoidPrimitive`,
  `Real.sigmoidPrimitive_injective`.
* `Real.lipschitzWith_one_sigmoidPrimitive`, `Real.abs_sigmoidPrimitive_sub_relu_le`,
  `Real.abs_sigmoidPrimitive_sub_relu_le_inv`, `Real.abs_sigmoidPrimitive_le`.
* `Real.abs_deriv_sigmoidPrimitive_le_one`, `Real.abs_deriv_deriv_sigmoidPrimitive_le`,
  `Real.abs_deriv_deriv_mul_sigmoidPrimitive_le`, `Real.one_sub_sigmoid_mul_sq_le`,
  `Real.abs_sigmoid_mul_sq_sub_indicator_le`.
* `Real.exists_sigmoidPrimitive_strictPos_ne_relu`,
  `Real.exists_sigmoidPrimitive_ne_rescaledSoftplus`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace Real

/-! ### 1. Definition, Special Values, and Softplus Relation -/

/-- The sigmoid primitive activation $\varphi_m(z) = \int_0^z \sigma(m u)\,\mathrm{d}u$. -/
def sigmoidPrimitive (m z : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..z, Real.sigmoid (m * u)

/-- Definitional expansion of `Real.sigmoidPrimitive`. -/
theorem sigmoidPrimitive_def (m z : ℝ) :
    sigmoidPrimitive m z = ∫ u in (0 : ℝ)..z, Real.sigmoid (m * u) := by
  rfl

/-- Evaluation at the origin: `Real.sigmoidPrimitive m 0 = 0`. -/
@[simp, grind =]
theorem sigmoidPrimitive_zero (m : ℝ) : sigmoidPrimitive m 0 = 0 := by
  rw [sigmoidPrimitive_def, intervalIntegral.integral_same]

/-- Evaluation at zero scale: `Real.sigmoidPrimitive 0 z = z / 2`. -/
@[simp, grind =]
theorem sigmoidPrimitive_zero_scale (z : ℝ) : sigmoidPrimitive 0 z = z / 2 := by
  simp [sigmoidPrimitive_def, div_eq_mul_inv]

private lemma sigmoid_eq_exp_div (x : ℝ) :
    Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  field_simp [hpos.ne']
  ring

/-- For nonzero scale `m ≠ 0`, `Real.sigmoidPrimitive m` equals `Real.rescaledSoftplus m`
shifted by `-Real.log 2 / m`. -/
theorem sigmoidPrimitive_eq_rescaledSoftplus {m : ℝ} (hm : m ≠ 0) (z : ℝ) :
    sigmoidPrimitive m z = rescaledSoftplus m z - Real.log 2 / m := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (rescaledSoftplus m) (Real.sigmoid (m * u)) u := fun u _ ↦ by
    simpa only [sigmoid_eq_exp_div] using hasDerivAt_rescaledSoftplus hm u
  have hint : IntervalIntegrable (fun u ↦ Real.sigmoid (m * u)) volume 0 z :=
    (_root_.continuous_sigmoid.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 z
  rw [sigmoidPrimitive_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
    rescaledSoftplus_zero]

/-! ### 2. Derivatives, Smoothness, and Monotonicity -/

/-- The sigmoid primitive `Real.sigmoidPrimitive m` has derivative `Real.sigmoid (m * z)` at
every `z : ℝ`. -/
theorem hasDerivAt_sigmoidPrimitive (m z : ℝ) :
    HasDerivAt (sigmoidPrimitive m) (Real.sigmoid (m * z)) z := by
  have hfun : sigmoidPrimitive m = fun y ↦ ∫ u in (0 : ℝ)..y, Real.sigmoid (m * u) :=
    funext (sigmoidPrimitive_def m)
  rw [hfun]
  have hcont : Continuous (fun u : ℝ ↦ Real.sigmoid (m * u)) :=
    _root_.continuous_sigmoid.comp (continuous_const.mul continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 z)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- Closed form for the first derivative: `deriv (sigmoidPrimitive m) z = Real.sigmoid (m * z)`.
-/
@[simp]
theorem deriv_sigmoidPrimitive (m z : ℝ) :
    deriv (sigmoidPrimitive m) z = Real.sigmoid (m * z) :=
  (hasDerivAt_sigmoidPrimitive m z).deriv

/-- `Real.sigmoidPrimitive m` is differentiable on `ℝ` for every `m : ℝ`. -/
theorem differentiable_sigmoidPrimitive (m : ℝ) : Differentiable ℝ (sigmoidPrimitive m) :=
  fun z ↦ (hasDerivAt_sigmoidPrimitive m z).differentiableAt

/-- `Real.sigmoidPrimitive m` is continuous on `ℝ` for every `m : ℝ`. -/
@[fun_prop]
theorem continuous_sigmoidPrimitive (m : ℝ) : Continuous (sigmoidPrimitive m) :=
  (differentiable_sigmoidPrimitive m).continuous

/-- Second derivative `HasDerivAt` formula for `Real.sigmoidPrimitive m`. -/
theorem hasDerivAt_deriv_sigmoidPrimitive (m z : ℝ) :
    HasDerivAt (deriv (sigmoidPrimitive m))
      (m * Real.sigmoid (m * z) * (1 - Real.sigmoid (m * z))) z := by
  have hfun : deriv (sigmoidPrimitive m) = fun u ↦ Real.sigmoid (m * u) :=
    funext (deriv_sigmoidPrimitive m)
  rw [hfun]
  have hmul : HasDerivAt (fun u : ℝ ↦ m * u) m z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul m
  have hcomp := (Real.hasDerivAt_sigmoid (m * z)).comp z hmul
  have hf : (fun u : ℝ ↦ Real.sigmoid (m * u)) = Real.sigmoid ∘ fun u : ℝ ↦ m * u := rfl
  rw [hf]
  convert hcomp using 1
  ring

/-- Closed form for the second derivative of `Real.sigmoidPrimitive m`. -/
theorem deriv_deriv_sigmoidPrimitive (m z : ℝ) :
    deriv (deriv (sigmoidPrimitive m)) z =
      m * Real.sigmoid (m * z) * (1 - Real.sigmoid (m * z)) :=
  (hasDerivAt_deriv_sigmoidPrimitive m z).deriv

/-- `Real.sigmoidPrimitive m` is $C^n$ smooth for every `n : WithTop ℕ∞` and `m : ℝ`. -/
theorem contDiff_sigmoidPrimitive {n : WithTop ℕ∞} (m : ℝ) :
    ContDiff ℝ n (sigmoidPrimitive m) := by
  by_cases hm : m = 0
  · subst hm
    rw [show sigmoidPrimitive 0 = fun z ↦ z / 2 from funext sigmoidPrimitive_zero_scale]
    exact contDiff_id.div_const 2
  · rw [show sigmoidPrimitive m = fun z ↦ rescaledSoftplus m z - Real.log 2 / m from
      funext (sigmoidPrimitive_eq_rescaledSoftplus hm)]
    exact (contDiff_rescaledSoftplus m).sub contDiff_const

/-- `Real.sigmoidPrimitive m` is strictly increasing on `ℝ` for every `m : ℝ`. -/
theorem strictMono_sigmoidPrimitive (m : ℝ) : StrictMono (sigmoidPrimitive m) :=
  strictMono_of_deriv_pos fun z ↦ by
    rw [deriv_sigmoidPrimitive]
    exact Real.sigmoid_pos (m * z)

/-- For nonzero scale `m ≠ 0`, `Real.sigmoidPrimitive m` is injective on `ℝ`. -/
theorem sigmoidPrimitive_injective {m : ℝ} (hm : m ≠ 0) :
    Function.Injective (sigmoidPrimitive m) := by
  intro z₁ z₂ hz
  rw [sigmoidPrimitive_eq_rescaledSoftplus hm, sigmoidPrimitive_eq_rescaledSoftplus hm,
    sub_left_inj, rescaledSoftplus_def, rescaledSoftplus_def] at hz
  have hsp := congrArg (m * ·) hz
  rw [mul_inv_cancel_left₀ hm, mul_inv_cancel_left₀ hm] at hsp
  exact mul_left_cancel₀ hm (Real.strictMono_softplus.injective hsp)

/-! ### 3. Lipschitz Regularity and Uniform ReLU Approximation -/

/-- Global bound `|deriv (sigmoidPrimitive m) z| ≤ 1` for all `m, z : ℝ`. -/
theorem abs_deriv_sigmoidPrimitive_le_one (m z : ℝ) :
    |deriv (sigmoidPrimitive m) z| ≤ 1 := by
  rw [deriv_sigmoidPrimitive, abs_of_pos (Real.sigmoid_pos _)]
  exact (Real.sigmoid_lt_one _).le

/-- `Real.sigmoidPrimitive m` is `1`-Lipschitz on `ℝ` for every `m : ℝ`. -/
theorem lipschitzWith_one_sigmoidPrimitive (m : ℝ) :
    LipschitzWith 1 (sigmoidPrimitive m) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_sigmoidPrimitive m) fun z ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
  exact abs_deriv_sigmoidPrimitive_le_one m z

/-- Uniform ReLU approximation error `|sigmoidPrimitive m z - Real.relu z| ≤ Real.log 2 / m`
for `m > 0` and all `z : ℝ`. -/
theorem abs_sigmoidPrimitive_sub_relu_le {m : ℝ} (hm : 0 < m) (z : ℝ) :
    |sigmoidPrimitive m z - Real.relu z| ≤ Real.log 2 / m := by
  rw [sigmoidPrimitive_eq_rescaledSoftplus hm.ne' z]
  have hpos : 0 < rescaledSoftplus m z - Real.relu z := rescaledSoftplus_sub_relu_pos hm z
  have hle : rescaledSoftplus m z - Real.relu z ≤ Real.log 2 / m :=
    rescaledSoftplus_sub_relu_le hm z
  have hdiv_pos : 0 < Real.log 2 / m := div_pos (Real.log_pos one_lt_two) hm
  rw [abs_le]
  constructor <;> linarith

/-- Uniform `m⁻¹` ReLU approximation bound `|sigmoidPrimitive m z - Real.relu z| ≤ m⁻¹`
for `m > 0` and all `z : ℝ`. -/
theorem abs_sigmoidPrimitive_sub_relu_le_inv {m : ℝ} (hm : 0 < m) (z : ℝ) :
    |sigmoidPrimitive m z - Real.relu z| ≤ m⁻¹ := by
  have hlog : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hdiv : Real.log 2 / m ≤ m⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hm.le) hlog.le
  exact (abs_sigmoidPrimitive_sub_relu_le hm z).trans hdiv

/-- Linear envelope `|sigmoidPrimitive m z| ≤ |z|` for `m > 0` and all `z : ℝ`. -/
theorem abs_sigmoidPrimitive_le {m : ℝ} (hm : 0 < m) (z : ℝ) :
    |sigmoidPrimitive m z| ≤ |z| := by
  rcases le_total 0 z with hz | hz
  · have h0 : 0 ≤ sigmoidPrimitive m z := by
      simpa [sigmoidPrimitive_zero] using (strictMono_sigmoidPrimitive m).monotone hz
    have hle : sigmoidPrimitive m z ≤ z := by
      have hsp := rescaledSoftplus_sub_relu_le hm z
      rw [Real.relu_of_nonneg hz] at hsp
      rw [sigmoidPrimitive_eq_rescaledSoftplus hm.ne' z]
      have hdiv_pos : 0 ≤ Real.log 2 / m :=
        div_nonneg (Real.log_nonneg (by norm_num)) hm.le
      linarith
    rw [abs_of_nonneg h0, abs_of_nonneg hz]
    exact hle
  · have hlip := (lipschitzWith_one_sigmoidPrimitive m).dist_le_mul z 0
    rw [sigmoidPrimitive_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, NNReal.coe_one,
      one_mul] at hlip
    exact hlip

/-! ### 4. Global Second-Derivative and Tail Estimates -/

/-- Global second-derivative bound `|deriv (deriv (sigmoidPrimitive m)) z| ≤ |m| / 4`. -/
theorem abs_deriv_deriv_sigmoidPrimitive_le (m z : ℝ) :
    |deriv (deriv (sigmoidPrimitive m)) z| ≤ |m| / 4 := by
  rw [deriv_deriv_sigmoidPrimitive]
  set s := Real.sigmoid (m * z)
  have hs0 : 0 ≤ s := (Real.sigmoid_pos _).le
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr (Real.sigmoid_lt_one _).le
  have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * s - 1)]
  rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hs0 hs1)]
  calc |m| * (s * (1 - s)) ≤ |m| * (1 / 4) := mul_le_mul_of_nonneg_left hprod (abs_nonneg m)
    _ = |m| / 4 := by ring

private lemma sigmoid_mul_one_sub_sigmoid_le_exp_neg_abs (x : ℝ) :
    Real.sigmoid x * (1 - Real.sigmoid x) ≤ Real.exp (-|x|) := by
  rw [← Real.sigmoid_neg]
  have hsym : Real.sigmoid x * Real.sigmoid (-x) = Real.sigmoid |x| * Real.sigmoid (-|x|) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, neg_neg, mul_comm]
  have hle1 : Real.sigmoid |x| ≤ 1 := (Real.sigmoid_lt_one _).le
  have hle2 : Real.sigmoid (-|x|) ≤ Real.exp (-|x|) := by
    rw [Real.sigmoid_def, neg_neg, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (by linarith)
  rw [hsym]
  calc Real.sigmoid |x| * Real.sigmoid (-|x|)
      ≤ 1 * Real.exp (-|x|) :=
        mul_le_mul hle1 hle2 (Real.sigmoid_pos _).le zero_le_one
    _ = Real.exp (-|x|) := one_mul _

/-- Uniform product bound `|φ_m''(z) * φ_m(z)| ≤ 1` for `m > 0` and all `z : ℝ`. -/
theorem abs_deriv_deriv_mul_sigmoidPrimitive_le {m : ℝ} (hm : 0 < m) (z : ℝ) :
    |deriv (deriv (sigmoidPrimitive m)) z * sigmoidPrimitive m z| ≤ 1 := by
  rw [deriv_deriv_sigmoidPrimitive, abs_mul, mul_assoc, abs_mul, abs_of_pos hm,
    abs_of_nonneg (mul_nonneg (Real.sigmoid_pos _).le
      (sub_nonneg.mpr (Real.sigmoid_lt_one _).le))]
  have h1 :
      m * (Real.sigmoid (m * z) * (1 - Real.sigmoid (m * z))) * |sigmoidPrimitive m z| ≤
        m * Real.exp (-|m * z|) * |z| :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left (sigmoid_mul_one_sub_sigmoid_le_exp_neg_abs (m * z)) hm.le)
      (abs_sigmoidPrimitive_le hm z) (abs_nonneg _) (mul_nonneg hm.le (Real.exp_pos _).le)
  have habs : |m * z| = m * |z| := by rw [abs_mul, abs_of_pos hm]
  have hexp_bd : m * |z| * Real.exp (-(m * |z|)) ≤ 1 := by
    have hle : m * |z| ≤ Real.exp (m * |z|) := by linarith [Real.add_one_le_exp (m * |z|)]
    calc m * |z| * Real.exp (-(m * |z|))
        ≤ Real.exp (m * |z|) * Real.exp (-(m * |z|)) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc m * (Real.sigmoid (m * z) * (1 - Real.sigmoid (m * z))) * |sigmoidPrimitive m z|
      ≤ m * Real.exp (-|m * z|) * |z| := h1
    _ = m * |z| * Real.exp (-(m * |z|)) := by rw [habs]; ring
    _ ≤ 1 := hexp_bd

private lemma one_sub_sigmoid_sq_le_two_exp_neg_abs {x : ℝ} (hx : 0 ≤ x) :
    1 - (Real.sigmoid x) ^ 2 ≤ 2 * Real.exp (-|x|) := by
  have h1 : 1 - Real.sigmoid x ≤ Real.exp (-|x|) := by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, abs_of_nonneg hx, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (by linarith)
  have h2 : 1 + Real.sigmoid x ≤ 2 := by linarith [Real.sigmoid_lt_one x]
  have hpos : 0 ≤ 1 + Real.sigmoid x := by linarith [Real.sigmoid_pos x]
  calc 1 - (Real.sigmoid x) ^ 2
      = (1 - Real.sigmoid x) * (1 + Real.sigmoid x) := by ring
    _ ≤ Real.exp (-|x|) * 2 := mul_le_mul h1 h2 hpos (Real.exp_pos _).le
    _ = 2 * Real.exp (-|x|) := mul_comm _ _

/-- Exponential tail bound `1 - σ(m z)^2 ≤ 2 * exp (-m z)` for `m ≥ 0` and `z ≥ 0`. -/
theorem one_sub_sigmoid_mul_sq_le {m z : ℝ} (hm : 0 ≤ m) (hz : 0 ≤ z) :
    1 - (Real.sigmoid (m * z)) ^ 2 ≤ 2 * Real.exp (-m * z) := by
  have hmz : 0 ≤ m * z := mul_nonneg hm hz
  simpa only [abs_of_nonneg hmz, neg_mul] using one_sub_sigmoid_sq_le_two_exp_neg_abs hmz

/-- Exponential tail estimate comparing `σ(m z)^2` to the positive-halfline indicator for
`m > 0` and `z ≠ 0`. -/
theorem abs_sigmoid_mul_sq_sub_indicator_le {m z : ℝ} (hm : 0 < m) (hz : z ≠ 0) :
    |(Real.sigmoid (m * z)) ^ 2 - (if 0 < z then (1 : ℝ) else 0)| ≤ 2 * Real.exp (-m * |z|) := by
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · rw [ite_eq_right (fun h ↦ hz_neg.not_gt h), sub_zero,
      abs_of_pos (sq_pos_of_pos (Real.sigmoid_pos _)), abs_of_neg hz_neg]
    have hs : Real.sigmoid (m * z) ≤ Real.exp (-m * (-z)) := by
      rw [Real.sigmoid_def]
      calc (1 + Real.exp (-(m * z)))⁻¹
          ≤ (Real.exp (-(m * z)))⁻¹ := inv_anti₀ (Real.exp_pos _) (by linarith)
        _ = Real.exp (-m * (-z)) := by rw [← Real.exp_neg]; congr 1; ring
    have hs1 : Real.sigmoid (m * z) ≤ 1 := (Real.sigmoid_lt_one _).le
    calc (Real.sigmoid (m * z)) ^ 2
        = Real.sigmoid (m * z) * Real.sigmoid (m * z) := sq _
      _ ≤ Real.sigmoid (m * z) * 1 := mul_le_mul_of_nonneg_left hs1 (Real.sigmoid_pos _).le
      _ = Real.sigmoid (m * z) := mul_one _
      _ ≤ Real.exp (-m * (-z)) := hs
      _ ≤ 2 * Real.exp (-m * (-z)) := by linarith [Real.exp_pos (-m * (-z))]
  · rw [ite_eq_left hz_pos, abs_sub_comm, abs_of_pos, abs_of_pos hz_pos]
    · exact one_sub_sigmoid_mul_sq_le hm.le hz_pos.le
    · rw [sub_pos, sq_lt_one_iff_abs_lt_one, abs_of_pos (Real.sigmoid_pos _)]
      exact Real.sigmoid_lt_one _

/-! ### 5. Separation Witnesses -/

/-- Witness showing `Real.sigmoidPrimitive m` is distinct from `Real.relu` for `m > 0`. -/
theorem exists_sigmoidPrimitive_strictPos_ne_relu :
    ∃ m z : ℝ, 0 < m ∧ sigmoidPrimitive m z ≠ Real.relu z := by
  refine ⟨1, 1, one_pos, ne_of_lt ?_⟩
  rw [sigmoidPrimitive_eq_rescaledSoftplus one_ne_zero, rescaledSoftplus_one,
    Real.softplus_def, div_one, Real.relu_of_nonneg zero_le_one,
    ← Real.log_div (by positivity) two_ne_zero]
  have h1 : (1 + Real.exp 1) / 2 < Real.exp 1 := by
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  exact (Real.log_lt_log (by positivity) h1).trans_eq (Real.log_exp 1)

/-- Witness showing `Real.sigmoidPrimitive m` is distinct from `Real.rescaledSoftplus m` for
`m > 0`. -/
theorem exists_sigmoidPrimitive_ne_rescaledSoftplus :
    ∃ m z : ℝ, 0 < m ∧ sigmoidPrimitive m z ≠ rescaledSoftplus m z := by
  refine ⟨1, 0, one_pos, ?_⟩
  rw [sigmoidPrimitive_zero, rescaledSoftplus_zero, div_one]
  exact (Real.log_pos one_lt_two).ne

end Real
