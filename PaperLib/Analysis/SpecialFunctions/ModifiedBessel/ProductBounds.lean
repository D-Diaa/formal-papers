/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan

/-!
# Argument Monotonicity, Product Bounds, and Improper Integrals for Modified Bessel Functions

Baricz–Ponnusamy logarithmic derivative bounds, Baricz argument monotonicity of `I_ν(x) K_ν(x)` on
`(0, ∞)`, small- and large-argument boundary asymptotics with the uniform bound
`I_ν(x) K_ν(x) < 1 / (2 ν)`, power-weighted antiderivatives, improper integrals involving
`K_0` and `K_1`, the exact `ν = 1 / 2` product formula, and endpoint sharpness at `x = 0`, all
established under standard Lean axioms.

## Main results

* `PaperLib.Real.mul_deriv_besselI_div_lt_sqrt`, `PaperLib.Real.mul_deriv_besselK_div_lt_neg_sqrt`:
  Baricz–Ponnusamy logarithmic derivative inequalities on `(0, ∞)`.
* `PaperLib.Real.hasDerivAt_besselI_mul_besselK`, `PaperLib.Real.deriv_besselI_mul_besselK`,
  `PaperLib.Real.deriv_besselI_mul_besselK_neg`, `PaperLib.Real.strictAntiOn_besselI_mul_besselK`:
  derivative formula, strict negativity, and strict argument anti-monotonicity of
  `x ↦ besselI ν x * besselK ν x` on `(0, ∞)` for `0 ≤ ν`.
* `PaperLib.Real.tendsto_besselI_mul_besselK_nhdsGT_zero`,
  `PaperLib.Real.besselI_mul_besselK_lt_inv_two_mul`,
  `PaperLib.Real.tendsto_two_mul_besselI_mul_besselK_atTop`,
  `PaperLib.Real.tendsto_besselI_mul_besselK_atTop`:
  endpoint limits at `0⁺` and `∞`, and the uniform bound `besselI ν x * besselK ν x < 1 / (2 * ν)`
  for `0 < ν` and `0 < x`.
* `PaperLib.Real.hasDerivAt_rpow_mul_besselI`, `PaperLib.Real.hasDerivAt_neg_rpow_mul_besselK`,
  `PaperLib.Real.hasDerivAt_neg_mul_besselK_one`: power-weighted antiderivative identities on
  `(0, ∞)`.
* `PaperLib.Real.tendsto_self_mul_besselK_one_nhdsGT_zero`,
  `PaperLib.Real.tendsto_rpow_mul_besselK_atTop`,
  `PaperLib.Real.integrableOn_mul_besselK_zero_Ioi`,
  `PaperLib.Real.integrableOn_mul_besselK_zero_Ioi_of_nonneg`,
  `PaperLib.Real.integrableOn_mul_besselK_zero_Ioc`, `PaperLib.Real.integrableOn_besselK_one_Ioi`,
  `PaperLib.Real.integrableOn_mul_besselK_zero_mul_log_Ioi`,
  `PaperLib.Real.integrableOn_mul_besselK_zero_mul_log_Ioi_of_nonneg`: asymptotic decay,
  integrability, and `PaperLib.Real.integral_Ioi_mul_besselK_zero`,
  `PaperLib.Real.integral_Ioi_mul_besselK_zero_of_pos`,
  `PaperLib.Real.integral_Ioc_mul_besselK_zero`, `PaperLib.Real.integral_Ioi_besselK_one`,
  `PaperLib.Real.integral_Ioi_mul_besselK_zero_mul_log`: exact improper and partial modified
  Bessel integrals.
* `PaperLib.Real.besselI_half_mul_besselK_half`,
  `PaperLib.Real.not_strictAntiOn_besselI_mul_besselK_Ici_zero`: closed-form `ν = 1 / 2` product
  identity and endpoint sharpness witness on `[0, ∞)`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapters 1,
  7, and 8, ISBN 0-07-100276-6.
* [E. T. Whittaker and G. N. Watson, *A course of modern analysis*][WW21] (2021), Cambridge
  University Press, Chapter XVII, doi:10.1017/9781009004091, ISBN 978-1-316-51893-9, Zbl 1468.30001.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press (1944).
* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark, *NIST Handbook of Mathematical
  Functions*, Cambridge University Press (2010), Chapter 10.

## Tags

modified Bessel functions, Baricz-Ponnusamy inequality, product monotonicity, improper integrals
-/

public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology

namespace PaperLib.Real

/-! ### Baricz–Ponnusamy logarithmic derivative bounds -/

/-- **Baricz–Ponnusamy logarithmic derivative bound for `Real.besselI`**: for `0 ≤ ν` and `0 < x`,
`x * deriv (besselI ν) x / besselI ν x < √(x ^ 2 + ν ^ 2)`. -/
theorem mul_deriv_besselI_div_lt_sqrt {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    x * deriv (besselI ν) x / besselI ν x < √(x ^ 2 + ν ^ 2) := by
  have hI_pos : 0 < besselI ν x := besselI_pos (by linarith) hx
  have hseg := besselI_div_besselI_lt_div_add_sqrt (ν := ν + 1 / 2) (by linarith) hx
  rw [show ν + 1 / 2 + 1 / 2 = ν + 1 by ring, show ν + 1 / 2 - 1 / 2 = ν by ring] at hseg
  have hs_lt : √(x ^ 2 + ν ^ 2) < √((ν + 1 / 2) ^ 2 + x ^ 2) := by
    refine sqrt_lt_sqrt (by positivity) ?_
    nlinarith
  have hden_pos : 0 < ν + √(x ^ 2 + ν ^ 2) := by positivity
  have hden_lt : ν + √(x ^ 2 + ν ^ 2) < ν + 1 / 2 + √((ν + 1 / 2) ^ 2 + x ^ 2) := by linarith
  have hratio : besselI (ν + 1) x / besselI ν x < x / (ν + √(x ^ 2 + ν ^ 2)) :=
    hseg.trans (div_lt_div_of_pos_left hx hden_pos hden_lt)
  have hmul : x * (besselI (ν + 1) x / besselI ν x) + ν <
      x * (x / (ν + √(x ^ 2 + ν ^ 2))) + ν := by
    nlinarith
  have heq : x * deriv (besselI ν) x / besselI ν x =
      x * (besselI (ν + 1) x / besselI ν x) + ν := by
    rw [deriv_besselI ν hx.ne']
    field_simp [hx.ne', hI_pos.ne']
  have hrat : x * (x / (ν + √(x ^ 2 + ν ^ 2))) + ν = √(x ^ 2 + ν ^ 2) := by
    field_simp [hden_pos.ne']
    linear_combination -sq_sqrt (by positivity : 0 ≤ x ^ 2 + ν ^ 2)
  linarith

/-- **Baricz–Ponnusamy logarithmic derivative bound for `Real.besselK`**: for any `ν : ℝ` and
`0 < x`, `x * deriv (besselK ν) x / besselK ν x < -√(x ^ 2 + ν ^ 2)`. -/
theorem mul_deriv_besselK_div_lt_neg_sqrt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (besselK ν) x / besselK ν x < -√(x ^ 2 + ν ^ 2) := by
  have h := sqrt_sq_add_sq_lt_besselKLogDeriv ν hx
  rw [besselKLogDeriv_def] at h
  linarith [show -x * deriv (besselK ν) x / besselK ν x =
    -(x * deriv (besselK ν) x / besselK ν x) by ring]

/-! ### Argument monotonicity of `I_ν(x) K_ν(x)` -/

/-- Product-rule derivative of `t ↦ besselI ν t * besselK ν t` at any `x > 0`. -/
theorem hasDerivAt_besselI_mul_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ besselI ν t * besselK ν t)
      (deriv (besselI ν) x * besselK ν x + besselI ν x * deriv (besselK ν) x) x :=
  ((hasDerivAt_besselI ν hx.ne').differentiableAt.hasDerivAt).mul
    ((hasDerivAt_besselK ν hx).differentiableAt.hasDerivAt)

/-- Derivative value of `t ↦ besselI ν t * besselK ν t` at any `x > 0`. -/
theorem deriv_besselI_mul_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun t ↦ besselI ν t * besselK ν t) x =
      deriv (besselI ν) x * besselK ν x + besselI ν x * deriv (besselK ν) x :=
  (hasDerivAt_besselI_mul_besselK ν hx).deriv

/-- Strict negativity of the derivative of `t ↦ besselI ν t * besselK ν t` for `0 ≤ ν` and
`0 < x`. -/
theorem deriv_besselI_mul_besselK_neg {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    deriv (fun t ↦ besselI ν t * besselK ν t) x < 0 := by
  rw [deriv_besselI_mul_besselK ν hx]
  have hI_pos : 0 < besselI ν x := besselI_pos (by linarith) hx
  have hK_pos : 0 < besselK ν x := besselK_pos ν hx
  have hsum : x * deriv (besselI ν) x / besselI ν x +
      x * deriv (besselK ν) x / besselK ν x < 0 := by
    linarith [mul_deriv_besselI_div_lt_sqrt hν hx, mul_deriv_besselK_div_lt_neg_sqrt ν hx]
  have hid : x * (deriv (besselI ν) x * besselK ν x + besselI ν x * deriv (besselK ν) x) =
      (besselI ν x * besselK ν x) *
        (x * deriv (besselI ν) x / besselI ν x + x * deriv (besselK ν) x / besselK ν x) := by
    field_simp [hI_pos.ne', hK_pos.ne']
  have hmul : x * (deriv (besselI ν) x * besselK ν x +
      besselI ν x * deriv (besselK ν) x) < 0 := by
    rw [hid]
    exact mul_neg_of_pos_of_neg (mul_pos hI_pos hK_pos) hsum
  nlinarith

/-- **Baricz argument monotonicity**: for `0 ≤ ν`, `x ↦ besselI ν x * besselK ν x` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_besselI_mul_besselK {ν : ℝ} (hν : 0 ≤ ν) :
    StrictAntiOn (fun x ↦ besselI ν x * besselK ν x) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_besselI_mul_besselK ν hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  exact deriv_besselI_mul_besselK_neg hν hx

/-! ### Endpoint asymptotics and uniform product bound -/

/-- Small-argument limit of the product: for `0 < ν`,
`besselI ν x * besselK ν x → 1 / (2 * ν)` as `x → 0⁺`. -/
theorem tendsto_besselI_mul_besselK_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun x ↦ besselI ν x * besselK ν x) (𝓝[>] 0) (𝓝 (1 / (2 * ν))) := by
  have hprod := (tendsto_rpow_neg_mul_besselI_nhdsGT ν).mul
    (tendsto_rpow_mul_besselK_nhdsGT_zero hν)
  have hG : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν).ne'
  have h2ne : (2 : ℝ) ^ ν ≠ 0 := (rpow_pos_of_pos two_pos ν).ne'
  have h2pow : (2 : ℝ) ^ (ν - 1) = (2 : ℝ) ^ ν / 2 := by
    rw [sub_eq_add_neg, rpow_add two_pos, rpow_neg_one, div_eq_mul_inv]
  have hlim : (2 ^ ν * Gamma (ν + 1))⁻¹ * ((2 : ℝ) ^ (ν - 1) * Gamma ν) = 1 / (2 * ν) := by
    rw [Gamma_add_one hν.ne', h2pow]
    field_simp [hν.ne', hG, h2ne]
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hxpow : x ^ (-ν) * x ^ ν = 1 := by
    rw [← rpow_add hx, neg_add_cancel, rpow_zero]
  linear_combination besselI ν x * besselK ν x * hxpow

/-- **Uniform product bound**: for `0 < ν` and `0 < x`,
`besselI ν x * besselK ν x < 1 / (2 * ν)`. -/
theorem besselI_mul_besselK_lt_inv_two_mul {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    besselI ν x * besselK ν x < 1 / (2 * ν) := by
  let y : ℝ := x / 2
  have hy_pos : 0 < y := half_pos hx
  have hlt : besselI ν x * besselK ν x < besselI ν y * besselK ν y :=
    strictAntiOn_besselI_mul_besselK hν.le hy_pos hx (half_lt_self hx)
  have hle : besselI ν y * besselK ν y ≤ 1 / (2 * ν) := by
    refine ge_of_tendsto (tendsto_besselI_mul_besselK_nhdsGT_zero hν) ?_
    filter_upwards [Ioo_mem_nhdsGT hy_pos] with t ht
    exact (strictAntiOn_besselI_mul_besselK hν.le ht.1 hy_pos ht.2).le
  exact hlt.trans_le hle

/-- Scaled large-argument product limit: for every `ν : ℝ`,
`2 * x * (besselI ν x * besselK ν x) → 1` as `x → ∞`. -/
theorem tendsto_two_mul_besselI_mul_besselK_atTop (ν : ℝ) :
    Tendsto (fun x ↦ 2 * x * (besselI ν x * besselK ν x)) atTop (𝓝 1) := by
  have hprod := (tendsto_sqrt_mul_exp_neg_mul_besselI ν).mul (tendsto_sqrt_mul_exp_mul_besselK ν)
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hsqrt : √(2 * π * x) * √(2 * x / π) = 2 * x := by
    rw [← sqrt_mul (by positivity),
      show (2 * π * x) * (2 * x / π) = (2 * x) ^ 2 by field_simp [pi_ne_zero],
      sqrt_sq (by positivity)]
  have hexp : exp (-x) * exp x = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  calc (√(2 * π * x) * exp (-x) * besselI ν x) * (√(2 * x / π) * exp x * besselK ν x)
      = (√(2 * π * x) * √(2 * x / π)) * (exp (-x) * exp x) * (besselI ν x * besselK ν x) := by
        ring
    _ = 2 * x * (besselI ν x * besselK ν x) := by rw [hsqrt, hexp, mul_one]

/-- Large-argument decay of the product: for every `ν : ℝ`,
`besselI ν x * besselK ν x → 0` as `x → ∞`. -/
theorem tendsto_besselI_mul_besselK_atTop (ν : ℝ) :
    Tendsto (fun x ↦ besselI ν x * besselK ν x) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ (2 * x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hprod := (tendsto_two_mul_besselI_mul_besselK_atTop ν).mul hinv
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']

/-! ### Power-weighted antiderivatives and improper modified Bessel integrals -/

private lemma hasDerivAt_rpow_add_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (ν + 1)) ((ν + 1) * x ^ ν) x := by
  simpa [add_sub_cancel_right] using hasDerivAt_rpow_const (p := ν + 1) (Or.inl hx.ne')

private lemma rpow_add_one_div_self (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ (ν + 1) / x = x ^ ν := by
  rw [rpow_add_one hx.ne', mul_div_cancel_right₀ _ hx.ne']

/-- Power-weighted antiderivative of `Real.besselI`: for `ν : ℝ` and `0 < x`,
`HasDerivAt (fun t ↦ t ^ (ν + 1) * besselI (ν + 1) t) (x ^ (ν + 1) * besselI ν x) x`. -/
theorem hasDerivAt_rpow_mul_besselI (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ t ^ (ν + 1) * besselI (ν + 1) t) (x ^ (ν + 1) * besselI ν x) x := by
  have hpow := hasDerivAt_rpow_add_one ν hx
  have hI : HasDerivAt (besselI (ν + 1)) (besselI ν x - (ν + 1) / x * besselI (ν + 1) x) x := by
    have hrec := besselI_sub_besselI (ν + 1) hx.ne'
    rw [add_sub_cancel_right] at hrec
    exact (hasDerivAt_besselI (ν + 1) hx.ne').congr_deriv (by linear_combination -hrec)
  refine (hpow.mul hI).congr_deriv ?_
  have hxp := rpow_add_one_div_self ν hx
  calc (ν + 1) * x ^ ν * besselI (ν + 1) x +
        x ^ (ν + 1) * (besselI ν x - (ν + 1) / x * besselI (ν + 1) x)
      = x ^ (ν + 1) * besselI ν x +
          (ν + 1) * besselI (ν + 1) x * (x ^ ν - x ^ (ν + 1) / x) := by ring
    _ = x ^ (ν + 1) * besselI ν x := by rw [hxp, sub_self, mul_zero, add_zero]

/-- Power-weighted antiderivative of `Real.besselK`: for `ν : ℝ` and `0 < x`,
`HasDerivAt (fun t ↦ -(t ^ (ν + 1) * besselK (ν + 1) t)) (x ^ (ν + 1) * besselK ν x) x`. -/
theorem hasDerivAt_neg_rpow_mul_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ -(t ^ (ν + 1) * besselK (ν + 1) t)) (x ^ (ν + 1) * besselK ν x) x := by
  have hpow := hasDerivAt_rpow_add_one ν hx
  have hK : HasDerivAt (besselK (ν + 1))
      (-((ν + 1) / x * besselK (ν + 1) x) - besselK ν x) x := by
    have hrec := besselK_add_one_sub_besselK_sub_one (ν + 1) hx
    have hdK := hasDerivAt_besselK (ν + 1) hx
    rw [add_sub_cancel_right] at hrec hdK
    exact hdK.congr_deriv (by linear_combination -hrec / 2)
  refine (hpow.mul hK).neg.congr_deriv ?_
  have hxp := rpow_add_one_div_self ν hx
  calc -((ν + 1) * x ^ ν * besselK (ν + 1) x +
          x ^ (ν + 1) * (-((ν + 1) / x * besselK (ν + 1) x) - besselK ν x))
      = x ^ (ν + 1) * besselK ν x +
          (ν + 1) * besselK (ν + 1) x * (x ^ (ν + 1) / x - x ^ ν) := by ring
    _ = x ^ (ν + 1) * besselK ν x := by rw [hxp, sub_self, mul_zero, add_zero]

/-- Specialized antiderivative `d/dt (-(t * K_1(t))) = t * K_0(t)` for `0 < x`. -/
theorem hasDerivAt_neg_mul_besselK_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ -(t * besselK 1 t)) (x * besselK 0 x) x := by
  have h := hasDerivAt_neg_rpow_mul_besselK 0 hx
  rw [zero_add, rpow_one] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp only [rpow_one])

private lemma hasDerivAt_neg_besselK_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ -besselK 0 t) (besselK 1 x) x := by
  refine (hasDerivAt_besselK 0 hx).neg.congr_deriv ?_
  rw [zero_sub, zero_add, besselK_neg_left]
  ring

/-- Right limit at `0`: `x * besselK 1 x → 1` as `x → 0⁺`. -/
theorem tendsto_self_mul_besselK_one_nhdsGT_zero :
    Tendsto (fun x ↦ x * besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 1) zero_lt_one
  rw [sub_self, rpow_zero, one_mul, Gamma_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [rpow_one]

/-- Super-polynomial decay at infinity: for all `ν, p : ℝ`, `x ^ p * besselK ν x → 0` as
`x → ∞`. -/
theorem tendsto_rpow_mul_besselK_atTop (ν p : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ p * besselK ν x) atTop (𝓝 0) := by
  have h1 := tendsto_sqrt_mul_exp_mul_besselK ν
  have h2 : Tendsto (fun x : ℝ ↦ √(π / 2) * (x ^ (p - 1 / 2) * exp (-1 * x))) atTop (𝓝 0) := by
    simpa using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p - 1 / 2) 1 zero_lt_one).const_mul _
  have hprod := h1.mul h2
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hsqrt : √(2 * x / π) * √(π / 2) = x ^ (1 / 2 : ℝ) := by
    rw [← sqrt_mul (by positivity),
      show (2 * x / π) * (π / 2) = x by field_simp [pi_ne_zero], sqrt_eq_rpow]
  have hrpow : x ^ (1 / 2 : ℝ) * x ^ (p - 1 / 2) = x ^ p := by
    rw [← rpow_add hx, show (1 / 2 : ℝ) + (p - 1 / 2) = p by ring]
  have hexp : exp x * exp (-1 * x) = 1 := by
    rw [← exp_add, show x + -1 * x = 0 by ring, exp_zero]
  calc (√(2 * x / π) * exp x * besselK ν x) * (√(π / 2) * (x ^ (p - 1 / 2) * exp (-1 * x)))
      = (√(2 * x / π) * √(π / 2)) * x ^ (p - 1 / 2) * (exp x * exp (-1 * x)) * besselK ν x := by
        ring
    _ = x ^ p * besselK ν x := by rw [hsqrt, hexp, mul_one, hrpow]

private lemma tendsto_neg_besselK_zero_atTop :
    Tendsto (fun u : ℝ ↦ -besselK 0 u) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_besselK_atTop 0 0).neg
  rw [neg_zero] at h
  simpa [rpow_zero] using h

/-- Integrability of `u ↦ u * besselK 0 u` on `(0, ∞)`. -/
theorem integrableOn_mul_besselK_zero_Ioi :
    IntegrableOn (fun u : ℝ ↦ u * besselK 0 u) (Ioi 0) := by
  refine (integrableOn_rpow_mul_besselK (ν := 0) (s := 2) (by norm_num)).congr_fun
    (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]

/-- Integrability of `u ↦ u * besselK 0 u` on `(x, ∞)` for `0 ≤ x`. -/
theorem integrableOn_mul_besselK_zero_Ioi_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun u : ℝ ↦ u * besselK 0 u) (Ioi x) :=
  integrableOn_mul_besselK_zero_Ioi.mono_set (Ioi_subset_Ioi hx)

/-- Integrability of `u ↦ u * besselK 0 u` on `(0, x]` for every `x : ℝ`. -/
theorem integrableOn_mul_besselK_zero_Ioc (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u * besselK 0 u) (Ioc 0 x) :=
  integrableOn_mul_besselK_zero_Ioi.mono_set Ioc_subset_Ioi_self

/-- Integrability of `besselK 1` on `(x, ∞)` for `0 < x`. -/
theorem integrableOn_besselK_one_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (besselK 1) (Ioi x) := by
  have hint : IntegrableOn (fun u : ℝ ↦ x⁻¹ * (u ^ (2 - 1 : ℝ) * besselK 1 u)) (Ioi x) :=
    ((integrableOn_rpow_mul_besselK (ν := 1) (s := 2) (by norm_num)).mono_set
      (Ioi_subset_Ioi hx.le)).const_mul x⁻¹
  have hmeas : AEStronglyMeasurable (besselK 1) (volume.restrict (Ioi x)) :=
    ((contDiffOn_besselK_Ioi 1).continuousOn.mono (Ioi_subset_Ioi hx.le)).aestronglyMeasurable
      measurableSet_Ioi
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : x < u)
  have hu_pos : 0 < u := hx.trans hu
  have hK_pos : 0 < besselK 1 u := besselK_pos 1 hu_pos
  rw [norm_eq_abs, abs_of_pos hK_pos, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
  calc besselK 1 u = x⁻¹ * (x * besselK 1 u) := by field_simp [hx.ne']
    _ ≤ x⁻¹ * (u * besselK 1 u) := by gcongr

/-- Integrability of `u ↦ u * besselK 0 u * log u` on `(0, ∞)`. -/
theorem integrableOn_mul_besselK_zero_mul_log_Ioi :
    IntegrableOn (fun u : ℝ ↦ u * besselK 0 u * log u) (Ioi 0) := by
  have hmaj : IntegrableOn
      (fun u : ℝ ↦ u ^ (1 - 1 : ℝ) * besselK 0 u + u ^ (3 - 1 : ℝ) * besselK 0 u) (Ioi 0) :=
    (integrableOn_rpow_mul_besselK (ν := 0) (s := 1) (by norm_num)).add
      (integrableOn_rpow_mul_besselK (ν := 0) (s := 3) (by norm_num))
  have hcont : ContinuousOn (fun u : ℝ ↦ u * besselK 0 u * log u) (Ioi 0) :=
    (continuousOn_id.mul (contDiffOn_besselK_Ioi 0).continuousOn).mul
      (continuousOn_log.mono fun _ hu ↦ ne_of_gt hu)
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hK_pos : 0 < besselK 0 u := besselK_pos 0 hu
  rw [sub_self, rpow_zero, one_mul, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast,
    norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos hK_pos]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hlog : |log u| ≤ u⁻¹ := by
      rw [abs_of_nonpos (log_nonpos hu.le hu1), ← log_inv]
      linarith [log_le_sub_one_of_pos (inv_pos.mpr hu)]
    calc u * besselK 0 u * |log u| ≤ u * besselK 0 u * u⁻¹ := by gcongr
      _ = besselK 0 u := by field_simp [hu.ne']
      _ ≤ besselK 0 u + u ^ 2 * besselK 0 u := le_add_of_nonneg_right (by positivity)
  · have hlog : |log u| ≤ u := by
      rw [abs_of_nonneg (log_nonneg hu1.le)]
      linarith [log_le_sub_one_of_pos hu]
    calc u * besselK 0 u * |log u| ≤ u * besselK 0 u * u := by gcongr
      _ = u ^ 2 * besselK 0 u := by ring
      _ ≤ besselK 0 u + u ^ 2 * besselK 0 u := le_add_of_nonneg_left hK_pos.le

/-- Integrability of `u ↦ u * besselK 0 u * log u` on `(x, ∞)` for `0 ≤ x`. -/
theorem integrableOn_mul_besselK_zero_mul_log_Ioi_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun u : ℝ ↦ u * besselK 0 u * log u) (Ioi x) :=
  integrableOn_mul_besselK_zero_mul_log_Ioi.mono_set (Ioi_subset_Ioi hx)

/-- Total integral `∫ u in Ioi (0 : ℝ), u * besselK 0 u = 1`. -/
theorem integral_Ioi_mul_besselK_zero :
    ∫ u in Ioi (0 : ℝ), u * besselK 0 u = 1 := by
  have h := integral_rpow_mul_besselK (ν := 0) (s := 2) (by norm_num)
  rw [show (2 : ℝ) - 2 = 0 by norm_num, rpow_zero, sub_zero, add_zero,
    show (2 : ℝ) / 2 = 1 by norm_num, Gamma_one, mul_one, mul_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]

/-- Improper tail integral `∫ u in Ioi x, u * besselK 0 u = x * besselK 1 x` for `0 < x`. -/
theorem integral_Ioi_mul_besselK_zero_of_pos {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi x, u * besselK 0 u = x * besselK 1 x := by
  have hlim : Tendsto (fun u : ℝ ↦ -(u * besselK 1 u)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_besselK_atTop 1 1).neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
    rw [rpow_one]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u (hu : x ≤ u) ↦ hasDerivAt_neg_mul_besselK_one (hx.trans_le hu))
    (integrableOn_mul_besselK_zero_Ioi_of_nonneg hx.le) hlim
  linarith

/-- Partial integral `∫ u in Ioc (0 : ℝ) x, u * besselK 0 u = 1 - x * besselK 1 x` for `0 < x`. -/
theorem integral_Ioc_mul_besselK_zero {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioc (0 : ℝ) x, u * besselK 0 u = 1 - x * besselK 1 x := by
  have hunion := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (integrableOn_mul_besselK_zero_Ioc x) (integrableOn_mul_besselK_zero_Ioi_of_nonneg hx.le)
  rw [Ioc_union_Ioi_eq_Ioi hx.le, integral_Ioi_mul_besselK_zero,
    integral_Ioi_mul_besselK_zero_of_pos hx] at hunion
  linarith

/-- Improper tail integral `∫ u in Ioi x, besselK 1 u = besselK 0 x` for `0 < x`. -/
theorem integral_Ioi_besselK_one {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi x, besselK 1 u = besselK 0 x := by
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u (hu : x ≤ u) ↦ hasDerivAt_neg_besselK_zero (hx.trans_le hu))
    (integrableOn_besselK_one_Ioi hx) tendsto_neg_besselK_zero_atTop
  linarith

/-- Improper logarithmic tail integral: for `0 < x`,
`∫ u in Ioi x, u * besselK 0 u * log u = x * besselK 1 x * log x + besselK 0 x`. -/
theorem integral_Ioi_mul_besselK_zero_mul_log {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi x, u * besselK 0 u * log u = x * besselK 1 x * log x + besselK 0 x := by
  let F : ℝ → ℝ := fun u ↦ -(u * besselK 1 u) * log u + -besselK 0 u
  have hderiv : ∀ u ∈ Ici x, HasDerivAt F (u * besselK 0 u * log u) u := by
    intro u (hu : x ≤ u)
    have hu_pos : 0 < u := hx.trans_le hu
    have hd := ((hasDerivAt_neg_mul_besselK_one hu_pos).mul
      (hasDerivAt_log hu_pos.ne')).add (hasDerivAt_neg_besselK_zero hu_pos)
    refine hd.congr_deriv ?_
    field_simp [hu_pos.ne']
    ring
  have hlog_lim : Tendsto (fun u : ℝ ↦ -(u * besselK 1 u) * log u) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_besselK_atTop 1 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have hK_pos : 0 < besselK 1 u := besselK_pos 1 hu_pos
    have hlog : log u ≤ u := by linarith [log_le_sub_one_of_pos hu_pos]
    rw [norm_eq_abs, abs_mul, abs_neg, abs_of_pos (mul_pos hu_pos hK_pos),
      abs_of_nonneg (log_nonneg hu), show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]
    calc u * besselK 1 u * log u ≤ u * besselK 1 u * u := by gcongr
      _ = u ^ 2 * besselK 1 u := by ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using hlog_lim.add tendsto_neg_besselK_zero_atTop
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_mul_besselK_zero_mul_log_Ioi_of_nonneg hx.le) hlim
  dsimp only [F] at hftc
  linarith

/-! ### Half-integer closed form and endpoint sharpness witness -/

/-- Exact closed form at order `ν = 1 / 2`: for `0 < x`,
`besselI (1 / 2) x * besselK (1 / 2) x = (1 - exp (-2 * x)) / (2 * x)`. -/
theorem besselI_half_mul_besselK_half {x : ℝ} (hx : 0 < x) :
    besselI (1 / 2) x * besselK (1 / 2) x = (1 - exp (-2 * x)) / (2 * x) := by
  rw [besselI_one_half hx, besselK_one_half hx]
  have hsqrt : √(2 / (π * x)) * √(π / (2 * x)) = 1 / x := by
    rw [← sqrt_mul (by positivity),
      show (2 / (π * x)) * (π / (2 * x)) = (1 / x) ^ 2 by field_simp [pi_ne_zero, hx.ne'],
      sqrt_sq (by positivity)]
  have hexp : sinh x * exp (-x) = (1 - exp (-2 * x)) / 2 := by
    rw [sinh_eq]
    have h1 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h2 : exp (-x) * exp (-x) = exp (-2 * x) := by rw [← exp_add]; congr 1; ring
    linear_combination h1 / 2 - h2 / 2
  calc (√(2 / (π * x)) * sinh x) * (√(π / (2 * x)) * exp (-x))
      = (√(2 / (π * x)) * √(π / (2 * x))) * (sinh x * exp (-x)) := by ring
    _ = (1 / x) * ((1 - exp (-2 * x)) / 2) := by rw [hsqrt, hexp]
    _ = (1 - exp (-2 * x)) / (2 * x) := by ring

/-- Endpoint sharpness on `[0, ∞)`: `StrictAntiOn` fails on `Ici 0` at `ν = 1` because
`besselK 1 0 = 0`. -/
theorem not_strictAntiOn_besselI_mul_besselK_Ici_zero :
    ¬ StrictAntiOn (fun x ↦ besselI 1 x * besselK 1 x) (Ici 0) := by
  intro hanti
  have hlt : besselI 1 1 * besselK 1 1 < besselI 1 0 * besselK 1 0 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  rw [besselK_zero_right, mul_zero] at hlt
  have hpos : 0 < besselI 1 1 * besselK 1 1 :=
    mul_pos (besselI_pos (by norm_num) zero_lt_one) (besselK_pos 1 zero_lt_one)
  linarith

end PaperLib.Real

end
