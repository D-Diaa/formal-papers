module

public import PaperLib.Probability.SteinMethod.NormalEquation.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Probability.CDF

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Indicator Normal Stein Solution, Non-Uniform Tail Bounds, and Smooth Ramp Approximation

Building on `PaperLib.Probability.SteinMethod.NormalEquation.Basic` and
`PaperLib.Probability.GaussianTail.MillsRatio`, this module develops the canonical normal Stein
solution `ProbabilityTheory.normalSteinSol` associated with the half-line indicator test function
`1_{(-∞, z]}` (`z : ℝ`), establishes Pólya's Gaussian cumulative-product inequality, global uniform
Kolmogorov-type regularity bounds, non-uniform exponential decay bounds on `{x | |x| ≤ z / 2}`, and
smooth compactly-transitioning ramp approximations `ProbabilityTheory.steinIndicatorRamp` with
dominated convergence of Stein solutions and pointwise derivatives off `{z}`.

## Main declarations

* `ProbabilityTheory.normalSteinSol_indicator_Iic_eq_piecewise`,
  `ProbabilityTheory.normalSteinSol_indicator_Iic_of_le`,
  `ProbabilityTheory.normalSteinSol_indicator_Iic_of_lt`,
  `ProbabilityTheory.normalSteinSol_indicator_Iic_neg_neg`,
  `ProbabilityTheory.normalSteinSol_indicator_Iic_pos`,
  `ProbabilityTheory.continuous_normalSteinSol_indicator_Iic`: canonical half-line indicator
  Stein solution,
  closed-form piecewise expression, reflection symmetry, strict positivity, and continuity.
* `ProbabilityTheory.hasDerivWithinAt_normalSteinSol_indicator_Iic_Iic`,
  `ProbabilityTheory.hasDerivWithinAt_normalSteinSol_indicator_Iic_Ici`,
  `ProbabilityTheory.hasDerivWithinAt_normalSteinSol_indicator_Iic_Ioi`,
  `ProbabilityTheory.hasDerivAt_normalSteinSol_indicator_Iic_of_ne`,
  `ProbabilityTheory.deriv_normalSteinSol_indicator_Iic_of_ne`,
  `ProbabilityTheory.normalSteinOp_normalSteinSol_indicator_Iic_of_ne`,
  `ProbabilityTheory.not_differentiableAt_normalSteinSol_indicator_Iic_self`,
  `ProbabilityTheory.deriv_normalSteinSol_indicator_Iic_self`: one-sided derivatives, exact
  Stein ODE off
  `{z}`, and unit-jump non-differentiability at `x = z`.
* `ProbabilityTheory.four_mul_cdf_mul_one_sub_cdf_le_exp`,
  `ProbabilityTheory.strictMono_exp_mul_cdf`,
  `ProbabilityTheory.strictAnti_exp_mul_one_sub_cdf`,
  `ProbabilityTheory.normalSteinSol_indicator_Iic_le_self`,
  `ProbabilityTheory.normalSteinSol_indicator_Iic_le_sqrt_two_pi_div_four`,
  `ProbabilityTheory.abs_mul_normalSteinSol_indicator_Iic_add_ite_le_one`,
  `ProbabilityTheory.abs_deriv_normalSteinSol_indicator_Iic_le_one`,
  `ProbabilityTheory.sqrt_two_mul_pi_lt_four`,
  `ProbabilityTheory.sqrt_two_mul_pi_div_two_lt_two`,
  `ProbabilityTheory.sqrt_two_mul_pi_div_four_lt_one`,
  `ProbabilityTheory.normalSteinSol_indicator_Iic_le_of_abs_le_half`,
  `ProbabilityTheory.abs_deriv_normalSteinSol_indicator_Iic_le_of_abs_le_half`,
  `ProbabilityTheory.normalSteinSol_indicator_Iic_le_of_abs_le_abs_div_two`,
  `ProbabilityTheory.abs_deriv_normalSteinSol_indicator_Iic_le_of_abs_le_abs_div_two`: Pólya's
  Gaussian bound,
  global uniform bounds (`f_z(x) ≤ √(2π) / 4`, `|f_z'(x)| ≤ 1`), and small-`|x|` exponential tail
  estimates (`f_z(x) ≤ (√(2π) / 2) e^{-z²/4}`, `|f_z'(x)| ≤ 2 e^{-z²/4}` for `|x| ≤ |z| / 2`).
* `ProbabilityTheory.steinIndicatorRamp`, `ProbabilityTheory.contDiff_steinIndicatorRamp`,
  `ProbabilityTheory.steinIndicatorRamp_mem_Icc`,
  `ProbabilityTheory.lipschitzWith_steinIndicatorRamp`,
  `ProbabilityTheory.steinIndicatorRamp_eq_one_of_le`,
  `ProbabilityTheory.tendsto_steinIndicatorRamp`,
  `ProbabilityTheory.tendsto_normalSteinSol_steinIndicatorRamp`,
  `ProbabilityTheory.tendsto_deriv_normalSteinSol_steinIndicatorRamp`,
  `ProbabilityTheory.contDiff_one_normalSteinSol_steinIndicatorRamp`,
  `ProbabilityTheory.normalSteinOp_normalSteinSol_steinIndicatorRamp`,
  `ProbabilityTheory.abs_normalSteinSol_steinIndicatorRamp_le`,
  `ProbabilityTheory.abs_deriv_normalSteinSol_steinIndicatorRamp_le_two`: smooth `[0, 1]`-valued
  ramp approximations and `C¹_b` Stein solution convergence.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff NNReal Topology

namespace ProbabilityTheory
/-! ### Canonical Half-Line Indicator Stein Solution, Continuity, and Piecewise Derivatives -/
section IndicatorSolution
/-- The half-line indicator `(Set.Iic z).indicator 1` is integrable under `gaussianReal 0 1`. -/
theorem integrable_indicator_Iic_gaussianReal (z : ℝ) :
    Integrable ((Iic z).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
  (integrable_indicator_iff measurableSet_Iic).mpr (integrable_const (1 : ℝ)).integrableOn

/-- Expectation of the half-line indicator `(Set.Iic z).indicator 1` under `gaussianReal 0 1`
equals the cumulative distribution function `cdf (gaussianReal 0 1) z`. -/
theorem integral_indicator_Iic_gaussianReal (z : ℝ) :
    ∫ u, (Iic z).indicator (1 : ℝ → ℝ) u ∂gaussianReal 0 1 = cdf (gaussianReal 0 1) z := by
  rw [integral_indicator measurableSet_Iic]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, cdf_eq_real]

private lemma setIntegral_Ioi_exp_neg_half_sq_eq (x : ℝ) :
    ∫ u in Ioi x, exp (-(u ^ 2 / 2)) = sqrt (2 * π) * (1 - cdf (gaussianReal 0 1) x) := by
  have hs : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hq := gaussianQ_eq_one_sub_cdf x
  rw [gaussianQ_def] at hq
  have hcongr : (∫ u in Ioi x, exp (-(u ^ 2 / 2))) = ∫ u in Ioi x, exp (-u ^ 2 / 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring_nf
  rw [hcongr]
  linear_combination sqrt (2 * π) * hq -
    (∫ u in Ioi x, exp (-u ^ 2 / 2)) * mul_inv_cancel₀ hs

private lemma setIntegral_Iic_exp_neg_half_sq_eq (x : ℝ) :
    ∫ u in Iic x, exp (-(u ^ 2 / 2)) = sqrt (2 * π) * cdf (gaussianReal 0 1) x := by
  have hrefl := integral_comp_neg_Iic x (fun u ↦ exp (-(u ^ 2 / 2)))
  simp_rw [neg_sq] at hrefl
  rw [hrefl, setIntegral_Ioi_exp_neg_half_sq_eq (-x),
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Closed-form expression for `normalSteinSol ((Iic z).indicator 1) x` on the lower half-line `x
≤ z`. -/
theorem normalSteinSol_indicator_Iic_of_le {z x : ℝ} (hx : x ≤ z) :
    normalSteinSol ((Iic z).indicator 1) x =
      sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x *
        (1 - cdf (gaussianReal 0 1) z) := by
  rw [normalSteinSol_apply,
    integral_indicator_Iic_gaussianReal]
  have hcongr : (∫ u in Iic x,
      ((Iic z).indicator (1 : ℝ → ℝ) u - cdf (gaussianReal 0 1) z) * exp (-(u ^ 2 / 2))) =
      (1 - cdf (gaussianReal 0 1) z) * ∫ u in Iic x, exp (-(u ^ 2 / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun u (hu : u ≤ x) ↦ ?_
    rw [indicator_of_mem (mem_Iic.mpr (hu.trans hx)), Pi.one_apply]
  rw [hcongr, setIntegral_Iic_exp_neg_half_sq_eq]
  ring

/-- Closed-form expression for `normalSteinSol ((Iic z).indicator 1) x` on the upper half-line `z
< x`. -/
theorem normalSteinSol_indicator_Iic_of_lt {z x : ℝ} (hx : z < x) :
    normalSteinSol ((Iic z).indicator 1) x =
      sqrt (2 * π) * exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x) *
        cdf (gaussianReal 0 1) z := by
  rw [normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi (integrable_indicator_Iic_gaussianReal z),
    integral_indicator_Iic_gaussianReal]
  have hcongr : (∫ u in Ioi x,
      ((Iic z).indicator (1 : ℝ → ℝ) u - cdf (gaussianReal 0 1) z) * exp (-(u ^ 2 / 2))) =
      (-cdf (gaussianReal 0 1) z) * ∫ u in Ioi x, exp (-(u ^ 2 / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : x < u) ↦ ?_
    rw [indicator_of_notMem (not_le.mpr (hx.trans hu)), zero_sub]
  rw [hcongr, setIntegral_Ioi_exp_neg_half_sq_eq]
  ring

/-- Exact piecewise closed-form formula for `normalSteinSol ((Iic z).indicator 1) x` for all `z, x
: ℝ`. -/
theorem normalSteinSol_indicator_Iic_eq_piecewise (z x : ℝ) :
    normalSteinSol ((Iic z).indicator 1) x =
      if x ≤ z then
        sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x *
          (1 - cdf (gaussianReal 0 1) z)
      else
        sqrt (2 * π) * exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x) *
          cdf (gaussianReal 0 1) z := by
  split_ifs with hx
  · exact normalSteinSol_indicator_Iic_of_le hx
  · exact normalSteinSol_indicator_Iic_of_lt (not_le.mp hx)

/-- Closed-form expression for `normalSteinSol ((Iic z).indicator 1) x` on `z ≤ x` (including `x =
z`). -/
theorem normalSteinSol_indicator_Iic_of_ge {z x : ℝ} (hx : z ≤ x) :
    normalSteinSol ((Iic z).indicator 1) x =
      sqrt (2 * π) * exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x) *
        cdf (gaussianReal 0 1) z := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [normalSteinSol_indicator_Iic_of_le le_rfl]; ring
  · exact normalSteinSol_indicator_Iic_of_lt hlt

/-- Value of `normalSteinSol ((Iic (0 : ℝ)).indicator 1) 0` at the origin: `√(2π) / 4`. -/
theorem normalSteinSol_indicator_Iic_zero_zero :
    normalSteinSol ((Iic (0 : ℝ)).indicator 1) 0 = sqrt (2 * π) / 4 := by
  rw [normalSteinSol_indicator_Iic_of_le le_rfl,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  simp only [zero_pow two_ne_zero, zero_div, exp_zero, mul_one]; ring

/-- Simultaneous reflection symmetry `f_{-z}(-x) = f_z(x)` of the indicator Stein solution for all
`z, x : ℝ`. -/
theorem normalSteinSol_indicator_Iic_neg_neg (z x : ℝ) :
    normalSteinSol ((Iic (-z)).indicator 1) (-x) = normalSteinSol ((Iic z).indicator 1) x := by
  rcases le_or_gt x z with hx | hx
  · rw [normalSteinSol_indicator_Iic_of_le hx, normalSteinSol_indicator_Iic_of_ge (neg_le_neg hx),
    neg_sq,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring
  · rw [normalSteinSol_indicator_Iic_of_lt hx,
    normalSteinSol_indicator_Iic_of_le (neg_le_neg hx.le), neg_sq,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring

/-- The indicator Stein solution `normalSteinSol ((Iic z).indicator 1) x` is strictly positive for
all `z, x : ℝ`. -/
theorem normalSteinSol_indicator_Iic_pos (z x : ℝ)
    : 0 < normalSteinSol ((Iic z).indicator 1) x := by
  have hs : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
  have he : 0 < exp (x ^ 2 / 2) := exp_pos _
  rcases le_or_gt x z with hx | hx
  · rw [normalSteinSol_indicator_Iic_of_le hx]
    have h1 : 0 < cdf (gaussianReal 0 1) x :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
    have h2 : 0 < 1 - cdf (gaussianReal 0 1) z :=
      sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z)
    positivity
  · rw [normalSteinSol_indicator_Iic_of_lt hx]
    have h1 : 0 < 1 - cdf (gaussianReal 0 1) x :=
      sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x)
    have h2 : 0 < cdf (gaussianReal 0 1) z :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
    positivity

/-- The indicator Stein solution `normalSteinSol ((Iic z).indicator 1) x` is nonnegative for all
`z, x : ℝ`. -/
theorem normalSteinSol_indicator_Iic_nonneg (z x : ℝ) : 0 ≤
    normalSteinSol ((Iic z).indicator 1) x :=
  (normalSteinSol_indicator_Iic_pos z x).le

private def steinIndicatorLeftBranch (z x : ℝ) : ℝ :=
  sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) z)

private def steinIndicatorRightBranch (z x : ℝ) : ℝ :=
  sqrt (2 * π) * exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x) * cdf (gaussianReal 0 1) z

private lemma sqrt_two_pi_mul_exp_mul_gaussianPDFReal (x : ℝ) :
    sqrt (2 * π) * exp (x ^ 2 / 2) * gaussianPDFReal 0 1 x = 1 := by
  have hs : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hexp : exp (x ^ 2 / 2) * exp (-(x ^ 2 / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  calc sqrt (2 * π) * exp (x ^ 2 / 2) * ((sqrt (2 * π))⁻¹ * exp (-(x ^ 2 / 2)))
      = (sqrt (2 * π) * (sqrt (2 * π))⁻¹) * (exp (x ^ 2 / 2) * exp (-(x ^ 2 / 2))) := by ring
    _ = 1 * 1 := by rw [mul_inv_cancel₀ hs, hexp]
    _ = 1 := mul_one 1

private lemma hasDerivAt_steinIndicatorLeftBranch (z x : ℝ) :
    HasDerivAt (steinIndicatorLeftBranch z)
      (x * steinIndicatorLeftBranch z x + (1 - cdf (gaussianReal 0 1) z)) x := by
  have hd_exp : HasDerivAt (fun y : ℝ ↦ exp (y ^ 2 / 2)) (x * exp (x ^ 2 / 2)) x := by
    convert (((hasDerivAt_pow 2 x).div_const 2).exp) using 1; ring
  have hd_cdf : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  dsimp only [steinIndicatorLeftBranch]
  refine (((hd_exp.const_mul (sqrt (2 * π))).mul hd_cdf).mul_const
    (1 - cdf (gaussianReal 0 1) z)).congr_deriv ?_
  linear_combination (1 - cdf (gaussianReal 0 1) z) * sqrt_two_pi_mul_exp_mul_gaussianPDFReal x

private lemma hasDerivAt_steinIndicatorRightBranch (z x : ℝ) :
    HasDerivAt (steinIndicatorRightBranch z)
      (x * steinIndicatorRightBranch z x - cdf (gaussianReal 0 1) z) x := by
  have hd_exp : HasDerivAt (fun y : ℝ ↦ exp (y ^ 2 / 2)) (x * exp (x ^ 2 / 2)) x := by
    convert (((hasDerivAt_pow 2 x).div_const 2).exp) using 1; ring
  have hd_cdf : HasDerivAt (fun y ↦ 1 - cdf (gaussianReal 0 1) y) (-gaussianPDFReal 0 1 x) x :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub 1
  dsimp only [steinIndicatorRightBranch]
  refine (((hd_exp.const_mul (sqrt (2 * π))).mul hd_cdf).mul_const
    (cdf (gaussianReal 0 1) z)).congr_deriv ?_
  linear_combination -(cdf (gaussianReal 0 1) z) * sqrt_two_pi_mul_exp_mul_gaussianPDFReal x

/-- For every threshold `z : ℝ`, `normalSteinSol ((Iic z).indicator 1)` is continuous on `ℝ`. -/
theorem continuous_normalSteinSol_indicator_Iic (z : ℝ)
    : Continuous (normalSteinSol ((Iic z).indicator 1)) := by
  have hL : Continuous (steinIndicatorLeftBranch z) :=
    Differentiable.continuous fun x ↦ (hasDerivAt_steinIndicatorLeftBranch z x).differentiableAt
  have hR : Continuous (steinIndicatorRightBranch z) :=
    Differentiable.continuous fun x ↦ (hasDerivAt_steinIndicatorRightBranch z x).differentiableAt
  rw [funext (normalSteinSol_indicator_Iic_eq_piecewise z)]
  exact continuous_if_le continuous_id continuous_const hL.continuousOn hR.continuousOn
    fun x hx ↦ by rw [hx]; ring

/-- Left-hand derivative of `normalSteinSol ((Iic z).indicator 1)` within `Set.Iic z` at any `x ≤
z`. -/
theorem hasDerivWithinAt_normalSteinSol_indicator_Iic_Iic {z x : ℝ} (hx : x ≤ z) :
    HasDerivWithinAt (normalSteinSol ((Iic z).indicator 1))
      (x * normalSteinSol ((Iic z).indicator 1) x + (1 - cdf (gaussianReal 0 1) z)) (Iic z) x := by
  have heq : EqOn (normalSteinSol ((Iic z).indicator 1)) (steinIndicatorLeftBranch z) (Iic z) :=
    fun y hy ↦ normalSteinSol_indicator_Iic_of_le hy
  rw [heq hx]
  exact ((hasDerivAt_steinIndicatorLeftBranch z x).hasDerivWithinAt).congr heq (heq hx)

/-- Right-hand derivative of `normalSteinSol ((Iic z).indicator 1)` within `Set.Ici z` at any `z ≤
x`. -/
theorem hasDerivWithinAt_normalSteinSol_indicator_Iic_Ici {z x : ℝ} (hx : z ≤ x) :
    HasDerivWithinAt (normalSteinSol ((Iic z).indicator 1))
      (x * normalSteinSol ((Iic z).indicator 1) x - cdf (gaussianReal 0 1) z) (Ici z) x := by
  have heq : EqOn (normalSteinSol ((Iic z).indicator 1)) (steinIndicatorRightBranch z) (Ici z) :=
    fun y hy ↦ normalSteinSol_indicator_Iic_of_ge hy
  rw [heq hx]
  exact ((hasDerivAt_steinIndicatorRightBranch z x).hasDerivWithinAt).congr heq (heq hx)

/-- Derivative of `normalSteinSol ((Iic z).indicator 1)` within `Set.Ioi z` at any `z < x`. -/
theorem hasDerivWithinAt_normalSteinSol_indicator_Iic_Ioi {z x : ℝ} (hx : z < x) :
    HasDerivWithinAt (normalSteinSol ((Iic z).indicator 1))
      (x * normalSteinSol ((Iic z).indicator 1) x - cdf (gaussianReal 0 1) z) (Ioi z) x :=
  (hasDerivWithinAt_normalSteinSol_indicator_Iic_Ici hx.le).mono Ioi_subset_Ici_self

/-- Exact derivative of `normalSteinSol ((Iic z).indicator 1)` on `x < z`. -/
theorem hasDerivAt_normalSteinSol_indicator_Iic_of_lt {z x : ℝ} (hx : x < z) :
    HasDerivAt (normalSteinSol ((Iic z).indicator 1))
      (x * normalSteinSol ((Iic z).indicator 1) x + (1 - cdf (gaussianReal 0 1) z)) x :=
  (hasDerivWithinAt_normalSteinSol_indicator_Iic_Iic hx.le).hasDerivAt (Iic_mem_nhds hx)

/-- Exact derivative of `normalSteinSol ((Iic z).indicator 1)` on `z < x`. -/
theorem hasDerivAt_normalSteinSol_indicator_Iic_of_gt {z x : ℝ} (hx : z < x) :
    HasDerivAt (normalSteinSol ((Iic z).indicator 1))
      (x * normalSteinSol ((Iic z).indicator 1) x - cdf (gaussianReal 0 1) z) x :=
  (hasDerivWithinAt_normalSteinSol_indicator_Iic_Ioi hx).hasDerivAt (Ioi_mem_nhds hx)

/-- Exact piecewise derivative of `normalSteinSol ((Iic z).indicator 1)` at every point `x ≠ z`. -/
theorem hasDerivAt_normalSteinSol_indicator_Iic_of_ne {z x : ℝ} (hx : x ≠ z) :
    HasDerivAt (normalSteinSol ((Iic z).indicator 1))
      (x * normalSteinSol ((Iic z).indicator 1) x +
        (if x ≤ z then 1 - cdf (gaussianReal 0 1) z else -cdf (gaussianReal 0 1) z)) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simpa only [hlt.le, ↓reduceIte] using hasDerivAt_normalSteinSol_indicator_Iic_of_lt hlt
  · simpa only [not_le.mpr hgt, ↓reduceIte, ← sub_eq_add_neg] using
      hasDerivAt_normalSteinSol_indicator_Iic_of_gt hgt

/-- Explicit `deriv` formula for `normalSteinSol ((Iic z).indicator 1)` at every `x ≠ z`. -/
theorem deriv_normalSteinSol_indicator_Iic_of_ne {z x : ℝ} (hx : x ≠ z) :
    deriv (normalSteinSol ((Iic z).indicator 1)) x =
      x * normalSteinSol ((Iic z).indicator 1) x +
        (if x ≤ z then 1 - cdf (gaussianReal 0 1) z else -cdf (gaussianReal 0 1) z) :=
  (hasDerivAt_normalSteinSol_indicator_Iic_of_ne hx).deriv

/-- Indicator-form `deriv` formula for `normalSteinSol ((Iic z).indicator 1)` at every `x ≠ z`. -/
theorem deriv_normalSteinSol_indicator_Iic_eq_indicator_of_ne {z x : ℝ} (hx : x ≠ z) :
    deriv (normalSteinSol ((Iic z).indicator 1)) x =
      x * normalSteinSol ((Iic z).indicator 1) x +
        ((Iic z).indicator 1 x - cdf (gaussianReal 0 1) z) := by
  rw [deriv_normalSteinSol_indicator_Iic_of_ne hx]
  by_cases hle : x ≤ z <;> simp [hle]

/-- At every point `x ≠ z`, `normalSteinSol ((Iic z).indicator 1)` satisfies the exact normal
Stein ODE for
`(Set.Iic z).indicator 1`. -/
theorem normalSteinOp_normalSteinSol_indicator_Iic_of_ne {z x : ℝ} (hx : x ≠ z) :
    normalSteinOp (normalSteinSol ((Iic z).indicator 1)) x =
      (Iic z).indicator 1 x - cdf (gaussianReal 0 1) z := by
  rw [normalSteinOp_apply, deriv_normalSteinSol_indicator_Iic_eq_indicator_of_ne hx]
  ring

/-- At the jump point `x = z`, `normalSteinSol ((Iic z).indicator 1)` is not differentiable
because its left and
right derivatives differ by `1`. -/
theorem not_differentiableAt_normalSteinSol_indicator_Iic_self (z : ℝ) :
    ¬ DifferentiableAt ℝ (normalSteinSol ((Iic z).indicator 1)) z := by
  intro hd
  have h1 := (uniqueDiffOn_Iic z z self_mem_Iic).eq
    hd.hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt
    (hasDerivWithinAt_normalSteinSol_indicator_Iic_Iic le_rfl).hasFDerivWithinAt
  have h2 := (uniqueDiffOn_Ici z z self_mem_Ici).eq
    hd.hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt
    (hasDerivWithinAt_normalSteinSol_indicator_Iic_Ici le_rfl).hasFDerivWithinAt
  have hleft : deriv (normalSteinSol ((Iic z).indicator 1)) z =
      z * normalSteinSol ((Iic z).indicator 1) z + (1 - cdf (gaussianReal 0 1) z) := by
    simpa using DFunLike.congr_fun h1 1
  have hright : deriv (normalSteinSol ((Iic z).indicator 1)) z =
      z * normalSteinSol ((Iic z).indicator 1) z - cdf (gaussianReal 0 1) z := by
    simpa using DFunLike.congr_fun h2 1
  linarith

/-- At `x = z`, Lean's totalized derivative `deriv (normalSteinSol ((Iic z).indicator 1)) z`
vanishes. -/
theorem deriv_normalSteinSol_indicator_Iic_self (z : ℝ) :
    deriv (normalSteinSol ((Iic z).indicator 1)) z = 0 :=
  deriv_zero_of_not_differentiableAt (not_differentiableAt_normalSteinSol_indicator_Iic_self z)

/-- Odd reflection identity for `deriv (normalSteinSol ((Iic z).indicator 1))` across all `z, x :
ℝ`. -/
theorem deriv_normalSteinSol_indicator_Iic_neg_neg (z x : ℝ) :
    deriv (normalSteinSol ((Iic (-z)).indicator 1)) (-x) =
      -deriv (normalSteinSol ((Iic z).indicator 1)) x := by
  by_cases hx : x = z
  · subst hx; simp [deriv_normalSteinSol_indicator_Iic_self]
  · have hnx : -x ≠ -z := neg_injective.ne hx
    rw [deriv_normalSteinSol_indicator_Iic_of_ne hnx, deriv_normalSteinSol_indicator_Iic_of_ne hx,
      normalSteinSol_indicator_Iic_neg_neg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hgt' : ¬ (-x ≤ -z) := not_le.mpr (neg_lt_neg hlt)
      simp only [hlt.le, hgt', ↓reduceIte]; ring
    · have hle' : -x ≤ -z := (neg_lt_neg hgt).le
      simp only [not_le.mpr hgt, hle', ↓reduceIte]; ring
end IndicatorSolution

/-! ### Pólya's Gaussian Inequality and Uniform / Non-Uniform Stein Bounds -/

section UniformAndTailBounds
/-- **Pólya's Gaussian cumulative-product inequality**: for all `z : ℝ`,
`4 * Φ(z) * (1 - Φ(z)) ≤ exp (-(z ^ 2 / 2))`. -/
theorem four_mul_cdf_mul_one_sub_cdf_le_exp (z : ℝ) :
    4 * cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) z) ≤ exp (-(z ^ 2 / 2)) := by
  wlog hz : 0 ≤ z generalizing z
  · push Not at hz
    have h := this (-z) (neg_nonneg.mpr hz.le)
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, neg_sq] at h
    linarith
  let J : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, exp (-u ^ 2 / 2)
  have hJ_eq : ∀ t, J t = sqrt (2 * π) * (1 / 2 - gaussianQ t) := fun t ↦ by
    have hs : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have hq := congrArg (sqrt (2 * π) * ·) (gaussianQ_eq_half_sub_intervalIntegral t)
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hs, one_mul] at hq
    dsimp only [J]
    linarith
  have hJ_deriv : ∀ t, HasDerivAt J (exp (-(t ^ 2 / 2))) t := fun t ↦ by
    have hd := ((by fun_prop : Continuous fun u : ℝ ↦ exp (-u ^ 2 / 2)).integral_hasStrictDerivAt
      0 t).hasDerivAt
    exact hd.congr_deriv (by ring_nf)
  let M : ℝ → ℝ := fun t ↦ 2 * J t - (π / 2) * t
  have hM_deriv : ∀ t, HasDerivAt M (2 * exp (-(t ^ 2 / 2)) - π / 2) t := fun t ↦
    ((hJ_deriv t).const_mul 2).sub (((hasDerivAt_id' t).const_mul (π / 2)).congr_deriv (by ring))
  have hM_cont : Continuous M := Differentiable.continuous fun t ↦ (hM_deriv t).differentiableAt
  have hM0 : M 0 = 0 := by simp [M, J]
  set t₀ : ℝ := sqrt (2 * log (4 / π))
  have h4pi_gt : 1 < 4 / π := (one_lt_div pi_pos).mpr pi_lt_four
  have ht₀_pos : 0 < t₀ := sqrt_pos.mpr (mul_pos two_pos (log_pos h4pi_gt))
  have ht₀_exp : exp (-(t₀ ^ 2 / 2)) = π / 4 := by
    dsimp only [t₀]
    rw [sq_sqrt (mul_pos two_pos (log_pos h4pi_gt)).le,
      show -(2 * log (4 / π) / 2) = -log (4 / π) by ring, exp_neg,
      exp_log (by positivity : 0 < 4 / π), inv_div]
  have hM_mono : StrictMonoOn M (Icc 0 t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₀) hM_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hM_deriv t).deriv]
    have hsq : t ^ 2 < t₀ ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos ht.1, abs_of_pos ht₀_pos]; exact ht.2)
    have hexp_gt : π / 4 < exp (-(t ^ 2 / 2)) :=
      ht₀_exp ▸ exp_lt_exp.mpr (by linarith)
    linarith
  have hM_anti : StrictAntiOn M (Ici t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici t₀) hM_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hM_deriv t).deriv]
    have hsq : t₀ ^ 2 < t ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos ht₀_pos, abs_of_pos (ht₀_pos.trans ht)]; exact ht)
    have hexp_lt : exp (-(t ^ 2 / 2)) < π / 4 :=
      ht₀_exp ▸ exp_lt_exp.mpr (by linarith)
    linarith
  have hMt₀_pos : 0 < M t₀ := hM0 ▸ hM_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos
  set t₁ : ℝ := max t₀ 3
  have hMt₁_neg : M t₁ < 0 := by
    have hs4 : sqrt (2 * π) < 4 := by
      rw [sqrt_lt' (by norm_num : (0 : ℝ) < 4)]; linarith [pi_lt_four]
    have hJt₁ : 2 * J t₁ < 4 := by
      rw [hJ_eq t₁]
      have hq_pos : 0 < gaussianQ t₁ := gaussianQ_pos t₁
      have hs_pos : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
      nlinarith
    have hpit₁ : 4 < (π / 2) * t₁ := by
      have ht₁3 : (3 : ℝ) ≤ t₁ := le_max_right t₀ 3
      nlinarith [pi_gt_three]
    dsimp only [M]; linarith
  obtain ⟨t_star, ht_star_mem, ht_star_zero⟩ : ∃ t_star ∈ Icc t₀ t₁, M t_star = 0 :=
    intermediate_value_Icc' (le_max_left t₀ 3) hM_cont.continuousOn ⟨hMt₁_neg.le, hMt₀_pos.le⟩
  have ht_star_pos : 0 < t_star := ht₀_pos.trans_le ht_star_mem.1
  let L : ℝ → ℝ := fun t ↦ J t ^ 2 - (π / 2) * (1 - exp (-(t ^ 2 / 2)))
  have hL0 : L 0 = 0 := by simp [L, J]
  have hL_deriv : ∀ t, HasDerivAt L (exp (-(t ^ 2 / 2)) * M t) t := fun t ↦ by
    have hd_sq : HasDerivAt (fun s ↦ J s ^ 2) (2 * J t * exp (-(t ^ 2 / 2))) t := by
      convert (hJ_deriv t).pow 2 using 1; ring
    have hd_e : HasDerivAt (fun s : ℝ ↦ (π / 2) * (1 - exp (-(s ^ 2 / 2))))
        ((π / 2) * t * exp (-(t ^ 2 / 2))) t := by
      convert (((((hasDerivAt_pow 2 t).div_const 2).fun_neg).exp).const_sub 1).const_mul (π / 2)
        using 1
      ring
    exact (hd_sq.sub hd_e).congr_deriv (by dsimp only [M]; ring)
  have hL_diff : Differentiable ℝ L := fun t ↦ (hL_deriv t).differentiableAt
  have hL_mono : MonotoneOn L (Icc 0 t_star) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t_star) hL_diff.continuous.continuousOn
      hL_diff.differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hL_deriv t).deriv]
    refine mul_nonneg (exp_pos _).le ?_
    rcases le_or_gt t t₀ with htt₀ | htt₀
    · exact (hM0 ▸ hM_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht.1.le, htt₀⟩ ht.1).le
    · exact (ht_star_zero ▸ hM_anti htt₀.le ht_star_mem.1 ht.2).le
  have hL_anti : AntitoneOn L (Ici t_star) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t_star) hL_diff.continuous.continuousOn
      hL_diff.differentiableOn fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hL_deriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (ht_star_zero ▸ hM_anti ht_star_mem.1 (ht_star_mem.1.trans ht.le) ht).le
  have hL_lim : Tendsto L atTop (𝓝 0) := by
    have hJ_lim : Tendsto J atTop (𝓝 (sqrt (2 * π) * (1 / 2 - 0))) :=
      (tendsto_const_nhds.sub tendsto_gaussianQ_atTop).const_mul (sqrt (2 * π)) |>.congr
        fun t ↦ (hJ_eq t).symm
    have hexp_lim : Tendsto (fun t : ℝ ↦ exp (-(t ^ 2 / 2))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const two_pos))
    have hlim_val : (sqrt (2 * π) * (1 / 2 - 0)) ^ 2 - (π / 2) * (1 - 0) = 0 := by
      rw [sub_zero, mul_pow, sq_sqrt (by positivity)]; ring
    exact hlim_val ▸ (hJ_lim.pow 2).sub ((tendsto_const_nhds.sub hexp_lim).const_mul (π / 2))
  have hLz_nn : 0 ≤ L z := by
    by_cases hzt : z ≤ t_star
    · exact hL0 ▸ hL_mono ⟨le_rfl, ht_star_pos.le⟩ ⟨hz, hzt⟩ hz
    · push Not at hzt
      exact le_of_tendsto hL_lim (eventually_atTop.mpr ⟨z, fun y hy ↦
        hL_anti hzt.le (hzt.le.trans hy) hy⟩)
  have hprod_eq : 4 * cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) z) =
      1 - (2 / π) * J z ^ 2 := by
    have h1 : 1 - cdf (gaussianReal 0 1) z = 1 / 2 - (sqrt (2 * π))⁻¹ * J z := by
      rw [← gaussianQ_eq_one_sub_cdf, gaussianQ_eq_half_sub_intervalIntegral]
    have h2 : cdf (gaussianReal 0 1) z = 1 / 2 + (sqrt (2 * π))⁻¹ * J z := by linarith
    rw [h1, h2]
    have hsq : ((sqrt (2 * π))⁻¹) ^ 2 = (2 * π)⁻¹ := by
      rw [inv_pow, sq_sqrt (by positivity)]
    linear_combination -4 * J z ^ 2 * hsq
  have hLz_scaled : 0 ≤ (2 / π) * L z := mul_nonneg (by positivity) hLz_nn
  dsimp only [L] at hLz_scaled
  have hcancel : (2 / π) * (J z ^ 2 - (π / 2) * (1 - exp (-(z ^ 2 / 2)))) =
      (2 / π) * J z ^ 2 - (1 - exp (-(z ^ 2 / 2))) := by
    field_simp [pi_pos.ne']
  linarith

private lemma sqrt_two_pi_mul_exp_mul_one_sub_cdf_eq_millsRatio (x : ℝ) :
    sqrt (2 * π) * exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x) = millsRatio x := by
  rw [millsRatio_def, gaussianQ_eq_one_sub_cdf,
    eq_div_iff (gaussianPDFReal_pos 0 1 x one_ne_zero).ne']
  calc sqrt (2 * π) * exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x) * gaussianPDFReal 0 1 x
      = (1 - cdf (gaussianReal 0 1) x) *
          (sqrt (2 * π) * exp (x ^ 2 / 2) * gaussianPDFReal 0 1 x) := by ring
    _ = 1 - cdf (gaussianReal 0 1) x := by
          rw [sqrt_two_pi_mul_exp_mul_gaussianPDFReal, mul_one]

private lemma sqrt_two_pi_mul_exp_mul_cdf_eq_millsRatio_neg (x : ℝ) :
    sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x = millsRatio (-x) := by
  have h := sqrt_two_pi_mul_exp_mul_one_sub_cdf_eq_millsRatio (-x)
  rwa [neg_sq, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel] at h

/-- The function `x ↦ exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x)` is strictly decreasing on
`ℝ`. -/
theorem strictAnti_exp_mul_one_sub_cdf :
    StrictAnti (fun x ↦ exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x)) := by
  intro x y hxy
  have hs : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
  have hlt := strictAnti_millsRatio hxy
  rw [← sqrt_two_pi_mul_exp_mul_one_sub_cdf_eq_millsRatio,
    ← sqrt_two_pi_mul_exp_mul_one_sub_cdf_eq_millsRatio] at hlt
  nlinarith

/-- The function `x ↦ exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x)` is antitone on `ℝ`. -/
theorem antitone_exp_mul_one_sub_cdf :
    Antitone (fun x ↦ exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x)) :=
  strictAnti_exp_mul_one_sub_cdf.antitone

/-- The function `x ↦ exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x` is strictly increasing on `ℝ`. -/
theorem strictMono_exp_mul_cdf :
    StrictMono (fun x ↦ exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x) := by
  intro x y hxy
  have hs : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
  have hlt := strictAnti_millsRatio (neg_lt_neg hxy)
  rw [← sqrt_two_pi_mul_exp_mul_cdf_eq_millsRatio_neg,
    ← sqrt_two_pi_mul_exp_mul_cdf_eq_millsRatio_neg] at hlt
  nlinarith

/-- The function `x ↦ exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x` is monotone on `ℝ`. -/
theorem monotone_exp_mul_cdf :
    Monotone (fun x ↦ exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x) :=
  strictMono_exp_mul_cdf.monotone

/-- For every `z : ℝ`, `normalSteinSol ((Iic z).indicator 1)` attains its global maximum over `ℝ`
at `x = z`. -/
theorem normalSteinSol_indicator_Iic_le_self (z x : ℝ) :
    normalSteinSol ((Iic z).indicator 1) x ≤ normalSteinSol ((Iic z).indicator 1) z := by
  rcases le_or_gt x z with hx | hx
  · rw [normalSteinSol_indicator_Iic_of_le hx, normalSteinSol_indicator_Iic_of_le le_rfl]
    have h1 : 0 ≤ 1 - cdf (gaussianReal 0 1) z :=
      sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
    have hm : exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x ≤
        exp (z ^ 2 / 2) * cdf (gaussianReal 0 1) z := monotone_exp_mul_cdf hx
    calc sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x *
          (1 - cdf (gaussianReal 0 1) z)
        = sqrt (2 * π) * (exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x) *
            (1 - cdf (gaussianReal 0 1) z) := by ring
      _ ≤ sqrt (2 * π) * (exp (z ^ 2 / 2) * cdf (gaussianReal 0 1) z) *
            (1 - cdf (gaussianReal 0 1) z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sqrt_nonneg _)) h1
      _ = sqrt (2 * π) * exp (z ^ 2 / 2) * cdf (gaussianReal 0 1) z *
            (1 - cdf (gaussianReal 0 1) z) := by ring
  · rw [normalSteinSol_indicator_Iic_of_lt hx, normalSteinSol_indicator_Iic_of_ge le_rfl]
    have h1 : 0 ≤ cdf (gaussianReal 0 1) z :=
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
    have ha : exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x) ≤
        exp (z ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) z) := antitone_exp_mul_one_sub_cdf hx.le
    calc sqrt (2 * π) * exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x) *
          cdf (gaussianReal 0 1) z
        = sqrt (2 * π) * (exp (x ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) x)) *
            cdf (gaussianReal 0 1) z := by ring
      _ ≤ sqrt (2 * π) * (exp (z ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) z)) *
            cdf (gaussianReal 0 1) z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sqrt_nonneg _)) h1
      _ = sqrt (2 * π) * exp (z ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) z) *
            cdf (gaussianReal 0 1) z := by ring

/-- Global uniform bound `normalSteinSol ((Iic z).indicator 1) x ≤ √(2π) / 4` for all `z, x : ℝ`. -/
theorem normalSteinSol_indicator_Iic_le_sqrt_two_pi_div_four (z x : ℝ) :
    normalSteinSol ((Iic z).indicator 1) x ≤ sqrt (2 * π) / 4 := by
  refine (normalSteinSol_indicator_Iic_le_self z x).trans ?_
  rw [normalSteinSol_indicator_Iic_of_le le_rfl]
  have hpolya := four_mul_cdf_mul_one_sub_cdf_le_exp z
  have hexp : exp (z ^ 2 / 2) * exp (-(z ^ 2 / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  calc sqrt (2 * π) * exp (z ^ 2 / 2) * cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) z)
      = (sqrt (2 * π) / 4) * exp (z ^ 2 / 2) *
          (4 * cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) z)) := by ring
    _ ≤ (sqrt (2 * π) / 4) * exp (z ^ 2 / 2) * exp (-(z ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hpolya (by positivity)
    _ = sqrt (2 * π) / 4 := by rw [mul_assoc, hexp, mul_one]

private lemma mul_normalSteinSol_indicator_Iic_add_one_sub_cdf_bounds {z x : ℝ} (hx : x ≤ z) :
    0 < x * normalSteinSol ((Iic z).indicator 1) x + (1 - cdf (gaussianReal 0 1) z) ∧
      x * normalSteinSol ((Iic z).indicator 1) x + (1 - cdf (gaussianReal 0 1) z) < 1 := by
  have h1z : 0 < 1 - cdf (gaussianReal 0 1) z :=
    sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z)
  have hΦz : 0 < cdf (gaussianReal 0 1) z :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
  have hsol : normalSteinSol ((Iic z).indicator 1) x =
    millsRatio (-x) * (1 - cdf (gaussianReal 0 1) z) := by
    rw [normalSteinSol_indicator_Iic_of_le hx, ← sqrt_two_pi_mul_exp_mul_cdf_eq_millsRatio_neg]
  have hexpr : x * normalSteinSol ((Iic z).indicator 1) x + (1 - cdf (gaussianReal 0 1) z) =
      (1 - cdf (gaussianReal 0 1) z) * (1 + x * millsRatio (-x)) := by
    rw [hsol]; ring
  rw [hexpr]
  refine ⟨mul_pos h1z (by linarith [mul_millsRatio_lt_one (-x)]), ?_⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · have hnp : x * millsRatio (-x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hx0 (millsRatio_nonneg (-x))
    nlinarith
  · have hmono : millsRatio (-x) ≤ millsRatio (-z) :=
      antitone_millsRatio (neg_le_neg hx)
    have hxle : x * millsRatio (-x) ≤ z * millsRatio (-z) :=
      mul_le_mul hx hmono (millsRatio_nonneg (-x)) (hx0.le.trans hx)
    have hswap : (1 - cdf (gaussianReal 0 1) z) * millsRatio (-z) =
        cdf (gaussianReal 0 1) z * millsRatio z := by
      rw [← sqrt_two_pi_mul_exp_mul_cdf_eq_millsRatio_neg,
        ← sqrt_two_pi_mul_exp_mul_one_sub_cdf_eq_millsRatio]
      ring
    calc (1 - cdf (gaussianReal 0 1) z) * (1 + x * millsRatio (-x))
        ≤ (1 - cdf (gaussianReal 0 1) z) * (1 + z * millsRatio (-z)) :=
          mul_le_mul_of_nonneg_left (by linarith) h1z.le
      _ = 1 - cdf (gaussianReal 0 1) z * (1 - z * millsRatio z) := by
          linear_combination z * hswap
      _ < 1 := by
          have hg : 0 < 1 - z * millsRatio z := sub_pos.mpr (mul_millsRatio_lt_one z)
          nlinarith

/-- Global strict bound `|x * f_z(x) + (if x ≤ z then 1 - Φ(z) else -Φ(z))| < 1` on the
one-sided derivative expression of `normalSteinSol ((Iic z).indicator 1)` for all `z, x : ℝ`. -/
theorem abs_mul_normalSteinSol_indicator_Iic_add_ite_lt_one (z x : ℝ) :
    |x * normalSteinSol ((Iic z).indicator 1) x +
      (if x ≤ z then 1 - cdf (gaussianReal 0 1) z else -cdf (gaussianReal 0 1) z)| < 1 := by
  split_ifs with hx
  · obtain ⟨hpos, hlt⟩ := mul_normalSteinSol_indicator_Iic_add_one_sub_cdf_bounds hx
    rwa [abs_of_pos hpos]
  · have hgt : z < x := not_le.mp hx
    obtain ⟨hpos, hlt⟩ :=
      mul_normalSteinSol_indicator_Iic_add_one_sub_cdf_bounds (neg_le_neg hgt.le)
    rw [normalSteinSol_indicator_Iic_neg_neg,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at hpos hlt
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Non-strict global bound `|x * f_z(x) + (if x ≤ z then 1 - Φ(z) else -Φ(z))| ≤ 1` for all
`z, x : ℝ`. -/
theorem abs_mul_normalSteinSol_indicator_Iic_add_ite_le_one (z x : ℝ) :
    |x * normalSteinSol ((Iic z).indicator 1) x +
      (if x ≤ z then 1 - cdf (gaussianReal 0 1) z else -cdf (gaussianReal 0 1) z)| ≤ 1 :=
  (abs_mul_normalSteinSol_indicator_Iic_add_ite_lt_one z x).le

/-- Indicator-form global bound `|x * f_z(x) + (1_{(-∞, z]}(x) - Φ(z))| ≤ 1` for all `z, x : ℝ`. -/
theorem abs_mul_normalSteinSol_indicator_Iic_add_indicator_sub_cdf_le_one (z x : ℝ) :
    |x * normalSteinSol ((Iic z).indicator 1) x +
      ((Iic z).indicator 1 x - cdf (gaussianReal 0 1) z)| ≤ 1 := by
  convert abs_mul_normalSteinSol_indicator_Iic_add_ite_le_one z x using 2
  by_cases hx : x ≤ z <;> simp [hx]

/-- Global derivative bound `|deriv (normalSteinSol ((Iic z).indicator 1)) x| ≤ 1` for all `z, x :
ℝ` (including
`x = z`, where `deriv (normalSteinSol ((Iic z).indicator 1)) z = 0`). -/
theorem abs_deriv_normalSteinSol_indicator_Iic_le_one (z x : ℝ) :
    |deriv (normalSteinSol ((Iic z).indicator 1)) x| ≤ 1 := by
  by_cases hx : x = z
  · subst hx; simp [deriv_normalSteinSol_indicator_Iic_self]
  · rw [deriv_normalSteinSol_indicator_Iic_of_ne hx]
    exact abs_mul_normalSteinSol_indicator_Iic_add_ite_le_one z x

/-- Numeric bound `√(2π) < 4`. -/
theorem sqrt_two_mul_pi_lt_four : sqrt (2 * π) < 4 := by
  rw [sqrt_lt' (by norm_num : (0 : ℝ) < 4)]
  have hpi : π < 4 := pi_lt_four
  linarith

/-- Numeric bound `√(2π) / 2 < 2`. -/
theorem sqrt_two_mul_pi_div_two_lt_two : sqrt (2 * π) / 2 < 2 := by
  have h := sqrt_two_mul_pi_lt_four
  linarith

/-- Numeric bound `√(2π) / 4 < 1`. -/
theorem sqrt_two_mul_pi_div_four_lt_one : sqrt (2 * π) / 4 < 1 := by
  have h := sqrt_two_mul_pi_lt_four
  linarith

/-- Small-`|x|` exponential decay bound `f_z(x) ≤ (√(2π) / 2) * exp (-(z ^ 2 / 4))` for all
`z ≥ 0` and `|x| ≤ z / 2`. -/
theorem normalSteinSol_indicator_Iic_le_of_abs_le_half {z x : ℝ} (hz : 0 ≤ z) (hx : |x| ≤ z / 2) :
    normalSteinSol ((Iic z).indicator 1) x ≤ (sqrt (2 * π) / 2) * exp (-(z ^ 2 / 4)) := by
  have hxz : x ≤ z := (le_abs_self x).trans (hx.trans (by linarith))
  rw [normalSteinSol_indicator_Iic_of_le hxz]
  have hsq : x ^ 2 / 2 ≤ z ^ 2 / 8 := by
    have habs : |x| ^ 2 ≤ (z / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at habs; linarith
  have hexp_x : exp (x ^ 2 / 2) ≤ exp (z ^ 2 / 8) := exp_le_exp.mpr hsq
  have hcdf_le : cdf (gaussianReal 0 1) x ≤ 1 :=
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x).le
  have htail : 1 - cdf (gaussianReal 0 1) z ≤ (1 / 2) * exp (-(z ^ 2 / 2)) := by
    rw [← gaussianQ_eq_one_sub_cdf, show -(z ^ 2 / 2) = -z ^ 2 / 2 by ring]
    exact gaussianQ_le_half_mul_exp_neg_sq_div_two hz
  have h1 : exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x ≤ exp (z ^ 2 / 8) :=
    (mul_le_mul hexp_x hcdf_le (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).le
      (exp_pos _).le).trans_eq (mul_one _)
  have h2 : (1 - cdf (gaussianReal 0 1) z) ≥ 0 :=
    sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
  calc sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) z)
      = sqrt (2 * π) * (exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x) *
          (1 - cdf (gaussianReal 0 1) z) := by ring
    _ ≤ sqrt (2 * π) * exp (z ^ 2 / 8) * ((1 / 2) * exp (-(z ^ 2 / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)) htail h2 (by positivity)
    _ = (sqrt (2 * π) / 2) * exp (-(3 * z ^ 2 / 8)) := by
        rw [show sqrt (2 * π) * exp (z ^ 2 / 8) * ((1 / 2) * exp (-(z ^ 2 / 2))) =
          (sqrt (2 * π) / 2) * (exp (z ^ 2 / 8) * exp (-(z ^ 2 / 2))) by ring, ← exp_add]
        congr 2; ring
    _ ≤ (sqrt (2 * π) / 2) * exp (-(z ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [sq_nonneg z])) (by positivity)

private lemma abs_mul_normalSteinSol_indicator_Iic_add_one_sub_cdf_le_of_abs_le_half {z x : ℝ}
    (hz : 0 ≤ z) (hx : |x| ≤ z / 2) :
    |x * normalSteinSol ((Iic z).indicator 1) x + (1 - cdf (gaussianReal 0 1) z)| ≤
      2 * exp (-(z ^ 2 / 4)) := by
  have hxz : x ≤ z := (le_abs_self x).trans (hx.trans (by linarith))
  obtain ⟨hpos, _⟩ := mul_normalSteinSol_indicator_Iic_add_one_sub_cdf_bounds hxz
  rw [abs_of_pos hpos, normalSteinSol_indicator_Iic_of_le hxz,
    show x * (sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x *
      (1 - cdf (gaussianReal 0 1) z)) + (1 - cdf (gaussianReal 0 1) z) =
      (1 - cdf (gaussianReal 0 1) z) *
        (1 + x * (sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x)) by ring]
  have hsq : x ^ 2 / 2 ≤ z ^ 2 / 8 := by
    have habs : |x| ^ 2 ≤ (z / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at habs; linarith
  have hx_term : x * (sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x) ≤
      (sqrt (2 * π) / 2) * z * exp (z ^ 2 / 8) := by
    have hcdf_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
    have hcdf_le := (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x).le
    rcases le_or_gt x 0 with hx0 | hx0
    · exact (mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity)).trans (by positivity)
    · have hexp_le : exp (x ^ 2 / 2) ≤ exp (z ^ 2 / 8) := exp_le_exp.mpr hsq
      have hx_le : x ≤ z / 2 := (le_abs_self x).trans hx
      calc x * (sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x)
          ≤ (z / 2) * (sqrt (2 * π) * exp (z ^ 2 / 8) * 1) :=
            mul_le_mul hx_le
              (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (sqrt_nonneg _)) hcdf_le hcdf_pos.le
                (by positivity)) (by positivity) (by positivity)
        _ = (sqrt (2 * π) / 2) * z * exp (z ^ 2 / 8) := by ring
  have htail : 1 - cdf (gaussianReal 0 1) z ≤ (1 / 2) * exp (-(z ^ 2 / 2)) := by
    rw [← gaussianQ_eq_one_sub_cdf, show -(z ^ 2 / 2) = -z ^ 2 / 2 by ring]
    exact gaussianQ_le_half_mul_exp_neg_sq_div_two hz
  have hz_exp : z * exp (-(z ^ 2 / 8)) ≤ 3 / 2 := by
    have hquad : z ≤ (3 / 2) * (1 + z ^ 2 / 8) := by nlinarith [sq_nonneg (z - 8 / 3)]
    have hexp_lo : z ≤ (3 / 2) * exp (z ^ 2 / 8) :=
      hquad.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (z ^ 2 / 8)])
        (by positivity))
    calc z * exp (-(z ^ 2 / 8))
        ≤ ((3 / 2) * exp (z ^ 2 / 8)) * exp (-(z ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_right hexp_lo (exp_pos _).le
      _ = 3 / 2 := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hbracket : exp (-(z ^ 2 / 4)) + (sqrt (2 * π) / 2) * (z * exp (-(z ^ 2 / 8))) ≤ 4 := by
    have he1 : exp (-(z ^ 2 / 4)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have hs2 : sqrt (2 * π) / 2 < 2 := sqrt_two_mul_pi_div_two_lt_two
    nlinarith [mul_nonneg hz (exp_pos (-(z ^ 2 / 8))).le]
  calc (1 - cdf (gaussianReal 0 1) z) *
        (1 + x * (sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x))
      ≤ ((1 / 2) * exp (-(z ^ 2 / 2))) * (1 + (sqrt (2 * π) / 2) * z * exp (z ^ 2 / 8)) := by
        have hpos_rhs :
            0 ≤ 1 + x * (sqrt (2 * π) * exp (x ^ 2 / 2) * cdf (gaussianReal 0 1) x) := by
          rw [sqrt_two_pi_mul_exp_mul_cdf_eq_millsRatio_neg]
          linarith [mul_millsRatio_lt_one (-x)]
        exact mul_le_mul htail (by linarith) hpos_rhs (by positivity)
    _ = (1 / 2) * exp (-(z ^ 2 / 4)) *
          (exp (-(z ^ 2 / 4)) + (sqrt (2 * π) / 2) * (z * exp (-(z ^ 2 / 8)))) := by
        have he_split1 : exp (-(z ^ 2 / 2)) = exp (-(z ^ 2 / 4)) * exp (-(z ^ 2 / 4)) := by
          rw [← exp_add]; congr 1; ring
        have he_split2 : exp (-(z ^ 2 / 2)) * exp (z ^ 2 / 8) =
            exp (-(z ^ 2 / 4)) * exp (-(z ^ 2 / 8)) := by
          rw [← exp_add, ← exp_add]; congr 1; ring
        linear_combination (1 / 2) * he_split1 + (1 / 2) * (sqrt (2 * π) / 2) * z * he_split2
    _ ≤ (1 / 2) * exp (-(z ^ 2 / 4)) * 4 :=
        mul_le_mul_of_nonneg_left hbracket (by positivity)
    _ = 2 * exp (-(z ^ 2 / 4)) := by ring

/-- Small-`|x|` exponential derivative bound `|deriv (normalSteinSol ((Iic z).indicator 1)) x| ≤ 2
* exp (-(z² / 4))`
for all `z ≥ 0` and `|x| ≤ z / 2`. -/
theorem abs_deriv_normalSteinSol_indicator_Iic_le_of_abs_le_half {z x : ℝ} (hz : 0 ≤ z) (hx : |x| ≤
    z / 2) :
    |deriv (normalSteinSol ((Iic z).indicator 1)) x| ≤ 2 * exp (-(z ^ 2 / 4)) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · have hx0 : x = 0 := abs_nonpos_iff.mp (by simpa using hx)
    subst hx0; simp [deriv_normalSteinSol_indicator_Iic_self]
  · have hlt : x < z := (le_abs_self x).trans_lt (hx.trans_lt (half_lt_self hz_pos))
    rw [(hasDerivAt_normalSteinSol_indicator_Iic_of_lt hlt).deriv]
    exact abs_mul_normalSteinSol_indicator_Iic_add_one_sub_cdf_le_of_abs_le_half hz hx

/-- Two-sided small-`|x|` exponential decay bound
`normalSteinSol ((Iic z).indicator 1) x ≤ (√(2π) / 2) * exp (-(z ^ 2 / 4))` for all `z, x : ℝ` with
`|x| ≤ |z| / 2`. -/
theorem normalSteinSol_indicator_Iic_le_of_abs_le_abs_div_two {z x : ℝ} (hx : |x| ≤ |z| / 2) :
    normalSteinSol ((Iic z).indicator 1) x ≤ (sqrt (2 * π) / 2) * exp (-(z ^ 2 / 4)) := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz] at hx
    exact normalSteinSol_indicator_Iic_le_of_abs_le_half hz hx
  · rw [← normalSteinSol_indicator_Iic_neg_neg, ← neg_sq z]
    refine normalSteinSol_indicator_Iic_le_of_abs_le_half (neg_nonneg.mpr hz.le) ?_
    rwa [abs_neg, ← abs_of_neg hz]

/-- Two-sided small-`|x|` exponential derivative bound
`|deriv (normalSteinSol ((Iic z).indicator 1)) x| ≤ 2 * exp (-(z ^ 2 / 4))` for all `z, x : ℝ` with
`|x| ≤ |z| / 2`. -/
theorem abs_deriv_normalSteinSol_indicator_Iic_le_of_abs_le_abs_div_two {z x : ℝ} (hx : |x| ≤
    |z| / 2) :
    |deriv (normalSteinSol ((Iic z).indicator 1)) x| ≤ 2 * exp (-(z ^ 2 / 4)) := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz] at hx
    exact abs_deriv_normalSteinSol_indicator_Iic_le_of_abs_le_half hz hx
  · have hderiv := deriv_normalSteinSol_indicator_Iic_neg_neg z x
    have hbound : |deriv (normalSteinSol ((Iic (-z)).indicator 1)) (-x)| ≤
      2 * exp (-((-z) ^ 2 / 4)) :=
      abs_deriv_normalSteinSol_indicator_Iic_le_of_abs_le_half (neg_nonneg.mpr hz.le)
        (by rwa [abs_neg, ← abs_of_neg hz])
    rwa [hderiv, abs_neg, neg_sq] at hbound
end UniformAndTailBounds

/-! ### Smooth Ramp Approximation to the Half-Line Indicator and Stein Convergence -/

section SmoothRampApproximation
/-- Smooth `[0, 1]`-valued ramp approximation
`u ↦ 1 - Real.smoothTransition ((u - z) * ((n + 1 : ℕ) : ℝ))` to `(Set.Iic z).indicator 1`,
equal to `1` on `(-∞, z]` and `0` on `[z + (n + 1)⁻¹, +∞)`. -/
def steinIndicatorRamp (z : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  1 - smoothTransition ((u - z) * ((n + 1 : ℕ) : ℝ))

/-- Definitional equation for `ProbabilityTheory.steinIndicatorRamp`. -/
lemma steinIndicatorRamp_def (z : ℝ) (n : ℕ) :
    steinIndicatorRamp z n = fun u ↦ 1 - smoothTransition ((u - z) * ((n + 1 : ℕ) : ℝ)) := rfl

/-- Pointwise evaluation of `steinIndicatorRamp z n` at `u : ℝ`. -/
@[simp, grind =] theorem steinIndicatorRamp_apply (z : ℝ) (n : ℕ) (u : ℝ) :
    steinIndicatorRamp z n u = 1 - smoothTransition ((u - z) * ((n : ℝ) + 1)) := by
  simp [steinIndicatorRamp]

/-- Every ramp approximation `steinIndicatorRamp z n` is infinitely smooth (`C^∞`) on `ℝ`. -/
@[fun_prop] theorem contDiff_steinIndicatorRamp (z : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (steinIndicatorRamp z n) := by
  rw [steinIndicatorRamp_def]
  exact contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const))

/-- Every ramp approximation `steinIndicatorRamp z n` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_steinIndicatorRamp (z : ℝ) (n : ℕ) :
    Continuous (steinIndicatorRamp z n) :=
  (contDiff_steinIndicatorRamp z n).continuous

/-- `steinIndicatorRamp z n u` is nonnegative for all `z : ℝ`, `n : ℕ`, and `u : ℝ`. -/
theorem steinIndicatorRamp_nonneg (z : ℝ) (n : ℕ) (u : ℝ) :
    0 ≤ steinIndicatorRamp z n u :=
  sub_nonneg.mpr (smoothTransition.le_one _)

/-- `steinIndicatorRamp z n u ≤ 1` for all `z : ℝ`, `n : ℕ`, and `u : ℝ`. -/
theorem steinIndicatorRamp_le_one (z : ℝ) (n : ℕ) (u : ℝ) :
    steinIndicatorRamp z n u ≤ 1 :=
  sub_le_self 1 (smoothTransition.nonneg _)

/-- Every ramp approximation `steinIndicatorRamp z n` takes values in `[0, 1]`. -/
theorem steinIndicatorRamp_mem_Icc (z : ℝ) (n : ℕ) (u : ℝ) :
    steinIndicatorRamp z n u ∈ Icc 0 1 :=
  ⟨steinIndicatorRamp_nonneg z n u, steinIndicatorRamp_le_one z n u⟩

/-- On `(-∞, z]`, `steinIndicatorRamp z n` takes the exact value `1`. -/
theorem steinIndicatorRamp_eq_one_of_le {z : ℝ} {n : ℕ} {u : ℝ} (hu : u ≤ z) :
    steinIndicatorRamp z n u = 1 := by
  rw [steinIndicatorRamp_apply, smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by positivity)), sub_zero]

/-- On `[z + (n + 1)⁻¹, +∞)`, `steinIndicatorRamp z n` vanishes identically. -/
theorem steinIndicatorRamp_eq_zero_of_ge {z : ℝ} {n : ℕ} {u : ℝ}
    (hu : z + ((n + 1 : ℕ) : ℝ)⁻¹ ≤ u) :
    steinIndicatorRamp z n u = 0 := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hge1 : 1 ≤ (u - z) * ((n + 1 : ℕ) : ℝ) := by
    have hsub : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ u - z := by linarith
    calc (1 : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) := (inv_mul_cancel₀ hn_pos.ne').symm
      _ ≤ (u - z) * ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hsub hn_pos.le
  rw [steinIndicatorRamp_def]; dsimp only
  rw [smoothTransition.one_of_one_le hge1, sub_self]

/-- Every ramp approximation `steinIndicatorRamp z n` has bounded derivative and is globally
Lipschitz on `ℝ`. -/
theorem lipschitzWith_steinIndicatorRamp (z : ℝ) (n : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (steinIndicatorRamp z n) := by
  have hc := contDiff_steinIndicatorRamp z n
  have hcont_d : Continuous (fun u ↦ ‖deriv (steinIndicatorRamp z n) u‖₊) :=
    continuous_nnNorm.comp (hc.continuous_deriv (by simp))
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := z - 1) (b := z + 2)).bddAbove_image hcont_d.continuousOn
  refine ⟨max L 0, lipschitzWith_of_nnNorm_deriv_le (hc.differentiable (by simp)) fun u ↦ ?_⟩
  by_cases hmem : u ∈ Icc (z - 1) (z + 2)
  · exact (hL ⟨u, hmem, rfl⟩).trans (le_max_left L 0)
  · have hzero : deriv (steinIndicatorRamp z n) u = 0 := by
      rcases lt_or_gt_of_ne (fun h : u = z ↦ hmem ⟨by linarith, by linarith⟩) with hlt | hgt
      · refine ((hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [Iio_mem_nhds hlt] with w (hw : w < z)
        exact steinIndicatorRamp_eq_one_of_le hw.le
      · have hu_gt : z + 1 < u := by
          by_contra hle; push Not at hle; exact hmem ⟨by linarith, by linarith⟩
        have hinv_le : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
        refine ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [Ioi_mem_nhds hu_gt] with w (hw : z + 1 < w)
        exact steinIndicatorRamp_eq_zero_of_ge (by linarith)
    simp [hzero]

/-- For every fixed `z, u : ℝ`, `steinIndicatorRamp z n u` is eventually equal to
`(Set.Iic z).indicator 1 u` for sufficiently large `n`. -/
theorem eventuallyEq_steinIndicatorRamp (z u : ℝ) :
    (fun n ↦ steinIndicatorRamp z n u) =ᶠ[atTop] fun _ ↦ (Iic z).indicator 1 u := by
  rcases le_or_gt u z with hu | hu
  · refine Eventually.of_forall fun n ↦ ?_
    dsimp only
    rw [steinIndicatorRamp_eq_one_of_le hu, indicator_of_mem (mem_Iic.mpr hu), Pi.one_apply]
  · obtain ⟨N, hN⟩ := exists_nat_gt (u - z)⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [indicator_of_notMem (not_le.mpr hu)]
    refine steinIndicatorRamp_eq_zero_of_ge ?_
    have hpos : 0 < u - z := sub_pos.mpr hu
    have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hgt : (u - z)⁻¹ < ((n + 1 : ℕ) : ℝ) :=
      hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ u - z := (inv_le_comm₀ hpos hN_pos).mp hgt.le
    linarith

/-- Pointwise convergence `steinIndicatorRamp z n u → (Set.Iic z).indicator 1 u` as `n → ∞` for
every `z, u : ℝ`. -/
theorem tendsto_steinIndicatorRamp (z u : ℝ) :
    Tendsto (fun n ↦ steinIndicatorRamp z n u) atTop (𝓝 ((Iic z).indicator 1 u)) :=
  tendsto_const_nhds.congr' (eventuallyEq_steinIndicatorRamp z u).symm

/-- Every ramp approximation `steinIndicatorRamp z n` is integrable under `gaussianReal 0 1`. -/
theorem integrable_steinIndicatorRamp_gaussianReal (z : ℝ) (n : ℕ) :
    Integrable (steinIndicatorRamp z n) (gaussianReal 0 1) := by
  obtain ⟨L, hL⟩ := lipschitzWith_steinIndicatorRamp z n
  exact integrable_gaussianReal_of_lipschitzWith hL 0 1

/-- Convergence of the Gaussian expectations
`∫ u, steinIndicatorRamp z n u ∂gaussianReal 0 1 → cdf (gaussianReal 0 1) z` as `n → ∞`. -/
theorem tendsto_integral_steinIndicatorRamp_gaussianReal (z : ℝ) :
    Tendsto (fun n ↦ ∫ u, steinIndicatorRamp z n u ∂gaussianReal 0 1) atTop
      (𝓝 (cdf (gaussianReal 0 1) z)) := by
  rw [← integral_indicator_Iic_gaussianReal z]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (continuous_steinIndicatorRamp z n).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all _ fun u ↦ ?_)
    (ae_of_all _ fun u ↦ tendsto_steinIndicatorRamp z u)
  rw [Real.norm_of_nonneg (steinIndicatorRamp_nonneg z n u)]
  exact steinIndicatorRamp_le_one z n u

/-- Pointwise convergence of the smoothed Stein solutions
`normalSteinSol (steinIndicatorRamp z n) x → normalSteinSol ((Iic z).indicator 1) x` as `n → ∞`
for all
`z, x : ℝ`. -/
theorem tendsto_normalSteinSol_steinIndicatorRamp (z x : ℝ) :
    Tendsto (fun n ↦ normalSteinSol (steinIndicatorRamp z n) x) atTop
      (𝓝 (normalSteinSol ((Iic z).indicator 1) x)) := by
  simp only [normalSteinSol_apply, integral_indicator_Iic_gaussianReal]
  refine Tendsto.const_mul (exp (x ^ 2 / 2)) ?_
  have hdom : IntegrableOn (fun u : ℝ ↦ exp (-(u ^ 2 / 2))) (Iic x) volume :=
    ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by positivity)).congr
      (ae_of_all _ fun _ ↦ by ring_nf)).integrableOn
  refine tendsto_integral_of_dominated_convergence (fun u ↦ exp (-(u ^ 2 / 2)))
    (fun n ↦ (((continuous_steinIndicatorRamp z n).sub continuous_const).mul
      (by fun_prop)).aestronglyMeasurable)
    hdom (fun n ↦ ae_of_all _ fun u ↦ ?_) (ae_of_all _ fun u ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have hmean_lo : 0 ≤ ∫ w, steinIndicatorRamp z n w ∂gaussianReal 0 1 :=
      integral_nonneg fun w ↦ steinIndicatorRamp_nonneg z n w
    have hmean_hi : ∫ w, steinIndicatorRamp z n w ∂gaussianReal 0 1 ≤ 1 := by
      simpa using integral_mono (integrable_steinIndicatorRamp_gaussianReal z n)
        (integrable_const (1 : ℝ)) fun w ↦ steinIndicatorRamp_le_one z n w
    have habs :
        |steinIndicatorRamp z n u - ∫ w, steinIndicatorRamp z n w ∂gaussianReal 0 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [steinIndicatorRamp_nonneg z n u],
        by linarith [steinIndicatorRamp_le_one z n u]⟩
    exact (mul_le_mul_of_nonneg_right habs (exp_pos _).le).trans_eq (one_mul _)
  · exact ((tendsto_steinIndicatorRamp z u).sub
      (tendsto_integral_steinIndicatorRamp_gaussianReal z)).mul_const _

/-- For every `x ≠ z`, the derivatives `deriv (normalSteinSol (steinIndicatorRamp z n)) x` converge
to `deriv (normalSteinSol ((Iic z).indicator 1)) x` as `n → ∞`. -/
theorem tendsto_deriv_normalSteinSol_steinIndicatorRamp {z x : ℝ} (hx : x ≠ z) :
    Tendsto (fun n ↦ deriv (normalSteinSol (steinIndicatorRamp z n)) x) atTop
      (𝓝 (deriv (normalSteinSol ((Iic z).indicator 1)) x)) := by
  have hderiv_n : ∀ n, deriv (normalSteinSol (steinIndicatorRamp z n)) x =
      x * normalSteinSol (steinIndicatorRamp z n) x +
        (steinIndicatorRamp z n x - ∫ w, steinIndicatorRamp z n w ∂gaussianReal 0 1) :=
    fun n ↦ deriv_normalSteinSol (continuous_steinIndicatorRamp z n)
      (integrable_steinIndicatorRamp_gaussianReal z n) x
  simp_rw [hderiv_n, deriv_normalSteinSol_indicator_Iic_eq_indicator_of_ne hx]
  exact ((tendsto_normalSteinSol_steinIndicatorRamp z x).const_mul x).add
    ((tendsto_steinIndicatorRamp z x).sub (tendsto_integral_steinIndicatorRamp_gaussianReal z))

/-- For each `z : ℝ` and `n : ℕ`, `normalSteinSol (steinIndicatorRamp z n)` belongs to `C¹(ℝ)`. -/
theorem contDiff_one_normalSteinSol_steinIndicatorRamp (z : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (normalSteinSol (steinIndicatorRamp z n)) :=
  contDiff_one_normalSteinSol (continuous_steinIndicatorRamp z n)
    (integrable_steinIndicatorRamp_gaussianReal z n)

/-- For each `z : ℝ` and `n : ℕ`, `normalSteinSol (steinIndicatorRamp z n)` solves the exact normal
Stein ODE everywhere on `ℝ`. -/
theorem normalSteinOp_normalSteinSol_steinIndicatorRamp (z : ℝ) (n : ℕ) (x : ℝ) :
    normalSteinOp (normalSteinSol (steinIndicatorRamp z n)) x =
      steinIndicatorRamp z n x - ∫ u, steinIndicatorRamp z n u ∂gaussianReal 0 1 :=
  normalSteinOp_normalSteinSol (continuous_steinIndicatorRamp z n)
    (integrable_steinIndicatorRamp_gaussianReal z n) x

/-- Uniform bound `|normalSteinSol (steinIndicatorRamp z n) x| ≤ √(π / 2)` across all
`z : ℝ`, `n : ℕ`, and `x : ℝ`. -/
theorem abs_normalSteinSol_steinIndicatorRamp_le (z : ℝ) (n : ℕ) (x : ℝ) :
    |normalSteinSol (steinIndicatorRamp z n) x| ≤ sqrt (π / 2) := by
  simpa using abs_normalSteinSol_le_of_mem_Icc (continuous_steinIndicatorRamp z n)
    (fun u ↦ steinIndicatorRamp_mem_Icc z n u) x

/-- Uniform bound `|x * normalSteinSol (steinIndicatorRamp z n) x| ≤ 1` across all
`z : ℝ`, `n : ℕ`, and `x : ℝ`. -/
theorem abs_mul_normalSteinSol_steinIndicatorRamp_le_one (z : ℝ) (n : ℕ) (x : ℝ) :
    |x * normalSteinSol (steinIndicatorRamp z n) x| ≤ 1 := by
  simpa using abs_mul_normalSteinSol_le_of_mem_Icc (continuous_steinIndicatorRamp z n)
    (fun u ↦ steinIndicatorRamp_mem_Icc z n u) x

/-- Uniform derivative bound `|deriv (normalSteinSol (steinIndicatorRamp z n)) x| ≤ 2` across all
`z : ℝ`, `n : ℕ`, and `x : ℝ`. -/
theorem abs_deriv_normalSteinSol_steinIndicatorRamp_le_two (z : ℝ) (n : ℕ) (x : ℝ) :
    |deriv (normalSteinSol (steinIndicatorRamp z n)) x| ≤ 2 := by
  simpa using abs_deriv_normalSteinSol_le_of_mem_Icc (continuous_steinIndicatorRamp z n)
    (fun u ↦ steinIndicatorRamp_mem_Icc z n u) x

/-- Boundedness witness for `normalSteinSol (steinIndicatorRamp z n)` for `C¹_b` Stein
identities. -/
theorem exists_abs_normalSteinSol_steinIndicatorRamp_le (z : ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ x, |normalSteinSol (steinIndicatorRamp z n) x| ≤ B :=
  ⟨sqrt (π / 2), abs_normalSteinSol_steinIndicatorRamp_le z n⟩

/-- Bounded-derivative witness for `normalSteinSol (steinIndicatorRamp z n)` for `C¹_b` Stein
identities. -/
theorem exists_abs_deriv_normalSteinSol_steinIndicatorRamp_le (z : ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ x, |deriv (normalSteinSol (steinIndicatorRamp z n)) x| ≤ B :=
  ⟨2, abs_deriv_normalSteinSol_steinIndicatorRamp_le_two z n⟩
end SmoothRampApproximation
end ProbabilityTheory
