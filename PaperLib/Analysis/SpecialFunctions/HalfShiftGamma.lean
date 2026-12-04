module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Half-Shift Gamma Ratios, Log-Convexity, and Pochhammer Tails

This module develops real-variable estimates for the half-shift Gamma ratio
`Real.halfShiftGammaRatio x = Real.Gamma (x + 1 / 2) / Real.Gamma x`, its reciprocal
`Real.halfShiftInvGammaRatio x`, the doubled ratio product
`Real.halfShiftRatioProduct x = 2 ^ x * Real.Gamma ((x + 1) / 2) ^ 2 /`
`(√π * Real.Gamma (x + 1 / 2))`,
the dimension-dependent spherical lower-bound factor `Real.halfShiftLowerFactor`, and the
even-indexed Pochhammer tail `Real.halfShiftOddTail`.

## Main declarations

* `Real.halfShiftGammaRatio`, `Real.halfShiftInvGammaRatio`, `Real.halfShiftRatioProduct`:
  half-shift Gamma ratio, its reciprocal, and the doubled Gamma ratio product, with `_def`,
  positivity, special values, and unit-shift recurrences.
* `Real.strictLogConvex_Gamma`, `Real.Gamma_midpoint_lt_sqrt_mul`:
  strict log-convexity of `Real.Gamma` on `(0, ∞)` and strict midpoint geometric-mean inequality.
* `Real.stirling_binet_lt_Gamma`, `Real.Gamma_lt_stirling_binet`:
  two-sided continuous Stirling–Binet bounds on `(0, ∞)`.
* `Real.halfShiftGammaRatio_lt_sqrt`, `Real.sqrt_sub_half_lt_halfShiftGammaRatio`,
  `Real.sqrt_sub_half_lt_halfShiftGammaRatio_of_le`:
  sharp square-root inequalities for `Real.halfShiftGammaRatio`.
* `Real.halfShiftRatioProduct_eq_duplication`, `Real.sqrt_two_mul_sqrt_lt_halfShiftRatioProduct`,
  `Real.halfShiftRatioProduct_lt_sqrt_two`,
  `Real.inv_sqrt_two_pi_mul_sqrt_lt_halfShiftBetaConst`,
  `Real.halfShiftBetaConst_lt_inv_sqrt_two_pi`,
  `Real.inv_sqrt_pi_mul_lt_halfShiftBetaConst_mul_product`,
  `Real.halfShiftBetaConst_mul_product_lt_inv_sqrt_pi`,
  `Real.halfShiftOdds_lower`, `Real.halfShiftOdds_upper`:
  two-sided inequalities for the spherical constants `C_x` and `I_x`.
* `Real.exists_abs_halfShiftRatioProduct_sub_le`,
  `Real.isBigO_halfShiftRatioProduct_sub_one_sub_atTop`,
  `Real.isBigO_halfShiftRatioProduct_nat_sub_one_sub_atTop`:
  asymptotic expansion `I_x = √2 (1 - 1 / (8 x) + O(x⁻²))` as `x → ∞`.
* `Real.halfShiftLowerFactor`, `Real.halfShiftLowerF`, `Real.halfShiftLowerH`,
  `Real.halfShiftLowerConst_mul_lt_halfShiftLowerFactor`,
  `Real.strictMonoOn_halfShiftLowerH`, `Real.halfShiftLowerH_one_le`,
  `Real.halfShiftLowerF_nine_lt`, `Real.halfShiftLowerF_nine_le`,
  `Real.one_div_eight_lt_halfShiftLowerConst`,
  `Real.one_div_eight_mul_rpow_lt_halfShiftLowerFactor`:
  uniform lower bound `(1 / 8) * (1 / √d) ^ (d / (d + 1))` for the rescaled extremal factor.
* `Real.halfShiftOddTail`, `Real.summable_halfShiftOddTail`, `Real.halfShiftOddTail_succ`,
  `Real.halfShiftOddTail_pos`, `Real.one_div_two_mul_sqrt_two_pi_mul_lt_halfShiftOddTail`,
  `Real.one_div_two_mul_sqrt_two_pi_mul_le_halfShiftOddTail`,
  `Real.rpow_half_lt_Gamma_add_div_Gamma_add_half`:
  positivity, summability, and `1 / (2 √(2 π M))` lower bound for the even Pochhammer tail,
  plus the iterated half-shift Gamma ratio power lower bound.
-/

@[expose] public section

open Filter Set Topology Asymptotics
open scoped Real Nat

namespace Real

/-! ### 1. Half-shift Gamma ratios and basic API -/

/-- The half-shift real Gamma ratio `Γ(x + 1 / 2) / Γ(x)`. -/
noncomputable def halfShiftGammaRatio (x : ℝ) : ℝ :=
  Gamma (x + 1 / 2) / Gamma x

/-- Definitional unfolding of `Real.halfShiftGammaRatio`. -/
theorem halfShiftGammaRatio_def (x : ℝ) :
    halfShiftGammaRatio x = Gamma (x + 1 / 2) / Gamma x := rfl

/-- At `x = 0`, `Real.halfShiftGammaRatio 0 = 0` (by Mathlib's `Gamma 0 = 0` convention). -/
@[simp, grind =]
theorem halfShiftGammaRatio_zero : halfShiftGammaRatio 0 = 0 := by
  simp [halfShiftGammaRatio_def, Gamma_zero]

/-- At `x = 1 / 2`, `Real.halfShiftGammaRatio (1 / 2) = 1 / √π`. -/
@[grind =]
theorem halfShiftGammaRatio_one_half :
    halfShiftGammaRatio (1 / 2) = 1 / √π := by
  rw [halfShiftGammaRatio_def, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Gamma_one,
    Gamma_one_half_eq]

/-- Simp-normal form at `x = 2⁻¹`: `Real.halfShiftGammaRatio 2⁻¹ = (√π)⁻¹`. -/
@[simp, grind =]
theorem halfShiftGammaRatio_inv_two :
    halfShiftGammaRatio (2⁻¹ : ℝ) = (√π)⁻¹ := by
  simpa [one_div] using halfShiftGammaRatio_one_half

/-- At `x = 1`, `Real.halfShiftGammaRatio 1 = √π / 2`. -/
@[simp, grind =]
theorem halfShiftGammaRatio_one : halfShiftGammaRatio 1 = √π / 2 := by
  rw [halfShiftGammaRatio_def, show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num,
    Gamma_add_one (by norm_num), Gamma_one_half_eq, Gamma_one, div_one]
  ring

/-- Positivity of `Real.halfShiftGammaRatio x` for `0 < x`. -/
theorem halfShiftGammaRatio_pos {x : ℝ} (hx : 0 < x) : 0 < halfShiftGammaRatio x :=
  div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos hx)

/-- Nonvanishing of `Real.halfShiftGammaRatio x` for `0 < x`. -/
theorem halfShiftGammaRatio_ne_zero {x : ℝ} (hx : 0 < x) : halfShiftGammaRatio x ≠ 0 :=
  (halfShiftGammaRatio_pos hx).ne'

/-- Unit-shift recurrence for `Real.halfShiftGammaRatio`:
`halfShiftGammaRatio (x + 1) = ((x + 1 / 2) / x) * halfShiftGammaRatio x` whenever `x ≠ 0` and
`x + 1 / 2 ≠ 0`. -/
theorem halfShiftGammaRatio_add_one {x : ℝ} (hx : x ≠ 0) (hx' : x + 1 / 2 ≠ 0) :
    halfShiftGammaRatio (x + 1) = ((x + 1 / 2) / x) * halfShiftGammaRatio x := by
  rw [halfShiftGammaRatio_def, halfShiftGammaRatio_def,
    show x + 1 + 1 / 2 = x + 1 / 2 + 1 by ring, Gamma_add_one hx', Gamma_add_one hx]
  ring

/-- Unit-shift recurrence for `Real.halfShiftGammaRatio` on `(0, ∞)`. -/
theorem halfShiftGammaRatio_add_one_of_pos {x : ℝ} (hx : 0 < x) :
    halfShiftGammaRatio (x + 1) = ((x + 1 / 2) / x) * halfShiftGammaRatio x :=
  halfShiftGammaRatio_add_one hx.ne' (by linarith)

/-- Product across a half-unit step: for `0 < x`,
`halfShiftGammaRatio x * halfShiftGammaRatio (x + 1 / 2) = x`. -/
theorem halfShiftGammaRatio_mul_add_half {x : ℝ} (hx : 0 < x) :
    halfShiftGammaRatio x * halfShiftGammaRatio (x + 1 / 2) = x := by
  have h1 : Gamma (x + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Gamma x ≠ 0 := (Gamma_pos_of_pos hx).ne'
  rw [halfShiftGammaRatio_def, halfShiftGammaRatio_def,
    show x + 1 / 2 + 1 / 2 = x + 1 by ring, Gamma_add_one hx.ne']
  field_simp [h1, h2]

/-- The reciprocal half-shift Gamma ratio `Γ(x) / Γ(x + 1 / 2)`. -/
noncomputable def halfShiftInvGammaRatio (x : ℝ) : ℝ :=
  Gamma x / Gamma (x + 1 / 2)

/-- Definitional unfolding of `Real.halfShiftInvGammaRatio`. -/
theorem halfShiftInvGammaRatio_def (x : ℝ) :
    halfShiftInvGammaRatio x = Gamma x / Gamma (x + 1 / 2) := rfl

/-- `Real.halfShiftInvGammaRatio x` equals `(Real.halfShiftGammaRatio x)⁻¹` everywhere. -/
@[simp, grind =]
theorem halfShiftInvGammaRatio_eq_inv (x : ℝ) :
    halfShiftInvGammaRatio x = (halfShiftGammaRatio x)⁻¹ := by
  rw [halfShiftInvGammaRatio_def, halfShiftGammaRatio_def, inv_div]

/-- At `x = 0`, `Real.halfShiftInvGammaRatio 0 = 0`. -/
@[grind =]
theorem halfShiftInvGammaRatio_zero : halfShiftInvGammaRatio 0 = 0 := by
  simp

/-- At `x = 1 / 2`, `Real.halfShiftInvGammaRatio (1 / 2) = √π`. -/
@[grind =]
theorem halfShiftInvGammaRatio_one_half : halfShiftInvGammaRatio (1 / 2) = √π := by
  rw [halfShiftInvGammaRatio_eq_inv, halfShiftGammaRatio_one_half, one_div, inv_inv]

/-- At `x = 1`, `Real.halfShiftInvGammaRatio 1 = 2 / √π`. -/
@[grind =]
theorem halfShiftInvGammaRatio_one : halfShiftInvGammaRatio 1 = 2 / √π := by
  simp [inv_div]

/-- Positivity of `Real.halfShiftInvGammaRatio x` for `0 < x`. -/
theorem halfShiftInvGammaRatio_pos {x : ℝ} (hx : 0 < x) : 0 < halfShiftInvGammaRatio x :=
  div_pos (Gamma_pos_of_pos hx) (Gamma_pos_of_pos (by linarith))

/-- The doubled half-shift Gamma ratio product
`I(x) = 2 ^ x * Γ((x + 1) / 2) ^ 2 / (√π * Γ(x + 1 / 2))`. -/
noncomputable def halfShiftRatioProduct (x : ℝ) : ℝ :=
  (2 : ℝ) ^ x * Gamma ((x + 1) / 2) ^ 2 / (√π * Gamma (x + 1 / 2))

/-- Definitional unfolding of `Real.halfShiftRatioProduct`. -/
theorem halfShiftRatioProduct_def (x : ℝ) :
    halfShiftRatioProduct x =
      (2 : ℝ) ^ x * Gamma ((x + 1) / 2) ^ 2 / (√π * Gamma (x + 1 / 2)) := rfl

/-- At `x = 0`, `Real.halfShiftRatioProduct 0 = 1`. -/
@[simp, grind =]
theorem halfShiftRatioProduct_zero : halfShiftRatioProduct 0 = 1 := by
  rw [halfShiftRatioProduct_def, rpow_zero, zero_add, zero_add, Gamma_one_half_eq,
    sq_sqrt pi_pos.le, one_mul]
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp [hpi]
  rw [sq_sqrt pi_pos.le]

/-- At `x = 1`, `Real.halfShiftRatioProduct 1 = 4 / π`. -/
@[simp, grind =]
theorem halfShiftRatioProduct_one : halfShiftRatioProduct 1 = 4 / π := by
  rw [halfShiftRatioProduct_def, rpow_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Gamma_one,
    one_pow, mul_one, show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_one_half_eq]
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  calc
    (2 : ℝ) / (√π * (1 / 2 * √π)) = 4 / (√π * √π) := by ring
    _ = 4 / π := by rw [mul_self_sqrt pi_pos.le]

/-- Positivity of `Real.halfShiftRatioProduct x` for `-1 / 2 < x` (and in particular `0 < x`). -/
theorem halfShiftRatioProduct_pos {x : ℝ} (hx : -1 / 2 < x) : 0 < halfShiftRatioProduct x := by
  rw [halfShiftRatioProduct_def]
  have hx1 : 0 < (x + 1) / 2 := by linarith
  have hx2 : 0 < x + 1 / 2 := by linarith
  have h2x : 0 < (2 : ℝ) ^ x := rpow_pos_of_pos two_pos x
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hG1 : 0 < Gamma ((x + 1) / 2) := Gamma_pos_of_pos hx1
  have hG2 : 0 < Gamma (x + 1 / 2) := Gamma_pos_of_pos hx2
  positivity

/-! ### 2. Strict log-convexity and continuous Stirling–Binet bounds -/

/-- Strict log-convexity of Euler's Gamma function on `(0, ∞)`. -/
theorem strictLogConvex_Gamma : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x ↦ log (Gamma x)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) ?_ ?_
  · intro x hx
    have hreg : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m hm ↦ by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [mem_Ioi.mp hx]
    exact (hasDerivAt_log_Gamma hreg).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    refine strictMonoOn_digamma_Ioi.congr fun x hx ↦ ?_
    have hreg : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m hm ↦ by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [mem_Ioi.mp hx]
    exact digamma_eq_deriv_log_Gamma hreg

/-- Strict midpoint geometric-mean inequality for `Real.Gamma` on `(0, ∞)`:
for `0 < u`, `0 < v`, and `u ≠ v`, `Gamma ((u + v) / 2) < √(Gamma u * Gamma v)`. -/
theorem Gamma_midpoint_lt_sqrt_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    Gamma ((u + v) / 2) < √(Gamma u * Gamma v) := by
  have hconv := strictLogConvex_Gamma.2 (mem_Ioi.mpr hu) (mem_Ioi.mpr hv) huv
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmid : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 := by ring
  have hGu : 0 < Gamma u := Gamma_pos_of_pos hu
  have hGv : 0 < Gamma v := Gamma_pos_of_pos hv
  have hGmid : 0 < Gamma ((u + v) / 2) := Gamma_pos_of_pos (by linarith)
  have hlog : log (Gamma ((u + v) / 2)) < log (√(Gamma u * Gamma v)) := by
    rw [sqrt_eq_rpow, log_rpow (mul_pos hGu hGv), log_mul hGu.ne' hGv.ne']
    rw [hmid] at hconv
    linarith
  have hexp := exp_lt_exp.mpr hlog
  rwa [exp_log hGmid, exp_log (sqrt_pos.mpr (mul_pos hGu hGv))] at hexp

private theorem exp_stirling_binet_main {x : ℝ} (hx : 0 < x) :
    exp ((x - 1 / 2) * log x - x + log (2 * π) / 2) =
      √(2 * π) * x ^ (x - 1 / 2) * exp (-x) := by
  have h1 : exp (log (2 * π) / 2) = √(2 * π) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (by positivity)]
    congr 1; ring
  have h2 : exp ((x - 1 / 2) * log x) = x ^ (x - 1 / 2) := by
    rw [rpow_def_of_pos hx, mul_comm]
  rw [show (x - 1 / 2) * log x - x + log (2 * π) / 2 =
      log (2 * π) / 2 + (x - 1 / 2) * log x + -x by ring,
    exp_add, exp_add, h1, h2]

/-- Strict continuous Stirling–Binet lower bound for `Real.Gamma` on `(0, ∞)`. -/
theorem stirling_binet_lt_Gamma {x : ℝ} (hx : 0 < x) :
    √(2 * π) * x ^ (x - 1 / 2) * exp (-x) < Gamma x := by
  have hlog : (x - 1 / 2) * log x - x + log (2 * π) / 2 < log (Gamma x) := by
    rw [log_Gamma_eq_binetMu hx]
    linarith [binetMu_pos hx]
  have hexp := exp_lt_exp.mpr hlog
  rwa [exp_stirling_binet_main hx, exp_log (Gamma_pos_of_pos hx)] at hexp

/-- Strict continuous Stirling–Binet upper bound for `Real.Gamma` on `(0, ∞)`. -/
theorem Gamma_lt_stirling_binet {x : ℝ} (hx : 0 < x) :
    Gamma x < √(2 * π) * x ^ (x - 1 / 2) * exp (-x) * exp (1 / (12 * x)) := by
  have hlog : log (Gamma x) <
      (x - 1 / 2) * log x - x + log (2 * π) / 2 + 1 / (12 * x) := by
    rw [log_Gamma_eq_binetMu hx]
    linarith [binetMu_lt_inv_twelve_mul hx]
  have hexp := exp_lt_exp.mpr hlog
  rwa [exp_add, exp_stirling_binet_main hx, exp_log (Gamma_pos_of_pos hx)] at hexp

/-! ### 3. Half-shift Gamma ratio bounds and spherical constant inequalities -/

/-- Upper square-root bound `Real.halfShiftGammaRatio x < √x` for `0 < x`. -/
theorem halfShiftGammaRatio_lt_sqrt {x : ℝ} (hx : 0 < x) :
    halfShiftGammaRatio x < √x := by
  have hmid := Gamma_midpoint_lt_sqrt_mul hx (by linarith : 0 < x + 1) (by linarith)
  have hGx : 0 < Gamma x := Gamma_pos_of_pos hx
  rw [show (x + (x + 1)) / 2 = x + 1 / 2 by ring, Gamma_add_one hx.ne',
    show Gamma x * (x * Gamma x) = x * Gamma x ^ 2 by ring,
    sqrt_mul hx.le, sqrt_sq hGx.le] at hmid
  rw [halfShiftGammaRatio_def, div_lt_iff₀ hGx]
  exact hmid

/-- Lower square-root bound `√(x - 1 / 2) < Real.halfShiftGammaRatio x` for `1 / 2 < x`. -/
theorem sqrt_sub_half_lt_halfShiftGammaRatio {x : ℝ} (hx : 1 / 2 < x) :
    √(x - 1 / 2) < halfShiftGammaRatio x := by
  have hsub : 0 < x - 1 / 2 := by linarith
  have hup := halfShiftGammaRatio_lt_sqrt hsub
  have hrec : halfShiftGammaRatio x = (x - 1 / 2) / halfShiftGammaRatio (x - 1 / 2) := by
    rw [halfShiftGammaRatio_def, halfShiftGammaRatio_def,
      show x - 1 / 2 + 1 / 2 = x by ring,
      show x + 1 / 2 = (x - 1 / 2) + 1 by ring, Gamma_add_one hsub.ne']
    have hGx : Gamma x ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have hGs : Gamma (x - 1 / 2) ≠ 0 := (Gamma_pos_of_pos hsub).ne'
    field_simp [hGx, hGs]
  have hrpos : 0 < halfShiftGammaRatio (x - 1 / 2) := halfShiftGammaRatio_pos hsub
  rw [hrec, lt_div_iff₀ hrpos]
  calc
    √(x - 1 / 2) * halfShiftGammaRatio (x - 1 / 2)
        < √(x - 1 / 2) * √(x - 1 / 2) :=
      mul_lt_mul_of_pos_left hup (sqrt_pos.mpr hsub)
    _ = x - 1 / 2 := mul_self_sqrt hsub.le

/-- Extended lower square-root bound `√(x - 1 / 2) < Real.halfShiftGammaRatio x` for `1 / 2 ≤ x`.
-/
theorem sqrt_sub_half_lt_halfShiftGammaRatio_of_le {x : ℝ} (hx : 1 / 2 ≤ x) :
    √(x - 1 / 2) < halfShiftGammaRatio x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [sub_self, sqrt_zero, halfShiftGammaRatio_one_half]
    positivity
  · exact sqrt_sub_half_lt_halfShiftGammaRatio hlt

/-- Legendre duplication identity for `Real.halfShiftRatioProduct`:
`halfShiftRatioProduct x = √2 * Γ(x / 2 + 1 / 2) ^ 2 / (Γ(x / 2 + 1 / 4) * Γ(x / 2 + 3 / 4))`.
-/
theorem halfShiftRatioProduct_eq_duplication (x : ℝ) :
    halfShiftRatioProduct x =
      √2 * Gamma (x / 2 + 1 / 2) ^ 2 / (Gamma (x / 2 + 1 / 4) * Gamma (x / 2 + 3 / 4)) := by
  have hdup := Gamma_mul_Gamma_add_half (x / 2 + 1 / 4)
  rw [show x / 2 + 1 / 4 + 1 / 2 = x / 2 + 3 / 4 by ring,
    show 2 * (x / 2 + 1 / 4) = x + 1 / 2 by ring,
    show 1 - (x + 1 / 2) = 1 / 2 - x by ring] at hdup
  have h2pow : (2 : ℝ) ^ (1 / 2 - x) = √2 * ((2 : ℝ) ^ x)⁻¹ := by
    rw [sub_eq_add_neg, rpow_add two_pos, rpow_neg zero_le_two, ← sqrt_eq_rpow]
  rw [hdup, h2pow, halfShiftRatioProduct_def, show (x + 1) / 2 = x / 2 + 1 / 2 by ring]
  have h2x : (2 : ℝ) ^ x ≠ 0 := (rpow_pos_of_pos two_pos x).ne'
  have h2s : √2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  by_cases hG : Gamma (x + 1 / 2) = 0
  · rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num] at hG
    simp [hG]
  · field_simp [h2x, h2s, hpi, hG]

/-- Strict upper bound `Real.halfShiftRatioProduct x < √2` for `0 < x`. -/
theorem halfShiftRatioProduct_lt_sqrt_two {x : ℝ} (hx : 0 < x) :
    halfShiftRatioProduct x < √2 := by
  rw [halfShiftRatioProduct_eq_duplication]
  have hmid := Gamma_midpoint_lt_sqrt_mul (by linarith : 0 < x / 2 + 1 / 4)
    (by linarith : 0 < x / 2 + 3 / 4) (by linarith)
  rw [show (x / 2 + 1 / 4 + (x / 2 + 3 / 4)) / 2 = x / 2 + 1 / 2 by ring] at hmid
  have hG1 : 0 < Gamma (x / 2 + 1 / 4) := Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Gamma (x / 2 + 3 / 4) := Gamma_pos_of_pos (by linarith)
  have hGm : 0 < Gamma (x / 2 + 1 / 2) := Gamma_pos_of_pos (by linarith)
  have hsq : Gamma (x / 2 + 1 / 2) ^ 2 < Gamma (x / 2 + 1 / 4) * Gamma (x / 2 + 3 / 4) := by
    have hs := mul_self_lt_mul_self hGm.le hmid
    rwa [← sq, mul_self_sqrt (mul_pos hG1 hG2).le] at hs
  rw [div_lt_iff₀ (mul_pos hG1 hG2)]
  exact mul_lt_mul_of_pos_left hsq (sqrt_pos.mpr two_pos)

/-- Strict lower bound `√2 * √(1 - 1 / x) < Real.halfShiftRatioProduct x` for `1 ≤ x`. -/
theorem sqrt_two_mul_sqrt_lt_halfShiftRatioProduct {x : ℝ} (hx : 1 ≤ x) :
    √2 * √(1 - 1 / x) < halfShiftRatioProduct x := by
  have hx0 : 0 < x := by linarith
  have hdup := Gamma_mul_Gamma_add_half (x / 2)
  rw [show x / 2 + 1 / 2 = (x + 1) / 2 by ring, show 2 * (x / 2) = x by ring,
    show 1 - x = -(x - 1) by ring, rpow_neg zero_le_two] at hdup
  have hup := halfShiftGammaRatio_lt_sqrt hx0
  rw [halfShiftGammaRatio_def] at hup
  have hGhalf : 0 < Gamma (x + 1 / 2) := Gamma_pos_of_pos (by linarith)
  have hGx : 0 < Gamma x := Gamma_pos_of_pos hx0
  have hGmid : 0 < Gamma ((x + 1) / 2) := Gamma_pos_of_pos (by linarith)
  have hGx2 : 0 < Gamma (x / 2) := Gamma_pos_of_pos (by linarith)
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hI_mid : (2 / √x) * halfShiftGammaRatio (x / 2) < halfShiftRatioProduct x := by
    rw [halfShiftRatioProduct_def, halfShiftGammaRatio_def,
      show x / 2 + 1 / 2 = (x + 1) / 2 by ring]
    have hGx_eq : Gamma x = (2 : ℝ) ^ (x - 1) * (Gamma (x / 2) * Gamma ((x + 1) / 2)) / √π := by
      have h2ne : (2 : ℝ) ^ (x - 1) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
      rw [eq_div_iff hpi.ne', mul_comm, hdup]
      have : (2 : ℝ) ^ (x - 1) * ((2 : ℝ) ^ (x - 1))⁻¹ = 1 := mul_inv_cancel₀ h2ne
      linear_combination (Gamma x * √π) * this.symm
    have hlt_gam : Gamma (x + 1 / 2) < √x * Gamma x := (div_lt_iff₀ hGx).mp hup
    have h2pow : (2 : ℝ) ^ x = 2 * (2 : ℝ) ^ (x - 1) := by
      conv_lhs => rw [show x = 1 + (x - 1) by ring, rpow_add two_pos, rpow_one]
    rw [lt_div_iff₀ (mul_pos hpi hGhalf)]
    have h1 : 2 / √x * (Gamma ((x + 1) / 2) / Gamma (x / 2)) * (√π * Gamma (x + 1 / 2)) <
        2 / √x * (Gamma ((x + 1) / 2) / Gamma (x / 2)) * (√π * (√x * Gamma x)) := by
      refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt_gam hpi) ?_
      positivity
    refine h1.trans_eq ?_
    rw [hGx_eq, h2pow]
    have hsqrt_x : √x ≠ 0 := (sqrt_pos.mpr hx0).ne'
    field_simp [hsqrt_x, hGx2.ne', hpi.ne', hGmid.ne']
  have hlow := sqrt_sub_half_lt_halfShiftGammaRatio_of_le (show 1 / 2 ≤ x / 2 by linarith)
  have hsimp : (2 / √x) * √(x / 2 - 1 / 2) = √2 * √(1 - 1 / x) := by
    rw [show x / 2 - 1 / 2 = (x - 1) / 2 by ring,
      show 1 - 1 / x = (x - 1) / x by field_simp [hx0.ne'],
      sqrt_div (by linarith : 0 ≤ x - 1), sqrt_div (by linarith : 0 ≤ x - 1)]
    have hsqrt_2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
    have hs2 : √2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
    calc
      (2 / √x) * (√(x - 1) / √2) = (2 / √2) * (√(x - 1) / √x) := by ring
      _ = ((√2 * √2) / √2) * (√(x - 1) / √x) := by rw [hsqrt_2]
      _ = √2 * (√(x - 1) / √x) := by rw [mul_div_cancel_right₀ _ hs2]
  calc
    √2 * √(1 - 1 / x) = (2 / √x) * √(x / 2 - 1 / 2) := hsimp.symm
    _ < (2 / √x) * halfShiftGammaRatio (x / 2) :=
      mul_lt_mul_of_pos_left hlow (div_pos two_pos (sqrt_pos.mpr hx0))
    _ < halfShiftRatioProduct x := hI_mid

/-- Lower bound on the spherical beta factor `C_x = halfShiftGammaRatio (x / 2) / (x * √π)`:
for `1 ≤ x`, `1 / √(2 * π * x) * √(1 - 1 / x) < halfShiftGammaRatio (x / 2) / (x * √π)`. -/
theorem inv_sqrt_two_pi_mul_sqrt_lt_halfShiftBetaConst {x : ℝ} (hx : 1 ≤ x) :
    1 / √(2 * π * x) * √(1 - 1 / x) < halfShiftGammaRatio (x / 2) / (x * √π) := by
  have hx0 : 0 < x := by linarith
  have hlow := sqrt_sub_half_lt_halfShiftGammaRatio_of_le (show 1 / 2 ≤ x / 2 by linarith)
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hsimp : √(x / 2 - 1 / 2) / (x * √π) = 1 / √(2 * π * x) * √(1 - 1 / x) := by
    rw [show x / 2 - 1 / 2 = (x - 1) / 2 by ring,
      show 1 - 1 / x = (x - 1) / x by field_simp [hx0.ne'],
      sqrt_div (by linarith : 0 ≤ x - 1), sqrt_div (by linarith : 0 ≤ x - 1),
      sqrt_mul (by positivity : 0 ≤ 2 * π), sqrt_mul zero_le_two π]
    have hsqrt_x : √x * √x = x := mul_self_sqrt hx0.le
    have hsqrt_x_ne : √x ≠ 0 := (sqrt_pos.mpr hx0).ne'
    have hsqrt_2_ne : √2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
    calc
      √(x - 1) / √2 / (x * √π) = √(x - 1) / (√2 * √π * (√x * √x)) := by rw [hsqrt_x]; ring
      _ = 1 / (√2 * √π * √x) * (√(x - 1) / √x) := by
        field_simp [hsqrt_x_ne, hsqrt_2_ne, hpi.ne']
  rw [← hsimp]
  exact div_lt_div_of_pos_right hlow (mul_pos hx0 hpi)

/-- Upper bound on the spherical beta factor `C_x = halfShiftGammaRatio (x / 2) / (x * √π)`:
for `0 < x`, `halfShiftGammaRatio (x / 2) / (x * √π) < 1 / √(2 * π * x)`. -/
theorem halfShiftBetaConst_lt_inv_sqrt_two_pi {x : ℝ} (hx : 0 < x) :
    halfShiftGammaRatio (x / 2) / (x * √π) < 1 / √(2 * π * x) := by
  have hup := halfShiftGammaRatio_lt_sqrt (half_pos hx)
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hsimp : √(x / 2) / (x * √π) = 1 / √(2 * π * x) := by
    rw [sqrt_div hx.le, sqrt_mul (by positivity : 0 ≤ 2 * π), sqrt_mul zero_le_two π]
    have hsqrt_x : √x * √x = x := mul_self_sqrt hx.le
    have hsqrt_x_ne : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
    have hsqrt_2_ne : √2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
    calc
      √x / √2 / (x * √π) = √x / (√2 * √π * (√x * √x)) := by rw [hsqrt_x]; ring
      _ = 1 / (√2 * √π * √x) := by field_simp [hsqrt_x_ne, hsqrt_2_ne, hpi.ne']
  rw [← hsimp]
  exact div_lt_div_of_pos_right hup (mul_pos hx hpi)

/-- Lower bound on `C_x * I_x` for `1 ≤ x`:
`1 / √(π * x) * (1 - 1 / x) < (halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x`.
-/
theorem inv_sqrt_pi_mul_lt_halfShiftBetaConst_mul_product {x : ℝ} (hx : 1 ≤ x) :
    1 / √(π * x) * (1 - 1 / x) <
      (halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x := by
  have hx0 : 0 < x := by linarith
  have hC := inv_sqrt_two_pi_mul_sqrt_lt_halfShiftBetaConst hx
  have hI := sqrt_two_mul_sqrt_lt_halfShiftRatioProduct hx
  have hC_nn : 0 ≤ 1 / √(2 * π * x) * √(1 - 1 / x) := by positivity
  have hI_pos : 0 < halfShiftRatioProduct x := halfShiftRatioProduct_pos (by linarith)
  have hmul : (1 / √(2 * π * x) * √(1 - 1 / x)) * (√2 * √(1 - 1 / x)) <
      (halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x := by
    refine mul_lt_mul'' hC hI hC_nn (by positivity)
  have h1x_nn : 0 ≤ 1 - 1 / x := sub_nonneg.mpr ((div_le_one hx0).mpr hx)
  have hsimp : (1 / √(2 * π * x) * √(1 - 1 / x)) * (√2 * √(1 - 1 / x)) =
      1 / √(π * x) * (1 - 1 / x) := by
    rw [show (1 / √(2 * π * x) * √(1 - 1 / x)) * (√2 * √(1 - 1 / x)) =
        (√2 / √(2 * π * x)) * (√(1 - 1 / x) * √(1 - 1 / x)) by ring,
      mul_self_sqrt h1x_nn,
      show 2 * π * x = 2 * (π * x) by ring,
      sqrt_mul zero_le_two]
    have hs2 : √2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
    field_simp [hs2]
  exact hsimp ▸ hmul

/-- Upper bound on `C_x * I_x` for `0 < x`:
`(halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x < 1 / √(π * x)`. -/
theorem halfShiftBetaConst_mul_product_lt_inv_sqrt_pi {x : ℝ} (hx : 0 < x) :
    (halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x < 1 / √(π * x) := by
  have hC := halfShiftBetaConst_lt_inv_sqrt_two_pi hx
  have hI := halfShiftRatioProduct_lt_sqrt_two hx
  have hC_pos : 0 < halfShiftGammaRatio (x / 2) / (x * √π) :=
    div_pos (halfShiftGammaRatio_pos (half_pos hx)) (mul_pos hx (sqrt_pos.mpr pi_pos))
  have hI_pos : 0 < halfShiftRatioProduct x := halfShiftRatioProduct_pos (by linarith)
  have hmul : (halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x <
      (1 / √(2 * π * x)) * √2 :=
    mul_lt_mul'' hC hI hC_pos.le hI_pos.le
  have hsimp : (1 / √(2 * π * x)) * √2 = 1 / √(π * x) := by
    rw [show 2 * π * x = 2 * (π * x) by ring, sqrt_mul zero_le_two]
    have hs2 : √2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
    field_simp [hs2]
  exact hsimp ▸ hmul

/-- For `1 ≤ x`, the spherical product satisfies `C_x * I_x < 1`. -/
theorem halfShiftBetaConst_mul_product_lt_one {x : ℝ} (hx : 1 ≤ x) :
    (halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x < 1 := by
  have hup := halfShiftBetaConst_mul_product_lt_inv_sqrt_pi (by linarith : 0 < x)
  have hpi : 1 < √(π * x) := by
    rw [lt_sqrt zero_le_one]
    nlinarith [pi_gt_three]
  exact hup.trans ((div_lt_one (by positivity)).mpr hpi)

/-- Lower bound on the spherical odds ratio `(C_x * I_x) / (1 - C_x * I_x)` for `1 ≤ x`:
`(1 - 1 / x) / (√(π * x) - (1 - 1 / x)) < (C_x * I_x) / (1 - C_x * I_x)`. -/
theorem halfShiftOdds_lower {x : ℝ} (hx : 1 ≤ x) :
    (1 - 1 / x) / (√(π * x) - (1 - 1 / x)) <
      ((halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x) /
        (1 - (halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x) := by
  have hx0 : 0 < x := by linarith
  have hlow := inv_sqrt_pi_mul_lt_halfShiftBetaConst_mul_product hx
  have hlt1 := halfShiftBetaConst_mul_product_lt_one hx
  have hspx : 1 < √(π * x) := (lt_sqrt zero_le_one).mpr (by nlinarith [pi_gt_three])
  have h1x_nn : 0 ≤ 1 - 1 / x := sub_nonneg.mpr ((div_le_one hx0).mpr hx)
  have h1x_lt1 : 1 - 1 / x < 1 := by linarith [div_pos one_pos hx0]
  have hden_lhs : 0 < √(π * x) - (1 - 1 / x) := by linarith
  have hden_rhs : 0 < 1 - (halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x := by
    linarith
  have ha_lt1 : 1 / √(π * x) * (1 - 1 / x) < 1 := by
    have : 1 / √(π * x) < 1 := (div_lt_one (by positivity)).mpr hspx
    nlinarith
  have hdiv_eq : (1 - 1 / x) / (√(π * x) - (1 - 1 / x)) =
      (1 / √(π * x) * (1 - 1 / x)) / (1 - 1 / √(π * x) * (1 - 1 / x)) := by
    have hsne : √(π * x) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsne]
  rw [hdiv_eq, div_lt_div_iff₀ (by linarith) hden_rhs]
  nlinarith

/-- Upper bound on the spherical odds ratio `(C_x * I_x) / (1 - C_x * I_x)` for `1 ≤ x`:
`(C_x * I_x) / (1 - C_x * I_x) < 1 / (√(π * x) - 1)`. -/
theorem halfShiftOdds_upper {x : ℝ} (hx : 1 ≤ x) :
    ((halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x) /
        (1 - (halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x) <
      1 / (√(π * x) - 1) := by
  have hx0 : 0 < x := by linarith
  have hup := halfShiftBetaConst_mul_product_lt_inv_sqrt_pi hx0
  have hlt1 := halfShiftBetaConst_mul_product_lt_one hx
  have hspx : 1 < √(π * x) := (lt_sqrt zero_le_one).mpr (by nlinarith [pi_gt_three])
  have hden_lhs : 0 < 1 - (halfShiftGammaRatio (x / 2) / (x * √π)) * halfShiftRatioProduct x := by
    linarith
  have hden_rhs : 0 < √(π * x) - 1 := by linarith
  have hdiv_eq : 1 / (√(π * x) - 1) = (1 / √(π * x)) / (1 - 1 / √(π * x)) := by
    have hsne : √(π * x) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsne]
  have hden_rhs' : 0 < 1 - 1 / √(π * x) :=
    by linarith [(div_lt_one (by positivity : 0 < √(π * x))).mpr hspx]
  rw [hdiv_eq, div_lt_div_iff₀ hden_lhs hden_rhs']
  nlinarith

/-! ### 4. Asymptotic expansion of `Real.halfShiftRatioProduct` -/

private lemma abs_log_one_add_sub_le {t : ℝ} (ht : 0 ≤ t) :
    |log (1 + t) - (t - t ^ 2 / 2)| ≤ t ^ 3 := by
  let g : ℝ → ℝ := fun s ↦ log (1 + s) - (s - s ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt g ((1 + s)⁻¹ - (1 - s)) (Icc 0 t) s := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hlog : HasDerivAt (fun u ↦ log (1 + u)) ((1 + s)⁻¹ * 1) s := by
      simpa using ((hasDerivAt_id s).const_add 1).log hs1
    have hpoly : HasDerivAt (fun u ↦ u - u ^ 2 / 2) (1 - ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2) s :=
      (hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)
    convert (hlog.sub hpoly).hasDerivWithinAt using 1
    simp
  have hbound : ∀ s ∈ Icc (0 : ℝ) t, ‖(1 + s)⁻¹ - (1 - s)‖ ≤ t ^ 2 := by
    intro s hs
    have hs1 : 0 < 1 + s := by linarith [hs.1]
    have heq : (1 + s)⁻¹ - (1 - s) = s ^ 2 / (1 + s) := by
      field_simp [hs1.ne']
      ring
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg s) hs1.le)]
    calc
      s ^ 2 / (1 + s) ≤ s ^ 2 / 1 :=
        div_le_div_of_nonneg_left (sq_nonneg s) zero_lt_one (by linarith [hs.1])
      _ = s ^ 2 := div_one _
      _ ≤ t ^ 2 := sq_le_sq' (by linarith [hs.1, hs.2]) hs.2
  have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hmvt
  simpa [g, show t ^ 2 * t = t ^ 3 by ring] using hmvt

private lemma abs_exp_sub_one_sub_le {y : ℝ} (hy : y ≤ 0) :
    |exp y - (1 + y)| ≤ y ^ 2 / 2 := by
  have hlow : 0 ≤ exp y - (1 + y) := sub_nonneg.mpr (by linarith [add_one_le_exp y])
  let k : ℝ → ℝ := fun u ↦ exp u - (1 + u + u ^ 2 / 2)
  have hk_deriv : ∀ u : ℝ, HasDerivAt k (exp u - (1 + u)) u := fun u ↦ by
    have hpoly : HasDerivAt (fun v : ℝ ↦ 1 + v + v ^ 2 / 2)
        (1 + ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2) u :=
      ((hasDerivAt_id u).const_add 1).add ((hasDerivAt_pow 2 u).div_const 2)
    convert (hasDerivAt_exp u).sub hpoly using 1
    simp
  have hk_mono : Monotone k := by
    refine monotone_of_deriv_nonneg (fun u ↦ (hk_deriv u).differentiableAt) fun u ↦ ?_
    rw [(hk_deriv u).deriv]
    linarith [add_one_le_exp u]
  have hk0 : k 0 = 0 := by simp [k]
  have hky : k y ≤ 0 := hk0 ▸ hk_mono hy
  rw [abs_of_nonneg hlow]
  dsimp [k] at hky
  linarith

private lemma abs_binetMu_sub_one_div_twelve_le {u : ℝ} (hu : 0 < u) :
    |binetMu u - 1 / (12 * u)| ≤ |(bernoulli 4 : ℝ)| / (12 * u ^ 3) := by
  have h := abs_binetMu_sub_sum_le hu 1
  rw [Finset.sum_range_one] at h
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.reduceAdd, pow_one] at h
  rw [show (2 * 1 : ℕ) = 2 by rfl, bernoulli_two] at h
  norm_num at h
  convert h using 2
  ring

private lemma log_add_div_eq {w a : ℝ} (hw : 0 < w) (ha : 0 < a) :
    log (w + a) = log w + log (1 + a / w) := by
  rw [← log_mul hw.ne' (by positivity)]
  congr 1
  field_simp [hw.ne']

private lemma abs_two_mul_sub_sub_add_le (a b c d : ℝ) :
    |2 * a - b - c + d| ≤ 2 * |a| + |b| + |c| + |d| := by
  have t1 := abs_add_le (2 * a - b - c) d
  have t2 := abs_sub (2 * a - b) c
  have t3 := abs_sub (2 * a) b
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at t3
  linarith

private lemma abs_add_sub_sub_le (a b c d : ℝ) :
    |a + (b - c - d)| ≤ |a| + |b| + |c| + |d| := by
  have t1 := abs_add_le a (b - c - d)
  have t2 := abs_sub (b - c) d
  have t3 := abs_sub b c
  linarith

/-- Quantitative asymptotic remainder bound for `Real.halfShiftRatioProduct`:
there exists `C > 0` such that `|halfShiftRatioProduct x - √2 * (1 - 1 / (8 * x))| ≤ C / x ^ 2`
for all `1 ≤ x`. -/
theorem exists_abs_halfShiftRatioProduct_sub_le :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |halfShiftRatioProduct x - √2 * (1 - 1 / (8 * x))| ≤ C / x ^ 2 := by
  let CB : ℝ := 4 * |(bernoulli 4 : ℝ)| / 6 + 1 / 48
  let CL : ℝ := CB + 31 / 32
  let CE : ℝ := (1 / 16 + 2 * CL) ^ 2 / 2 + CL
  refine ⟨4 * √2 * CE + 1, by positivity, fun x hx ↦ ?_⟩
  let w : ℝ := x / 2
  have hw : 1 / 2 ≤ w := by simp only [w]; linarith
  have hw0 : 0 < w := by linarith
  let L : ℝ := 2 * log (Gamma (w + 1 / 2)) - log (Gamma (w + 1 / 4)) - log (Gamma (w + 3 / 4))
  have hG1 : 0 < Gamma (w + 1 / 2) := Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Gamma (w + 1 / 4) := Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Gamma (w + 3 / 4) := Gamma_pos_of_pos (by linarith)
  have hI_eq : halfShiftRatioProduct x = √2 * exp L := by
    rw [halfShiftRatioProduct_eq_duplication, show x / 2 = w from rfl]
    dsimp [L]
    have h2log : (2 : ℝ) * log (Gamma (w + 1 / 2)) =
        ((2 : ℕ) : ℝ) * log (Gamma (w + 1 / 2)) := by norm_num
    rw [h2log, exp_sub, exp_sub, exp_nat_mul, exp_log hG1, exp_log hG2, exp_log hG3]
    ring
  have hL_neg : L < 0 := by
    have hlt := halfShiftRatioProduct_lt_sqrt_two (by linarith : 0 < x)
    rw [hI_eq] at hlt
    have hs2 : 0 < √2 := sqrt_pos.mpr two_pos
    exact exp_lt_one_iff.mp (by nlinarith)
  let B : ℝ := 2 * binetMu (w + 1 / 2) - binetMu (w + 1 / 4) - binetMu (w + 3 / 4)
  let mainLog : ℝ := 2 * w * log (1 + 1 / (2 * w)) -
    (w - 1 / 4) * log (1 + 1 / (4 * w)) - (w + 1 / 4) * log (1 + 3 / (4 * w))
  have hL_split : L = mainLog + B := by
    dsimp [L, mainLog, B]
    rw [log_Gamma_eq_binetMu (by linarith), log_Gamma_eq_binetMu (by linarith),
      log_Gamma_eq_binetMu (by linarith),
      log_add_div_eq hw0 (by norm_num : (0 : ℝ) < 1 / 2),
      log_add_div_eq hw0 (by norm_num : (0 : ℝ) < 1 / 4),
      log_add_div_eq hw0 (by norm_num : (0 : ℝ) < 3 / 4)]
    simp only [show (1 / 2 : ℝ) / w = 1 / (2 * w) by ring,
      show (1 / 4 : ℝ) / w = 1 / (4 * w) by ring, show (3 / 4 : ℝ) / w = 3 / (4 * w) by ring]
    ring
  have hB_bound : |B| ≤ CB / w ^ 2 := by
    have b_step {u : ℝ} (hu : w ≤ u) :
        |binetMu u - 1 / (12 * u)| ≤ |(bernoulli 4 : ℝ)| / (6 * w ^ 2) := by
      refine (abs_binetMu_sub_one_div_twelve_le (by linarith)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_)
      have hsq : w ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith) hu
      nlinarith
    have hrat_eq : 2 / (12 * (w + 1 / 2)) - 1 / (12 * (w + 1 / 4)) - 1 / (12 * (w + 3 / 4)) =
        -1 / (96 * (w + 1 / 2) * (w + 1 / 4) * (w + 3 / 4)) := by
      field_simp [(by linarith : w + 1 / 2 ≠ 0), (by linarith : w + 1 / 4 ≠ 0),
        (by linarith : w + 3 / 4 ≠ 0)]; ring
    have hrat_bd : |2 / (12 * (w + 1 / 2)) - 1 / (12 * (w + 1 / 4)) - 1 / (12 * (w + 3 / 4))| ≤
        (1 / 48) / w ^ 2 := by
      rw [hrat_eq, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      have hden : 48 * w ^ 2 ≤ 96 * (w + 1 / 2) * (w + 1 / 4) * (w + 3 / 4) := by
        have : w ^ 2 ≤ (w + 1 / 2) * (w + 1 / 4) := by nlinarith
        nlinarith
      exact (one_div_le_one_div_of_le (by positivity) hden).trans_eq (by ring)
    have hB_split : B = 2 * (binetMu (w + 1 / 2) - 1 / (12 * (w + 1 / 2))) -
        (binetMu (w + 1 / 4) - 1 / (12 * (w + 1 / 4))) -
        (binetMu (w + 3 / 4) - 1 / (12 * (w + 3 / 4))) +
        (2 / (12 * (w + 1 / 2)) - 1 / (12 * (w + 1 / 4)) - 1 / (12 * (w + 3 / 4))) := by
      dsimp [B]; ring
    rw [hB_split]
    have htri := abs_two_mul_sub_sub_add_le
      (binetMu (w + 1 / 2) - 1 / (12 * (w + 1 / 2)))
      (binetMu (w + 1 / 4) - 1 / (12 * (w + 1 / 4)))
      (binetMu (w + 3 / 4) - 1 / (12 * (w + 3 / 4)))
      (2 / (12 * (w + 1 / 2)) - 1 / (12 * (w + 1 / 4)) - 1 / (12 * (w + 3 / 4)))
    linarith [b_step (u := w + 1 / 2) (by linarith), b_step (u := w + 1 / 4) (by linarith),
      b_step (u := w + 3 / 4) (by linarith),
      show CB / w ^ 2 = 4 * (|(bernoulli 4 : ℝ)| / (6 * w ^ 2)) + (1 / 48) / w ^ 2 by
        dsimp [CB]; ring]
  let q : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2
  let r : ℝ → ℝ := fun t ↦ log (1 + t) - q t
  have hmain_split : mainLog + 1 / (16 * w) =
      1 / (16 * w ^ 2) + (2 * w * r (1 / (2 * w)) - (w - 1 / 4) * r (1 / (4 * w)) -
        (w + 1 / 4) * r (3 / (4 * w))) := by
    dsimp [mainLog, r, q]; field_simp [hw0.ne']; ring
  have hmain_bd : |mainLog + 1 / (16 * w)| ≤ (31 / 32) / w ^ 2 := by
    rw [hmain_split]
    have hc1 : |w - 1 / 4| ≤ 3 / 2 * w := by rw [abs_le]; constructor <;> linarith
    have hc2 : |w + 1 / 4| ≤ 3 / 2 * w := by rw [abs_of_pos (by linarith)]; linarith
    have hp1 : |2 * w * r (1 / (2 * w))| ≤ (1 / 4) / w ^ 2 := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact (mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le (by positivity))
        (by positivity)).trans_eq (by field_simp [hw0.ne']; ring)
    have hp2 : |(w - 1 / 4) * r (1 / (4 * w))| ≤ (3 / 128) / w ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hc1 (abs_log_one_add_sub_le (by positivity)) (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp [hw0.ne']; ring)
    have hp3 : |(w + 1 / 4) * r (3 / (4 * w))| ≤ (81 / 128) / w ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hc2 (abs_log_one_add_sub_le (by positivity)) (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp [hw0.ne']; ring)
    have hq_pos : |1 / (16 * w ^ 2)| = (1 / 16) / w ^ 2 := by rw [abs_of_pos (by positivity)]; ring
    have htri := abs_add_sub_sub_le (1 / (16 * w ^ 2))
      (2 * w * r (1 / (2 * w))) ((w - 1 / 4) * r (1 / (4 * w))) ((w + 1 / 4) * r (3 / (4 * w)))
    linarith [show (31 / 32) / w ^ 2 =
      (1 / 16) / w ^ 2 + (1 / 4) / w ^ 2 + (3 / 128) / w ^ 2 + (81 / 128) / w ^ 2 by ring]
  have hL_bd : |L + 1 / (16 * w)| ≤ CL / w ^ 2 := by
    rw [show L + 1 / (16 * w) = (mainLog + 1 / (16 * w)) + B by rw [hL_split]; ring]
    have := abs_add_le (mainLog + 1 / (16 * w)) B
    linarith [show CL / w ^ 2 = (31 / 32) / w ^ 2 + CB / w ^ 2 by dsimp [CL]; ring]
  have hL_mag : |L| ≤ (1 / 16 + 2 * CL) / w := by
    have htri : |L| ≤ |L + 1 / (16 * w)| + |1 / (16 * w)| := by
      simpa using abs_sub (L + 1 / (16 * w)) (1 / (16 * w))
    have h1 : |1 / (16 * w)| = (1 / 16) / w := by rw [abs_of_pos (by positivity)]; ring
    have h2 : CL / w ^ 2 ≤ (2 * CL) / w := by
      have hCL0 : 0 ≤ CL := by dsimp [CL, CB]; positivity
      have hmul : CL * w ≤ 2 * CL * w ^ 2 := by
        calc
          CL * w = 1 * (CL * w) := (one_mul _).symm
          _ ≤ (2 * w) * (CL * w) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * CL * w ^ 2 := by ring
      exact (div_le_div_iff₀ (by positivity) hw0).mpr hmul
    linarith [show (1 / 16 + 2 * CL) / w = (1 / 16) / w + (2 * CL) / w by ring]
  have hexp_bd : |exp L - (1 - 1 / (16 * w))| ≤ CE / w ^ 2 := by
    have hL2 : L ^ 2 / 2 ≤ ((1 / 16 + 2 * CL) ^ 2 / 2) / w ^ 2 := by
      have hsq : L ^ 2 ≤ ((1 / 16 + 2 * CL) / w) ^ 2 := by
        rw [← sq_abs L]; exact sq_le_sq' (by linarith [abs_nonneg L]) hL_mag
      linarith [show ((1 / 16 + 2 * CL) / w) ^ 2 / 2 = ((1 / 16 + 2 * CL) ^ 2 / 2) / w ^ 2 by ring]
    have htri : |exp L - (1 - 1 / (16 * w))| ≤ |exp L - (1 + L)| + |L + 1 / (16 * w)| := by
      have h := abs_add_le (exp L - (1 + L)) (L + 1 / (16 * w))
      rw [show exp L - (1 + L) + (L + 1 / (16 * w)) = exp L - (1 - 1 / (16 * w)) by ring] at h
      exact h
    linarith [abs_exp_sub_one_sub_le hL_neg.le, show CE / w ^ 2 =
      ((1 / 16 + 2 * CL) ^ 2 / 2) / w ^ 2 + CL / w ^ 2 by dsimp [CE]; ring]
  have hfinal : |halfShiftRatioProduct x - √2 * (1 - 1 / (8 * x))| =
      √2 * |exp L - (1 - 1 / (16 * w))| := by
    rw [hI_eq, show 1 / (16 * w) = 1 / (8 * x) by dsimp [w]; ring, ← mul_sub, abs_mul,
      abs_of_pos (sqrt_pos.mpr two_pos)]
  rw [hfinal]
  calc
    √2 * |exp L - (1 - 1 / (16 * w))| ≤ √2 * (CE / w ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_bd (sqrt_nonneg 2)
    _ = (4 * √2 * CE) / x ^ 2 := by dsimp [w]; ring
    _ ≤ (4 * √2 * CE + 1) / x ^ 2 := by gcongr; linarith

/-- Big-O asymptotic expansion of `Real.halfShiftRatioProduct`:
`halfShiftRatioProduct x = √2 * (1 - 1 / (8 * x)) + O(1 / x ^ 2)` as `x → ∞`. -/
theorem isBigO_halfShiftRatioProduct_sub_one_sub_atTop :
    (fun x : ℝ ↦ halfShiftRatioProduct x - √2 * (1 - 1 / (8 * x))) =O[atTop]
      fun x : ℝ ↦ 1 / x ^ 2 := by
  obtain ⟨C, _, hC⟩ := exists_abs_halfShiftRatioProduct_sub_le
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hbd : |halfShiftRatioProduct x - √2 * (1 - 1 / (8 * x))| ≤ C * |1 / x ^ 2| := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / x ^ 2)]
    exact (hC x hx).trans_eq (by ring)
  simpa [Real.norm_eq_abs] using hbd

/-- Big-O asymptotic expansion of `Real.halfShiftRatioProduct` along `d : ℕ`:
`halfShiftRatioProduct d = √2 * (1 - 1 / (8 * d)) + O(1 / d ^ 2)` as `d → ∞`. -/
theorem isBigO_halfShiftRatioProduct_nat_sub_one_sub_atTop :
    (fun d : ℕ ↦ halfShiftRatioProduct d - √2 * (1 - 1 / (8 * (d : ℝ)))) =O[atTop]
      fun d : ℕ ↦ 1 / (d : ℝ) ^ 2 :=
  isBigO_halfShiftRatioProduct_sub_one_sub_atTop.comp_tendsto tendsto_natCast_atTop_atTop

/-! ### 5. Quantitative bounds for the spherical extremal factor -/

/-- The rescaled spherical extremal lower-bound factor
`F_*(d) = d / (d + 1) ^ ((d + 1) / d) * (√π / Γ((d + 1) / 2)) ^ (1 / d)`. -/
noncomputable def halfShiftLowerFactor (d : ℝ) : ℝ :=
  d / (d + 1) ^ ((d + 1) / d) * (√π / Gamma ((d + 1) / 2)) ^ (1 / d)

/-- Definitional unfolding of `Real.halfShiftLowerFactor`. -/
theorem halfShiftLowerFactor_def (d : ℝ) :
    halfShiftLowerFactor d =
      d / (d + 1) ^ ((d + 1) / d) * (√π / Gamma ((d + 1) / 2)) ^ (1 / d) := rfl

/-- At `d = 0`, `Real.halfShiftLowerFactor 0 = 0`. -/
@[simp, grind =]
theorem halfShiftLowerFactor_zero : halfShiftLowerFactor 0 = 0 := by
  simp [halfShiftLowerFactor_def]

/-- Positivity of `Real.halfShiftLowerFactor d` for `0 < d`. -/
theorem halfShiftLowerFactor_pos {d : ℝ} (hd : 0 < d) : 0 < halfShiftLowerFactor d := by
  rw [halfShiftLowerFactor_def]
  have hG : 0 < Gamma ((d + 1) / 2) := Gamma_pos_of_pos (by linarith)
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  positivity

/-- Auxiliary factor `f(d) = (√(2 * π) / d * √(1 + 1 / d)) ^ (1 / (d + 1))`. -/
noncomputable def halfShiftLowerF (d : ℝ) : ℝ :=
  (√(2 * π) / d * √(1 + 1 / d)) ^ (1 / (d + 1))

/-- Definitional unfolding of `Real.halfShiftLowerF`. -/
theorem halfShiftLowerF_def (d : ℝ) :
    halfShiftLowerF d = (√(2 * π) / d * √(1 + 1 / d)) ^ (1 / (d + 1)) := rfl

/-- At `d = 0`, `Real.halfShiftLowerF 0 = 0`. -/
@[simp, grind =]
theorem halfShiftLowerF_zero : halfShiftLowerF 0 = 0 := by
  simp [halfShiftLowerF_def]

/-- Positivity of `Real.halfShiftLowerF d` for `0 < d`. -/
theorem halfShiftLowerF_pos {d : ℝ} (hd : 0 < d) : 0 < halfShiftLowerF d := by
  rw [halfShiftLowerF_def]
  have h1 : 0 < √(2 * π) / d * √(1 + 1 / d) := by positivity
  exact rpow_pos_of_pos h1 _

/-- Auxiliary factor `h(d) = exp (-1 / (6 * (d + 1) ^ 2)) / (1 + 1 / d) ^ (3 / 2 : ℝ)`. -/
noncomputable def halfShiftLowerH (d : ℝ) : ℝ :=
  exp (-1 / (6 * (d + 1) ^ 2)) / (1 + 1 / d) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `Real.halfShiftLowerH`. -/
theorem halfShiftLowerH_def (d : ℝ) :
    halfShiftLowerH d = exp (-1 / (6 * (d + 1) ^ 2)) / (1 + 1 / d) ^ (3 / 2 : ℝ) := rfl

/-- At `d = 0`, `Real.halfShiftLowerH 0 = exp (-1 / 6)`. -/
@[simp, grind =]
theorem halfShiftLowerH_zero : halfShiftLowerH 0 = exp (-1 / 6) := by
  simp [halfShiftLowerH_def]

/-- At `d = 1`, `Real.halfShiftLowerH 1 = exp (-1 / 24) / (2 : ℝ) ^ (3 / 2 : ℝ)`. -/
@[simp, grind =]
theorem halfShiftLowerH_one :
    halfShiftLowerH 1 = exp (-1 / 24) / (2 : ℝ) ^ (3 / 2 : ℝ) := by
  rw [halfShiftLowerH_def]
  norm_num

/-- Positivity of `Real.halfShiftLowerH d` for `0 < d`. -/
theorem halfShiftLowerH_pos {d : ℝ} (hd : 0 < d) : 0 < halfShiftLowerH d := by
  rw [halfShiftLowerH_def]
  positivity

/-- Decomposition lower bound for `(halfShiftLowerFactor d / (2 * √(2 * π))) ^ (d / (d + 1))`
in terms of `Real.halfShiftLowerF` and `Real.halfShiftLowerH` for all real `d > 0`. -/
theorem halfShiftLowerConst_mul_lt_halfShiftLowerFactor {d : ℝ} (hd : 0 < d) :
    (exp (1 / 2) / (2 * √π)) * (1 / √d) ^ (d / (d + 1)) * halfShiftLowerF d * halfShiftLowerH d <
      (halfShiftLowerFactor d / (2 * √(2 * π))) ^ (d / (d + 1)) := by
  have hd1 : 0 < d + 1 := by linarith
  have hpi : 0 < π := pi_pos
  have hsqrt_pi : 0 < √π := sqrt_pos.mpr hpi
  have hsqrt_2pi : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have hsqrt_d : 0 < √d := sqrt_pos.mpr hd
  have hG : 0 < Gamma ((d + 1) / 2) := Gamma_pos_of_pos (by linarith)
  have hGam_log : log (Gamma ((d + 1) / 2)) <
      (log 2 + log π) / 2 + d / 2 * (log (d + 1) - log 2) - (d + 1) / 2 + 1 / (6 * (d + 1)) := by
    have hlt := (log_lt_log_iff hG (by positivity)).mpr
      (Gamma_lt_stirling_binet (x := (d + 1) / 2) (by linarith))
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul hsqrt_2pi.ne' (by positivity), log_exp, log_exp, log_rpow (by linarith),
      log_div hd1.ne' two_ne_zero, sqrt_eq_rpow, log_rpow (by positivity),
      log_mul two_pos.ne' hpi.ne'] at hlt
    convert hlt using 1
    ring
  have h1d : 1 + 1 / d = (d + 1) / d := by field_simp [hd.ne']
  have hlog_lhs : log ((exp (1 / 2) / (2 * √π)) * (1 / √d) ^ (d / (d + 1)) *
      halfShiftLowerF d * halfShiftLowerH d) =
      1 / 2 - 1 / (6 * (d + 1) ^ 2) + d / (d + 1) * log d - (1 + d / (2 * (d + 1))) * log (d + 1) +
        (-1 + 1 / (2 * (d + 1))) * log 2 - d / (2 * (d + 1)) * log π := by
    have hl1 : log (exp (1 / 2) / (2 * √π)) = 1 / 2 - log 2 - 1 / 2 * log π := by
      rw [log_div (exp_pos _).ne' (by positivity), log_exp, log_mul two_pos.ne' hsqrt_pi.ne',
        sqrt_eq_rpow, log_rpow hpi]
      ring
    have hl2 : log ((1 / √d) ^ (d / (d + 1))) = -d / (2 * (d + 1)) * log d := by
      rw [log_rpow (by positivity), log_div one_ne_zero hsqrt_d.ne', log_one, zero_sub,
        sqrt_eq_rpow, log_rpow hd]
      field_simp [hd1.ne']
    have hl3 : log (halfShiftLowerF d) =
        1 / (d + 1) * ((log 2 + log π) / 2 - 3 / 2 * log d + 1 / 2 * log (d + 1)) := by
      rw [halfShiftLowerF_def, h1d, log_rpow (by positivity),
        log_mul (by positivity) (by positivity),
        log_div hsqrt_2pi.ne' hd.ne', sqrt_eq_rpow, log_rpow (by positivity),
        log_mul two_pos.ne' hpi.ne', sqrt_eq_rpow, log_rpow (by positivity),
        log_div hd1.ne' hd.ne']
      ring
    have hl4 : log (halfShiftLowerH d) =
        -1 / (6 * (d + 1) ^ 2) - 3 / 2 * (log (d + 1) - log d) := by
      rw [halfShiftLowerH_def, h1d, log_div (exp_pos _).ne' (by positivity), log_exp,
        log_rpow (by positivity), log_div hd1.ne' hd.ne']
    have hprod_ne : (exp (1 / 2) / (2 * √π)) * (1 / √d) ^ (d / (d + 1)) ≠ 0 :=
      mul_ne_zero (by positivity) (rpow_pos_of_pos (by positivity) _).ne'
    have hpf_ne : (exp (1 / 2) / (2 * √π)) * (1 / √d) ^ (d / (d + 1)) *
        halfShiftLowerF d ≠ 0 :=
      mul_ne_zero hprod_ne (halfShiftLowerF_pos hd).ne'
    rw [log_mul hpf_ne (halfShiftLowerH_pos hd).ne',
      log_mul hprod_ne (halfShiftLowerF_pos hd).ne',
      log_mul (by positivity) (rpow_pos_of_pos (by positivity) _).ne', hl1, hl2, hl3, hl4]
    field_simp [hd.ne', hd1.ne']; ring
  have hlog_rhs : log ((halfShiftLowerFactor d / (2 * √(2 * π))) ^ (d / (d + 1))) =
      d / (d + 1) * log d - log (d + 1) + 1 / (2 * (d + 1)) * log π -
        1 / (d + 1) * log (Gamma ((d + 1) / 2)) -
        d / (d + 1) * (3 / 2 * log 2 + 1 / 2 * log π) := by
    have hr1 : log (halfShiftLowerFactor d) =
        log d - (d + 1) / d * log (d + 1) +
          1 / d * (1 / 2 * log π - log (Gamma ((d + 1) / 2))) := by
      rw [halfShiftLowerFactor_def, log_mul (by positivity) (by positivity),
        log_div hd.ne' (by positivity), log_rpow hd1, log_rpow (by positivity),
        log_div hsqrt_pi.ne' hG.ne', sqrt_eq_rpow, log_rpow hpi]
    have hr2 : log (2 * √(2 * π)) = 3 / 2 * log 2 + 1 / 2 * log π := by
      rw [log_mul two_pos.ne' hsqrt_2pi.ne', sqrt_eq_rpow, log_rpow (by positivity),
        log_mul two_pos.ne' hpi.ne']
      ring
    rw [log_rpow (div_pos (halfShiftLowerFactor_pos hd) (by positivity)),
      log_div (halfShiftLowerFactor_pos hd).ne' (by positivity), hr1, hr2]
    field_simp [hd.ne', hd1.ne']; ring
  have hf_pos := halfShiftLowerF_pos hd
  have hh_pos := halfShiftLowerH_pos hd
  have hF_pos := halfShiftLowerFactor_pos hd
  refine (log_lt_log_iff (by positivity) (by positivity)).mp ?_
  rw [hlog_lhs, hlog_rhs]
  have hmul := mul_lt_mul_of_pos_left hGam_log (by positivity : 0 < 1 / (d + 1))
  have halg : 1 / 2 - 1 / (6 * (d + 1) ^ 2) + d / (d + 1) * log d -
      (1 + d / (2 * (d + 1))) * log (d + 1) + (-1 + 1 / (2 * (d + 1))) * log 2 -
      d / (2 * (d + 1)) * log π =
      d / (d + 1) * log d - log (d + 1) + 1 / (2 * (d + 1)) * log π -
        1 / (d + 1) * ((log 2 + log π) / 2 + d / 2 * (log (d + 1) - log 2) -
          (d + 1) / 2 + 1 / (6 * (d + 1))) -
        d / (d + 1) * (3 / 2 * log 2 + 1 / 2 * log π) := by
    field_simp [hd1.ne']; ring
  linarith

/-- Strict monotonicity of `Real.halfShiftLowerH` on `(0, ∞)`. -/
theorem strictMonoOn_halfShiftLowerH : StrictMonoOn halfShiftLowerH (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hy0 : 0 < y := mem_Ioi.mp hy
  have hnum : exp (-1 / (6 * (x + 1) ^ 2)) < exp (-1 / (6 * (y + 1) ^ 2)) := by
    rw [exp_lt_exp]
    have hsq : (x + 1) ^ 2 < (y + 1) ^ 2 := by nlinarith
    have hdiv : 1 / (6 * (y + 1) ^ 2) < 1 / (6 * (x + 1) ^ 2) :=
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    simpa [neg_div] using neg_lt_neg hdiv
  have hden : (1 + 1 / y) ^ (3 / 2 : ℝ) < (1 + 1 / x) ^ (3 / 2 : ℝ) := by
    refine rpow_lt_rpow (by positivity) ?_ (by norm_num)
    have : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx0 hxy
    linarith
  rw [halfShiftLowerH_def, halfShiftLowerH_def]
  exact div_lt_div₀ hnum hden.le (by positivity) (by positivity)

/-- For all real `x ≥ 1`, `halfShiftLowerH 1 ≤ halfShiftLowerH x`. -/
theorem halfShiftLowerH_one_le {x : ℝ} (hx : 1 ≤ x) :
    halfShiftLowerH 1 ≤ halfShiftLowerH x :=
  strictMonoOn_halfShiftLowerH.monotoneOn (mem_Ioi.mpr zero_lt_one)
    (mem_Ioi.mpr (by linarith)) hx

private lemma log_pi_gt_bound : log 3 + 7 / 157 < log π := by
  have h1 : 1 - (π / 3)⁻¹ ≤ log (π / 3) := one_sub_inv_le_log_of_pos (by positivity [pi_pos])
  have h2 : log π = log 3 + log (π / 3) := by
    rw [← log_mul three_ne_zero (by positivity [pi_pos])]
    congr 1; ring
  have h3 : (π / 3)⁻¹ < 3 / (3.14 : ℝ) := by
    rw [inv_div]
    exact div_lt_div_of_pos_left zero_lt_three (by norm_num) pi_gt_d2
  linarith

private lemma log_pi_lt_bound : log π < log 3 + 0.05 := by
  have h1 : log (π / 3) ≤ π / 3 - 1 := log_le_sub_one_of_pos (by positivity [pi_pos])
  have h2 : log π = log 3 + log (π / 3) := by
    rw [← log_mul three_ne_zero (by positivity [pi_pos])]
    congr 1; ring
  have h3 : π / 3 - 1 < 0.05 := by linarith [pi_lt_d2]
  linarith

/-- Minimum property of `Real.halfShiftLowerF` over positive integers:
`halfShiftLowerF 9 < halfShiftLowerF d` for every integer `d ≥ 1` with `d ≠ 9`. -/
theorem halfShiftLowerF_nine_lt {d : ℕ} (hd : 1 ≤ d) (hd9 : d ≠ 9) :
    halfShiftLowerF 9 < halfShiftLowerF d := by
  let N : ℝ → ℝ := fun x ↦ log (2 * π) / 2 - 3 / 2 * log x + 1 / 2 * log (x + 1)
  let g : ℝ → ℝ := fun x ↦ N x / (x + 1)
  let psi : ℝ → ℝ := fun x ↦
    -1 - 3 / (2 * x) - log (2 * π) / 2 + 3 / 2 * log x - 1 / 2 * log (x + 1)
  have hg_eq : ∀ {x : ℝ}, 0 < x → log (halfShiftLowerF x) = g x := fun {x} hx ↦ by
    have h1x : 1 + 1 / x = (x + 1) / x := by field_simp [hx.ne']
    rw [halfShiftLowerF_def, log_rpow (by positivity), log_mul (by positivity) (by positivity),
      log_div (sqrt_pos.mpr (by positivity)).ne' hx.ne', sqrt_eq_rpow, log_rpow (by positivity),
      h1x, sqrt_eq_rpow, log_rpow (by positivity), log_div (by positivity) hx.ne']
    dsimp [g, N]; ring
  have hg_deriv : ∀ {x : ℝ}, 0 < x → HasDerivAt g (psi x / (x + 1) ^ 2) x := fun {x} hx ↦ by
    have hx1 : x + 1 ≠ 0 := by linarith
    have hlog2 : HasDerivAt (fun u ↦ log (u + 1)) (x + 1)⁻¹ x := by
      simpa using ((hasDerivAt_id x).add_const 1).log (by simpa using hx1)
    have hN0 := ((hasDerivAt_const x (log (2 * π) / 2)).sub
      ((hasDerivAt_log hx.ne').const_mul (3 / 2))).add (hlog2.const_mul (1 / 2))
    have hN : HasDerivAt N (-3 / 2 * x⁻¹ + 1 / 2 * (x + 1)⁻¹) x := hN0.congr_deriv (by ring)
    refine (hN.div ((hasDerivAt_id x).add_const 1) hx1).congr_deriv ?_
    dsimp [psi, N]; field_simp [hx.ne', hx1]; ring
  have hg_cont : ContinuousOn g (Ioi 0) := fun x hx ↦
    (hg_deriv (mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  have hpsi_deriv : ∀ {x : ℝ}, 0 < x →
      HasDerivAt psi (3 / (2 * x ^ 2) + 3 / (2 * x) - 1 / (2 * (x + 1))) x := fun {x} hx ↦ by
    have hx1 : x + 1 ≠ 0 := by linarith
    have hlog2 : HasDerivAt (fun u ↦ log (u + 1)) (x + 1)⁻¹ x := by
      simpa using ((hasDerivAt_id x).add_const 1).log (by simpa using hx1)
    have h0 := (((hasDerivAt_const x (-1 : ℝ)).sub
      ((hasDerivAt_inv hx.ne').const_mul (3 / 2))).sub
      (hasDerivAt_const x (log (2 * π) / 2))).add
      ((hasDerivAt_log hx.ne').const_mul (3 / 2)) |>.sub (hlog2.const_mul (1 / 2))
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · dsimp [psi]; ring
    · field_simp [hx.ne', hx1]; ring
  have hpsi_mono : StrictMonoOn psi (Ioi 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
      (fun x hx ↦ (hpsi_deriv (mem_Ioi.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hpsi_deriv hx).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have heq : 3 / (2 * x ^ 2) + 3 / (2 * x) - 1 / (2 * (x + 1)) =
        (2 * x ^ 2 + 6 * x + 3) / (2 * x ^ 2 * (x + 1)) := by
      field_simp [hx0.ne', (by linarith : x + 1 ≠ 0)]; ring
    rw [heq]; positivity
  have hlog8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, log_pow]; norm_num
  have hlog9 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, log_pow]; norm_num
  have hlog10 : log 10 = log 2 + log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul two_ne_zero (by norm_num)]
  have hlog2pi : log (2 * π) = log 2 + log π := log_mul two_ne_zero pi_pos.ne'
  have hpsi8 : psi 8 < 0 := by
    dsimp [psi]; rw [show (8 : ℝ) + 1 = 9 by norm_num, hlog2pi, hlog8, hlog9]
    linarith [log_lt_log zero_lt_three pi_gt_three, log_two_lt_d9, log_three_gt_d9]
  have hpsi9 : 0 < psi 9 := by
    dsimp [psi]; rw [show (9 : ℝ) + 1 = 10 by norm_num, hlog2pi, hlog9, hlog10]
    linarith [log_pi_lt_bound, log_two_lt_d9, log_three_gt_d9, log_five_lt_d9]
  have hg_lt_89 : g 9 < g 8 := by
    have hdiff : 0 < 10 * N 8 - 9 * N 9 := by
      dsimp [N]
      rw [show (8 : ℝ) + 1 = 9 by norm_num, show (9 : ℝ) + 1 = 10 by norm_num,
        hlog2pi, hlog8, hlog9, hlog10]
      linarith [log_pi_gt_bound, log_two_lt_d9, log_three_gt_d9, log_five_lt_d9]
    dsimp [g]; norm_num; rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
  have hg_anti : AntitoneOn g (Ioc 0 8) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 8) (hg_cont.mono Ioc_subset_Ioi_self)
      (fun x hx ↦ by rw [interior_Ioc] at hx; exact (hg_deriv hx.1).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioc] at hx
        exact div_nonpos_of_nonpos_of_nonneg
          ((hpsi_mono (mem_Ioi.mpr hx.1) (mem_Ioi.mpr (by norm_num)) hx.2).trans hpsi8).le
          (sq_nonneg _))
  have hg_mono : StrictMonoOn g (Ici 9) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 9)
      (hg_cont.mono (Ici_subset_Ioi.mpr (by norm_num)))
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact (hg_deriv (by linarith [mem_Ioi.mp hx])).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        have hmx : 0 < x := by linarith [mem_Ioi.mp hx]
        have hpsix := hpsi_mono (mem_Ioi.mpr (by norm_num)) (mem_Ioi.mpr hmx) hx
        exact div_pos (hpsi9.trans hpsix) (sq_pos_of_pos (by linarith [mem_Ioi.mp hx])))
  have hg_nine_lt : g 9 < g (d : ℝ) := by
    rcases lt_trichotomy d 9 with hd_lt | rfl | hd_gt
    · have hd_le8 : (d : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ hd_lt
      exact hg_lt_89.trans_le (hg_anti ⟨Nat.cast_pos.mpr hd, hd_le8⟩ ⟨by norm_num, le_rfl⟩ hd_le8)
    · exact absurd rfl hd9
    · have hd9_lt : (9 : ℝ) < d := by exact_mod_cast hd_gt
      exact hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hd9_lt.le) hd9_lt
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [← hg_eq (by norm_num), ← hg_eq hd_pos] at hg_nine_lt
  exact (log_lt_log_iff (halfShiftLowerF_pos (by norm_num)) (halfShiftLowerF_pos hd_pos)).mp
    hg_nine_lt

/-- Minimum property of `Real.halfShiftLowerF` over all integers `d ≥ 1`:
`halfShiftLowerF 9 ≤ halfShiftLowerF d`. -/
theorem halfShiftLowerF_nine_le {d : ℕ} (hd : 1 ≤ d) :
    halfShiftLowerF 9 ≤ halfShiftLowerF d := by
  rcases eq_or_ne d 9 with rfl | hd9
  · exact le_rfl
  · exact (halfShiftLowerF_nine_lt hd hd9).le

/-- Strict numerical lower bound
`1 / 8 < exp (1 / 2) / (2 * √π) * halfShiftLowerF 9 * halfShiftLowerH 1`. -/
theorem one_div_eight_lt_halfShiftLowerConst :
    (1 / 8 : ℝ) < exp (1 / 2) / (2 * √π) * halfShiftLowerF 9 * halfShiftLowerH 1 := by
  have hf9 : 0 < halfShiftLowerF 9 := halfShiftLowerF_pos (d := 9) (by norm_num)
  have hh1 : 0 < halfShiftLowerH 1 := halfShiftLowerH_pos (d := 1) (by norm_num)
  have hc_pos : 0 < exp (1 / 2) / (2 * √π) * halfShiftLowerF 9 * halfShiftLowerH 1 := by positivity
  have hlog9 : log (halfShiftLowerF 9) = (log 2 - 3 * log 3 + log 5 / 2 + log π / 2) / 10 := by
    have h1 : 1 + 1 / (9 : ℝ) = 10 / 9 := by norm_num
    rw [halfShiftLowerF_def, log_rpow (by positivity), log_mul (by positivity) (by positivity),
      log_div (sqrt_pos.mpr (by positivity)).ne' (by norm_num), sqrt_eq_rpow,
      log_rpow (by positivity), h1, sqrt_eq_rpow, log_rpow (by positivity),
      log_div (by norm_num) (by norm_num), log_mul two_ne_zero pi_pos.ne',
      show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, log_pow,
      show (10 : ℝ) = 2 * 5 by norm_num, log_mul two_ne_zero (by norm_num)]
    norm_num; ring
  have hlogH1 : log (halfShiftLowerH 1) = -1 / 24 - 3 / 2 * log 2 := by
    rw [halfShiftLowerH_one, log_div (exp_pos _).ne' (by positivity), log_exp, log_rpow two_pos]
  have hlog_c : log (exp (1 / 2) / (2 * √π) * halfShiftLowerF 9 * halfShiftLowerH 1) =
      11 / 24 - 12 / 5 * log 2 - 3 / 10 * log 3 + 1 / 20 * log 5 - 9 / 20 * log π := by
    rw [log_mul (by positivity) hh1.ne', log_mul (by positivity) hf9.ne',
      log_div (exp_pos _).ne' (by positivity), log_exp,
      log_mul two_ne_zero (sqrt_pos.mpr pi_pos).ne', sqrt_eq_rpow, log_rpow pi_pos, hlog9, hlogH1]
    ring
  have hlog_eighth : log (1 / 8 : ℝ) = -3 * log 2 := by
    rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, log_inv, log_pow]; norm_num
  refine (log_lt_log_iff (by norm_num) hc_pos).mp ?_
  rw [hlog_eighth, hlog_c]
  linarith [log_pi_lt_bound, log_two_gt_d9, log_three_lt_d9, log_five_gt_d9]

/-- Uniform lower bound for the rescaled extremal spherical factor over all integers `d ≥ 1`:
`(1 / 8 : ℝ) * (1 / √d) ^ (d / (d + 1)) <`
`(halfShiftLowerFactor d / (2 * √(2 * π))) ^ (d / (d + 1))`. -/
theorem one_div_eight_mul_rpow_lt_halfShiftLowerFactor {d : ℕ} (hd : 1 ≤ d) :
    (1 / 8 : ℝ) * (1 / √d) ^ ((d : ℝ) / (d + 1)) <
      (halfShiftLowerFactor d / (2 * √(2 * π))) ^ ((d : ℝ) / (d + 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hf_le := halfShiftLowerF_nine_le hd
  have hh_le := halfShiftLowerH_one_le (Nat.one_le_cast.mpr hd)
  have hrpow_pos : 0 < (1 / √d) ^ ((d : ℝ) / (d + 1)) := by positivity
  have h1 : 0 < exp (1 / 2) / (2 * √π) := by positivity
  have hh1 : 0 ≤ halfShiftLowerH 1 := (halfShiftLowerH_pos zero_lt_one).le
  have hconst_le : exp (1 / 2) / (2 * √π) * halfShiftLowerF 9 * halfShiftLowerH 1 ≤
      exp (1 / 2) / (2 * √π) * halfShiftLowerF d * halfShiftLowerH d := by
    calc
      exp (1 / 2) / (2 * √π) * halfShiftLowerF 9 * halfShiftLowerH 1
          ≤ exp (1 / 2) / (2 * √π) * halfShiftLowerF d * halfShiftLowerH 1 := by gcongr
      _ ≤ exp (1 / 2) / (2 * √π) * halfShiftLowerF d * halfShiftLowerH d :=
        mul_le_mul_of_nonneg_left hh_le (mul_pos h1 (halfShiftLowerF_pos hd_pos)).le
  calc
    (1 / 8 : ℝ) * (1 / √d) ^ ((d : ℝ) / (d + 1))
        < (exp (1 / 2) / (2 * √π) * halfShiftLowerF 9 * halfShiftLowerH 1) *
          (1 / √d) ^ ((d : ℝ) / (d + 1)) :=
      mul_lt_mul_of_pos_right one_div_eight_lt_halfShiftLowerConst hrpow_pos
    _ ≤ (exp (1 / 2) / (2 * √π) * halfShiftLowerF d * halfShiftLowerH d) *
          (1 / √d) ^ ((d : ℝ) / (d + 1)) :=
      mul_le_mul_of_nonneg_right hconst_le hrpow_pos.le
    _ = (exp (1 / 2) / (2 * √π)) * (1 / √d) ^ ((d : ℝ) / (d + 1)) *
          halfShiftLowerF d * halfShiftLowerH d := by ring
    _ < (halfShiftLowerFactor d / (2 * √(2 * π))) ^ ((d : ℝ) / (d + 1)) :=
      halfShiftLowerConst_mul_lt_halfShiftLowerFactor hd_pos

/-! ### 6. BB25 Pochhammer tail identities, lower bound, and witnesses -/

/-- For every `n ≥ 1`, `-(-1 / 2)_n / n! = (1 / 2)_{n - 1} / (2 * n!)`. -/
theorem neg_ascPochhammer_neg_half_div_factorial {n : ℕ} (hn : 1 ≤ n) :
    -(ascPochhammer ℝ n).eval (-1 / 2) / (n ! : ℝ) =
      (ascPochhammer ℝ (n - 1)).eval (1 / 2) / (2 * (n ! : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  ring

/-- Positivity of `-(-1 / 2)_n / n!` for every `n ≥ 1`. -/
theorem neg_ascPochhammer_neg_half_div_factorial_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < -(ascPochhammer ℝ n).eval (-1 / 2) / (n ! : ℝ) := by
  rw [neg_ascPochhammer_neg_half_div_factorial hn]
  exact div_pos (ascPochhammer_pos (n - 1) (1 / 2) (by norm_num))
    (mul_pos two_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)))

/-- Gamma-function representation of `(1 / 2)_k / k! = Γ(k + 1 / 2) / (√π * Γ(k + 1))`. -/
theorem ascPochhammer_half_div_factorial_eq_Gamma (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 2) / (k ! : ℝ) =
      Gamma ((k : ℝ) + 1 / 2) / (√π * Gamma ((k : ℝ) + 1)) := by
  have h := Gamma_add_nat_div_Gamma_eq (n := k) (1 / 2 : ℝ) fun m hm ↦ by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [Gamma_one_half_eq, add_comm (1 / 2 : ℝ) k] at h
  rw [← h, Gamma_nat_eq_factorial]
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hpi, hk]

private lemma neg_ascPochhammer_neg_half_div_factorial_two_mul {r : ℕ} (hr : 1 ≤ r) :
    -(ascPochhammer ℝ (2 * r)).eval (-1 / 2) / ((2 * r).factorial : ℝ) =
      1 / (4 * (r : ℝ) * √π * halfShiftGammaRatio (2 * (r : ℝ) - 1 / 2)) := by
  have h2r_ne : 2 * r ≠ 0 := by omega
  have hfac : ((2 * r).factorial : ℝ) = (2 * (r : ℝ)) * ((2 * r - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred h2r_ne).symm
  rw [neg_ascPochhammer_neg_half_div_factorial (by omega : 1 ≤ 2 * r), hfac,
    show 2 * (2 * (r : ℝ) * ((2 * r - 1).factorial : ℝ)) =
      4 * (r : ℝ) * ((2 * r - 1).factorial : ℝ) by ring,
    div_mul_eq_div_div, div_right_comm, ascPochhammer_half_div_factorial_eq_Gamma]
  have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    norm_num
  rw [hcast, show 2 * (r : ℝ) - 1 + 1 / 2 = 2 * (r : ℝ) - 1 / 2 by ring,
    show 2 * (r : ℝ) - 1 + 1 = 2 * (r : ℝ) by ring,
    halfShiftGammaRatio_def, show 2 * (r : ℝ) - 1 / 2 + 1 / 2 = 2 * (r : ℝ) by ring]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hG1 : Gamma (2 * (r : ℝ)) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Gamma (2 * (r : ℝ) - 1 / 2) ≠ 0 :=
    (Gamma_pos_of_pos (by have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith)).ne'
  field_simp [hr_ne, hpi, hG1, hG2]

/-- Even-indexed tail of the half-integer binomial series:
`∑' r : ℕ, -(ascPochhammer ℝ (2 * (r + M))).eval (-1 / 2) / ((2 * (r + M))! : ℝ)`. -/
noncomputable def halfShiftOddTail (M : ℕ) : ℝ :=
  ∑' r : ℕ, -(ascPochhammer ℝ (2 * (r + M))).eval (-1 / 2) / ((2 * (r + M)).factorial : ℝ)

/-- Definitional unfolding of `Real.halfShiftOddTail`. -/
theorem halfShiftOddTail_def (M : ℕ) :
    halfShiftOddTail M =
      ∑' r : ℕ, -(ascPochhammer ℝ (2 * (r + M))).eval (-1 / 2) / ((2 * (r + M)).factorial : ℝ) :=
  rfl

private lemma summable_halfShiftOddTail_one :
    Summable (fun r : ℕ ↦
      -(ascPochhammer ℝ (2 * (r + 1))).eval (-1 / 2) / ((2 * (r + 1)).factorial : ℝ)) := by
  have hbound : ∀ r : ℕ, 0 ≤ -(ascPochhammer ℝ (2 * (r + 1))).eval (-1 / 2) /
      ((2 * (r + 1)).factorial : ℝ) ∧
      -(ascPochhammer ℝ (2 * (r + 1))).eval (-1 / 2) / ((2 * (r + 1)).factorial : ℝ) ≤
        (4 * √π)⁻¹ * (((r + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro r
    have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have hr_ge1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hr1
    refine ⟨(neg_ascPochhammer_neg_half_div_factorial_pos (by omega : 1 ≤ 2 * (r + 1))).le, ?_⟩
    rw [neg_ascPochhammer_neg_half_div_factorial_two_mul hr1]
    have hlow := sqrt_sub_half_lt_halfShiftGammaRatio
      (x := 2 * ((r + 1 : ℕ) : ℝ) - 1 / 2) (by linarith)
    have hsqrt_le : √((r + 1 : ℕ) : ℝ) ≤ halfShiftGammaRatio (2 * ((r + 1 : ℕ) : ℝ) - 1 / 2) := by
      have hsub : ((r + 1 : ℕ) : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) - 1 / 2 - 1 / 2 := by linarith
      exact (sqrt_le_sqrt hsub).trans hlow.le
    have hden : 4 * ((r + 1 : ℕ) : ℝ) * √π * √((r + 1 : ℕ) : ℝ) ≤
        4 * ((r + 1 : ℕ) : ℝ) * √π * halfShiftGammaRatio (2 * ((r + 1 : ℕ) : ℝ) - 1 / 2) := by
      refine mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have hrpow : ((r + 1 : ℕ) : ℝ) * √((r + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_one_add' (by positivity) (by norm_num)]
      norm_num
    calc
      1 / (4 * ((r + 1 : ℕ) : ℝ) * √π * halfShiftGammaRatio (2 * ((r + 1 : ℕ) : ℝ) - 1 / 2))
          ≤ 1 / (4 * ((r + 1 : ℕ) : ℝ) * √π * √((r + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hden
      _ = (4 * √π)⁻¹ * (((r + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [← hrpow]; ring
  have hsum_maj : Summable (fun r : ℕ ↦ (4 * √π)⁻¹ * (((r + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    ((summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      Nat.succ_injective).mul_left _
  exact Summable.of_nonneg_of_le (fun r ↦ (hbound r).1) (fun r ↦ (hbound r).2) hsum_maj

/-- Summability of the even-indexed Pochhammer tail `Real.halfShiftOddTail M` for every `M : ℕ`.
-/
theorem summable_halfShiftOddTail (M : ℕ) :
    Summable (fun r : ℕ ↦
      -(ascPochhammer ℝ (2 * (r + M))).eval (-1 / 2) / ((2 * (r + M)).factorial : ℝ)) := by
  cases M with
  | zero =>
    rw [← summable_nat_add_iff 1]
    simpa only [add_zero] using summable_halfShiftOddTail_one
  | succ m =>
    have h := (summable_nat_add_iff m).mpr summable_halfShiftOddTail_one
    simpa only [Nat.add_assoc, Nat.add_comm m 1] using h

/-- Step recurrence for `Real.halfShiftOddTail`:
`halfShiftOddTail M = -(-1 / 2)_{2M} / (2M)! + halfShiftOddTail (M + 1)`. -/
theorem halfShiftOddTail_succ (M : ℕ) :
    halfShiftOddTail M =
      -(ascPochhammer ℝ (2 * M)).eval (-1 / 2) / ((2 * M).factorial : ℝ) +
        halfShiftOddTail (M + 1) := by
  rw [halfShiftOddTail_def, halfShiftOddTail_def, (summable_halfShiftOddTail M).tsum_eq_zero_add]
  simp [add_assoc, add_comm 1 M]

/-- Strict positivity of `Real.halfShiftOddTail M` for every `M ≥ 1`. -/
theorem halfShiftOddTail_pos {M : ℕ} (hM : 1 ≤ M) : 0 < halfShiftOddTail M := by
  rw [halfShiftOddTail_def]
  exact Summable.tsum_pos (summable_halfShiftOddTail M)
    (fun r ↦ (neg_ascPochhammer_neg_half_div_factorial_pos (by omega)).le) 0
    (neg_ascPochhammer_neg_half_div_factorial_pos (by omega))

/-- Strict lower bound for the even Pochhammer tail `Real.halfShiftOddTail M` when `1 ≤ M`:
`1 / (2 * √(2 * π * M)) < halfShiftOddTail M`. -/
theorem one_div_two_mul_sqrt_two_pi_mul_lt_halfShiftOddTail {M : ℕ} (hM : 1 ≤ M) :
    1 / (2 * √(2 * π * M)) < halfShiftOddTail M := by
  let f : ℕ → ℝ := fun r ↦
    1 / (2 * √(2 * π)) * (1 / √((r + M : ℕ) : ℝ) - 1 / √((r + M + 1 : ℕ) : ℝ))
  let a : ℕ → ℝ := fun r ↦
    -(ascPochhammer ℝ (2 * (r + M))).eval (-1 / 2) / ((2 * (r + M)).factorial : ℝ)
  have hf_nn : ∀ r : ℕ, 0 ≤ f r := fun r ↦ by
    have hle : ((r + M : ℕ) : ℝ) ≤ ((r + M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt hle)))
  have hf_hasSum : HasSum f (1 / (2 * √(2 * π * M))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hf_nn]
    have hsum_eq : ∀ n : ℕ, ∑ r ∈ Finset.range n, f r =
        1 / (2 * √(2 * π)) * (1 / √(M : ℝ) - 1 / √((n + M : ℕ) : ℝ)) := fun n ↦ by
      dsimp [f]; rw [← Finset.mul_sum]
      have htel := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / √((k + M : ℕ) : ℝ)) n
      simpa only [zero_add, add_right_comm _ 1 M] using congrArg (1 / (2 * √(2 * π)) * ·) htel
    simp_rw [hsum_eq]
    have h2pi_pos : 0 < 2 * π := mul_pos two_pos pi_pos
    have htarget : 1 / (2 * √(2 * π * M)) = 1 / (2 * √(2 * π)) * (1 / √(M : ℝ) - 0) := by
      rw [sub_zero, sqrt_mul h2pi_pos.le]
      field_simp [(sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne', (sqrt_pos.mpr h2pi_pos).ne']
    rw [htarget]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)))))
  have hf_lt : ∀ r : ℕ, f r < a r := fun r ↦ by
    let k : ℕ := r + M
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    have hk14 : (0 : ℝ) < (k : ℝ) - 1 / 4 := by linarith
    have hup := halfShiftGammaRatio_lt_sqrt (x := 2 * (k : ℝ) - 1 / 2) (by linarith)
    have h2pi_eq : 4 * (k : ℝ) * √π * √(2 * (k : ℝ) - 1 / 2) =
        2 * √(2 * π) * (2 * (k : ℝ) * √((k : ℝ) - 1 / 4)) := by
      rw [show 2 * (k : ℝ) - 1 / 2 = 2 * ((k : ℝ) - 1 / 4) by ring, sqrt_mul zero_le_two,
        sqrt_mul zero_le_two π]
      ring
    have hratio_pos : 0 < halfShiftGammaRatio (2 * (k : ℝ) - 1 / 2) :=
      halfShiftGammaRatio_pos (by linarith)
    have ha_gt : 1 / (2 * √(2 * π)) * (1 / (2 * (k : ℝ) * √((k : ℝ) - 1 / 4))) < a r := by
      rw [show a r = 1 / (4 * (k : ℝ) * √π * halfShiftGammaRatio (2 * (k : ℝ) - 1 / 2)) from
        neg_ascPochhammer_neg_half_div_factorial_two_mul hk1]
      have hden_lt := mul_lt_mul_of_pos_left hup (by positivity : 0 < 4 * (k : ℝ) * √π)
      rw [h2pi_eq] at hden_lt
      refine (one_div_lt_one_div_of_lt (by positivity) hden_lt).trans_eq' ?_
      ring
    have hdiff_eq : 1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ) =
        1 / (√(k : ℝ) * (((k : ℝ) + 1) + √((k : ℝ) * ((k : ℝ) + 1)))) := by
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
      have hmul_s : √(k : ℝ) * √((k : ℝ) + 1) = √((k : ℝ) * ((k : ℝ) + 1)) :=
        (sqrt_mul hk_pos.le ((k : ℝ) + 1)).symm
      have hs1_pos : 0 < √(k : ℝ) := sqrt_pos.mpr hk_pos
      have hs2_pos : 0 < √((k : ℝ) + 1) := sqrt_pos.mpr (by linarith)
      have hden_ne : √(k : ℝ) * (((k : ℝ) + 1) + √((k : ℝ) * ((k : ℝ) + 1))) ≠ 0 := by
        have : 0 ≤ √((k : ℝ) * ((k : ℝ) + 1)) := sqrt_nonneg _
        positivity
      field_simp [hs1_pos.ne', hs2_pos.ne', hden_ne]
      rw [← hmul_s]
      ring_nf
      have hsq2' : √(1 + (k : ℝ)) ^ 2 = 1 + (k : ℝ) := sq_sqrt (by linarith)
      rw [sq_sqrt hk_pos.le, hsq2']
      ring
    have hden_cmp : 2 * (k : ℝ) * √((k : ℝ) - 1 / 4) <
        √(k : ℝ) * (((k : ℝ) + 1) + √((k : ℝ) * ((k : ℝ) + 1))) := by
      have hs_lt : √((k : ℝ) - 1 / 4) < √(k : ℝ) := sqrt_lt_sqrt (by linarith) (by linarith)
      have hk_lt : (k : ℝ) < √((k : ℝ) * ((k : ℝ) + 1)) := by rw [lt_sqrt hk_pos.le]; nlinarith
      calc
        2 * (k : ℝ) * √((k : ℝ) - 1 / 4) < √(k : ℝ) * (2 * (k : ℝ)) :=
          (mul_lt_mul_of_pos_left hs_lt (by positivity)).trans_eq (by ring)
        _ < √(k : ℝ) * (((k : ℝ) + 1) + √((k : ℝ) * ((k : ℝ) + 1))) :=
          mul_lt_mul_of_pos_left (by linarith) (sqrt_pos.mpr hk_pos)
    have hstep_lt : 1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ) <
        1 / (2 * (k : ℝ) * √((k : ℝ) - 1 / 4)) := by
      rw [hdiff_eq]
      exact one_div_lt_one_div_of_lt (mul_pos (mul_pos two_pos hk_pos) (sqrt_pos.mpr hk14)) hden_cmp
    exact (mul_lt_mul_of_pos_left hstep_lt (by positivity)).trans ha_gt
  rw [← hf_hasSum.tsum_eq, halfShiftOddTail_def]
  exact Summable.tsum_lt_tsum_of_nonneg hf_nn (fun r ↦ (hf_lt r).le) (hf_lt 0)
    (summable_halfShiftOddTail M)

/-- Non-strict lower bound for the even Pochhammer tail `Real.halfShiftOddTail M` when `1 ≤ M`:
`1 / (2 * √(2 * π * M)) ≤ halfShiftOddTail M`. -/
theorem one_div_two_mul_sqrt_two_pi_mul_le_halfShiftOddTail {M : ℕ} (hM : 1 ≤ M) :
    1 / (2 * √(2 * π * M)) ≤ halfShiftOddTail M :=
  (one_div_two_mul_sqrt_two_pi_mul_lt_halfShiftOddTail hM).le

/-- Strict Gamma-ratio lower bound `r ^ (d / 2) < Γ(r + (d + 1) / 2) / Γ(r + 1 / 2)`
for all `r ≥ 1` and `d ≥ 1`. -/
theorem rpow_half_lt_Gamma_add_div_Gamma_add_half {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (r : ℝ) ^ ((d : ℝ) / 2) < Gamma ((r : ℝ) + ((d : ℝ) + 1) / 2) / Gamma ((r : ℝ) + 1 / 2) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ge1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases Nat.lt_trichotomy d 2 with hd_lt2 | rfl | hd_gt2
    · have hd1 : d = 1 := by omega
      subst hd1
      have hlow := sqrt_sub_half_lt_halfShiftGammaRatio (x := (r : ℝ) + 1 / 2) (by linarith)
      rw [show (r : ℝ) + 1 / 2 - 1 / 2 = r by ring, sqrt_eq_rpow,
        halfShiftGammaRatio_def, show (r : ℝ) + 1 / 2 + 1 / 2 = r + ((1 : ℝ) + 1) / 2 by ring]
        at hlow
      simpa using hlow
    · have hrec := Gamma_add_one (by linarith : (r : ℝ) + 1 / 2 ≠ 0)
      rw [show (r : ℝ) + ((2 : ℕ) + 1) / 2 = (r : ℝ) + 1 / 2 + 1 by push_cast; ring, hrec,
        mul_div_cancel_right₀ _ (Gamma_pos_of_pos (by positivity)).ne',
        show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, rpow_one]
      linarith
    · let m : ℕ := d - 2
      have ihm := ih m (by omega) (by omega)
      have hd_cast : (d : ℝ) = m + 2 := by exact_mod_cast (by omega : d = m + 2)
      have hrec := Gamma_add_one (by linarith : (r : ℝ) + ((m : ℝ) + 1) / 2 ≠ 0)
      have hshift : (r : ℝ) + ((d : ℝ) + 1) / 2 = ((r : ℝ) + ((m : ℝ) + 1) / 2) + 1 := by
        rw [hd_cast]; ring
      rw [hshift, hrec, mul_div_assoc,
        show (r : ℝ) ^ ((d : ℝ) / 2) = (r : ℝ) * (r : ℝ) ^ ((m : ℝ) / 2) by
          rw [hd_cast, show ((m : ℝ) + 2) / 2 = 1 + (m : ℝ) / 2 by ring, rpow_add hr_pos, rpow_one]]
      have hcoef : (r : ℝ) < (r : ℝ) + ((m : ℝ) + 1) / 2 := by
        linarith [show (0 : ℝ) < ((m : ℝ) + 1) / 2 by positivity]
      exact mul_lt_mul'' hcoef ihm hr_pos.le (by positivity)

/-! ### 7. Non-vacuity and concrete boundary witnesses -/

/-- Non-vacuity witness for `Real.halfShiftGammaRatio`, `Real.halfShiftRatioProduct`, and the
spherical beta inequalities at `x = 1`. -/
theorem halfShiftRatio_witness :
    halfShiftGammaRatio (1 / 2) = 1 / √π ∧
      halfShiftRatioProduct 1 = 4 / π ∧
      1 / √(2 * π * 1) * √(1 - 1 / 1) < halfShiftGammaRatio (1 / 2) / (1 * √π) ∧
      halfShiftGammaRatio (1 / 2) / (1 * √π) < 1 / √(2 * π * 1) :=
  ⟨halfShiftGammaRatio_one_half, halfShiftRatioProduct_one,
    inv_sqrt_two_pi_mul_sqrt_lt_halfShiftBetaConst le_rfl,
    halfShiftBetaConst_lt_inv_sqrt_two_pi zero_lt_one⟩

/-- Non-vacuity witness for `Real.one_div_eight_mul_rpow_lt_halfShiftLowerFactor` at `d = 1`
and `d = 9`. -/
theorem halfShiftLowerFactor_witness :
    (1 / 8 : ℝ) * (1 / √1) ^ ((1 : ℝ) / (1 + 1)) <
        (halfShiftLowerFactor 1 / (2 * √(2 * π))) ^ ((1 : ℝ) / (1 + 1)) ∧
      (1 / 8 : ℝ) * (1 / √9) ^ ((9 : ℝ) / (9 + 1)) <
        (halfShiftLowerFactor 9 / (2 * √(2 * π))) ^ ((9 : ℝ) / (9 + 1)) :=
  ⟨by simpa using one_div_eight_mul_rpow_lt_halfShiftLowerFactor (d := 1) (by norm_num),
    by simpa using one_div_eight_mul_rpow_lt_halfShiftLowerFactor (d := 9) (by norm_num)⟩

/-- Non-vacuity witness for `Real.halfShiftOddTail` at `M = 1`. -/
theorem halfShiftOddTail_witness :
    0 < halfShiftOddTail 1 ∧ 1 / (2 * √(2 * π * 1)) < halfShiftOddTail 1 :=
  ⟨halfShiftOddTail_pos (M := 1) (by norm_num),
    by simpa using one_div_two_mul_sqrt_two_pi_mul_lt_halfShiftOddTail (M := 1) (by norm_num)⟩

end Real
