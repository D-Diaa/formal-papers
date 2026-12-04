module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Catoni's Logarithmic Influence Function and Quadratic-Moment Bounds

This module develops Catoni's logarithmic truncation/influence function
`ProbabilityTheory.catoniInfluence`, defined on `ℝ` by
`catoniInfluence x = log (1 + x + x ^ 2 / 2)` for `0 ≤ x` and
`catoniInfluence x = -log (1 - x + x ^ 2 / 2)` for `x < 0`:

- **Basic analytic and order API**: definitional and branch unfoldings (`catoniInfluence_def`,
  `catoniInfluence_of_nonneg`, `catoniInfluence_of_nonpos`), vanishing at zero
  (`catoniInfluence_zero`), odd symmetry (`catoniInfluence_neg`), continuity
  (`continuous_catoniInfluence`), measurability (`measurable_catoniInfluence`), strict monotonicity
  (`strictMono_catoniInfluence`, `monotone_catoniInfluence`), sign characterizations, contraction
  bounds (`catoniInfluence_le_self`, `self_le_catoniInfluence`, `abs_catoniInfluence_le`), and
  global `C¹` differentiability (`hasDerivAt_catoniInfluence`).
- **Logarithmic and exponential majorants**: pointwise bounds
  `catoniInfluence x ≤ Real.log (1 + x + x ^ 2 / 2)` (`catoniInfluence_le_log`) and
  `Real.exp (catoniInfluence x) ≤ 1 + x + x ^ 2 / 2` (`exp_catoniInfluence_le`) across all
  `x : ℝ`, together with their symmetric negative companions (`neg_log_le_catoniInfluence`,
  `exp_neg_catoniInfluence_le`).
- **Sharp quadratic approximation error**: global bound
  `|x - catoniInfluence x| ≤ x ^ 2 / (4 * (1 + Real.sqrt 2))` (`abs_sub_catoniInfluence_le`),
  proved via the derivative bound `t ^ 2 / (2 * (1 + t + t ^ 2 / 2)) ≤ t / (2 * (1 + Real.sqrt 2))`
  for `0 ≤ t`, which is strict off `0` (`abs_sub_catoniInfluence_lt`) while attaining exact
  derivative equality at `t = Real.sqrt 2`.
- **Moment and log-MGF bounds for `L²` random variables**: on any probability space, for every
  `X ∈ L²(μ)` and real scale `c : ℝ`, `exp (catoniInfluence (c * X))` and
  `exp (catoniInfluence (-c * X))` are integrable and satisfy
  `integral_exp_catoniInfluence_mul_le`, `log_integral_exp_catoniInfluence_mul_le`,
  `integral_exp_catoniInfluence_neg_mul_le`, and `log_integral_exp_catoniInfluence_neg_mul_le`,
  along with shifted variance-plus-bias forms and `L²` expectation approximation bounds.
- **Quantitative evaluations and sharpness witnesses**: exact values at `x = 1` and
  `x = Real.sqrt 2`, strict gap in `exp_catoniInfluence_le` at `x = -1`, optimal derivative
  constant witness at `x = Real.sqrt 2`, and a nontrivial symmetric two-point probability witness
  on `ℝ`.

## Main declarations

- `ProbabilityTheory.catoniInfluence`, `ProbabilityTheory.catoniInfluence_def`,
  `ProbabilityTheory.catoniInfluence_of_nonneg`, `ProbabilityTheory.catoniInfluence_of_nonpos`,
  `ProbabilityTheory.catoniInfluence_zero`, `ProbabilityTheory.catoniInfluence_neg`,
  `ProbabilityTheory.continuous_catoniInfluence`, `ProbabilityTheory.measurable_catoniInfluence`,
  `ProbabilityTheory.strictMono_catoniInfluence`, `ProbabilityTheory.monotone_catoniInfluence`,
  `ProbabilityTheory.abs_catoniInfluence_le`.
- `ProbabilityTheory.catoniInfluence_le_log`, `ProbabilityTheory.exp_catoniInfluence_le`,
  `ProbabilityTheory.neg_log_le_catoniInfluence`, `ProbabilityTheory.exp_neg_catoniInfluence_le`.
- `ProbabilityTheory.hasDerivAt_catoniInfluence`,
  `ProbabilityTheory.hasDerivAt_sub_catoniInfluence`,
  `ProbabilityTheory.abs_sub_catoniInfluence_le`, `ProbabilityTheory.abs_sub_catoniInfluence_lt`.
- `ProbabilityTheory.integrable_exp_catoniInfluence_mul`,
  `ProbabilityTheory.integrable_exp_catoniInfluence_neg_mul`,
  `ProbabilityTheory.integral_exp_catoniInfluence_mul_le`,
  `ProbabilityTheory.log_integral_exp_catoniInfluence_mul_le`,
  `ProbabilityTheory.integral_exp_catoniInfluence_neg_mul_le`,
  `ProbabilityTheory.log_integral_exp_catoniInfluence_neg_mul_le`,
  `ProbabilityTheory.integral_exp_neg_catoniInfluence_mul_le`,
  `ProbabilityTheory.log_integral_exp_neg_catoniInfluence_mul_le`,
  `ProbabilityTheory.integral_exp_catoniInfluence_mul_sub_le`,
  `ProbabilityTheory.log_integral_exp_catoniInfluence_mul_sub_le`,
  `ProbabilityTheory.integral_exp_catoniInfluence_neg_mul_sub_le`,
  `ProbabilityTheory.log_integral_exp_catoniInfluence_neg_mul_sub_le`,
  `ProbabilityTheory.memLp_catoniInfluence_mul`,
  `ProbabilityTheory.abs_integral_sub_catoniInfluence_le`.
- `ProbabilityTheory.catoniInfluence_one`, `ProbabilityTheory.catoniInfluence_neg_one`,
  `ProbabilityTheory.exp_catoniInfluence_one`, `ProbabilityTheory.exp_catoniInfluence_neg_one`,
  `ProbabilityTheory.catoniInfluence_sqrt_two`, `ProbabilityTheory.exp_catoniInfluence_sqrt_two`,
  `ProbabilityTheory.deriv_sub_catoniInfluence_sqrt_two`,
  `ProbabilityTheory.exists_nontrivial_catoniInfluence_witness`,
  `ProbabilityTheory.catoniInfluence_sharpness_witnesses`.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-! ### Definition and basic properties of Catoni's influence function -/

section DefinitionAndBasic

private lemma one_add_add_sq_div_two_pos (x : ℝ) : 0 < 1 + x + x ^ 2 / 2 := by
  nlinarith [sq_nonneg (x + 1)]

private lemma one_sub_add_sq_div_two_pos (x : ℝ) : 0 < 1 - x + x ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - 1)]

/-- **Catoni's logarithmic influence function** on `ℝ`:
`catoniInfluence x = log (1 + x + x ^ 2 / 2)` for `0 ≤ x` and
`-log (1 - x + x ^ 2 / 2)` for `x < 0`. -/
noncomputable def catoniInfluence (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.log (1 + x + x ^ 2 / 2) else -Real.log (1 - x + x ^ 2 / 2)

/-- Definitional unfolding of `catoniInfluence`. -/
theorem catoniInfluence_def (x : ℝ) :
    catoniInfluence x =
      if 0 ≤ x then Real.log (1 + x + x ^ 2 / 2) else -Real.log (1 - x + x ^ 2 / 2) := by
  rfl

/-- Branch formula for `catoniInfluence x` when `0 ≤ x`. -/
theorem catoniInfluence_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    catoniInfluence x = Real.log (1 + x + x ^ 2 / 2) := by
  simp [catoniInfluence_def, hx]

/-- Branch formula for `catoniInfluence x` when `x ≤ 0`. -/
theorem catoniInfluence_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    catoniInfluence x = -Real.log (1 - x + x ^ 2 / 2) := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp [catoniInfluence_def]
  · simp [catoniInfluence_def, hlt.not_ge]

/-- `catoniInfluence` vanishes at `0`. -/
@[simp, grind =]
theorem catoniInfluence_zero : catoniInfluence 0 = 0 := by
  simp [catoniInfluence_def]

/-- Odd symmetry of `catoniInfluence`: `catoniInfluence (-x) = -catoniInfluence x`. -/
theorem catoniInfluence_neg (x : ℝ) : catoniInfluence (-x) = -catoniInfluence x := by
  rcases le_total 0 x with hx | hx
  · rw [catoniInfluence_of_nonneg hx, catoniInfluence_of_nonpos (neg_nonpos.mpr hx)]
    ring_nf
  · rw [catoniInfluence_of_nonpos hx, catoniInfluence_of_nonneg (neg_nonneg.mpr hx)]
    ring_nf

/-- `catoniInfluence` is nonnegative on `[0, ∞)`. -/
theorem catoniInfluence_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ catoniInfluence x := by
  rw [catoniInfluence_of_nonneg hx]
  exact Real.log_nonneg (by linarith [sq_nonneg x])

/-- `catoniInfluence` is strictly positive on `(0, ∞)`. -/
theorem catoniInfluence_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < catoniInfluence x := by
  rw [catoniInfluence_of_nonneg hx.le]
  exact Real.log_pos (by nlinarith [sq_nonneg x])

/-- `catoniInfluence` is nonpositive on `(-∞, 0]`. -/
theorem catoniInfluence_nonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) : catoniInfluence x ≤ 0 := by
  rw [catoniInfluence_of_nonpos hx, neg_nonpos]
  exact Real.log_nonneg (by linarith [sq_nonneg x])

/-- `catoniInfluence` is strictly negative on `(-∞, 0)`. -/
theorem catoniInfluence_neg_of_neg {x : ℝ} (hx : x < 0) : catoniInfluence x < 0 := by
  rw [catoniInfluence_of_nonpos hx.le, Left.neg_neg_iff]
  exact Real.log_pos (by nlinarith [sq_nonneg x])

/-- `catoniInfluence` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_catoniInfluence : Continuous catoniInfluence := by
  rw [show catoniInfluence =
      fun x : ℝ ↦ if 0 ≤ x then Real.log (1 + x + x ^ 2 / 2) else -Real.log (1 - x + x ^ 2 / 2)
      from funext catoniInfluence_def]
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id ?_
  · exact ((continuous_const.add continuous_id).add
      ((continuous_id.pow 2).div_const 2)).log (fun x ↦ (one_add_add_sq_div_two_pos x).ne')
  · exact (((continuous_const.sub continuous_id).add
      ((continuous_id.pow 2).div_const 2)).log (fun x ↦ (one_sub_add_sq_div_two_pos x).ne')).neg
  · intro x hx
    rw [← hx]
    simp

/-- `catoniInfluence` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_catoniInfluence : Measurable catoniInfluence :=
  continuous_catoniInfluence.measurable

/-- `catoniInfluence` is strictly increasing on `ℝ`. -/
theorem strictMono_catoniInfluence : StrictMono catoniInfluence := by
  have hnonneg : ∀ a b : ℝ, 0 ≤ a → a < b → catoniInfluence a < catoniInfluence b := by
    intro a b ha hab
    rw [catoniInfluence_of_nonneg ha, catoniInfluence_of_nonneg (ha.trans hab.le)]
    exact Real.log_lt_log (one_add_add_sq_div_two_pos a) (by nlinarith)
  intro x y hxy
  rcases le_total 0 x with hx | hx
  · exact hnonneg x y hx hxy
  · rcases le_total 0 y with hy | hy
    · rcases hx.eq_or_lt with rfl | hx_lt
      · simpa using catoniInfluence_pos_of_pos hxy
      · exact (catoniInfluence_neg_of_neg hx_lt).trans_le (catoniInfluence_nonneg_of_nonneg hy)
    · have hlt := hnonneg (-y) (-x) (neg_nonneg.mpr hy) (neg_lt_neg hxy)
      rw [catoniInfluence_neg, catoniInfluence_neg] at hlt
      linarith

/-- `catoniInfluence` is monotone nondecreasing on `ℝ`. -/
theorem monotone_catoniInfluence : Monotone catoniInfluence :=
  strictMono_catoniInfluence.monotone

/-- `0 ≤ catoniInfluence x` holds if and only if `0 ≤ x`. -/
@[simp, grind =]
theorem catoniInfluence_nonneg_iff {x : ℝ} : 0 ≤ catoniInfluence x ↔ 0 ≤ x := by
  conv_lhs => rw [← catoniInfluence_zero]
  exact strictMono_catoniInfluence.le_iff_le

/-- `0 < catoniInfluence x` holds if and only if `0 < x`. -/
@[simp, grind =]
theorem catoniInfluence_pos_iff {x : ℝ} : 0 < catoniInfluence x ↔ 0 < x := by
  conv_lhs => rw [← catoniInfluence_zero]
  exact strictMono_catoniInfluence.lt_iff_lt

/-- `catoniInfluence x ≤ 0` holds if and only if `x ≤ 0`. -/
@[simp, grind =]
theorem catoniInfluence_le_zero_iff {x : ℝ} : catoniInfluence x ≤ 0 ↔ x ≤ 0 := by
  conv_lhs => rw [← catoniInfluence_zero]
  exact strictMono_catoniInfluence.le_iff_le

/-- `catoniInfluence x < 0` holds if and only if `x < 0`. -/
@[simp, grind =]
theorem catoniInfluence_lt_zero_iff {x : ℝ} : catoniInfluence x < 0 ↔ x < 0 := by
  conv_lhs => rw [← catoniInfluence_zero]
  exact strictMono_catoniInfluence.lt_iff_lt

/-- `catoniInfluence x = 0` holds if and only if `x = 0`. -/
@[simp, grind =]
theorem catoniInfluence_eq_zero_iff {x : ℝ} : catoniInfluence x = 0 ↔ x = 0 := by
  conv_lhs => rw [← catoniInfluence_zero]
  exact strictMono_catoniInfluence.injective.eq_iff

/-- For `0 ≤ x`, `catoniInfluence x ≤ x`. -/
theorem catoniInfluence_le_self {x : ℝ} (hx : 0 ≤ x) : catoniInfluence x ≤ x := by
  have hexp : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx 3
    simpa [Finset.sum_range_succ, Nat.factorial, add_assoc, div_eq_mul_inv] using hsum
  rw [catoniInfluence_of_nonneg hx]
  calc
    Real.log (1 + x + x ^ 2 / 2) ≤ Real.log (Real.exp x) :=
      Real.log_le_log (one_add_add_sq_div_two_pos x) hexp
    _ = x := Real.log_exp x

/-- For `x ≤ 0`, `x ≤ catoniInfluence x`. -/
theorem self_le_catoniInfluence {x : ℝ} (hx : x ≤ 0) : x ≤ catoniInfluence x := by
  have h := catoniInfluence_le_self (neg_nonneg.mpr hx)
  rw [catoniInfluence_neg] at h
  linarith

/-- Exact formula for `|catoniInfluence x|` in terms of `|x|`. -/
theorem abs_catoniInfluence (x : ℝ) :
    |catoniInfluence x| = Real.log (1 + |x| + x ^ 2 / 2) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (catoniInfluence_nonneg_of_nonneg hx), abs_of_nonneg hx,
      catoniInfluence_of_nonneg hx]
  · rw [abs_of_nonpos (catoniInfluence_nonpos_of_nonpos hx), abs_of_nonpos hx,
      catoniInfluence_of_nonpos hx, neg_neg, sub_eq_add_neg]

/-- Contraction bound `|catoniInfluence x| ≤ |x|` for every `x : ℝ`. -/
theorem abs_catoniInfluence_le (x : ℝ) : |catoniInfluence x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (catoniInfluence_nonneg_of_nonneg hx), abs_of_nonneg hx]
    exact catoniInfluence_le_self hx
  · rw [abs_of_nonpos (catoniInfluence_nonpos_of_nonpos hx), abs_of_nonpos hx]
    linarith [self_le_catoniInfluence hx]

end DefinitionAndBasic

/-! ### Logarithmic and exponential majorants -/

section ExponentialBounds

/-- Pointwise logarithmic majorant: `catoniInfluence x ≤ Real.log (1 + x + x ^ 2 / 2)` for all
`x : ℝ`. -/
theorem catoniInfluence_le_log (x : ℝ) :
    catoniInfluence x ≤ Real.log (1 + x + x ^ 2 / 2) := by
  rcases le_total 0 x with hx | hx
  · rw [catoniInfluence_of_nonneg hx]
  · rw [catoniInfluence_of_nonpos hx]
    have hprod : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) = 1 + x ^ 4 / 4 := by ring
    have hlog : 0 ≤ Real.log (1 - x + x ^ 2 / 2) + Real.log (1 + x + x ^ 2 / 2) := by
      rw [← Real.log_mul (one_sub_add_sq_div_two_pos x).ne' (one_add_add_sq_div_two_pos x).ne',
        hprod]
      exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    linarith

/-- Strict logarithmic majorant on `(-∞, 0)`: `catoniInfluence x < Real.log (1 + x + x ^ 2 / 2)`
whenever `x < 0`. -/
theorem catoniInfluence_lt_log_of_neg {x : ℝ} (hx : x < 0) :
    catoniInfluence x < Real.log (1 + x + x ^ 2 / 2) := by
  rw [catoniInfluence_of_nonpos hx.le]
  have hprod : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) = 1 + x ^ 4 / 4 := by ring
  have hx4 : 0 < x ^ 4 := by
    have hpos : 0 < (-x) ^ 4 := pow_pos (neg_pos.mpr hx) 4
    linarith [show (-x) ^ 4 = x ^ 4 by ring]
  have hlog : 0 < Real.log (1 - x + x ^ 2 / 2) + Real.log (1 + x + x ^ 2 / 2) := by
    rw [← Real.log_mul (one_sub_add_sq_div_two_pos x).ne' (one_add_add_sq_div_two_pos x).ne',
      hprod]
    exact Real.log_pos (by linarith)
  linarith

/-- **Catoni exponential majorant**: `Real.exp (catoniInfluence x) ≤ 1 + x + x ^ 2 / 2` for every
`x : ℝ`. -/
theorem exp_catoniInfluence_le (x : ℝ) :
    Real.exp (catoniInfluence x) ≤ 1 + x + x ^ 2 / 2 := by
  calc
    Real.exp (catoniInfluence x) ≤ Real.exp (Real.log (1 + x + x ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (catoniInfluence_le_log x)
    _ = 1 + x + x ^ 2 / 2 := Real.exp_log (one_add_add_sq_div_two_pos x)

/-- Strict Catoni exponential majorant for negative arguments:
`Real.exp (catoniInfluence x) < 1 + x + x ^ 2 / 2` whenever `x < 0`. -/
theorem exp_catoniInfluence_lt_of_neg {x : ℝ} (hx : x < 0) :
    Real.exp (catoniInfluence x) < 1 + x + x ^ 2 / 2 := by
  calc
    Real.exp (catoniInfluence x) < Real.exp (Real.log (1 + x + x ^ 2 / 2)) :=
      Real.exp_lt_exp.mpr (catoniInfluence_lt_log_of_neg hx)
    _ = 1 + x + x ^ 2 / 2 := Real.exp_log (one_add_add_sq_div_two_pos x)

/-- Symmetric logarithmic minorant: `-Real.log (1 - x + x ^ 2 / 2) ≤ catoniInfluence x` for all
`x : ℝ`. -/
theorem neg_log_le_catoniInfluence (x : ℝ) :
    -Real.log (1 - x + x ^ 2 / 2) ≤ catoniInfluence x := by
  have h := catoniInfluence_le_log (-x)
  rw [catoniInfluence_neg] at h
  have hpoly : 1 + (-x) + (-x) ^ 2 / 2 = 1 - x + x ^ 2 / 2 := by ring
  rw [hpoly] at h
  linarith

/-- Symmetric negative-exponential majorant:
`Real.exp (-catoniInfluence x) ≤ 1 - x + x ^ 2 / 2` for all `x : ℝ`. -/
theorem exp_neg_catoniInfluence_le (x : ℝ) :
    Real.exp (-catoniInfluence x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := exp_catoniInfluence_le (-x)
  rw [catoniInfluence_neg] at h
  have hpoly : 1 + (-x) + (-x) ^ 2 / 2 = 1 - x + x ^ 2 / 2 := by ring
  rwa [hpoly] at h

end ExponentialBounds

/-! ### Differentiability and quadratic approximation error -/

section QuadraticApproximation

private lemma hasDerivAt_log_one_add_sq_div_two (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t + t ^ 2 / 2))
      ((1 + x) / (1 + x + x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    have hsq := (hasDerivAt_pow 2 x).div_const 2
    simpa using hsq
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t + t ^ 2 / 2) (1 + x) x := h1.add h2
  exact hpoly.log (one_add_add_sq_div_two_pos x).ne'

private lemma hasDerivAt_sub_log_one_add_sq_div_two (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t + t ^ 2 / 2))
      (x ^ 2 / (2 * (1 + x + x ^ 2 / 2))) x := by
  have h := (hasDerivAt_id x).sub (hasDerivAt_log_one_add_sq_div_two x)
  have hden : 1 + x + x ^ 2 / 2 ≠ 0 := (one_add_add_sq_div_two_pos x).ne'
  have hval : 1 - (1 + x) / (1 + x + x ^ 2 / 2) = x ^ 2 / (2 * (1 + x + x ^ 2 / 2)) := by
    calc
      1 - (1 + x) / (1 + x + x ^ 2 / 2) = ((1 + x + x ^ 2 / 2) - (1 + x)) /
          (1 + x + x ^ 2 / 2) := by rw [one_sub_div hden]
      _ = (x ^ 2 / 2) / (1 + x + x ^ 2 / 2) := by ring
      _ = x ^ 2 / (2 * (1 + x + x ^ 2 / 2)) := by rw [div_div]
  rwa [hval] at h

private lemma hasDerivAt_optimal_quad (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 / (4 * (1 + Real.sqrt 2)))
      (x / (2 * (1 + Real.sqrt 2))) x := by
  have h := ((hasDerivAt_id x).pow 2).div_const (4 * (1 + Real.sqrt 2))
  have hval : ((↑2 * id x ^ (2 - 1) * 1) / (4 * (1 + Real.sqrt 2))) =
      x / (2 * (1 + Real.sqrt 2)) := by
    simp only [id_eq, Nat.add_one_sub_one, pow_one, mul_one]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  exact h.congr_deriv hval

private lemma deriv_sub_log_le_optimal_mul {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / (2 * (1 + t + t ^ 2 / 2)) ≤ t / (2 * (1 + Real.sqrt 2)) := by
  have hden1 : 0 < 2 * (1 + t + t ^ 2 / 2) := by positivity [one_add_add_sq_div_two_pos t]
  have hden2 : 0 < 2 * (1 + Real.sqrt 2) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hdiff : t * (2 * (1 + t + t ^ 2 / 2)) - t ^ 2 * (2 * (1 + Real.sqrt 2)) =
      t * (t - Real.sqrt 2) ^ 2 := by
    nlinarith [hsq2]
  have hnonneg : 0 ≤ t * (t - Real.sqrt 2) ^ 2 := mul_nonneg ht (sq_nonneg _)
  linarith

private theorem sub_catoniInfluence_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - catoniInfluence x ≤ x ^ 2 / (4 * (1 + Real.sqrt 2)) := by
  let g : ℝ → ℝ := fun t ↦
    t ^ 2 / (4 * (1 + Real.sqrt 2)) - (t - Real.log (1 + t + t ^ 2 / 2))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (t / (2 * (1 + Real.sqrt 2)) - t ^ 2 / (2 * (1 + t + t ^ 2 / 2))) t :=
    fun t ↦ (hasDerivAt_optimal_quad t).sub (hasDerivAt_sub_log_one_add_sq_div_two t)
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro t (ht : 0 < t)
    rw [(hg_deriv t).deriv]
    exact sub_nonneg.mpr (deriv_sub_log_le_optimal_mul ht.le)
  have hg0 : g 0 = 0 := by simp [g]
  have hle : 0 ≤ g x := by
    have h := hg_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
    rwa [hg0] at h
  rw [catoniInfluence_of_nonneg hx]
  dsimp only [g] at hle
  linarith

/-- **Quadratic error bound for Catoni's influence function**: for every `x : ℝ`,
`|x - catoniInfluence x| ≤ x ^ 2 / (4 * (1 + Real.sqrt 2))`. -/
theorem abs_sub_catoniInfluence_le (x : ℝ) :
    |x - catoniInfluence x| ≤ x ^ 2 / (4 * (1 + Real.sqrt 2)) := by
  rcases le_total 0 x with hx | hx
  · have hnn : 0 ≤ x - catoniInfluence x := sub_nonneg.mpr (catoniInfluence_le_self hx)
    rw [abs_of_nonneg hnn]
    exact sub_catoniInfluence_le_of_nonneg hx
  · have hpos : 0 ≤ -x := neg_nonneg.mpr hx
    have heq : |x - catoniInfluence x| = (-x) - catoniInfluence (-x) := by
      rw [catoniInfluence_neg]
      have hneg : x - catoniInfluence x = -((-x) - -catoniInfluence x) := by ring
      rw [hneg, abs_neg, abs_of_nonneg]
      linarith [self_le_catoniInfluence hx]
    rw [heq]
    simpa [neg_sq] using sub_catoniInfluence_le_of_nonneg hpos

/-- Strict quadratic error bound away from zero: for every `x ≠ 0`,
`|x - catoniInfluence x| < x ^ 2 / (4 * (1 + Real.sqrt 2))`. -/
theorem abs_sub_catoniInfluence_lt {x : ℝ} (hx : x ≠ 0) :
    |x - catoniInfluence x| < x ^ 2 / (4 * (1 + Real.sqrt 2)) := by
  suffices hpos_lt : ∀ y : ℝ, 0 < y →
      y - catoniInfluence y < y ^ 2 / (4 * (1 + Real.sqrt 2)) by
    rcases hx.lt_or_gt with hlt | hgt
    · have hy := hpos_lt (-x) (neg_pos.mpr hlt)
      have heq : |x - catoniInfluence x| = (-x) - catoniInfluence (-x) := by
        rw [catoniInfluence_neg]
        have hneg : x - catoniInfluence x = -((-x) - -catoniInfluence x) := by ring
        rw [hneg, abs_neg, abs_of_nonneg]
        linarith [self_le_catoniInfluence hlt.le]
      rw [heq]
      simpa [neg_sq] using hy
    · rw [abs_of_nonneg (sub_nonneg.mpr (catoniInfluence_le_self hgt.le))]
      exact hpos_lt x hgt
  intro y hy
  let g : ℝ → ℝ := fun t ↦
    t ^ 2 / (4 * (1 + Real.sqrt 2)) - (t - Real.log (1 + t + t ^ 2 / 2))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (t / (2 * (1 + Real.sqrt 2)) - t ^ 2 / (2 * (1 + t + t ^ 2 / 2))) t :=
    fun t ↦ (hasDerivAt_optimal_quad t).sub (hasDerivAt_sub_log_one_add_sq_div_two t)
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (by
        rw [interior_Ici]
        intro t (ht : 0 < t)
        rw [(hg_deriv t).deriv]
        exact sub_nonneg.mpr (deriv_sub_log_le_optimal_mul ht.le))
  set a : ℝ := min y 1
  have ha_pos : 0 < a := lt_min hy zero_lt_one
  have ha_le_y : a ≤ y := min_le_left y 1
  have ha_le_one : a ≤ 1 := min_le_right y 1
  have hmvt := exists_hasDerivAt_eq_slope g
    (fun t : ℝ ↦ t / (2 * (1 + Real.sqrt 2)) - t ^ 2 / (2 * (1 + t + t ^ 2 / 2))) ha_pos
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hg_deriv t)
  rcases hmvt with ⟨c, ⟨hc0, hca⟩, hslope⟩
  have hlt_sqrt : c < Real.sqrt 2 :=
    hca.trans_le (ha_le_one.trans (by
      rw [Real.le_sqrt zero_le_one zero_le_two]
      norm_num))
  have hc_ne : c - Real.sqrt 2 ≠ 0 := sub_ne_zero.mpr hlt_sqrt.ne
  have hnum_pos : 0 < c * (c - Real.sqrt 2) ^ 2 := mul_pos hc0 (sq_pos_of_ne_zero hc_ne)
  have hden_pos : 0 < 4 * (1 + Real.sqrt 2) * (1 + c + c ^ 2 / 2) :=
    mul_pos (by positivity) (one_add_add_sq_div_two_pos c)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hg'_pos : 0 < c / (2 * (1 + Real.sqrt 2)) - c ^ 2 / (2 * (1 + c + c ^ 2 / 2)) := by
    have h1 : c / (2 * (1 + Real.sqrt 2)) - c ^ 2 / (2 * (1 + c + c ^ 2 / 2)) =
        c * (c - Real.sqrt 2) ^ 2 / (4 * (1 + Real.sqrt 2) * (1 + c + c ^ 2 / 2)) := by
      have hda : 1 + Real.sqrt 2 ≠ 0 := by positivity
      have hdb : 2 + 2 * c + c ^ 2 ≠ 0 := by nlinarith [sq_nonneg (c + 1)]
      field_simp [hda, hdb]
      nlinarith [hsq2]
    rw [h1]
    exact div_pos hnum_pos hden_pos
  have hg_a_pos : 0 < g a := by
    have h0 : g 0 = 0 := by simp [g]
    have hdiff : 0 < (g a - g 0) / (a - 0) := hslope ▸ hg'_pos
    have hga : 0 < g a - g 0 := by nlinarith [sub_pos.mpr ha_pos, (lt_div_iff₀ ha_pos).mp (by
      simpa using hdiff)]
    linarith [h0]
  have hgy : g a ≤ g y := hg_mono ha_pos.le hy.le ha_le_y
  have hpos_gy : 0 < g y := hg_a_pos.trans_le hgy
  rw [catoniInfluence_of_nonneg hy.le]
  dsimp only [g] at hpos_gy
  linarith

/-- Global derivative of `catoniInfluence`: at every `x : ℝ`, `catoniInfluence` is
differentiable with derivative `(1 + |x|) / (1 + |x| + x ^ 2 / 2)`. -/
theorem hasDerivAt_catoniInfluence (x : ℝ) :
    HasDerivAt catoniInfluence ((1 + |x|) / (1 + |x| + x ^ 2 / 2)) x := by
  have hneg_branch : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t + t ^ 2 / 2))
      ((1 - x) / (1 - x + x ^ 2 / 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + x) x := h1.add h2
    have hlog := (hpoly.log (one_sub_add_sq_div_two_pos x).ne').neg
    have hneg_eq : -((-1 + x) / (1 - x + x ^ 2 / 2)) = (1 - x) / (1 - x + x ^ 2 / 2) := by
      ring
    rwa [hneg_eq] at hlog
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hval : (1 + |x|) / (1 + |x| + x ^ 2 / 2) = (1 - x) / (1 - x + x ^ 2 / 2) := by
      rw [abs_of_neg hx, sub_eq_add_neg]
    rw [hval]
    refine hneg_branch.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with t (ht : t < 0)
    exact catoniInfluence_of_nonpos ht.le
  · simp only [abs_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, div_one]
    have hleft : HasDerivWithinAt catoniInfluence 1 (Iic 0) 0 := by
      have h0 : HasDerivWithinAt (fun t : ℝ ↦ -Real.log (1 - t + t ^ 2 / 2)) 1 (Iic 0) 0 := by
        simpa using hneg_branch.hasDerivWithinAt
      refine h0.congr (fun t ht ↦ catoniInfluence_of_nonpos ht) (by simp)
    have hright : HasDerivWithinAt catoniInfluence 1 (Ici 0) 0 := by
      have h0 : HasDerivWithinAt (fun t : ℝ ↦ Real.log (1 + t + t ^ 2 / 2)) 1 (Ici 0) 0 := by
        simpa using (hasDerivAt_log_one_add_sq_div_two 0).hasDerivWithinAt
      refine h0.congr (fun t ht ↦ catoniInfluence_of_nonneg ht) (by simp)
    have hunion : HasDerivWithinAt catoniInfluence 1 (Iic 0 ∪ Ici 0) 0 := hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rw [abs_of_pos hx]
    refine (hasDerivAt_log_one_add_sq_div_two x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    exact catoniInfluence_of_nonneg ht.le

/-- Global derivative of `t ↦ t - catoniInfluence t`: at every `x : ℝ`,
`HasDerivAt (fun t ↦ t - catoniInfluence t) (x ^ 2 / (2 * (1 + |x| + x ^ 2 / 2))) x`. -/
theorem hasDerivAt_sub_catoniInfluence (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t - catoniInfluence t)
      (x ^ 2 / (2 * (1 + |x| + x ^ 2 / 2))) x := by
  have h := (hasDerivAt_id x).sub (hasDerivAt_catoniInfluence x)
  have hden : 1 + |x| + x ^ 2 / 2 ≠ 0 := by
    have := one_add_add_sq_div_two_pos |x|
    simpa [sq_abs] using this.ne'
  have hden2 : 2 + |x| * 2 + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (|x| + 1), sq_abs x]
  have hval : 1 - (1 + |x|) / (1 + |x| + x ^ 2 / 2) =
      x ^ 2 / (2 * (1 + |x| + x ^ 2 / 2)) := by
    field_simp [hden, hden2]
    ring
  rwa [hval] at h

end QuadraticApproximation

/-! ### Moment and log-MGF bounds for square-integrable random variables -/

section ProbabilityBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- For `X ∈ L²(μ)` on a probability space and any `c : ℝ`, `ω ↦ exp (catoniInfluence (c * X ω))`
is `μ`-integrable. -/
theorem integrable_exp_catoniInfluence_mul (hX : MemLp X 2 μ) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (catoniInfluence (c * X ω))) μ := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hdom : Integrable (fun ω ↦ 1 + c * X ω + (c ^ 2 / 2) * X ω ^ 2) μ :=
    ((integrable_const 1).add (hXi.const_mul c)).add (hX2.const_mul (c ^ 2 / 2))
  have hae : AEStronglyMeasurable (fun ω ↦ Real.exp (catoniInfluence (c * X ω))) μ :=
    ((Real.continuous_exp.comp continuous_catoniInfluence).measurable.comp_aemeasurable
      (hX.aemeasurable.const_mul c)).aestronglyMeasurable
  refine hdom.mono' hae (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    Real.exp (catoniInfluence (c * X ω)) ≤ 1 + c * X ω + (c * X ω) ^ 2 / 2 :=
      exp_catoniInfluence_le (c * X ω)
    _ = 1 + c * X ω + (c ^ 2 / 2) * X ω ^ 2 := by ring

/-- For `X ∈ L²(μ)` on a probability space and any `c : ℝ`,
`ω ↦ exp (catoniInfluence (-c * X ω))` is `μ`-integrable. -/
theorem integrable_exp_catoniInfluence_neg_mul (hX : MemLp X 2 μ) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (catoniInfluence (-c * X ω))) μ :=
  integrable_exp_catoniInfluence_mul hX (-c)

/-- **Exponential Catoni moment bound**: for `X ∈ L²(μ)` on a probability space and any `c : ℝ`,
`∫ ω, Real.exp (catoniInfluence (c * X ω)) ∂μ ≤
  1 + c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ`. -/
theorem integral_exp_catoniInfluence_mul_le (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, Real.exp (catoniInfluence (c * X ω)) ∂μ ≤
      1 + c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have h1 : Integrable (fun ω ↦ 1 + c * X ω) μ := (integrable_const 1).add (hXi.const_mul c)
  have hdom : Integrable (fun ω ↦ 1 + c * X ω + (c ^ 2 / 2) * X ω ^ 2) μ :=
    h1.add (hX2.const_mul (c ^ 2 / 2))
  have hle : ∀ ω, Real.exp (catoniInfluence (c * X ω)) ≤
      1 + c * X ω + (c ^ 2 / 2) * X ω ^ 2 := fun ω ↦ by
    calc
      Real.exp (catoniInfluence (c * X ω)) ≤ 1 + c * X ω + (c * X ω) ^ 2 / 2 :=
        exp_catoniInfluence_le (c * X ω)
      _ = 1 + c * X ω + (c ^ 2 / 2) * X ω ^ 2 := by ring
  calc
    ∫ ω, Real.exp (catoniInfluence (c * X ω)) ∂μ
        ≤ ∫ ω, (1 + c * X ω + (c ^ 2 / 2) * X ω ^ 2) ∂μ :=
          integral_mono (integrable_exp_catoniInfluence_mul hX c) hdom hle
    _ = 1 + c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ := by
      rw [integral_add h1 (hX2.const_mul (c ^ 2 / 2)),
        integral_add (integrable_const 1) (hXi.const_mul c),
        integral_const, integral_const_mul, integral_const_mul, probReal_univ, one_smul]

/-- **Logarithmic Catoni MGF bound**: for `X ∈ L²(μ)` on a probability space and any `c : ℝ`,
`Real.log (∫ ω, Real.exp (catoniInfluence (c * X ω)) ∂μ) ≤
  c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ`. -/
theorem log_integral_exp_catoniInfluence_mul_le (hX : MemLp X 2 μ) (c : ℝ) :
    Real.log (∫ ω, Real.exp (catoniInfluence (c * X ω)) ∂μ) ≤
      c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have hpos : 0 < ∫ ω, Real.exp (catoniInfluence (c * X ω)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_catoniInfluence_mul hX c)]
    have hsupp : Function.support (fun ω ↦ Real.exp (catoniInfluence (c * X ω))) = univ := by
      ext ω
      simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]
    exact one_pos
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith [integral_exp_catoniInfluence_mul_le hX c]

/-- **Negated-scale exponential Catoni moment bound**: for `X ∈ L²(μ)` on a probability space and
any `c : ℝ`,
`∫ ω, Real.exp (catoniInfluence (-c * X ω)) ∂μ ≤
  1 - c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ`. -/
theorem integral_exp_catoniInfluence_neg_mul_le (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, Real.exp (catoniInfluence (-c * X ω)) ∂μ ≤
      1 - c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have h := integral_exp_catoniInfluence_mul_le hX (-c)
  simpa [neg_mul, neg_sq, sub_eq_add_neg] using h

/-- **Negated-scale logarithmic Catoni MGF bound**: for `X ∈ L²(μ)` on a probability space and any
`c : ℝ`,
`Real.log (∫ ω, Real.exp (catoniInfluence (-c * X ω)) ∂μ) ≤
  -c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ`. -/
theorem log_integral_exp_catoniInfluence_neg_mul_le (hX : MemLp X 2 μ) (c : ℝ) :
    Real.log (∫ ω, Real.exp (catoniInfluence (-c * X ω)) ∂μ) ≤
      -c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have h := log_integral_exp_catoniInfluence_mul_le hX (-c)
  simpa [neg_mul, neg_sq] using h

/-- **Outer-negated exponential Catoni moment bound**: for `X ∈ L²(μ)` on a probability space and
any `c : ℝ`,
`∫ ω, Real.exp (-catoniInfluence (c * X ω)) ∂μ ≤
  1 - c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ`. -/
theorem integral_exp_neg_catoniInfluence_mul_le (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, Real.exp (-catoniInfluence (c * X ω)) ∂μ ≤
      1 - c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have h := integral_exp_catoniInfluence_neg_mul_le hX c
  simpa [neg_mul, catoniInfluence_neg] using h

/-- **Outer-negated logarithmic Catoni MGF bound**: for `X ∈ L²(μ)` on a probability space and any
`c : ℝ`,
`Real.log (∫ ω, Real.exp (-catoniInfluence (c * X ω)) ∂μ) ≤
  -c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ`. -/
theorem log_integral_exp_neg_catoniInfluence_mul_le (hX : MemLp X 2 μ) (c : ℝ) :
    Real.log (∫ ω, Real.exp (-catoniInfluence (c * X ω)) ∂μ) ≤
      -c * ∫ ω, X ω ∂μ + c ^ 2 / 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have h := log_integral_exp_catoniInfluence_neg_mul_le hX c
  simpa [neg_mul, catoniInfluence_neg] using h

private lemma integral_sub_const_sq_eq (hX : MemLp X 2 μ) (θ : ℝ) :
    ∫ ω, (X ω - θ) ^ 2 ∂μ = variance X μ + (∫ ω, X ω ∂μ - θ) ^ 2 := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have h1 : Integrable (fun ω ↦ X ω ^ 2 - 2 * θ * X ω) μ := hX2.sub (hXi.const_mul (2 * θ))
  have hvar : variance X μ = (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 := by
    simpa [Pi.pow_apply] using variance_eq_sub hX
  have hexp : (fun ω ↦ (X ω - θ) ^ 2) = fun ω ↦ (X ω ^ 2 - 2 * θ * X ω) + θ ^ 2 := by
    ext ω
    ring
  rw [hexp, integral_add h1 (integrable_const (θ ^ 2)),
    integral_sub hX2 (hXi.const_mul (2 * θ)), integral_const_mul, integral_const, probReal_univ,
    one_smul, hvar]
  ring

/-- Shifted variance-plus-bias exponential Catoni moment bound around `θ : ℝ`. -/
theorem integral_exp_catoniInfluence_mul_sub_le (hX : MemLp X 2 μ) (c θ : ℝ) :
    ∫ ω, Real.exp (catoniInfluence (c * (X ω - θ))) ∂μ ≤
      1 + c * (∫ ω, X ω ∂μ - θ) +
        c ^ 2 / 2 * (variance X μ + (∫ ω, X ω ∂μ - θ) ^ 2) := by
  have hsub : MemLp (fun ω ↦ X ω - θ) 2 μ := by
    convert hX.sub (memLp_const θ)
  have h := integral_exp_catoniInfluence_mul_le hsub c
  have hmean : ∫ ω, (X ω - θ) ∂μ = ∫ ω, X ω ∂μ - θ := by
    rw [integral_sub (hX.integrable one_le_two) (integrable_const θ), integral_const,
      probReal_univ, one_smul]
  rwa [hmean, integral_sub_const_sq_eq hX θ] at h

/-- Shifted variance-plus-bias logarithmic Catoni MGF bound around `θ : ℝ`. -/
theorem log_integral_exp_catoniInfluence_mul_sub_le (hX : MemLp X 2 μ) (c θ : ℝ) :
    Real.log (∫ ω, Real.exp (catoniInfluence (c * (X ω - θ))) ∂μ) ≤
      c * (∫ ω, X ω ∂μ - θ) +
        c ^ 2 / 2 * (variance X μ + (∫ ω, X ω ∂μ - θ) ^ 2) := by
  have hsub : MemLp (fun ω ↦ X ω - θ) 2 μ := by
    convert hX.sub (memLp_const θ)
  have h := log_integral_exp_catoniInfluence_mul_le hsub c
  have hmean : ∫ ω, (X ω - θ) ∂μ = ∫ ω, X ω ∂μ - θ := by
    rw [integral_sub (hX.integrable one_le_two) (integrable_const θ), integral_const,
      probReal_univ, one_smul]
  rwa [hmean, integral_sub_const_sq_eq hX θ] at h

/-- Shifted variance-plus-bias negated-scale exponential Catoni moment bound around `θ : ℝ`. -/
theorem integral_exp_catoniInfluence_neg_mul_sub_le (hX : MemLp X 2 μ) (c θ : ℝ) :
    ∫ ω, Real.exp (catoniInfluence (-c * (X ω - θ))) ∂μ ≤
      1 - c * (∫ ω, X ω ∂μ - θ) +
        c ^ 2 / 2 * (variance X μ + (∫ ω, X ω ∂μ - θ) ^ 2) := by
  have h := integral_exp_catoniInfluence_mul_sub_le hX (-c) θ
  simpa [neg_mul, neg_sq, sub_eq_add_neg] using h

/-- Shifted variance-plus-bias negated-scale logarithmic Catoni MGF bound around `θ : ℝ`. -/
theorem log_integral_exp_catoniInfluence_neg_mul_sub_le (hX : MemLp X 2 μ) (c θ : ℝ) :
    Real.log (∫ ω, Real.exp (catoniInfluence (-c * (X ω - θ))) ∂μ) ≤
      -c * (∫ ω, X ω ∂μ - θ) +
        c ^ 2 / 2 * (variance X μ + (∫ ω, X ω ∂μ - θ) ^ 2) := by
  have h := log_integral_exp_catoniInfluence_mul_sub_le hX (-c) θ
  simpa [neg_mul, neg_sq] using h

end ProbabilityBounds

section GeneralMeasure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- For `X ∈ L²(μ)`, the truncated variable `ω ↦ catoniInfluence (c * X ω)` belongs to
`L²(μ)`. -/
theorem memLp_catoniInfluence_mul (hX : MemLp X 2 μ) (c : ℝ) :
    MemLp (fun ω ↦ catoniInfluence (c * X ω)) 2 μ := by
  have hae : AEStronglyMeasurable (fun ω ↦ catoniInfluence (c * X ω)) μ :=
    (continuous_catoniInfluence.measurable.comp_aemeasurable
      (hX.aemeasurable.const_mul c)).aestronglyMeasurable
  refine (hX.const_mul c).mono hae (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_catoniInfluence_le (c * X ω)

/-- Expectation approximation error for Catoni's influence function on `L²(μ)`:
`|∫ ω, (c * X ω - catoniInfluence (c * X ω)) ∂μ| ≤
  c ^ 2 / (4 * (1 + Real.sqrt 2)) * ∫ ω, X ω ^ 2 ∂μ`. -/
theorem abs_integral_sub_catoniInfluence_le [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (c : ℝ) :
    |∫ ω, (c * X ω - catoniInfluence (c * X ω)) ∂μ| ≤
      c ^ 2 / (4 * (1 + Real.sqrt 2)) * ∫ ω, X ω ^ 2 ∂μ := by
  have hint_sub : Integrable (fun ω ↦ c * X ω - catoniInfluence (c * X ω)) μ :=
    ((hX.const_mul c).integrable one_le_two).sub
      ((memLp_catoniInfluence_mul hX c).integrable one_le_two)
  have hint_rhs : Integrable (fun ω ↦ (c ^ 2 / (4 * (1 + Real.sqrt 2))) * X ω ^ 2) μ :=
    hX.integrable_sq.const_mul _
  calc
    |∫ ω, (c * X ω - catoniInfluence (c * X ω)) ∂μ|
        ≤ ∫ ω, |c * X ω - catoniInfluence (c * X ω)| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ c * X ω - catoniInfluence (c * X ω))
    _ ≤ ∫ ω, (c ^ 2 / (4 * (1 + Real.sqrt 2))) * X ω ^ 2 ∂μ := by
      refine integral_mono hint_sub.abs hint_rhs fun ω ↦ ?_
      calc
        |c * X ω - catoniInfluence (c * X ω)| ≤ (c * X ω) ^ 2 / (4 * (1 + Real.sqrt 2)) :=
          abs_sub_catoniInfluence_le (c * X ω)
        _ = (c ^ 2 / (4 * (1 + Real.sqrt 2))) * X ω ^ 2 := by ring
    _ = c ^ 2 / (4 * (1 + Real.sqrt 2)) * ∫ ω, X ω ^ 2 ∂μ := integral_const_mul _ _

end GeneralMeasure

/-! ### Quantitative evaluations and sharpness witnesses -/

section Witnesses

/-- Exact evaluation of `catoniInfluence` at `x = 1`: `catoniInfluence 1 = Real.log (5 / 2)`. -/
theorem catoniInfluence_one : catoniInfluence 1 = Real.log (5 / 2) := by
  rw [catoniInfluence_of_nonneg zero_le_one]
  norm_num

/-- Exact evaluation of `catoniInfluence` at `x = -1`:
`catoniInfluence (-1) = -Real.log (5 / 2)`. -/
theorem catoniInfluence_neg_one : catoniInfluence (-1) = -Real.log (5 / 2) := by
  rw [catoniInfluence_neg, catoniInfluence_one]

/-- Exact exponential evaluation at `x = 1`: `Real.exp (catoniInfluence 1) = 5 / 2`, attaining
equality in `exp_catoniInfluence_le`. -/
theorem exp_catoniInfluence_one : Real.exp (catoniInfluence 1) = 5 / 2 := by
  rw [catoniInfluence_one, Real.exp_log (by norm_num)]

/-- Exact exponential evaluation at `x = -1`: `Real.exp (catoniInfluence (-1)) = 2 / 5`. -/
theorem exp_catoniInfluence_neg_one : Real.exp (catoniInfluence (-1)) = 2 / 5 := by
  rw [catoniInfluence_neg_one, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- Exact evaluation of `catoniInfluence` at `x = Real.sqrt 2`:
`catoniInfluence (Real.sqrt 2) = Real.log (2 + Real.sqrt 2)`. -/
theorem catoniInfluence_sqrt_two :
    catoniInfluence (Real.sqrt 2) = Real.log (2 + Real.sqrt 2) := by
  rw [catoniInfluence_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
  ring_nf

/-- Exact exponential evaluation at `x = Real.sqrt 2`:
`Real.exp (catoniInfluence (Real.sqrt 2)) = 2 + Real.sqrt 2`. -/
theorem exp_catoniInfluence_sqrt_two :
    Real.exp (catoniInfluence (Real.sqrt 2)) = 2 + Real.sqrt 2 := by
  rw [catoniInfluence_sqrt_two, Real.exp_log (by positivity)]

/-- Sharpness of the quadratic approximation derivative constant at `x = Real.sqrt 2`:
`deriv (fun t ↦ t - catoniInfluence t) (Real.sqrt 2) = Real.sqrt 2 / (2 * (1 + Real.sqrt 2))`. -/
theorem deriv_sub_catoniInfluence_sqrt_two :
    deriv (fun t : ℝ ↦ t - catoniInfluence t) (Real.sqrt 2) =
      Real.sqrt 2 / (2 * (1 + Real.sqrt 2)) := by
  rw [(hasDerivAt_sub_catoniInfluence (Real.sqrt 2)).deriv,
    abs_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
  have h1 : 1 + Real.sqrt 2 + 2 / 2 = 2 + Real.sqrt 2 := by ring
  rw [h1]
  have hden1 : 2 + Real.sqrt 2 ≠ 0 := by positivity
  have hden2 : 1 + Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hden1, hden2]
  nlinarith [Real.sq_sqrt zero_le_two]

/-- **Quantitative evaluation and sharpness witnesses** at `x = 1` and `x = Real.sqrt 2`:
1. At `x = 1`: `catoniInfluence 1 = Real.log (5 / 2)`, exact equality in
   `exp_catoniInfluence_le 1`, strict separation `exp (catoniInfluence (-1)) = 2 / 5 < 1 / 2`,
   and strict quadratic error bounds `0 < |1 - catoniInfluence 1| < 1 ^ 2 / (4 * (1 + √2))`.
2. At `x = Real.sqrt 2`: `catoniInfluence (√2) = Real.log (2 + √2)`, exact equality in
   `exp_catoniInfluence_le (√2)`, strict quadratic error bounds
   `0 < |√2 - catoniInfluence (√2)| < (√2) ^ 2 / (4 * (1 + √2))`, and exact optimality of the
   derivative constant `1 / (2 * (1 + √2))`: no smaller constant `C < 1 / (2 * (1 + √2))`
   satisfies `deriv (fun t ↦ t - catoniInfluence t) x ≤ C * x` across all `x ≥ 0`. -/
theorem catoniInfluence_sharpness_witnesses :
    catoniInfluence 1 = Real.log (5 / 2) ∧
      Real.exp (catoniInfluence 1) = 1 + 1 + (1 : ℝ) ^ 2 / 2 ∧
      Real.exp (catoniInfluence (-1)) < 1 + (-1 : ℝ) + (-1 : ℝ) ^ 2 / 2 ∧
      0 < |1 - catoniInfluence 1| ∧
      |1 - catoniInfluence 1| < 1 ^ 2 / (4 * (1 + Real.sqrt 2)) ∧
      catoniInfluence (Real.sqrt 2) = Real.log (2 + Real.sqrt 2) ∧
      Real.exp (catoniInfluence (Real.sqrt 2)) = 1 + Real.sqrt 2 + Real.sqrt 2 ^ 2 / 2 ∧
      0 < |Real.sqrt 2 - catoniInfluence (Real.sqrt 2)| ∧
      |Real.sqrt 2 - catoniInfluence (Real.sqrt 2)| <
        Real.sqrt 2 ^ 2 / (4 * (1 + Real.sqrt 2)) ∧
      deriv (fun t : ℝ ↦ t - catoniInfluence t) (Real.sqrt 2) =
        Real.sqrt 2 / (2 * (1 + Real.sqrt 2)) ∧
      ∀ C : ℝ, C < 1 / (2 * (1 + Real.sqrt 2)) →
        ∃ x : ℝ, 0 < x ∧ C * x < deriv (fun t : ℝ ↦ t - catoniInfluence t) x := by
  have hlt1 : catoniInfluence 1 < 1 := by
    have h4 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    have h52 : (5 / 2 : ℝ) < Real.exp 1 := by
      have hs : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) = 8 / 3 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    rw [catoniInfluence_one, ← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) h52
  have hlt2 : catoniInfluence (Real.sqrt 2) < Real.sqrt 2 := by
    have h4 := Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg 2) 4
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hs : ∑ i ∈ Finset.range 4, (Real.sqrt 2) ^ i / (Nat.factorial i : ℝ) =
        2 + 4 / 3 * Real.sqrt 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hcu : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
        calc
          Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
          _ = 2 * Real.sqrt 2 := by rw [hsq]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [zero_add, pow_zero, pow_one, Nat.factorial, Nat.mul_one,
        Nat.succ_eq_add_one, Nat.cast_one, div_one, hsq, hcu]
      ring
    have hgt : 2 + Real.sqrt 2 < Real.exp (Real.sqrt 2) := by linarith
    rw [catoniInfluence_sqrt_two]
    calc
      Real.log (2 + Real.sqrt 2) < Real.log (Real.exp (Real.sqrt 2)) :=
        Real.log_lt_log (by positivity) hgt
      _ = Real.sqrt 2 := Real.log_exp _
  refine ⟨catoniInfluence_one, ?_, ?_, ?_, abs_sub_catoniInfluence_lt one_ne_zero,
    catoniInfluence_sqrt_two, ?_, ?_,
    abs_sub_catoniInfluence_lt (Real.sqrt_pos.mpr zero_lt_two).ne',
    deriv_sub_catoniInfluence_sqrt_two, ?_⟩
  · rw [exp_catoniInfluence_one]
    norm_num
  · rw [exp_catoniInfluence_neg_one]
    norm_num
  · exact abs_pos.mpr (sub_ne_zero.mpr hlt1.ne')
  · rw [exp_catoniInfluence_sqrt_two, Real.sq_sqrt zero_le_two]
    ring
  · exact abs_pos.mpr (sub_ne_zero.mpr hlt2.ne')
  · intro C hC
    refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two, ?_⟩
    rw [deriv_sub_catoniInfluence_sqrt_two, show Real.sqrt 2 / (2 * (1 + Real.sqrt 2)) =
      (1 / (2 * (1 + Real.sqrt 2))) * Real.sqrt 2 by ring]
    exact mul_lt_mul_of_pos_right hC (Real.sqrt_pos.mpr zero_lt_two)

/-- **Nontrivial probability-space witness** for Catoni's moment bounds: on the nontrivial space
`ℝ` equipped with the symmetric Rademacher law `Ber(1, -1, 1 / 2)` and `X = id`, `X ∈ L²(μ)`
with mean `0` and second moment `1`, and at `c = 1` the integral
`∫ x, Real.exp (catoniInfluence (-1 * x)) ∂μ = 29 / 20` is strictly positive and strictly below
the upper bound `1 - 1 * 0 + 1 ^ 2 / 2 * 1 = 3 / 2` (with logarithm `log (29 / 20) < 1 / 2`). -/
theorem exists_nontrivial_catoniInfluence_witness :
    ∃ (μ : Measure ℝ) (X : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ Nontrivial ℝ ∧ MemLp X 2 μ ∧
        ∫ x, X x ∂μ = 0 ∧ ∫ x, X x ^ 2 ∂μ = 1 ∧
        ∫ x, Real.exp (catoniInfluence (-1 * X x)) ∂μ = 29 / 20 ∧
        ∫ x, Real.exp (catoniInfluence (-1 * X x)) ∂μ <
          1 - 1 * ∫ x, X x ∂μ + 1 ^ 2 / 2 * ∫ x, X x ^ 2 ∂μ ∧
        Real.log (∫ x, Real.exp (catoniInfluence (-1 * X x)) ∂μ) <
          -1 * ∫ x, X x ∂μ + 1 ^ 2 / 2 * ∫ x, X x ^ 2 ∂μ := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure ℝ := bernoulliMeasure 1 (-1) p
  have hmem : MemLp (id : ℝ → ℝ) 2 μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_bernoulliMeasure 1 (-1) p fun x ↦ x ^ 2)
  have hmean : ∫ x, id x ∂μ = 0 := by
    rw [integral_bernoulliMeasure]
    simp [p]
    norm_num
  have hsq : ∫ x, id x ^ 2 ∂μ = 1 := by
    rw [integral_bernoulliMeasure]
    simp [p]
  have hint : ∫ x, Real.exp (catoniInfluence (-1 * id x)) ∂μ = 29 / 20 := by
    rw [integral_bernoulliMeasure]
    simp only [id_eq, neg_mul, one_mul, p, smul_eq_mul]
    rw [exp_catoniInfluence_neg_one, neg_neg, exp_catoniInfluence_one]
    norm_num
  refine ⟨μ, id, inferInstance, inferInstance, hmem, hmean, hsq, hint, ?_, ?_⟩
  · rw [hint, hmean, hsq]
    norm_num
  · rw [hint, hmean, hsq]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 29 / 20)
    linarith

end Witnesses

end ProbabilityTheory
