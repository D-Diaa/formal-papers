module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Kaniadakis Deformed Exponential and Logarithm

Theory of the one-parameter Kaniadakis deformed exponential `Real.kappaExp` ($\exp_\kappa$) and
deformed logarithm `Real.kappaLog` ($\ln_\kappa$) for deformation parameter $\kappa \in \mathbb{R}$,
together with their hyperbolic / inverse-hyperbolic representations, order-isomorphism properties,
$C^\infty$ calculus, second-order differential equation, power/multiplicative identities,
integral representation, asymptotic limits, and Taylor series expansion on $(\kappa y)^2 < 1$.

## Main declarations

* `Real.kappaExp`, `Real.kappaExp_def`, `Real.kappaExp_of_ne_zero`, `Real.kappaExp_zero_left`,
  `Real.kappaExp_zero_right`, `Real.kappaExp_pos`, `Real.kappaExp_neg`, `Real.kappaExp_neg_param`,
  `Real.kappaLog`, `Real.kappaLog_def`, `Real.kappaLog_of_ne_zero`, `Real.kappaLog_zero_left`,
  `Real.kappaLog_one`, `Real.kappaLog_inv`, `Real.kappaLog_neg_param`: definitions, special values,
  positivity, reciprocal/reflection identities, and parameter parity.
* `Real.kappaExp_eq_exp_arsinh_div`, `Real.kappaLog_eq_sinh_log_div`, `Real.kappaLog_kappaExp`,
  `Real.kappaExp_kappaLog`, `Real.kappaLog_eq_iff`, `Real.kappaLog_le_iff`,
  `Real.le_kappaLog_iff`, `Real.strictMono_kappaExp`, `Real.strictMonoOn_kappaLog`,
  `Real.range_kappaExp`: hyperbolic representations, mutual invertibility, strict monotonicity,
  and range $(0, \infty)$.
* `Real.hasDerivAt_kappaExp`, `Real.deriv_kappaExp`, `Real.hasDerivAt_deriv_kappaExp`,
  `Real.contDiff_kappaExp`, `Real.continuous_kappaExp`, `Real.measurable_kappaExp`,
  `Real.hasDerivAt_kappaLog`, `Real.deriv_kappaLog`, `Real.hasDerivAt_deriv_kappaLog`,
  `Real.contDiffOn_kappaLog`, `Real.continuousOn_kappaLog`, `Real.measurable_kappaLog`:
  first and second derivatives, smoothness, continuity, and measurability.
* `Real.kappaExp_rpow`, `Real.kappaExp_pow`, `Real.kappaLog_mul`,
  `Real.kappaLog_eq_half_integral`, `Real.kappaExp_le_two_rpow`,
  `Real.tendsto_kappaExp_atTop`, `Real.tendsto_kappaExp_atBot`,
  `Real.tendsto_kappaLog_nhdsGT_zero`, `Real.tendsto_kappaLog_atTop`,
  `Real.tendsto_kappaExp_param_zero`, `Real.tendsto_kappaLog_param_zero`:
  power identities, deformed addition law, symmetric reciprocal integral representation,
  polynomial growth bound, and domain / parameter limits.
* `Real.kappaExpPoly`, `Real.kappaExpPoly_def`, `Real.kappaExpPoly_zero`, `Real.kappaExpPoly_one`,
  `Real.kappaExpPoly_two`, `Real.kappaExpPoly_add_two`, `Real.iteratedDeriv_kappaExp_zero`,
  `Real.hasSum_kappaExp`: Kaniadakis Taylor polynomials, iterated derivatives at $0$, and
  convergent power series on $\{(\kappa, y) : (\kappa y)^2 < 1\}$.
* `Real.kappaLog_one_two`, `Real.kappaExp_one_three_fourths`, `Real.not_kappaLog_mul_neg`:
  concrete evaluations and a negative-domain counterexample.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology ContDiff

namespace Real

/-! ### Definitions and basic algebraic API -/

private lemma one_add_sq_mul_sq_pos (κ y : ℝ) : 0 < 1 + κ ^ 2 * y ^ 2 := by
  positivity

private lemma sqrt_one_add_sq_add_pos (κ y : ℝ) : 0 < √(1 + κ ^ 2 * y ^ 2) + κ * y := by
  have hsq : (κ * y) ^ 2 < √(1 + κ ^ 2 * y ^ 2) ^ 2 := by
    rw [sq_sqrt (one_add_sq_mul_sq_pos κ y).le]
    linarith [sq_nonneg (κ * y)]
  have habs := abs_lt_of_sq_lt_sq' hsq (sqrt_nonneg _)
  linarith [habs.1]

/-- Kaniadakis deformed exponential `exp_κ(y)`, equal to `exp y` when `κ = 0` and
`(√(1 + κ ^ 2 * y ^ 2) + κ * y) ^ (1 / κ)` when `κ ≠ 0`. -/
def kappaExp (κ y : ℝ) : ℝ :=
  if κ = 0 then Real.exp y else (√(1 + κ ^ 2 * y ^ 2) + κ * y) ^ (1 / κ)

/-- Unfolding formula for `Real.kappaExp`. -/
theorem kappaExp_def (κ y : ℝ) :
    kappaExp κ y = if κ = 0 then Real.exp y else (√(1 + κ ^ 2 * y ^ 2) + κ * y) ^ (1 / κ) := by
  rfl

/-- Evaluation of `Real.kappaExp` for nonzero deformation parameter `κ ≠ 0`. -/
theorem kappaExp_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) :
    kappaExp κ y = (√(1 + κ ^ 2 * y ^ 2) + κ * y) ^ (1 / κ) := by
  rw [kappaExp_def, ite_eq_right_iff]
  exact fun h ↦ (hκ h).elim

/-- At `κ = 0`, `Real.kappaExp 0 y` reduces to `Real.exp y`. -/
@[simp, grind =]
theorem kappaExp_zero_left (y : ℝ) : kappaExp 0 y = Real.exp y := by
  rw [kappaExp_def, ite_eq_left_iff]
  exact fun h ↦ (h rfl).elim

/-- At `y = 0`, `Real.kappaExp κ 0 = 1` for every `κ : ℝ`. -/
@[simp, grind =]
theorem kappaExp_zero_right (κ : ℝ) : kappaExp κ 0 = 1 := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kappaExp_of_ne_zero hκ]

/-- Kaniadakis deformed logarithm `ln_κ(x)`, equal to `log x` when `κ = 0` and
`(x ^ κ - x ^ (-κ)) / (2 * κ)` when `κ ≠ 0`. -/
def kappaLog (κ x : ℝ) : ℝ :=
  if κ = 0 then Real.log x else (x ^ κ - x ^ (-κ)) / (2 * κ)

/-- Unfolding formula for `Real.kappaLog`. -/
theorem kappaLog_def (κ x : ℝ) :
    kappaLog κ x = if κ = 0 then Real.log x else (x ^ κ - x ^ (-κ)) / (2 * κ) := by
  rfl

/-- Evaluation of `Real.kappaLog` for nonzero deformation parameter `κ ≠ 0`. -/
theorem kappaLog_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    kappaLog κ x = (x ^ κ - x ^ (-κ)) / (2 * κ) := by
  rw [kappaLog_def, ite_eq_right_iff]
  exact fun h ↦ (hκ h).elim

/-- At `κ = 0`, `Real.kappaLog 0 x` reduces to `Real.log x`. -/
@[simp, grind =]
theorem kappaLog_zero_left (x : ℝ) : kappaLog 0 x = Real.log x := by
  rw [kappaLog_def, ite_eq_left_iff]
  exact fun h ↦ (h rfl).elim

/-- At `x = 1`, `Real.kappaLog κ 1 = 0` for every `κ : ℝ`. -/
@[simp, grind =]
theorem kappaLog_one (κ : ℝ) : kappaLog κ 1 = 0 := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · simp [kappaLog_of_ne_zero hκ]

/-- Hyperbolic inverse-sine representation of `Real.kappaExp` for `κ ≠ 0`. -/
theorem kappaExp_eq_exp_arsinh_div {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) :
    kappaExp κ y = Real.exp (Real.arsinh (κ * y) / κ) := by
  rw [kappaExp_of_ne_zero hκ, rpow_def_of_pos (sqrt_one_add_sq_add_pos κ y)]
  have hlog : Real.log (√(1 + κ ^ 2 * y ^ 2) + κ * y) = Real.arsinh (κ * y) := by
    have hsq : κ ^ 2 * y ^ 2 = (κ * y) ^ 2 := by ring
    rw [hsq, add_comm (√(1 + (κ * y) ^ 2)) (κ * y), ← exp_arsinh, log_exp]
  rw [hlog, mul_one_div]

/-- Hyperbolic sine representation of `Real.kappaLog` for `κ ≠ 0` and `0 < x`. -/
theorem kappaLog_eq_sinh_log_div {κ : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 < x) :
    kappaLog κ x = Real.sinh (κ * Real.log x) / κ := by
  rw [kappaLog_of_ne_zero hκ, rpow_def_of_pos hx, rpow_def_of_pos hx, sinh_eq]
  have h1 : Real.log x * κ = κ * Real.log x := mul_comm _ _
  have h2 : Real.log x * (-κ) = -(κ * Real.log x) := by ring
  rw [h1, h2]
  ring

/-- `Real.kappaExp κ y` is strictly positive for all `κ, y : ℝ`. -/
theorem kappaExp_pos (κ y : ℝ) : 0 < kappaExp κ y := by
  by_cases hκ : κ = 0
  · simp [hκ, exp_pos]
  · rw [kappaExp_eq_exp_arsinh_div hκ]
    exact exp_pos _

/-- Reciprocal identity `kappaExp κ (-y) = (kappaExp κ y)⁻¹`. -/
theorem kappaExp_neg (κ y : ℝ) : kappaExp κ (-y) = (kappaExp κ y)⁻¹ := by
  by_cases hκ : κ = 0
  · simp [hκ, exp_neg]
  · rw [kappaExp_eq_exp_arsinh_div hκ, kappaExp_eq_exp_arsinh_div hκ, mul_neg, arsinh_neg,
      neg_div, exp_neg]

/-- Parameter parity `kappaExp (-κ) y = kappaExp κ y`. -/
theorem kappaExp_neg_param (κ y : ℝ) : kappaExp (-κ) y = kappaExp κ y := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · have hκ' : -κ ≠ 0 := neg_ne_zero.mpr hκ
    rw [kappaExp_eq_exp_arsinh_div hκ', kappaExp_eq_exp_arsinh_div hκ, neg_mul, arsinh_neg,
      neg_div_neg_eq]

/-- Reciprocal identity `kappaLog κ x⁻¹ = -kappaLog κ x` for `0 < x`. -/
theorem kappaLog_inv (κ : ℝ) {x : ℝ} (hx : 0 < x) : kappaLog κ x⁻¹ = -kappaLog κ x := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · rw [kappaLog_of_ne_zero hκ, kappaLog_of_ne_zero hκ, inv_rpow hx.le, inv_rpow hx.le,
      ← rpow_neg hx.le, ← rpow_neg hx.le, neg_neg]
    ring

/-- Parameter parity `kappaLog (-κ) x = kappaLog κ x` for all `κ, x : ℝ`. -/
theorem kappaLog_neg_param (κ x : ℝ) : kappaLog (-κ) x = kappaLog κ x := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · have hκ' : -κ ≠ 0 := neg_ne_zero.mpr hκ
    rw [kappaLog_of_ne_zero hκ', kappaLog_of_ne_zero hκ, neg_neg]
    ring

/-! ### Mutual invertibility, order equivalences, monotonicity, and range -/

/-- Left-inverse identity `kappaLog κ (kappaExp κ y) = y` for all `κ, y : ℝ`. -/
@[simp, grind =]
theorem kappaLog_kappaExp (κ y : ℝ) : kappaLog κ (kappaExp κ y) = y := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · rw [kappaLog_eq_sinh_log_div hκ (kappaExp_pos κ y), kappaExp_eq_exp_arsinh_div hκ, log_exp,
      mul_div_cancel₀ _ hκ, sinh_arsinh, mul_div_cancel_left₀ _ hκ]

/-- Right-inverse identity `kappaExp κ (kappaLog κ x) = x` for `0 < x`. -/
@[simp, grind =]
theorem kappaExp_kappaLog (κ : ℝ) {x : ℝ} (hx : 0 < x) : kappaExp κ (kappaLog κ x) = x := by
  by_cases hκ : κ = 0
  · simp [hκ, exp_log hx]
  · rw [kappaExp_eq_exp_arsinh_div hκ, kappaLog_eq_sinh_log_div hκ hx, mul_div_cancel₀ _ hκ,
      arsinh_sinh, mul_div_cancel_left₀ _ hκ, exp_log hx]

private lemma strictMono_kappaExp_pos {κ : ℝ} (hκ : 0 < κ) : StrictMono (kappaExp κ) := by
  intro a b hab
  rw [kappaExp_eq_exp_arsinh_div hκ.ne', kappaExp_eq_exp_arsinh_div hκ.ne']
  exact exp_lt_exp.mpr
    (div_lt_div_of_pos_right (arsinh_strictMono (mul_lt_mul_of_pos_left hab hκ)) hκ)

/-- `Real.kappaExp κ` is strictly increasing on `ℝ` for every `κ : ℝ`. -/
theorem strictMono_kappaExp (κ : ℝ) : StrictMono (kappaExp κ) := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have heq : kappaExp κ = kappaExp (-κ) := funext fun y ↦ (kappaExp_neg_param κ y).symm
    rw [heq]
    exact strictMono_kappaExp_pos (neg_pos.mpr hκ)
  · intro a b hab
    simpa using exp_lt_exp.mpr hab
  · exact strictMono_kappaExp_pos hκ

private lemma strictMonoOn_kappaLog_pos {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (kappaLog κ) (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [kappaLog_eq_sinh_log_div hκ.ne' ha, kappaLog_eq_sinh_log_div hκ.ne' hb]
  exact div_lt_div_of_pos_right
    (sinh_strictMono (mul_lt_mul_of_pos_left (log_lt_log ha hab) hκ)) hκ

/-- `Real.kappaLog κ` is strictly increasing on `(0, ∞)` for every `κ : ℝ`. -/
theorem strictMonoOn_kappaLog (κ : ℝ) : StrictMonoOn (kappaLog κ) (Set.Ioi 0) := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · intro a ha b hb hab
    rw [← kappaLog_neg_param κ a, ← kappaLog_neg_param κ b]
    exact strictMonoOn_kappaLog_pos (neg_pos.mpr hκ) ha hb hab
  · intro a ha b hb hab
    simpa using log_lt_log ha hab
  · exact strictMonoOn_kappaLog_pos hκ

/-- Equation equivalence `kappaLog κ x = y ↔ kappaExp κ y = x` for `0 < x`. -/
theorem kappaLog_eq_iff (κ : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    kappaLog κ x = y ↔ kappaExp κ y = x := by
  constructor
  · rintro rfl
    exact kappaExp_kappaLog κ hx
  · rintro rfl
    exact kappaLog_kappaExp κ y

/-- Order equivalence `kappaLog κ x ≤ y ↔ x ≤ kappaExp κ y` for `0 < x`. -/
theorem kappaLog_le_iff (κ : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    kappaLog κ x ≤ y ↔ x ≤ kappaExp κ y := by
  rw [← (strictMono_kappaExp κ).le_iff_le, kappaExp_kappaLog κ hx]

/-- Order equivalence `y ≤ kappaLog κ x ↔ kappaExp κ y ≤ x` for `0 < x`. -/
theorem le_kappaLog_iff (κ : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    y ≤ kappaLog κ x ↔ kappaExp κ y ≤ x := by
  rw [← (strictMono_kappaExp κ).le_iff_le, kappaExp_kappaLog κ hx]

/-- The range of `Real.kappaExp κ` is `(0, ∞)` for every `κ : ℝ`. -/
theorem range_kappaExp (κ : ℝ) : Set.range (kappaExp κ) = Set.Ioi 0 :=
  Set.ext fun x ↦
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ kappaExp_pos κ y, fun hx ↦ ⟨kappaLog κ x, kappaExp_kappaLog κ hx⟩⟩

/-! ### Derivatives, smoothness, continuity, and measurability -/

/-- First derivative of `Real.kappaExp κ`: `d/dy exp_κ(y) = exp_κ(y) / √(1 + κ ^ 2 * y ^ 2)`. -/
theorem hasDerivAt_kappaExp (κ y : ℝ) :
    HasDerivAt (kappaExp κ) (kappaExp κ y / √(1 + κ ^ 2 * y ^ 2)) y := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : kappaExp 0 = Real.exp := funext kappaExp_zero_left
    simpa [hfun] using hasDerivAt_exp y
  · have hfun : kappaExp κ = fun t ↦ Real.exp (Real.arsinh (κ * t) / κ) :=
      funext (kappaExp_eq_exp_arsinh_div hκ)
    rw [hfun]
    have hlin : HasDerivAt (fun t ↦ κ * t) κ y := by
      simpa using (hasDerivAt_id' y).const_mul κ
    have hars : HasDerivAt (fun t ↦ Real.arsinh (κ * t) / κ)
        ((√(1 + (κ * y) ^ 2))⁻¹ * κ / κ) y :=
      (hlin.arsinh).div_const κ
    refine (hars.exp).congr_deriv ?_
    dsimp only
    have hsq : 1 + (κ * y) ^ 2 = 1 + κ ^ 2 * y ^ 2 := by ring
    rw [hsq, mul_div_cancel_right₀ _ hκ, ← div_eq_mul_inv]

/-- Evaluation of `deriv (Real.kappaExp κ) y`. -/
theorem deriv_kappaExp (κ y : ℝ) :
    deriv (kappaExp κ) y = kappaExp κ y / √(1 + κ ^ 2 * y ^ 2) :=
  (hasDerivAt_kappaExp κ y).deriv

/-- Derivative of `t ↦ kappaExp κ t / √(1 + κ ^ 2 * t ^ 2)`, giving the second derivative of
`Real.kappaExp κ`. -/
theorem hasDerivAt_deriv_kappaExp (κ y : ℝ) :
    HasDerivAt (fun t ↦ kappaExp κ t / √(1 + κ ^ 2 * t ^ 2))
      (kappaExp κ y * (√(1 + κ ^ 2 * y ^ 2) - κ ^ 2 * y) /
        (1 + κ ^ 2 * y ^ 2) ^ ((3 : ℝ) / 2)) y := by
  have hpos : 0 < 1 + κ ^ 2 * y ^ 2 := one_add_sq_mul_sq_pos κ y
  have hrpos : 0 < √(1 + κ ^ 2 * y ^ 2) := sqrt_pos.mpr hpos
  have hrad : HasDerivAt (fun t ↦ 1 + κ ^ 2 * t ^ 2) (2 * κ ^ 2 * y) y := by
    refine (((hasDerivAt_pow 2 y).const_mul (κ ^ 2)).const_add 1).congr_deriv ?_
    simp
    ring
  have hsqrt : HasDerivAt (fun t ↦ √(1 + κ ^ 2 * t ^ 2))
      (2 * κ ^ 2 * y / (2 * √(1 + κ ^ 2 * y ^ 2))) y := by
    refine ((hasDerivAt_sqrt hpos.ne').comp y hrad).congr_deriv ?_
    ring
  refine ((hasDerivAt_kappaExp κ y).div hsqrt hrpos.ne').congr_deriv ?_
  have hcube : (1 + κ ^ 2 * y ^ 2) ^ ((3 : ℝ) / 2) = √(1 + κ ^ 2 * y ^ 2) ^ 3 := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, rpow_mul hpos.le,
      ← sqrt_eq_rpow, rpow_natCast]
  rw [hcube]
  have hsq : √(1 + κ ^ 2 * y ^ 2) ^ 2 = 1 + κ ^ 2 * y ^ 2 := sq_sqrt hpos.le
  field_simp [hrpos.ne']

private lemma contDiff_kappaExp_withTop (κ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (kappaExp κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    rw [show kappaExp 0 = Real.exp from funext kappaExp_zero_left]
    exact contDiff_exp
  · rw [show kappaExp κ = fun t ↦ Real.exp (Real.arsinh (κ * t) / κ) from
      funext (kappaExp_eq_exp_arsinh_div hκ)]
    have hid : ContDiff ℝ n (fun t : ℝ ↦ t) := contDiff_id
    have hars : ContDiff ℝ n (fun t : ℝ ↦ Real.arsinh (κ * t)) :=
      (contDiff_arsinh (n := n)).comp ((contDiff_const (c := κ)).mul hid)
    exact (contDiff_exp (n := n)).comp (hars.div_const κ)

/-- `Real.kappaExp κ` is `C^∞`-smooth on `ℝ` for every `κ : ℝ`. -/
theorem contDiff_kappaExp (κ : ℝ) : ContDiff ℝ ∞ (kappaExp κ) :=
  contDiff_kappaExp_withTop κ ∞

/-- `Real.kappaExp κ` is continuous on `ℝ` for every `κ : ℝ`. -/
@[fun_prop]
theorem continuous_kappaExp (κ : ℝ) : Continuous (kappaExp κ) :=
  (contDiff_kappaExp κ).continuous

/-- `Real.kappaExp κ` is measurable for every `κ : ℝ`. -/
@[fun_prop]
theorem measurable_kappaExp (κ : ℝ) : Measurable (kappaExp κ) :=
  (continuous_kappaExp κ).measurable

/-- First derivative of `Real.kappaLog κ` at `0 < x`. -/
theorem hasDerivAt_kappaLog (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kappaLog κ) ((x ^ κ + x ^ (-κ)) / (2 * x)) x := by
  by_cases hκ : κ = 0
  · subst hκ
    rw [show kappaLog 0 = Real.log from funext kappaLog_zero_left]
    refine (hasDerivAt_log hx.ne').congr_deriv ?_
    simp [two_mul]
    ring
  · rw [show kappaLog κ = fun t ↦ (t ^ κ - t ^ (-κ)) / (2 * κ) from
      funext (kappaLog_of_ne_zero hκ)]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ κ) (κ * x ^ (κ - 1)) x :=
      hasDerivAt_rpow_const (Or.inl hx.ne')
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (-κ)) ((-κ) * x ^ (-κ - 1)) x :=
      hasDerivAt_rpow_const (Or.inl hx.ne')
    refine ((h1.sub h2).div_const (2 * κ)).congr_deriv ?_
    rw [rpow_sub hx, rpow_sub hx, rpow_one]
    field_simp [hx.ne', hκ]
    ring

/-- Evaluation of `deriv (Real.kappaLog κ) x` for `0 < x`. -/
theorem deriv_kappaLog (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kappaLog κ) x = (x ^ κ + x ^ (-κ)) / (2 * x) :=
  (hasDerivAt_kappaLog κ hx).deriv

/-- Derivative of `t ↦ (t ^ κ + t ^ (-κ)) / (2 * t)` at `0 < x`, giving the second derivative
of `Real.kappaLog κ`. -/
theorem hasDerivAt_deriv_kappaLog (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ (t ^ κ + t ^ (-κ)) / (2 * t))
      (((κ - 1) * x ^ κ - (κ + 1) * x ^ (-κ)) / (2 * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ κ) (κ * x ^ (κ - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (-κ)) ((-κ) * x ^ (-κ - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx.ne')
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul 2
  refine ((h1.add h2).div hden (by positivity)).congr_deriv ?_
  simp only [Pi.add_apply]
  rw [rpow_sub hx, rpow_sub hx, rpow_one]
  field_simp [hx.ne']
  ring

/-- `Real.kappaLog κ` is `C^∞`-smooth on `(0, ∞)` for every `κ : ℝ`. -/
theorem contDiffOn_kappaLog (κ : ℝ) : ContDiffOn ℝ ∞ (kappaLog κ) (Set.Ioi 0) := by
  by_cases hκ : κ = 0
  · subst hκ
    rw [show kappaLog 0 = Real.log from funext kappaLog_zero_left]
    exact contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx
  · rw [show kappaLog κ = fun t ↦ (t ^ κ - t ^ (-κ)) / (2 * κ) from
      funext (kappaLog_of_ne_zero hκ)]
    intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    exact (((contDiffAt_rpow_const_of_ne hx').sub
      (contDiffAt_rpow_const_of_ne hx')).div_const (2 * κ)).contDiffWithinAt

/-- `Real.kappaLog κ` is continuous on `(0, ∞)` for every `κ : ℝ`. -/
theorem continuousOn_kappaLog (κ : ℝ) : ContinuousOn (kappaLog κ) (Set.Ioi 0) :=
  (contDiffOn_kappaLog κ).continuousOn

/-- `Real.kappaLog κ` is measurable on `ℝ` for every `κ : ℝ`. -/
@[fun_prop]
theorem measurable_kappaLog (κ : ℝ) : Measurable (kappaLog κ) := by
  by_cases hκ : κ = 0
  · subst hκ
    rw [show kappaLog 0 = Real.log from funext kappaLog_zero_left]
    exact measurable_log
  · rw [show kappaLog κ = fun t ↦ (t ^ κ - t ^ (-κ)) / (2 * κ) from
      funext (kappaLog_of_ne_zero hκ)]
    exact ((measurable_id.pow_const κ).sub (measurable_id.pow_const (-κ))).div_const (2 * κ)

/-! ### Algebraic identities, integral representation, growth, and limits -/

/-- Real power law `(kappaExp κ y) ^ r = kappaExp (κ / r) (r * y)` for `r ≠ 0`. -/
theorem kappaExp_rpow (κ : ℝ) {r : ℝ} (hr : r ≠ 0) (y : ℝ) :
    kappaExp κ y ^ r = kappaExp (κ / r) (r * y) := by
  by_cases hκ : κ = 0
  · subst hκ
    rw [zero_div, kappaExp_zero_left, kappaExp_zero_left, ← exp_mul, mul_comm y r]
  · have hkr : κ / r ≠ 0 := div_ne_zero hκ hr
    rw [kappaExp_eq_exp_arsinh_div hκ, kappaExp_eq_exp_arsinh_div hkr, ← exp_mul]
    congr 1
    rw [show κ / r * (r * y) = κ * y by field_simp [hr]]
    field_simp [hκ, hr]

/-- Natural power law `(kappaExp κ y) ^ n = kappaExp (κ / n) (n * y)` for `n ≠ 0`. -/
theorem kappaExp_pow (κ : ℝ) {n : ℕ} (hn : n ≠ 0) (y : ℝ) :
    kappaExp κ y ^ n = kappaExp (κ / n) (n * y) := by
  rw [← rpow_natCast]
  exact kappaExp_rpow κ (Nat.cast_ne_zero.mpr hn) y

private lemma sqrt_one_add_sq_mul_sinh_div (κ u : ℝ) (hκ : κ ≠ 0) :
    √(1 + κ ^ 2 * (Real.sinh u / κ) ^ 2) = Real.cosh u := by
  have h1 : 1 + κ ^ 2 * (Real.sinh u / κ) ^ 2 = Real.cosh u ^ 2 := by
    have hcs := cosh_sq_sub_sinh_sq u
    field_simp [hκ]
    linarith
  rw [h1, sqrt_sq (cosh_pos u).le]

/-- Deformed multiplicative addition law for `Real.kappaLog` on `(0, ∞)`. -/
theorem kappaLog_mul (κ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    kappaLog κ (x * y) =
      kappaLog κ x * √(1 + κ ^ 2 * kappaLog κ y ^ 2) +
        kappaLog κ y * √(1 + κ ^ 2 * kappaLog κ x ^ 2) := by
  by_cases hκ : κ = 0
  · simp [hκ, log_mul hx.ne' hy.ne']
  · rw [kappaLog_eq_sinh_log_div hκ (mul_pos hx hy), kappaLog_eq_sinh_log_div hκ hx,
      kappaLog_eq_sinh_log_div hκ hy, log_mul hx.ne' hy.ne', mul_add, sinh_add,
      sqrt_one_add_sq_mul_sinh_div κ _ hκ, sqrt_one_add_sq_mul_sinh_div κ _ hκ]
    ring

/-- Symmetric integral representation `kappaLog κ x = (1 / 2) * ∫ t in x⁻¹..x, t ^ (-κ - 1)`
for `0 < x`. -/
theorem kappaLog_eq_half_integral (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kappaLog κ x = (1 / 2) * ∫ t in x⁻¹..x, t ^ (-κ - 1) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc x⁻¹ x := by
    intro hmem
    exact (lt_min (inv_pos.mpr hx) hx).not_ge hmem.1
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : (fun t : ℝ ↦ t ^ (-(0 : ℝ) - 1)) = fun t : ℝ ↦ t⁻¹ := by
      ext t
      rw [neg_zero, zero_sub, rpow_neg_one]
    rw [kappaLog_zero_left, hfun, _root_.integral_inv hzero, div_inv_eq_mul, ← sq,
      log_pow, Nat.cast_ofNat]
    ring
  · have hne : -κ - 1 ≠ -1 := fun h ↦ hκ (by linarith)
    rw [kappaLog_of_ne_zero hκ, _root_.integral_rpow (Or.inr ⟨hne, hzero⟩)]
    have hexp : -κ - 1 + 1 = -κ := by ring
    rw [hexp, inv_rpow hx.le, ← rpow_neg hx.le, neg_neg]
    ring

/-- Polynomial upper bound `kappaExp κ y ≤ 2 ^ (1 / κ) * (1 + κ ^ 2 * y ^ 2) ^ (1 / (2 * κ))`
for `0 < κ`. -/
theorem kappaExp_le_two_rpow {κ : ℝ} (hκ : 0 < κ) (y : ℝ) :
    kappaExp κ y ≤ 2 ^ (1 / κ) * (1 + κ ^ 2 * y ^ 2) ^ (1 / (2 * κ)) := by
  rw [kappaExp_of_ne_zero hκ.ne']
  have hpos : 0 < 1 + κ ^ 2 * y ^ 2 := one_add_sq_mul_sq_pos κ y
  have hle : √(1 + κ ^ 2 * y ^ 2) + κ * y ≤ 2 * √(1 + κ ^ 2 * y ^ 2) := by
    have hsq : (κ * y) ^ 2 ≤ √(1 + κ ^ 2 * y ^ 2) ^ 2 := by
      rw [sq_sqrt hpos.le]
      linarith [sq_nonneg (κ * y)]
    have habs := abs_le_of_sq_le_sq' hsq (sqrt_nonneg _)
    linarith [habs.2]
  calc
    (√(1 + κ ^ 2 * y ^ 2) + κ * y) ^ (1 / κ)
      ≤ (2 * √(1 + κ ^ 2 * y ^ 2)) ^ (1 / κ) :=
        rpow_le_rpow (sqrt_one_add_sq_add_pos κ y).le hle (by positivity)
    _ = 2 ^ (1 / κ) * √(1 + κ ^ 2 * y ^ 2) ^ (1 / κ) :=
        mul_rpow (by positivity) (sqrt_nonneg _)
    _ = 2 ^ (1 / κ) * (1 + κ ^ 2 * y ^ 2) ^ (1 / (2 * κ)) := by
        rw [sqrt_eq_rpow, ← rpow_mul hpos.le]
        congr 2
        ring

private lemma tendsto_arsinh_atTop : Tendsto Real.arsinh atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦
    ⟨Real.sinh M, fun _ hx ↦ (arsinh_sinh M ▸ arsinh_le_arsinh.mpr hx)⟩

private lemma tendsto_arsinh_atBot : Tendsto Real.arsinh atBot atBot :=
  tendsto_atBot_atBot.mpr fun M ↦
    ⟨Real.sinh M, fun _ hx ↦ (arsinh_sinh M ▸ arsinh_le_arsinh.mpr hx)⟩

private lemma tendsto_kappaExp_atTop_pos {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (kappaExp κ) atTop atTop := by
  rw [show kappaExp κ = fun y ↦ Real.exp (Real.arsinh (κ * y) / κ) from
    funext (kappaExp_eq_exp_arsinh_div hκ.ne')]
  refine tendsto_exp_atTop.comp ?_
  exact (tendsto_arsinh_atTop.comp (tendsto_id.const_mul_atTop hκ)).atTop_div_const hκ

/-- Asymptotic limit `kappaExp κ y → +∞` as `y → +∞`. -/
theorem tendsto_kappaExp_atTop (κ : ℝ) : Tendsto (kappaExp κ) atTop atTop := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have heq : kappaExp κ = kappaExp (-κ) := funext fun y ↦ (kappaExp_neg_param κ y).symm
    rw [heq]
    exact tendsto_kappaExp_atTop_pos (neg_pos.mpr hκ)
  · rw [show kappaExp 0 = Real.exp from funext kappaExp_zero_left]
    exact tendsto_exp_atTop
  · exact tendsto_kappaExp_atTop_pos hκ

private lemma tendsto_kappaExp_atBot_pos {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (kappaExp κ) atBot (𝓝 0) := by
  rw [show kappaExp κ = fun y ↦ Real.exp (Real.arsinh (κ * y) / κ) from
    funext (kappaExp_eq_exp_arsinh_div hκ.ne')]
  refine tendsto_exp_atBot.comp ?_
  exact (tendsto_arsinh_atBot.comp (tendsto_id.const_mul_atBot hκ)).atBot_div_const hκ

/-- Asymptotic limit `kappaExp κ y → 0` as `y → -∞`. -/
theorem tendsto_kappaExp_atBot (κ : ℝ) : Tendsto (kappaExp κ) atBot (𝓝 0) := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have heq : kappaExp κ = kappaExp (-κ) := funext fun y ↦ (kappaExp_neg_param κ y).symm
    rw [heq]
    exact tendsto_kappaExp_atBot_pos (neg_pos.mpr hκ)
  · rw [show kappaExp 0 = Real.exp from funext kappaExp_zero_left]
    exact tendsto_exp_atBot
  · exact tendsto_kappaExp_atBot_pos hκ

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ ⟨Real.arsinh M, fun _ hx ↦ (sinh_arsinh M ▸ sinh_le_sinh.mpr hx)⟩

private lemma tendsto_sinh_atBot : Tendsto Real.sinh atBot atBot :=
  tendsto_atBot_atBot.mpr fun M ↦ ⟨Real.arsinh M, fun _ hx ↦ (sinh_arsinh M ▸ sinh_le_sinh.mpr hx)⟩

private lemma tendsto_kappaLog_nhdsGT_zero_pos {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (kappaLog κ) (𝓝[>] 0) atBot := by
  have hev : kappaLog κ =ᶠ[𝓝[>] 0] fun x ↦ Real.sinh (κ * Real.log x) / κ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact kappaLog_eq_sinh_log_div hκ.ne' hx
  refine Tendsto.congr' hev.symm ?_
  exact (tendsto_sinh_atBot.comp (tendsto_log_nhdsGT_zero.const_mul_atBot hκ)).atBot_div_const hκ

/-- Boundary limit `kappaLog κ x → -∞` as `x → 0⁺`. -/
theorem tendsto_kappaLog_nhdsGT_zero (κ : ℝ) : Tendsto (kappaLog κ) (𝓝[>] 0) atBot := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have heq : kappaLog κ = kappaLog (-κ) := funext fun x ↦ (kappaLog_neg_param κ x).symm
    rw [heq]
    exact tendsto_kappaLog_nhdsGT_zero_pos (neg_pos.mpr hκ)
  · rw [show kappaLog 0 = Real.log from funext kappaLog_zero_left]
    exact tendsto_log_nhdsGT_zero
  · exact tendsto_kappaLog_nhdsGT_zero_pos hκ

private lemma tendsto_kappaLog_atTop_pos {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (kappaLog κ) atTop atTop := by
  have hev : kappaLog κ =ᶠ[atTop] fun x ↦ Real.sinh (κ * Real.log x) / κ := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact kappaLog_eq_sinh_log_div hκ.ne' hx
  refine Tendsto.congr' hev.symm ?_
  exact (tendsto_sinh_atTop.comp (tendsto_log_atTop.const_mul_atTop hκ)).atTop_div_const hκ

/-- Asymptotic limit `kappaLog κ x → +∞` as `x → +∞`. -/
theorem tendsto_kappaLog_atTop (κ : ℝ) : Tendsto (kappaLog κ) atTop atTop := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have heq : kappaLog κ = kappaLog (-κ) := funext fun x ↦ (kappaLog_neg_param κ x).symm
    rw [heq]
    exact tendsto_kappaLog_atTop_pos (neg_pos.mpr hκ)
  · rw [show kappaLog 0 = Real.log from funext kappaLog_zero_left]
    exact tendsto_log_atTop
  · exact tendsto_kappaLog_atTop_pos hκ

private lemma tendsto_nhds_of_tendsto_nhdsWithin_ne {g : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto g (𝓝[≠] 0) (𝓝 L)) (hzero : g 0 = L) :
    Tendsto g (𝓝 0) (𝓝 L) := by
  rw [tendsto_def]
  intro s hs
  have hne : ∀ᶠ κ in 𝓝[≠] 0, g κ ∈ s := hlim hs
  rw [eventually_nhdsWithin_iff] at hne
  filter_upwards [hne] with κ hκ
  rcases eq_or_ne κ 0 with rfl | h0
  · rw [Set.mem_preimage, hzero]
    exact mem_of_mem_nhds hs
  · exact hκ h0

/-- Classical exponential limit `kappaExp κ y → exp y` as `κ → 0`. -/
theorem tendsto_kappaExp_param_zero (y : ℝ) :
    Tendsto (fun κ ↦ kappaExp κ y) (𝓝 0) (𝓝 (Real.exp y)) := by
  let g : ℝ → ℝ := fun κ ↦ if κ = 0 then y else Real.arsinh (κ * y) / κ
  have hderiv : HasDerivAt (fun κ ↦ Real.arsinh (κ * y)) y 0 := by
    have hmul : HasDerivAt (fun κ ↦ κ * y) y 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const y
    simpa using hmul.arsinh
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hgne : Tendsto g (𝓝[≠] 0) (𝓝 y) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ ≠ 0)
    simp [g, hκ, smul_eq_mul, div_eq_inv_mul]
  have hg : Tendsto g (𝓝 0) (𝓝 y) :=
    tendsto_nhds_of_tendsto_nhdsWithin_ne hgne (by simp [g])
  have heq : (fun κ ↦ kappaExp κ y) = fun κ ↦ Real.exp (g κ) := by
    ext κ
    by_cases hκ : κ = 0
    · simp [g, hκ]
    · simp [g, hκ, kappaExp_eq_exp_arsinh_div hκ]
  rw [heq]
  exact hg.rexp

/-- Classical logarithm limit `kappaLog κ x → log x` as `κ → 0` for `0 < x`. -/
theorem tendsto_kappaLog_param_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun κ ↦ kappaLog κ x) (𝓝 0) (𝓝 (Real.log x)) := by
  have hderiv : HasDerivAt (fun κ ↦ Real.sinh (κ * Real.log x)) (Real.log x) 0 := by
    have hmul : HasDerivAt (fun κ ↦ κ * Real.log x) (Real.log x) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (Real.log x)
    simpa using hmul.sinh
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hne : Tendsto (fun κ ↦ kappaLog κ x) (𝓝[≠] 0) (𝓝 (Real.log x)) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ ≠ 0)
    rw [kappaLog_eq_sinh_log_div hκ hx]
    simp [smul_eq_mul, div_eq_inv_mul]
  exact tendsto_nhds_of_tendsto_nhdsWithin_ne hne (kappaLog_zero_left x)

/-! ### Taylor polynomials, ODE recurrence, and Taylor series -/

/-- Kaniadakis Taylor polynomial `P_n(κ)`: `1` for `n < 2` and
`∏ j ∈ Finset.Ico 1 n, (1 - (2 * j - n) * κ)` for `n ≥ 2`. -/
def kappaExpPoly (n : ℕ) (κ : ℝ) : ℝ :=
  if n < 2 then 1 else ∏ j ∈ Finset.Ico 1 n, (1 - (2 * (j : ℝ) - n) * κ)

/-- Unfolding formula for `Real.kappaExpPoly`. -/
theorem kappaExpPoly_def (n : ℕ) (κ : ℝ) :
    kappaExpPoly n κ =
      if n < 2 then 1 else ∏ j ∈ Finset.Ico 1 n, (1 - (2 * (j : ℝ) - n) * κ) := by
  rfl

/-- Evaluation `kappaExpPoly 0 κ = 1`. -/
theorem kappaExpPoly_zero (κ : ℝ) : kappaExpPoly 0 κ = 1 := by
  simp [kappaExpPoly]

/-- Evaluation `kappaExpPoly 1 κ = 1`. -/
theorem kappaExpPoly_one (κ : ℝ) : kappaExpPoly 1 κ = 1 := by
  simp [kappaExpPoly]

/-- Evaluation `kappaExpPoly 2 κ = 1`. -/
theorem kappaExpPoly_two (κ : ℝ) : kappaExpPoly 2 κ = 1 := by
  simp [kappaExpPoly]

/-- Two-step recurrence `kappaExpPoly (n + 2) κ = (1 - n ^ 2 * κ ^ 2) * kappaExpPoly n κ`. -/
theorem kappaExpPoly_add_two (n : ℕ) (κ : ℝ) :
    kappaExpPoly (n + 2) κ = (1 - (n : ℝ) ^ 2 * κ ^ 2) * kappaExpPoly n κ := by
  rcases n with _ | _ | m
  · simp [kappaExpPoly]
  · simp [kappaExpPoly, Finset.prod_Ico_succ_top]
    ring
  · set n := m + 2
    have hn2 : ¬ (n < 2) := by omega
    have hn4 : ¬ (n + 2 < 2) := by omega
    simp only [kappaExpPoly, hn2, hn4, ↓reduceIte]
    have hshift :
        (∏ j ∈ Finset.Ico 1 (n + 2), (1 - (2 * (j : ℝ) - (n + 2 : ℕ)) * κ)) =
          ∏ k ∈ Finset.Ico 0 (n + 1), (1 - (2 * (k : ℝ) - n) * κ) := by
      refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ hEq
        rw [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub hj.1, Nat.cast_one]
        rw [hcast, Nat.cast_add, Nat.cast_ofNat]
        ring
    rw [hshift, Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < n + 1),
      Finset.prod_Ico_succ_top (by omega : 1 ≤ n)]
    have h0 : 1 - (2 * ((0 : ℕ) : ℝ) - n) * κ = 1 + (n : ℝ) * κ := by
      simp
    have hn : 1 - (2 * (n : ℝ) - n) * κ = 1 - (n : ℝ) * κ := by ring
    rw [h0, hn]
    ring

private lemma iteratedDeriv_iteratedDeriv (f : ℝ → ℝ) (m k : ℕ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private lemma contDiffAt_iteratedDeriv_kappaExp (κ : ℝ) (k n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n (iteratedDeriv k (kappaExp κ)) x := by
  have hcd : ContDiff ℝ ∞ (iteratedDeriv k (kappaExp κ)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (contDiff_kappaExp κ).iterate_deriv k
  exact hcd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma ode_kappaExp (κ y : ℝ) :
    (1 + κ ^ 2 * y ^ 2) * iteratedDeriv 2 (kappaExp κ) y +
      κ ^ 2 * y * iteratedDeriv 1 (kappaExp κ) y = kappaExp κ y := by
  have hderiv1 : deriv (kappaExp κ) = fun t ↦ kappaExp κ t / √(1 + κ ^ 2 * t ^ 2) :=
    funext (deriv_kappaExp κ)
  have h1 : iteratedDeriv 1 (kappaExp κ) y = kappaExp κ y / √(1 + κ ^ 2 * y ^ 2) := by
    rw [iteratedDeriv_one, deriv_kappaExp]
  have h2 : iteratedDeriv 2 (kappaExp κ) y =
      kappaExp κ y * (√(1 + κ ^ 2 * y ^ 2) - κ ^ 2 * y) /
        (1 + κ ^ 2 * y ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    exact (hasDerivAt_deriv_kappaExp κ y).deriv
  have hpos : 0 < 1 + κ ^ 2 * y ^ 2 := one_add_sq_mul_sq_pos κ y
  have hrpos : 0 < √(1 + κ ^ 2 * y ^ 2) := sqrt_pos.mpr hpos
  have hcube : (1 + κ ^ 2 * y ^ 2) ^ ((3 : ℝ) / 2) = √(1 + κ ^ 2 * y ^ 2) ^ 3 := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, rpow_mul hpos.le,
      ← sqrt_eq_rpow, rpow_natCast]
  have hsq : 1 + κ ^ 2 * y ^ 2 = √(1 + κ ^ 2 * y ^ 2) ^ 2 := (sq_sqrt hpos.le).symm
  rw [h1, h2, hcube]
  conv_lhs => lhs; lhs; rw [hsq]
  field_simp [hrpos.ne']
  ring

private lemma iteratedDeriv_quad_zero (κ : ℝ) :
    ∀ i : ℕ, iteratedDeriv i (fun y : ℝ ↦ 1 + κ ^ 2 * y ^ 2) 0 =
      if i = 0 then 1 else if i = 2 then 2 * κ ^ 2 else 0
  | 0 => by simp
  | 1 => by
    rw [iteratedDeriv_const_add (by norm_num : 0 < 1), iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero]
    simp
  | 2 => by
    rw [iteratedDeriv_const_add (by norm_num : 0 < 2), iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero]
    norm_num [Nat.factorial]
    ring
  | k + 3 => by
    rw [iteratedDeriv_const_add (by omega : 0 < k + 3), iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero]
    simp [show k + 3 ≠ 2 by omega]

private lemma iteratedDeriv_lin_zero (κ : ℝ) :
    ∀ i : ℕ, iteratedDeriv i (fun y : ℝ ↦ κ ^ 2 * y) 0 =
      if i = 1 then κ ^ 2 else 0
  | 0 => by simp
  | 1 => by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
    simp
  | k + 2 => by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
    simp

private lemma iteratedDeriv_kappaExp_add_two_zero (n : ℕ) (κ : ℝ) :
    iteratedDeriv (n + 2) (kappaExp κ) 0 =
      (1 - (n : ℝ) ^ 2 * κ ^ 2) * iteratedDeriv n (kappaExp κ) 0 := by
  let E := kappaExp κ
  let p : ℝ → ℝ := fun y ↦ 1 + κ ^ 2 * y ^ 2
  let q : ℝ → ℝ := fun y ↦ κ ^ 2 * y
  have hp : ContDiffAt ℝ n p 0 :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hq : ContDiffAt ℝ n q 0 := contDiffAt_const.mul contDiffAt_id
  have hE1 : ContDiffAt ℝ n (iteratedDeriv 1 E) 0 := contDiffAt_iteratedDeriv_kappaExp κ 1 n 0
  have hE2 : ContDiffAt ℝ n (iteratedDeriv 2 E) 0 := contDiffAt_iteratedDeriv_kappaExp κ 2 n 0
  have hode : (fun y ↦ p y * iteratedDeriv 2 E y + q y * iteratedDeriv 1 E y) = E :=
    funext (ode_kappaExp κ)
  have hstep := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv n f 0) hode
  change iteratedDeriv n ((fun y ↦ p y * iteratedDeriv 2 E y) +
    (fun y ↦ q y * iteratedDeriv 1 E y)) 0 = iteratedDeriv n E 0 at hstep
  rw [iteratedDeriv_add (hp.mul hE2) (hq.mul hE1)] at hstep
  change iteratedDeriv n (p * iteratedDeriv 2 E) 0 +
    iteratedDeriv n (q * iteratedDeriv 1 E) 0 = iteratedDeriv n E 0 at hstep
  rw [iteratedDeriv_mul hp hE2, iteratedDeriv_mul hq hE1] at hstep
  have hmul_p :
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i p 0 * iteratedDeriv (n - i) (iteratedDeriv 2 E) 0) =
      iteratedDeriv (n + 2) E 0 + (n.choose 2 : ℝ) * (2 * κ ^ 2) * iteratedDeriv n E 0 := by
    rcases n with _ | _ | m
    · simp [p, iteratedDeriv_quad_zero]
    · simp [p, Finset.sum_range_succ, iteratedDeriv_quad_zero, iteratedDeriv_iteratedDeriv]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have htail :
          (∑ x ∈ Finset.range m,
            ((m + 2).choose (x + 3) : ℝ) * iteratedDeriv (x + 3) p 0 *
              iteratedDeriv (m + 2 - (x + 3)) (iteratedDeriv 2 E) 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [p, iteratedDeriv_quad_zero]
      rw [htail]
      simp [p, iteratedDeriv_quad_zero, iteratedDeriv_iteratedDeriv]
      ring
  have hmul_q :
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i q 0 * iteratedDeriv (n - i) (iteratedDeriv 1 E) 0) =
      (n : ℝ) * κ ^ 2 * iteratedDeriv n E 0 := by
    rcases n with _ | m
    · simp [q, iteratedDeriv_lin_zero]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail :
          (∑ x ∈ Finset.range m,
            ((m + 1).choose (x + 2) : ℝ) * iteratedDeriv (x + 2) q 0 *
              iteratedDeriv (m + 1 - (x + 2)) (iteratedDeriv 1 E) 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [q, iteratedDeriv_lin_zero]
      rw [htail]
      simp [q, iteratedDeriv_lin_zero, ← iteratedDeriv_succ']
  rw [hmul_p, hmul_q] at hstep
  have hchoose2 : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    rcases n with _ | k
    · simp
    · rw [Nat.choose_two_right]
      have hdvd : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨r, _⟩ | ⟨r, _⟩
        · exact dvd_mul_of_dvd_right ⟨r, by omega⟩ _
        · exact dvd_mul_of_dvd_left ⟨r + 1, by omega⟩ _
      have hnat : ((k + 1) * k / 2) * 2 = (k + 1) * k := Nat.div_mul_cancel hdvd
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
      push_cast at hcast ⊢
      linarith
  linear_combination hstep - (κ ^ 2 * iteratedDeriv n E 0) * hchoose2

/-- Exact formula for the `n`-th derivative of `Real.kappaExp κ` at `0`:
`iteratedDeriv n (kappaExp κ) 0 = kappaExpPoly n κ`. -/
theorem iteratedDeriv_kappaExp_zero (n : ℕ) (κ : ℝ) :
    iteratedDeriv n (kappaExp κ) 0 = kappaExpPoly n κ := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [kappaExpPoly_zero]
  | one =>
    rw [iteratedDeriv_one, deriv_kappaExp, kappaExpPoly_one]
    simp
  | more m ih0 _ =>
    rw [iteratedDeriv_kappaExp_add_two_zero, kappaExpPoly_add_two, ih0]

private lemma csqrt_add_mem_slitPlane (w : ℂ) :
    (1 + w ^ 2) ^ (1 / 2 : ℂ) + w ∈ Complex.slitPlane := by
  set s : ℂ := (1 + w ^ 2) ^ (1 / 2 : ℂ)
  have hs2 : s ^ 2 = 1 + w ^ 2 := by
    dsimp only [s]
    rw [← Complex.cpow_nat_mul]
    norm_num
  by_contra hnot
  rw [Complex.mem_slitPlane_iff] at hnot
  push Not at hnot
  set t : ℝ := -(s + w).re
  have ht_nonneg : 0 ≤ t := neg_nonneg.mpr hnot.1
  have hsw : s + w = -(t : ℂ) := by
    apply Complex.ext
    · simp [t]
    · simp [hnot.2]
  have hs_eq : s = -w - (t : ℂ) := by linear_combination hsw
  have hquad : 2 * (t : ℂ) * w = 1 - (t : ℂ) ^ 2 := by
    have hsq := congrArg (· ^ 2) hs_eq
    rw [hs2] at hsq
    linear_combination -hsq
  have ht_ne : t ≠ 0 := by
    intro h0
    rw [h0] at hquad
    simp at hquad
  have hw_real : w = (((1 - t ^ 2) / (2 * t) : ℝ) : ℂ) := by
    have ht_c : (2 * (t : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero ht_ne)
    rw [Complex.ofReal_div]
    push_cast
    rw [eq_div_iff ht_c]
    linear_combination hquad
  set u : ℝ := (1 - t ^ 2) / (2 * t)
  have hs_real : s = (√(1 + u ^ 2) : ℂ) := by
    dsimp only [s]
    rw [hw_real]
    have hpos : 0 ≤ 1 + u ^ 2 := by positivity
    rw [show (1 : ℂ) + (u : ℂ) ^ 2 = ((1 + u ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hpos (1 / 2 : ℝ)]
    rw [sqrt_eq_rpow]
  have hre := congrArg Complex.re hsw
  rw [hs_real, hw_real] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re] at hre
  have hpos_sum : 0 < √(1 + u ^ 2) + u := by
    simpa using sqrt_one_add_sq_add_pos 1 u
  linarith

private lemma kappaExpPoly_zero_param (n : ℕ) : kappaExpPoly n 0 = 1 := by
  rw [kappaExpPoly_def]
  split_ifs
  · rfl
  · exact Finset.prod_eq_one fun j _ ↦ by ring

private lemma hasSum_kappaExp_ne_zero {κ y : ℝ} (hκ : κ ≠ 0) (h : (κ * y) ^ 2 < 1) :
    HasSum (fun n : ℕ ↦ kappaExpPoly n κ * y ^ n / (n ! : ℝ)) (kappaExp κ y) := by
  let r : ℝ := |κ|⁻¹
  have hrpos : 0 < r := inv_pos.mpr (abs_pos.mpr hκ)
  let F : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.log ((1 + ((κ : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ) + (κ : ℂ) * z) / (κ : ℂ))
  have hnorm_mul : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖(κ : ℂ) * z‖ < 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |κ| * ‖z‖ < |κ| * r := mul_lt_mul_of_pos_left hz (abs_pos.mpr hκ)
      _ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr hκ)
  have hdiffF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) r) := by
    have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ (κ : ℂ) * z) (Metric.ball 0 r) :=
      (differentiable_id.const_mul (κ : ℂ)).differentiableOn
    have hrad : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + ((κ : ℂ) * z) ^ 2) (Metric.ball 0 r) :=
      (differentiableOn_const 1).add (hlin.pow 2)
    have hrad_slit : ∀ z ∈ Metric.ball (0 : ℂ) r, 1 + ((κ : ℂ) * z) ^ 2 ∈ Complex.slitPlane := by
      intro z hz
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rw [norm_pow]
      nlinarith [norm_nonneg ((κ : ℂ) * z), hnorm_mul z hz]
    have hsqrt : DifferentiableOn ℂ (fun z : ℂ ↦ (1 + ((κ : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ))
        (Metric.ball 0 r) :=
      hrad.cpow_const hrad_slit
    have harg : DifferentiableOn ℂ
        (fun z : ℂ ↦ (1 + ((κ : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ) + (κ : ℂ) * z)
        (Metric.ball 0 r) :=
      hsqrt.add hlin
    have harg_slit : ∀ z ∈ Metric.ball (0 : ℂ) r,
        (1 + ((κ : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ) + (κ : ℂ) * z ∈ Complex.slitPlane :=
      fun z _ ↦ csqrt_add_mem_slitPlane ((κ : ℂ) * z)
    exact ((harg.clog harg_slit).div_const (κ : ℂ)).cexp
  have hF_real : ∀ t : ℝ, F (t : ℂ) = (kappaExp κ t : ℂ) := by
    intro t
    dsimp only [F]
    have hpos1 : 0 ≤ 1 + κ ^ 2 * t ^ 2 := (one_add_sq_mul_sq_pos κ t).le
    have hpos2 : 0 < √(1 + κ ^ 2 * t ^ 2) + κ * t := sqrt_one_add_sq_add_pos κ t
    have h1 : (1 + ((κ : ℂ) * (t : ℂ)) ^ 2) ^ (1 / 2 : ℂ) = (√(1 + κ ^ 2 * t ^ 2) : ℂ) := by
      rw [show (1 : ℂ) + ((κ : ℂ) * (t : ℂ)) ^ 2 = ((1 + κ ^ 2 * t ^ 2 : ℝ) : ℂ) by
        push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hpos1 (1 / 2 : ℝ), sqrt_eq_rpow]
    rw [h1]
    rw [show (√(1 + κ ^ 2 * t ^ 2) : ℂ) + (κ : ℂ) * (t : ℂ) =
      ((√(1 + κ ^ 2 * t ^ 2) + κ * t : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log hpos2.le]
    rw [show ((Real.log (√(1 + κ ^ 2 * t ^ 2) + κ * t) : ℝ) : ℂ) / (κ : ℂ) =
      ((Real.log (√(1 + κ ^ 2 * t ^ 2) + κ * t) / κ : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_exp]
    congr 1
    rw [kappaExp_of_ne_zero hκ, rpow_def_of_pos hpos2, div_eq_mul_inv, one_div]
  have hdiffF_iter : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n F) (Metric.ball 0 r) := by
    intro n
    induction n with
    | zero => simpa using hdiffF
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv Metric.isOpen_ball
  have hiter_real : ∀ (n : ℕ) (t : ℝ), |t| < r →
      iteratedDeriv n F (t : ℂ) = ((iteratedDeriv n (kappaExp κ) t : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero =>
      intro t _
      simpa using hF_real t
    | succ k ih =>
      intro t ht
      have hmemC : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht
      have hdC : HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F (t : ℂ)) (t : ℂ) := by
        rw [iteratedDeriv_succ]
        exact ((hdiffF_iter k) (t : ℂ) hmemC).differentiableAt
          (Metric.isOpen_ball.mem_nhds hmemC) |>.hasDerivAt
      have hdFC : HasDerivAt (fun s : ℝ ↦ iteratedDeriv k F (s : ℂ))
          (iteratedDeriv (k + 1) F (t : ℂ)) t :=
        hdC.comp_ofReal
      have hdR : HasDerivAt (iteratedDeriv k (kappaExp κ))
          (iteratedDeriv (k + 1) (kappaExp κ) t) t := by
        rw [iteratedDeriv_succ]
        have hdiffR : Differentiable ℝ (iteratedDeriv k (kappaExp κ)) := by
          rw [iteratedDeriv_eq_iterate]
          exact ((contDiff_kappaExp κ).iterate_deriv k).differentiable (by simp)
        exact (hdiffR t).hasDerivAt
      have hdRC : HasDerivAt (fun s : ℝ ↦ ((iteratedDeriv k (kappaExp κ) s : ℝ) : ℂ))
          ((iteratedDeriv (k + 1) (kappaExp κ) t : ℝ) : ℂ) t :=
        hdR.ofReal_comp
      have hev : (fun s : ℝ ↦ iteratedDeriv k F (s : ℂ)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ ((iteratedDeriv k (kappaExp κ) s : ℝ) : ℂ) := by
        have hopen : IsOpen {s : ℝ | |s| < r} := by
          simpa [Real.norm_eq_abs, Metric.ball, dist_zero_right] using
            (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℝ) r))
        filter_upwards [hopen.mem_nhds ht] with s hs
        exact ih s hs
      exact (hdFC.congr_of_eventuallyEq hev.symm).unique hdRC
  have hy_abs : |y| < r := by
    have habs' := abs_lt_of_sq_lt_sq' (show (κ * y) ^ 2 < (1 : ℝ) ^ 2 by simpa using h) zero_le_one
    have habs : |y| * |κ| < 1 := by
      rw [mul_comm, ← abs_mul]
      exact abs_lt.mpr habs'
    simpa [r, one_div] using (lt_div_iff₀ (abs_pos.mpr hκ)).mpr habs
  have hy_ball : (y : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hy_abs
  have htsum := Complex.hasSum_taylorSeries_on_ball hdiffF hy_ball
  rw [← Complex.hasSum_ofReal, ← hF_real y]
  refine htsum.congr_fun fun n ↦ ?_
  have h0 : iteratedDeriv n F 0 = (kappaExpPoly n κ : ℂ) := by
    have h0' := hiter_real n 0 (by simpa using hrpos)
    rw [Complex.ofReal_zero, iteratedDeriv_kappaExp_zero] at h0'
    exact h0'
  rw [sub_zero, h0, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Convergent Kaniadakis Taylor series `∑' n, kappaExpPoly n κ * y ^ n / n! = kappaExp κ y`
whenever `(κ * y) ^ 2 < 1`. -/
theorem hasSum_kappaExp {κ y : ℝ} (h : (κ * y) ^ 2 < 1) :
    HasSum (fun n : ℕ ↦ kappaExpPoly n κ * y ^ n / (n ! : ℝ)) (kappaExp κ y) := by
  by_cases hκ : κ = 0
  · subst hκ
    simp only [kappaExpPoly_zero_param, one_mul, kappaExp_zero_left]
    simpa [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp y
  · exact hasSum_kappaExp_ne_zero hκ h

/-! ### Concrete evaluations and counterexample -/

/-- Exact evaluation `kappaLog 1 2 = 3 / 4`. -/
theorem kappaLog_one_two : kappaLog 1 2 = 3 / 4 := by
  rw [kappaLog_of_ne_zero one_ne_zero]
  norm_num

/-- Exact evaluation `kappaExp 1 (3 / 4) = 2`. -/
theorem kappaExp_one_three_fourths : kappaExp 1 (3 / 4) = 2 := by
  rw [← kappaLog_one_two]
  exact kappaExp_kappaLog 1 (by norm_num)

/-- Counterexample showing that the deformed addition law `kappaLog_mul` fails for negative
inputs. -/
theorem not_kappaLog_mul_neg :
    ∃ κ x y : ℝ, 0 < κ ∧ x < 0 ∧ y < 0 ∧
      kappaLog κ (x * y) ≠
        kappaLog κ x * √(1 + κ ^ 2 * kappaLog κ y ^ 2) +
          kappaLog κ y * √(1 + κ ^ 2 * kappaLog κ x ^ 2) := by
  refine ⟨1, -2, -1, one_pos, by norm_num, by norm_num, ?_⟩
  have hxy : kappaLog 1 ((-2) * (-1)) = 3 / 4 := by
    rw [show (-2 : ℝ) * (-1) = 2 by norm_num]
    exact kappaLog_one_two
  have hx : kappaLog 1 (-2) = -3 / 4 := by
    rw [kappaLog_of_ne_zero one_ne_zero, rpow_one, rpow_neg_one]
    norm_num
  have hy : kappaLog 1 (-1) = 0 := by
    rw [kappaLog_of_ne_zero one_ne_zero, rpow_one, rpow_neg_one]
    norm_num
  rw [hxy, hx, hy]
  norm_num

end Real

