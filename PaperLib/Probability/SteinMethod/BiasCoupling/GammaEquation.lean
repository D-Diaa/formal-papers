module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.ConvexOrder.CallOption
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Gamma Stein Equation, Call-Payoff Green Kernel, and Marsaglia Incomplete-Gamma Bounds

Charles Stein's operator equation for `ProbabilityTheory.gammaMeasure r s` ($\Gamma(r, s)$ with
shape $r > 0$ and rate $s > 0$), normalized lower and upper incomplete-gamma tail factors,
Marsaglia incomplete-gamma and Stirling-ratio bounds, the canonical gamma Stein solution, its
call-payoff Green kernel, and exact linear and quadratic polynomial benchmarks.

## Main declarations

* `ProbabilityTheory.gammaSteinOp`: gamma Stein operator `x * deriv f x + (r - s * x) * f x`.
* `ProbabilityTheory.gammaLowerTailFactor`, `ProbabilityTheory.gammaUpperTailFactor`: normalized
  incomplete-gamma tail factors $\Phi_a(x)$ and $\Psi_a(x)$, with integral representations on
  `(0, x]` / `(x, ∞)` and `(0, 1)` / `(1, ∞)`, complement identity, `C^∞` smoothness, derivative
  signs, strict monotonicity / antitonicity, and strict convexity on `(0, ∞)`.
* `ProbabilityTheory.gammaUpperTailFactor_self_le`,
  `ProbabilityTheory.gammaLowerTailFactor_self_le`,
  `ProbabilityTheory.gamma_mul_rpow_neg_mul_exp_le`,
  `ProbabilityTheory.gammaUpperTailFactor_self_lt_gammaLowerTailFactor_self`,
  `ProbabilityTheory.min_gammaTailFactor_le`: Marsaglia incomplete-gamma and Stirling-ratio bounds.
* `ProbabilityTheory.gammaSteinSol`, `ProbabilityTheory.gammaSteinSol_eq_integral_Ioo`,
  `ProbabilityTheory.gammaSteinSol_eq_neg_mul_integral_Ioi`,
  `ProbabilityTheory.gammaSteinSol_div_rate`, `ProbabilityTheory.hasDerivAt_gammaSteinSol`,
  `ProbabilityTheory.contDiffOn_one_gammaSteinSol`,
  `ProbabilityTheory.gammaSteinOp_gammaSteinSol_of_pos`,
  `ProbabilityTheory.gammaSteinOp_gammaSteinSol_zero`: canonical gamma Stein solution, integral
  representations, scale equivariance, `C¹` regularity on `(0, ∞)`, and exact Stein ODE.
* `ProbabilityTheory.gammaSteinSol_callPayoff_of_le`,
  `ProbabilityTheory.gammaSteinSol_callPayoff_of_ge`,
  `ProbabilityTheory.strictAntiOn_gammaSteinSol_callPayoff`,
  `ProbabilityTheory.gammaSteinSol_id`, `ProbabilityTheory.gammaSteinSol_half_sq`,
  `ProbabilityTheory.deriv_gammaSteinSol_half_sq`: call-payoff Green kernel formulas, strict
  antitonicity on `(0, ∞)`, and exact linear / quadratic polynomial benchmarks.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Gamma Stein Differential Operator -/

section GammaSteinOperator

/-- The gamma Stein differential operator `(𝒢_{r, s} f)(x) = x * f'(x) + (r - s * x) * f(x)`
associated with `ProbabilityTheory.gammaMeasure r s`. -/
noncomputable def gammaSteinOp (r s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * deriv f x + (r - s * x) * f x

/-- Definitional unfolding of `ProbabilityTheory.gammaSteinOp`. -/
lemma gammaSteinOp_def (r s : ℝ) (f : ℝ → ℝ) :
    gammaSteinOp r s f = fun x ↦ x * deriv f x + (r - s * x) * f x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.gammaSteinOp`. -/
@[simp, grind =] lemma gammaSteinOp_apply (r s : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    gammaSteinOp r s f x = x * deriv f x + (r - s * x) * f x := by rfl

/-- At `x = 0`, `gammaSteinOp r s f 0 = r * f 0`. -/
lemma gammaSteinOp_apply_zero (r s : ℝ) (f : ℝ → ℝ) :
    gammaSteinOp r s f 0 = r * f 0 := by simp [gammaSteinOp_apply]

/-- `gammaSteinOp r s` maps the zero function to `0`. -/
@[simp] lemma gammaSteinOp_zero (r s : ℝ) : gammaSteinOp r s 0 = 0 := by
  ext x; simp [gammaSteinOp_apply]

/-- Action of `gammaSteinOp r s` on a constant function `fun _ ↦ c`. -/
@[simp] lemma gammaSteinOp_const (r s c : ℝ) :
    gammaSteinOp r s (fun _ ↦ c) = fun x ↦ (r - s * x) * c := by ext x; simp [gammaSteinOp_apply]

/-- Scalar homogeneity of `gammaSteinOp r s`. -/
theorem gammaSteinOp_const_mul (r s c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    gammaSteinOp r s (fun y ↦ c * f y) x = c * gammaSteinOp r s f x := by
  simp only [gammaSteinOp_apply, deriv_const_mul_field']; ring

/-- Negation equivariance of `gammaSteinOp r s`. -/
theorem gammaSteinOp_neg (r s : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    gammaSteinOp r s (-f) x = -gammaSteinOp r s f x := by
  rw [Pi.neg_def]; simpa only [neg_one_mul] using gammaSteinOp_const_mul r s (-1) f x

end GammaSteinOperator

/-! ### 2. Normalized Incomplete-Gamma Tail Factors -/

section TailFactors

private lemma setIntegral_pos_of_forall_pos {s : Set ℝ} (hs : MeasurableSet s)
    (hvol : 0 < volume s) {f : ℝ → ℝ} (hint : IntegrableOn f s) (hpos : ∀ t ∈ s, 0 < f t) :
    0 < ∫ t in s, f t := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
  · filter_upwards [ae_restrict_mem hs] with t ht using (hpos t ht).le
  · rwa [show Function.support f ∩ s = s from
      Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hpos t h).ne', h⟩⟩]

private lemma rpow_neg_mul_exp_cancel {r x : ℝ} (hx : 0 < x) :
    x ^ (-r) * Real.exp x * (x ^ r * Real.exp (-x)) = 1 := by
  calc x ^ (-r) * Real.exp x * (x ^ r * Real.exp (-x))
      = (x ^ (-r) * x ^ r) * (Real.exp x * Real.exp (-x)) := by ring
    _ = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]

private lemma mul_setIntegral_Ioc_eq_setIntegral_Ioo {r s x : ℝ} (hx : 0 < x) (g : ℝ → ℝ) :
    x ^ (-r) * Real.exp (s * x) *
        (∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-(s * u)) * g u) =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (r - 1) * Real.exp (s * x * (1 - t)) * g (x * t) := by
  let k : ℝ → ℝ := fun u ↦ u ^ (r - 1) * Real.exp (-(s * u)) * g u
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (f := k) hx.ne'
  rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hx.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hcomp
  have hscale : ∫ u in Ioc 0 x, k u = x * ∫ t in Ioo (0 : ℝ) 1, k (x * t) := by
    calc ∫ u in Ioc 0 x, k u = x * (x⁻¹ * ∫ u in Ioc 0 x, k u) := by
          rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
      _ = x * ∫ t in Ioo (0 : ℝ) 1, k (x * t) := by rw [hcomp]
  rw [hscale, ← mul_assoc, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_; dsimp only [k]
  have hpow : x ^ (-r) * x * (x * t) ^ (r - 1) = t ^ (r - 1) := by
    rw [Real.mul_rpow hx.le ht.1.le, ← mul_assoc, ← Real.rpow_add_one hx.ne',
      ← Real.rpow_add hx, show -r + 1 + (r - 1) = 0 by ring, Real.rpow_zero, one_mul]
  have hexp : Real.exp (s * x) * Real.exp (-(s * (x * t))) = Real.exp (s * x * (1 - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc x ^ (-r) * Real.exp (s * x) * x * ((x * t) ^ (r - 1) * Real.exp (-(s * (x * t))) * g (x * t))
      = (x ^ (-r) * x * (x * t) ^ (r - 1)) *
          (Real.exp (s * x) * Real.exp (-(s * (x * t)))) * g (x * t) := by ring
    _ = t ^ (r - 1) * Real.exp (s * x * (1 - t)) * g (x * t) := by rw [hpow, hexp]

/-- Normalized lower incomplete-gamma tail factor `Φ_a(x) = x ^ (-a) * exp x * γ(a, x)` for
`0 < a ∧ 0 < x`, totalized to `0` outside `0 < a ∧ 0 < x`. -/
noncomputable def gammaLowerTailFactor (a x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < x then x ^ (-a) * Real.exp x * TauCeti.lowerIncompleteGamma a x else 0

/-- Definitional unfolding of `ProbabilityTheory.gammaLowerTailFactor`. -/
lemma gammaLowerTailFactor_def (a x : ℝ) :
    gammaLowerTailFactor a x =
      if 0 < a ∧ 0 < x then x ^ (-a) * Real.exp x * TauCeti.lowerIncompleteGamma a x else 0 := by
  rfl

/-- Inside `0 < a` and `0 < x`, `gammaLowerTailFactor a x = x ^ (-a) * exp x * γ(a, x)`. -/
theorem gammaLowerTailFactor_of_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    gammaLowerTailFactor a x = x ^ (-a) * Real.exp x * TauCeti.lowerIncompleteGamma a x := by
  rw [gammaLowerTailFactor_def, ite_eq_left ⟨ha, hx⟩]

/-- For nonpositive shape `a ≤ 0`, `gammaLowerTailFactor a x = 0`. -/
@[simp, grind =] lemma gammaLowerTailFactor_of_nonpos_left {a : ℝ} (ha : a ≤ 0) (x : ℝ) :
    gammaLowerTailFactor a x = 0 := by
  rw [gammaLowerTailFactor_def, ite_eq_right (fun h ↦ ha.not_gt h.1)]

/-- For nonpositive argument `x ≤ 0`, `gammaLowerTailFactor a x = 0`. -/
@[simp, grind =] lemma gammaLowerTailFactor_of_nonpos_right (a : ℝ) {x : ℝ} (hx : x ≤ 0) :
    gammaLowerTailFactor a x = 0 := by
  rw [gammaLowerTailFactor_def, ite_eq_right (fun h ↦ hx.not_gt h.2)]

/-- Normalized upper incomplete-gamma tail factor `Ψ_a(x) = x ^ (-a) * exp x * Γ(a, x)` for
`0 < a ∧ 0 < x`, totalized to `0` outside `0 < a ∧ 0 < x`. -/
noncomputable def gammaUpperTailFactor (a x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < x then x ^ (-a) * Real.exp x * Real.upperIncompleteGamma a x else 0

/-- Definitional unfolding of `ProbabilityTheory.gammaUpperTailFactor`. -/
lemma gammaUpperTailFactor_def (a x : ℝ) :
    gammaUpperTailFactor a x =
      if 0 < a ∧ 0 < x then x ^ (-a) * Real.exp x * Real.upperIncompleteGamma a x else 0 := by
  rfl

/-- Inside `0 < a` and `0 < x`, `gammaUpperTailFactor a x = x ^ (-a) * exp x * Γ(a, x)`. -/
theorem gammaUpperTailFactor_of_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    gammaUpperTailFactor a x = x ^ (-a) * Real.exp x * Real.upperIncompleteGamma a x := by
  rw [gammaUpperTailFactor_def, ite_eq_left ⟨ha, hx⟩]

/-- For nonpositive shape `a ≤ 0`, `gammaUpperTailFactor a x = 0`. -/
@[simp, grind =] lemma gammaUpperTailFactor_of_nonpos_left {a : ℝ} (ha : a ≤ 0) (x : ℝ) :
    gammaUpperTailFactor a x = 0 := by
  rw [gammaUpperTailFactor_def, ite_eq_right (fun h ↦ ha.not_gt h.1)]

/-- For nonpositive argument `x ≤ 0`, `gammaUpperTailFactor a x = 0`. -/
@[simp, grind =] lemma gammaUpperTailFactor_of_nonpos_right (a : ℝ) {x : ℝ} (hx : x ≤ 0) :
    gammaUpperTailFactor a x = 0 := by
  rw [gammaUpperTailFactor_def, ite_eq_right (fun h ↦ hx.not_gt h.2)]

/-- For `0 < a` and `0 < x`, `gammaUpperTailFactor a x = exp x * Real.scaledUpperGamma a x`. -/
theorem gammaUpperTailFactor_eq_exp_mul_scaledUpperGamma {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    gammaUpperTailFactor a x = Real.exp x * Real.scaledUpperGamma a x := by
  rw [gammaUpperTailFactor_of_pos ha hx, Real.scaledUpperGamma_def]; ring

/-- Lower-tail integral representation on `Set.Ioc 0 x` for `0 < a` and `0 < x`. -/
theorem gammaLowerTailFactor_eq_integral_Ioc {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    gammaLowerTailFactor a x =
      x ^ (-a) * Real.exp x * ∫ u in Ioc 0 x, u ^ (a - 1) * Real.exp (-u) := by
  rw [gammaLowerTailFactor_of_pos ha hx, TauCeti.lowerIncompleteGamma_eq_integral hx.le,
    intervalIntegral.integral_of_le hx.le]

/-- Upper-tail integral representation on `Set.Ioi x` for `0 < a` and `0 < x`. -/
theorem gammaUpperTailFactor_eq_integral_Ioi {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    gammaUpperTailFactor a x =
      x ^ (-a) * Real.exp x * ∫ u in Ioi x, u ^ (a - 1) * Real.exp (-u) := by
  rw [gammaUpperTailFactor_of_pos ha hx, Real.upperIncompleteGamma_eq_integral hx.le]

/-- Unit-interval integral representation
`gammaLowerTailFactor a x = ∫ t in Ioo 0 1, t ^ (a - 1) * exp (x * (1 - t))` for `0 < a, 0 < x`. -/
theorem gammaLowerTailFactor_eq_integral_Ioo {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    gammaLowerTailFactor a x = ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * Real.exp (x * (1 - t)) := by
  simpa only [one_mul, mul_one, ← gammaLowerTailFactor_eq_integral_Ioc ha hx] using
    mul_setIntegral_Ioc_eq_setIntegral_Ioo (r := a) (s := 1) hx (fun _ ↦ 1)

/-- Unit-rescaled upper-tail integral representation
`gammaUpperTailFactor a x = ∫ t in Ioi 1, t ^ (a - 1) * exp (-(x * (t - 1)))` for `0 < a, 0 < x`. -/
theorem gammaUpperTailFactor_eq_integral_Ioi_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    gammaUpperTailFactor a x = ∫ t in Ioi (1 : ℝ), t ^ (a - 1) * Real.exp (-(x * (t - 1))) := by
  rw [gammaUpperTailFactor_eq_exp_mul_scaledUpperGamma ha hx,
    ← Real.integral_Ioi_one_rpow_mul_exp_neg_mul a hx, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Complement identity `Φ_a(x) + Ψ_a(x) = Γ(a) * x ^ (-a) * exp x` for `0 < a` and `0 < x`. -/
theorem gammaLowerTailFactor_add_gammaUpperTailFactor {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    gammaLowerTailFactor a x + gammaUpperTailFactor a x = Real.Gamma a * x ^ (-a) * Real.exp x := by
  rw [gammaLowerTailFactor_of_pos ha hx, gammaUpperTailFactor_of_pos ha hx, ← mul_add,
    Real.lowerIncompleteGamma_add_upperIncompleteGamma ha x]; ring

/-- `gammaLowerTailFactor a x` is nonnegative for all `a, x : ℝ`. -/
theorem gammaLowerTailFactor_nonneg (a x : ℝ) : 0 ≤ gammaLowerTailFactor a x := by
  rw [gammaLowerTailFactor_def]; split_ifs with h
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h.2.le _) (Real.exp_nonneg _))
      (TauCeti.lowerIncompleteGamma_nonneg a x)
  · exact le_rfl

/-- `gammaUpperTailFactor a x` is nonnegative for all `a, x : ℝ`. -/
theorem gammaUpperTailFactor_nonneg (a x : ℝ) : 0 ≤ gammaUpperTailFactor a x := by
  rw [gammaUpperTailFactor_def]; split_ifs with h
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h.2.le _) (Real.exp_nonneg _))
      (Real.upperIncompleteGamma_nonneg a x)
  · exact le_rfl

/-- Strict positivity of `gammaLowerTailFactor a x` for `0 < a` and `0 < x`. -/
theorem gammaLowerTailFactor_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 < gammaLowerTailFactor a x := by
  rw [gammaLowerTailFactor_of_pos ha hx]
  have hreg := TauCeti.regularizedGamma_pos ha hx; rw [TauCeti.regularizedGamma_eq_div] at hreg
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))
    ((div_pos_iff_of_pos_right (Real.Gamma_pos_of_pos ha)).1 hreg)

/-- Strict positivity of `gammaUpperTailFactor a x` for `0 < a` and `0 < x`. -/
theorem gammaUpperTailFactor_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 < gammaUpperTailFactor a x := by
  rw [gammaUpperTailFactor_of_pos ha hx]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))
    (Real.upperIncompleteGamma_pos_of_pos_right hx)

private lemma rpow_neg_succ_mul_exp_step {a x : ℝ} (hx : 0 < x) (G c : ℝ) :
    x ^ (-(a + 1)) * Real.exp x * (a * G + c * (x ^ a * Real.exp (-x))) =
      a / x * (x ^ (-a) * Real.exp x * G) + c / x := by
  have hrp : x ^ (-(a + 1)) = x⁻¹ * x ^ (-a) := by
    rw [show -(a + 1) = -1 + -a by ring, Real.rpow_add hx, Real.rpow_neg_one]
  rw [hrp, div_eq_mul_inv, div_eq_mul_inv]
  calc x⁻¹ * x ^ (-a) * Real.exp x * (a * G + c * (x ^ a * Real.exp (-x)))
      = a * x⁻¹ * (x ^ (-a) * Real.exp x * G) +
          c * x⁻¹ * (x ^ (-a) * Real.exp x * (x ^ a * Real.exp (-x))) := by ring
    _ = a * x⁻¹ * (x ^ (-a) * Real.exp x * G) + c * x⁻¹ := by rw [rpow_neg_mul_exp_cancel hx]; ring

/-- Shape-shift recurrence `Φ_{a + 1}(x) = (a / x) * Φ_a(x) - 1 / x` for `0 < a` and `0 < x`. -/
theorem gammaLowerTailFactor_add_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    gammaLowerTailFactor (a + 1) x = a / x * gammaLowerTailFactor a x - 1 / x := by
  rw [gammaLowerTailFactor_of_pos (by linarith) hx, gammaLowerTailFactor_of_pos ha hx,
    TauCeti.lowerIncompleteGamma_add_one ha hx.le,
    show a * TauCeti.lowerIncompleteGamma a x - x ^ a * Real.exp (-x) =
      a * TauCeti.lowerIncompleteGamma a x + (-1) * (x ^ a * Real.exp (-x)) by ring,
    rpow_neg_succ_mul_exp_step hx]; ring

/-- Shape-shift recurrence `Ψ_{a + 1}(x) = (a / x) * Ψ_a(x) + 1 / x` for `0 < a` and `0 < x`. -/
theorem gammaUpperTailFactor_add_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    gammaUpperTailFactor (a + 1) x = a / x * gammaUpperTailFactor a x + 1 / x := by
  rw [gammaUpperTailFactor_of_pos (by linarith) hx, gammaUpperTailFactor_of_pos ha hx,
    Real.upperIncompleteGamma_add_one ha hx.le,
    show a * Real.upperIncompleteGamma a x + x ^ a * Real.exp (-x) =
      a * Real.upperIncompleteGamma a x + 1 * (x ^ a * Real.exp (-x)) by ring,
    rpow_neg_succ_mul_exp_step hx]

private lemma hasDerivAt_rpow_neg_mul_exp_mul (a s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ (-a) * Real.exp (s * y))
      ((-a / x + s) * (x ^ (-a) * Real.exp (s * x))) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := -a) (Or.inl hx.ne')
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (s * y)) (s * Real.exp (s * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul s).exp
  have hrp : x ^ (-a - 1) = x ^ (-a) / x := by rw [Real.rpow_sub hx, Real.rpow_one]
  exact (h1.mul h2).congr_deriv (by rw [hrp]; field_simp [hx.ne'])

private lemma rpow_neg_mul_exp_deriv_step {a x : ℝ} (hx : 0 < x) (G c : ℝ) :
    (-a / x + 1) * (x ^ (-a) * Real.exp x) * G +
        x ^ (-a) * Real.exp x * (c * (x ^ (a - 1) * Real.exp (-x))) =
      (1 - a / x) * (x ^ (-a) * Real.exp x * G) + c / x := by
  have hrp : x ^ (-a) * x ^ (a - 1) = x⁻¹ := by
    rw [← Real.rpow_add hx, show -a + (a - 1) = -1 by ring, Real.rpow_neg_one]
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc (-a * x⁻¹ + 1) * (x ^ (-a) * Real.exp x) * G +
          x ^ (-a) * Real.exp x * (c * (x ^ (a - 1) * Real.exp (-x)))
      = (1 - a * x⁻¹) * (x ^ (-a) * Real.exp x * G) +
          c * (x ^ (-a) * x ^ (a - 1)) * (Real.exp x * Real.exp (-x)) := by ring
    _ = (1 - a * x⁻¹) * (x ^ (-a) * Real.exp x * G) + c * x⁻¹ := by rw [hrp, hexp, mul_one]

/-- For `0 < a` and `0 < x`, `gammaLowerTailFactor a` has derivative
`(1 - a / x) * gammaLowerTailFactor a x + 1 / x` at `x`. -/
theorem hasDerivAt_gammaLowerTailFactor {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (gammaLowerTailFactor a) ((1 - a / x) * gammaLowerTailFactor a x + 1 / x) x := by
  have hd0 : HasDerivAt (fun y : ℝ ↦ y ^ (-a) * Real.exp y)
      ((-a / x + 1) * (x ^ (-a) * Real.exp x)) x := by
    simpa only [one_mul] using hasDerivAt_rpow_neg_mul_exp_mul a 1 hx
  refine ((hd0.mul (TauCeti.hasDerivAt_lowerIncompleteGamma ha hx)).congr_deriv ?_)
    |>.congr_of_eventuallyEq ?_
  · simpa only [one_mul, ← gammaLowerTailFactor_of_pos ha hx] using
      rpow_neg_mul_exp_deriv_step (a := a) hx (TauCeti.lowerIncompleteGamma a x) 1
  · filter_upwards [eventually_gt_nhds hx] with y hy using gammaLowerTailFactor_of_pos ha hy

/-- Difference-of-shapes derivative identity `HasDerivAt (gammaLowerTailFactor a) (Φ_a - Φ_{a+1}) x`
for `0 < a` and `0 < x`. -/
theorem hasDerivAt_gammaLowerTailFactor_eq_sub {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (gammaLowerTailFactor a)
      (gammaLowerTailFactor a x - gammaLowerTailFactor (a + 1) x) x :=
  (hasDerivAt_gammaLowerTailFactor ha hx).congr_deriv
    (by rw [gammaLowerTailFactor_add_one ha hx]; ring)

/-- Derivative formula for `gammaLowerTailFactor a` at `0 < x` when `0 < a`. -/
theorem deriv_gammaLowerTailFactor {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    deriv (gammaLowerTailFactor a) x = (1 - a / x) * gammaLowerTailFactor a x + 1 / x :=
  (hasDerivAt_gammaLowerTailFactor ha hx).deriv

/-- Difference-of-shapes formula `deriv (gammaLowerTailFactor a) x = Φ_a(x) - Φ_{a + 1}(x)` for
`0 < a` and `0 < x`. -/
theorem deriv_gammaLowerTailFactor_eq_sub {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    deriv (gammaLowerTailFactor a) x = gammaLowerTailFactor a x - gammaLowerTailFactor (a + 1) x :=
  (hasDerivAt_gammaLowerTailFactor_eq_sub ha hx).deriv

/-- For `0 < a` and `0 < x`, `gammaUpperTailFactor a` has derivative
`(1 - a / x) * gammaUpperTailFactor a x - 1 / x` at `x`. -/
theorem hasDerivAt_gammaUpperTailFactor {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (gammaUpperTailFactor a) ((1 - a / x) * gammaUpperTailFactor a x - 1 / x) x := by
  have hd0 : HasDerivAt (fun y : ℝ ↦ y ^ (-a) * Real.exp y)
      ((-a / x + 1) * (x ^ (-a) * Real.exp x)) x := by
    simpa only [one_mul] using hasDerivAt_rpow_neg_mul_exp_mul a 1 hx
  refine ((hd0.mul (Real.hasDerivAt_upperIncompleteGamma a hx)).congr_deriv ?_)
    |>.congr_of_eventuallyEq ?_
  · have h := rpow_neg_mul_exp_deriv_step (a := a) hx (Real.upperIncompleteGamma a x) (-1)
    rw [neg_one_mul, show (-1 : ℝ) / x = -(1 / x) by ring,
      ← gammaUpperTailFactor_of_pos ha hx] at h
    linarith
  · filter_upwards [eventually_gt_nhds hx] with y hy using gammaUpperTailFactor_of_pos ha hy

/-- Difference-of-shapes derivative identity `HasDerivAt (gammaUpperTailFactor a) (Ψ_a - Ψ_{a+1}) x`
for `0 < a` and `0 < x`. -/
theorem hasDerivAt_gammaUpperTailFactor_eq_sub {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (gammaUpperTailFactor a)
      (gammaUpperTailFactor a x - gammaUpperTailFactor (a + 1) x) x :=
  (hasDerivAt_gammaUpperTailFactor ha hx).congr_deriv
    (by rw [gammaUpperTailFactor_add_one ha hx]; ring)

/-- Derivative formula for `gammaUpperTailFactor a` at `0 < x` when `0 < a`. -/
theorem deriv_gammaUpperTailFactor {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    deriv (gammaUpperTailFactor a) x = (1 - a / x) * gammaUpperTailFactor a x - 1 / x :=
  (hasDerivAt_gammaUpperTailFactor ha hx).deriv

/-- Difference-of-shapes formula `deriv (gammaUpperTailFactor a) x = Ψ_a(x) - Ψ_{a + 1}(x)` for
`0 < a` and `0 < x`. -/
theorem deriv_gammaUpperTailFactor_eq_sub {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    deriv (gammaUpperTailFactor a) x = gammaUpperTailFactor a x - gammaUpperTailFactor (a + 1) x :=
  (hasDerivAt_gammaUpperTailFactor_eq_sub ha hx).deriv

private lemma integrableOn_rpow_mul_exp_Ioo {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (x * (1 - t))) (Ioo 0 1) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (x * (1 - t))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint).mono_set
    Ioo_subset_Ioc_self

private lemma integrableOn_rpow_mul_sub_exp_Ioo {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) * Real.exp (x * (1 - t))) (Ioo 0 1) := by
  refine ((integrableOn_rpow_mul_exp_Ioo ha x).sub
    (integrableOn_rpow_mul_exp_Ioo (by linarith : 0 < a + 1) x)).congr_fun (fun t ht ↦ ?_)
    measurableSet_Ioo
  simp only [Pi.sub_apply]
  rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add_one ht.1.ne']; ring

private lemma integrableOn_rpow_mul_exp_Ioi_one (a : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(x * (t - 1)))) (Ioi 1) :=
  IntegrableOn.congr_fun
    ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a) hx zero_lt_one).const_mul (Real.exp x))
    (fun t _ ↦ by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring) measurableSet_Ioi

private lemma integrableOn_rpow_mul_sub_exp_Ioi_one (a : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (t - 1) * Real.exp (-(x * (t - 1)))) (Ioi 1) := by
  refine ((integrableOn_rpow_mul_exp_Ioi_one (a + 1) hx).sub
    (integrableOn_rpow_mul_exp_Ioi_one a hx)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add_one (zero_lt_one.trans ht).ne']; ring

/-- Integral representation of `deriv (gammaLowerTailFactor a) x` on `Set.Ioo 0 1` (`0 < a, 0 < x`).
-/
theorem deriv_gammaLowerTailFactor_eq_integral_Ioo {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    deriv (gammaLowerTailFactor a) x =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) * Real.exp (x * (1 - t)) := by
  rw [deriv_gammaLowerTailFactor_eq_sub ha hx, gammaLowerTailFactor_eq_integral_Ioo ha hx,
    gammaLowerTailFactor_eq_integral_Ioo (by linarith) hx,
    ← integral_sub (integrableOn_rpow_mul_exp_Ioo ha x)
      (integrableOn_rpow_mul_exp_Ioo (by linarith) x)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add_one ht.1.ne']; ring

/-- Integral representation of `deriv (gammaUpperTailFactor a) x` on `Set.Ioi 1` (`0 < a, 0 < x`).
-/
theorem deriv_gammaUpperTailFactor_eq_neg_integral_Ioi_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    deriv (gammaUpperTailFactor a) x =
      -∫ t in Ioi (1 : ℝ), t ^ (a - 1) * (t - 1) * Real.exp (-(x * (t - 1))) := by
  rw [deriv_gammaUpperTailFactor_eq_sub ha hx, gammaUpperTailFactor_eq_integral_Ioi_one ha hx,
    gammaUpperTailFactor_eq_integral_Ioi_one (by linarith) hx,
    ← integral_sub (integrableOn_rpow_mul_exp_Ioi_one a hx)
      (integrableOn_rpow_mul_exp_Ioi_one (a + 1) hx), ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add_one (zero_lt_one.trans ht).ne']; ring

/-- For `0 < a` and `0 < x`, `0 < deriv (gammaLowerTailFactor a) x`. -/
theorem deriv_gammaLowerTailFactor_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 < deriv (gammaLowerTailFactor a) x := by
  rw [deriv_gammaLowerTailFactor_eq_integral_Ioo ha hx]
  exact setIntegral_pos_of_forall_pos measurableSet_Ioo (by simp)
    (integrableOn_rpow_mul_sub_exp_Ioo ha x) fun t ht ↦
    mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (sub_pos.2 ht.2)) (Real.exp_pos _)

/-- For `0 < a` and `0 < x`, `deriv (gammaUpperTailFactor a) x < 0`. -/
theorem deriv_gammaUpperTailFactor_neg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    deriv (gammaUpperTailFactor a) x < 0 := by
  rw [deriv_gammaUpperTailFactor_eq_neg_integral_Ioi_one ha hx, neg_lt_zero]
  exact setIntegral_pos_of_forall_pos measurableSet_Ioi (by simp)
    (integrableOn_rpow_mul_sub_exp_Ioi_one a hx) fun t ht ↦
    mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _) (sub_pos.2 ht))
      (Real.exp_pos _)

private lemma contDiffOn_of_deriv_eq_sub {F : ℝ → ℝ → ℝ}
    (hd : ∀ {b x : ℝ}, 0 < b → 0 < x → HasDerivAt (F b) (F b x - F (b + 1) x) x)
    {a : ℝ} (ha : 0 < a) : ContDiffOn ℝ ∞ (F a) (Ioi 0) := by
  have hall : ∀ (n : ℕ) {b : ℝ}, 0 < b → ContDiffOn ℝ n (F b) (Ioi 0) := by
    intro n; induction n with
    | zero => exact fun hb ↦ contDiffOn_zero.2 fun x hx ↦
        (hd hb hx).continuousAt.continuousWithinAt
    | succ m ih =>
      intro b hb; push_cast; rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      exact ⟨fun x hx ↦ (hd hb hx).differentiableAt.differentiableWithinAt, by simp,
        ((ih hb).sub (ih (by linarith : 0 < b + 1))).congr fun x hx ↦ (hd hb hx).deriv⟩
  exact contDiffOn_infty.2 fun n ↦ hall n ha

/-- `gammaLowerTailFactor a` is smooth (`C^∞`) on `Set.Ioi 0` for every `0 < a`. -/
theorem contDiffOn_gammaLowerTailFactor {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ∞ (gammaLowerTailFactor a) (Ioi 0) :=
  contDiffOn_of_deriv_eq_sub hasDerivAt_gammaLowerTailFactor_eq_sub ha

/-- `gammaLowerTailFactor a` is `C²` on `Set.Ioi 0` for every `0 < a`. -/
theorem contDiffOn_two_gammaLowerTailFactor {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 2 (gammaLowerTailFactor a) (Ioi 0) :=
  (contDiffOn_gammaLowerTailFactor ha).of_le (by simp)

/-- `gammaLowerTailFactor a` is `C¹` on `Set.Ioi 0` for every `0 < a`. -/
theorem contDiffOn_one_gammaLowerTailFactor {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (gammaLowerTailFactor a) (Ioi 0) :=
  (contDiffOn_gammaLowerTailFactor ha).of_le (by simp)

/-- `gammaLowerTailFactor a` is continuous on `Set.Ioi 0` for every `0 < a`. -/
theorem continuousOn_gammaLowerTailFactor {a : ℝ} (ha : 0 < a) :
    ContinuousOn (gammaLowerTailFactor a) (Ioi 0) :=
  (contDiffOn_gammaLowerTailFactor ha).continuousOn

/-- `gammaUpperTailFactor a` is smooth (`C^∞`) on `Set.Ioi 0` for every `0 < a`. -/
theorem contDiffOn_gammaUpperTailFactor {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ∞ (gammaUpperTailFactor a) (Ioi 0) :=
  contDiffOn_of_deriv_eq_sub hasDerivAt_gammaUpperTailFactor_eq_sub ha

/-- `gammaUpperTailFactor a` is `C²` on `Set.Ioi 0` for every `0 < a`. -/
theorem contDiffOn_two_gammaUpperTailFactor {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 2 (gammaUpperTailFactor a) (Ioi 0) :=
  (contDiffOn_gammaUpperTailFactor ha).of_le (by simp)

/-- `gammaUpperTailFactor a` is `C¹` on `Set.Ioi 0` for every `0 < a`. -/
theorem contDiffOn_one_gammaUpperTailFactor {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (gammaUpperTailFactor a) (Ioi 0) :=
  (contDiffOn_gammaUpperTailFactor ha).of_le (by simp)

/-- `gammaUpperTailFactor a` is continuous on `Set.Ioi 0` for every `0 < a`. -/
theorem continuousOn_gammaUpperTailFactor {a : ℝ} (ha : 0 < a) :
    ContinuousOn (gammaUpperTailFactor a) (Ioi 0) :=
  (contDiffOn_gammaUpperTailFactor ha).continuousOn

/-- For `0 < a` and `0 < x`, `0 < deriv (deriv (gammaLowerTailFactor a)) x`. -/
theorem deriv2_gammaLowerTailFactor_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 < deriv (deriv (gammaLowerTailFactor a)) x := by
  have hd : HasDerivAt (deriv (gammaLowerTailFactor a))
      ((gammaLowerTailFactor a x - gammaLowerTailFactor (a + 1) x) -
        (gammaLowerTailFactor (a + 1) x - gammaLowerTailFactor (a + 1 + 1) x)) x :=
    ((hasDerivAt_gammaLowerTailFactor_eq_sub ha hx).sub
      (hasDerivAt_gammaLowerTailFactor_eq_sub (by linarith : 0 < a + 1) hx)).congr_of_eventuallyEq
      (by filter_upwards [eventually_gt_nhds hx] with y hy
          exact deriv_gammaLowerTailFactor_eq_sub ha hy)
  rw [hd.deriv, ← deriv_gammaLowerTailFactor_eq_sub ha hx,
    ← deriv_gammaLowerTailFactor_eq_sub (by linarith : 0 < a + 1) hx,
    deriv_gammaLowerTailFactor_eq_integral_Ioo ha hx,
    deriv_gammaLowerTailFactor_eq_integral_Ioo (by linarith : 0 < a + 1) hx,
    ← integral_sub (integrableOn_rpow_mul_sub_exp_Ioo ha x)
      (integrableOn_rpow_mul_sub_exp_Ioo (by linarith : 0 < a + 1) x)]
  refine setIntegral_pos_of_forall_pos measurableSet_Ioo (by simp)
    ((integrableOn_rpow_mul_sub_exp_Ioo ha x).sub
      (integrableOn_rpow_mul_sub_exp_Ioo (by linarith : 0 < a + 1) x)) fun t ht ↦ ?_
  have hrew : t ^ (a - 1) * (1 - t) * Real.exp (x * (1 - t)) -
      t ^ (a + 1 - 1) * (1 - t) * Real.exp (x * (1 - t)) =
      t ^ (a - 1) * (1 - t) ^ 2 * Real.exp (x * (1 - t)) := by
    rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add_one ht.1.ne']; ring
  rw [hrew]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (sq_pos_of_pos (sub_pos.2 ht.2)))
    (Real.exp_pos _)

/-- For `0 < a` and `0 < x`, `0 < deriv (deriv (gammaUpperTailFactor a)) x`. -/
theorem deriv2_gammaUpperTailFactor_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 < deriv (deriv (gammaUpperTailFactor a)) x := by
  have hd : HasDerivAt (deriv (gammaUpperTailFactor a))
      ((gammaUpperTailFactor a x - gammaUpperTailFactor (a + 1) x) -
        (gammaUpperTailFactor (a + 1) x - gammaUpperTailFactor (a + 1 + 1) x)) x :=
    ((hasDerivAt_gammaUpperTailFactor_eq_sub ha hx).sub
      (hasDerivAt_gammaUpperTailFactor_eq_sub (by linarith : 0 < a + 1) hx)).congr_of_eventuallyEq
      (by filter_upwards [eventually_gt_nhds hx] with y hy
          exact deriv_gammaUpperTailFactor_eq_sub ha hy)
  rw [hd.deriv, ← deriv_gammaUpperTailFactor_eq_sub ha hx,
    ← deriv_gammaUpperTailFactor_eq_sub (by linarith : 0 < a + 1) hx,
    deriv_gammaUpperTailFactor_eq_neg_integral_Ioi_one ha hx,
    deriv_gammaUpperTailFactor_eq_neg_integral_Ioi_one (by linarith : 0 < a + 1) hx, sub_neg_eq_add,
    neg_add_eq_sub, ← integral_sub (integrableOn_rpow_mul_sub_exp_Ioi_one (a + 1) hx)
      (integrableOn_rpow_mul_sub_exp_Ioi_one a hx)]
  refine setIntegral_pos_of_forall_pos measurableSet_Ioi (by simp)
    ((integrableOn_rpow_mul_sub_exp_Ioi_one (a + 1) hx).sub
      (integrableOn_rpow_mul_sub_exp_Ioi_one a hx)) fun t ht ↦ ?_
  have hrew : t ^ (a + 1 - 1) * (t - 1) * Real.exp (-(x * (t - 1))) -
      t ^ (a - 1) * (t - 1) * Real.exp (-(x * (t - 1))) =
      t ^ (a - 1) * (t - 1) ^ 2 * Real.exp (-(x * (t - 1))) := by
    rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add_one (zero_lt_one.trans ht).ne']; ring
  rw [hrew]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _)
    (sq_pos_of_pos (sub_pos.2 ht))) (Real.exp_pos _)

/-- `gammaLowerTailFactor a` is strictly increasing on `Set.Ioi 0` for every `0 < a`. -/
theorem strictMonoOn_gammaLowerTailFactor {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (gammaLowerTailFactor a) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_gammaLowerTailFactor ha) fun _ hx ↦
    deriv_gammaLowerTailFactor_pos ha (by rwa [interior_Ioi] at hx)

/-- `gammaUpperTailFactor a` is strictly decreasing on `Set.Ioi 0` for every `0 < a`. -/
theorem strictAntiOn_gammaUpperTailFactor {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (gammaUpperTailFactor a) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_gammaUpperTailFactor ha) fun _ hx ↦
    deriv_gammaUpperTailFactor_neg ha (by rwa [interior_Ioi] at hx)

/-- `gammaLowerTailFactor a` is strictly convex on `Set.Ioi 0` for every `0 < a`. -/
theorem strictConvexOn_gammaLowerTailFactor {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Ioi 0) (gammaLowerTailFactor a) :=
  strictConvexOn_of_deriv2_pos' (convex_Ioi 0) (continuousOn_gammaLowerTailFactor ha) fun _ hx ↦ by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
      deriv2_gammaLowerTailFactor_pos ha hx

/-- `gammaUpperTailFactor a` is strictly convex on `Set.Ioi 0` for every `0 < a`. -/
theorem strictConvexOn_gammaUpperTailFactor {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Ioi 0) (gammaUpperTailFactor a) :=
  strictConvexOn_of_deriv2_pos' (convex_Ioi 0) (continuousOn_gammaUpperTailFactor ha) fun _ hx ↦ by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
      deriv2_gammaUpperTailFactor_pos ha hx

end TailFactors

/-! ### 3. Marsaglia Incomplete-Gamma and Stirling-Ratio Bounds -/

section MarsagliaBounds

private lemma integral_Ioi_exp_neg_half_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(a / 2 * t ^ 2)) = Real.sqrt (Real.pi / (2 * a)) := by
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-(a / 2 * t ^ 2)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(a / 2) * t ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
  rw [h1, integral_gaussian_Ioi (a / 2)]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [div_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le (half_pos ha).le),
    Real.sq_sqrt (div_nonneg Real.pi_pos.le (by positivity))]
  field_simp [ha.ne']

private lemma exp_mul_rpow_exp_eq {a t : ℝ} :
    Real.exp t * ((Real.exp t) ^ (a - 1) * Real.exp (-(a * (Real.exp t - 1)))) =
      Real.exp (-(a * (Real.exp t - 1 - t))) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← mul_assoc, ← Real.exp_add,
    ← Real.exp_add]; congr 1; ring

private lemma one_sub_le_exp_neg_add_half_sq {t : ℝ} (ht : 0 ≤ t) :
    1 - t ≤ Real.exp (-(t + t ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun u ↦ (1 - u) * Real.exp (u + u ^ 2 / 2)
  have hgd : ∀ u : ℝ, HasDerivAt g (-(u ^ 2 * Real.exp (u + u ^ 2 / 2))) u := fun u ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub 1
    have hp : HasDerivAt (fun v : ℝ ↦ v + v ^ 2 / 2) (1 + u) u :=
      ((hasDerivAt_id' u).fun_add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun v : ℝ ↦ Real.exp (v + v ^ 2 / 2))
        ((1 + u) * Real.exp (u + u ^ 2 / 2)) u := by simpa [mul_comm] using hp.exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hanti : Antitone g := antitone_of_deriv_nonpos (fun u ↦ (hgd u).differentiableAt) fun u ↦ by
    rw [(hgd u).deriv]; exact neg_nonpos.2 (mul_nonneg (sq_nonneg u) (Real.exp_nonneg _))
  have hle : g t ≤ 1 := (hanti ht).trans_eq (by simp [g])
  calc 1 - t = g t * Real.exp (-(t + t ^ 2 / 2)) := by
        dsimp only [g]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-(t + t ^ 2 / 2)) := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = Real.exp (-(t + t ^ 2 / 2)) := one_mul _

/-- Marsaglia upper incomplete-gamma bound: for every `0 < a`,
`gammaUpperTailFactor a a ≤ Real.sqrt (Real.pi / (2 * a))`. -/
theorem gammaUpperTailFactor_self_le {a : ℝ} (ha : 0 < a) :
    gammaUpperTailFactor a a ≤ Real.sqrt (Real.pi / (2 * a)) := by
  rw [gammaUpperTailFactor_eq_integral_Ioi_one ha ha]
  have hsub := integral_comp_exp_Ioi (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-(a * (u - 1)))) 0
  rw [Real.exp_zero] at hsub
  have hint_u : IntegrableOn
      (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-(a * (u - 1)))) (Ioi (Real.exp 0)) := by
    rw [Real.exp_zero]; exact integrableOn_rpow_mul_exp_Ioi_one a ha
  have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * (Real.exp t - 1 - t)))) (Ioi 0) :=
    ((integrableOn_comp_exp_Ioi _ 0).2 hint_u).congr_fun
      (fun t _ ↦ by simpa only [smul_eq_mul] using exp_mul_rpow_exp_eq (a := a) (t := t))
      measurableSet_Ioi
  have hint_g : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a / 2 * t ^ 2))) (Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff.2 (half_pos ha)).congr_fun
      (fun _ _ ↦ by ring_nf) measurableSet_Ioi
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioi
    (fun t _ ↦ by simpa only [smul_eq_mul] using exp_mul_rpow_exp_eq (a := a) (t := t)),
    ← integral_Ioi_exp_neg_half_mul_sq ha]
  exact setIntegral_mono_on hint_t hint_g measurableSet_Ioi fun t ht ↦
    Real.exp_le_exp.2 (by nlinarith [Real.quadratic_le_exp_of_nonneg ht.le])

/-- Marsaglia lower incomplete-gamma bound: for every `0 < a`,
`gammaLowerTailFactor a a ≤ Real.sqrt (Real.pi / (2 * a)) + 1 / a`. -/
theorem gammaLowerTailFactor_self_le {a : ℝ} (ha : 0 < a) :
    gammaLowerTailFactor a a ≤ Real.sqrt (Real.pi / (2 * a)) + 1 / a := by
  have hrec := gammaLowerTailFactor_add_one ha ha; rw [div_self ha.ne', one_mul] at hrec
  rw [show gammaLowerTailFactor a a = gammaLowerTailFactor (a + 1) a + 1 / a by linarith]; gcongr
  rw [gammaLowerTailFactor_eq_integral_Ioo (by linarith : 0 < a + 1) ha,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hflip := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ t ^ (a + 1 - 1) * Real.exp (a * (1 - t))) 1 (a := (0 : ℝ)) (b := 1)
  rw [sub_self, sub_zero] at hflip; rw [← hflip]; simp only [add_sub_cancel_right, sub_sub_cancel]
  have hcont : Continuous fun t : ℝ ↦ (1 - t) ^ a * Real.exp (a * t) :=
    ((Real.continuous_rpow_const ha.le).comp (continuous_const.sub continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint_g : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a / 2 * t ^ 2))) (Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff.2 (half_pos ha)).congr_fun
      (fun _ _ ↦ by ring_nf) measurableSet_Ioi
  have hint_mid : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(a / 2 * t ^ 2))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (hint_g.mono_set Ioc_subset_Ioi_self)
  have h1 : (∫ t in (0 : ℝ)..1, (1 - t) ^ a * Real.exp (a * t)) ≤
      ∫ t in (0 : ℝ)..1, Real.exp (-(a / 2 * t ^ 2)) :=
    intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1) hint_mid
      fun t ht ↦ (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.2 ht.2) (one_sub_le_exp_neg_add_half_sq ht.1) ha.le)
        (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring)
  have h2 : (∫ t in (0 : ℝ)..1, Real.exp (-(a / 2 * t ^ 2))) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-(a / 2 * t ^ 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set hint_g (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      Ioc_subset_Ioi_self.eventuallySubset
  exact (h1.trans h2).trans_eq (integral_Ioi_exp_neg_half_mul_sq ha)

/-- Stirling-ratio upper bound: for every `0 < a`,
`Real.Gamma a * a ^ (-a) * Real.exp a ≤ Real.sqrt (2 * Real.pi) / Real.sqrt a + 1 / a`. -/
theorem gamma_mul_rpow_neg_mul_exp_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma a * a ^ (-a) * Real.exp a ≤ Real.sqrt (2 * Real.pi) / Real.sqrt a + 1 / a := by
  have hsum := gammaLowerTailFactor_add_gammaUpperTailFactor ha ha
  have htwo : 2 * Real.sqrt (Real.pi / (2 * a)) = Real.sqrt (2 * Real.pi) / Real.sqrt a := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le (by positivity)),
      Real.sq_sqrt (by positivity), Real.sq_sqrt ha.le]; field_simp [ha.ne']
  linarith [gammaLowerTailFactor_self_le ha, gammaUpperTailFactor_self_le ha]

/-- At `x = a > 0`, `gammaUpperTailFactor a a < gammaLowerTailFactor a a`. -/
theorem gammaUpperTailFactor_self_lt_gammaLowerTailFactor_self {a : ℝ} (ha : 0 < a) :
    gammaUpperTailFactor a a < gammaLowerTailFactor a a := by
  let g : ℝ → ℝ := fun u ↦ u ^ (a - 1) * Real.exp (-(a * (u - 1)))
  let k : ℝ → ℝ := fun t ↦ Real.exp (-(a * (Real.exp t - 1 - t)))
  have hgk : ∀ t : ℝ, Real.exp t • g (Real.exp t) = k t := fun t ↦ by
    simpa only [g, k, smul_eq_mul] using exp_mul_rpow_exp_eq (a := a) (t := t)
  have hint_g : IntegrableOn g (Ioi 0) :=
    IntegrableOn.congr_fun
      ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos ha ha le_rfl).const_mul (Real.exp a))
      (fun _ _ ↦ by dsimp only [g]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
      measurableSet_Ioi
  have hint_k : Integrable k := ((integrable_comp_exp g).2 hint_g).congr (ae_of_all _ hgk)
  have hpsi : gammaUpperTailFactor a a = ∫ t in Ioi (0 : ℝ), k t := by
    rw [gammaUpperTailFactor_eq_integral_Ioi_one ha ha]
    have hsub := integral_comp_exp_Ioi g 0; rw [Real.exp_zero] at hsub; rw [← hsub]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hgk t
  have htot : gammaLowerTailFactor a a + gammaUpperTailFactor a a = ∫ t : ℝ, k t := by
    have hg_int : ∫ y in Ioi (0 : ℝ), g y = Real.Gamma a * a ^ (-a) * Real.exp a := by
      have h1 : ∫ y in Ioi (0 : ℝ), g y =
          Real.exp a * ∫ y in Ioi (0 : ℝ), y ^ (a - 1) * Real.exp (-(a * y)) := by
        rw [← MeasureTheory.integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          dsimp only [g]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [h1, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul ha ha]
      exact (mul_comm (Real.exp a) (a ^ (-a) * Real.Gamma a)).trans (by ring)
    rw [gammaLowerTailFactor_add_gammaUpperTailFactor ha ha, ← hg_int, ← integral_comp_exp g]
    exact integral_congr_ae (ae_of_all _ hgk)
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint_k
  rw [compl_Ioi, ← htot, ← hpsi] at hsplit
  have hphi : gammaLowerTailFactor a a = ∫ t in Ioi (0 : ℝ), k (-t) :=
    (by linarith : gammaLowerTailFactor a a = ∫ t in Iic (0 : ℝ), k t).trans (by simp)
  rw [hpsi, hphi, ← sub_pos, ← integral_sub hint_k.comp_neg.integrableOn hint_k.integrableOn]
  refine setIntegral_pos_of_forall_pos measurableSet_Ioi (by simp)
    (hint_k.comp_neg.integrableOn.sub hint_k.integrableOn) fun t ht ↦ ?_
  rw [sub_pos]; dsimp only [k]; refine Real.exp_lt_exp.2 ?_
  have hd : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ Real.exp v - Real.exp (-v) - 2 * v)
      ((Real.exp u - 1) ^ 2 * Real.exp (-u)) u := fun u ↦ by
    have h2 : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have h3 : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by simpa using (hasDerivAt_id' u).const_mul 2
    refine (((Real.hasDerivAt_exp u).sub h2).sub h3).congr_deriv ?_
    have hexp : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp u - -Real.exp (-u) - 2
        = Real.exp u * (Real.exp u * Real.exp (-u)) -
            2 * (Real.exp u * Real.exp (-u)) + Real.exp (-u) := by rw [hexp]; ring
      _ = (Real.exp u - 1) ^ 2 * Real.exp (-u) := by ring
  have hsm : StrictMonoOn (fun v : ℝ ↦ Real.exp v - Real.exp (-v) - 2 * v) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      fun u hu ↦ by
        rw [interior_Ici] at hu; rw [(hd u).deriv]
        exact mul_pos (sq_pos_of_pos (sub_pos.2 (Real.one_lt_exp_iff.2 hu))) (Real.exp_pos _)
  have hpos : 0 < Real.exp t - Real.exp (-t) - 2 * t := by
    simpa using hsm (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht
  nlinarith

/-- For all `0 < a` and `0 < x`,
`min (gammaLowerTailFactor a x) (gammaUpperTailFactor a x) ≤ gammaLowerTailFactor a a`. -/
theorem min_gammaTailFactor_le_gammaLowerTailFactor_self {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    min (gammaLowerTailFactor a x) (gammaUpperTailFactor a x) ≤ gammaLowerTailFactor a a := by
  rcases le_total x a with hxa | hax
  · exact (min_le_left _ _).trans ((strictMonoOn_gammaLowerTailFactor ha).monotoneOn hx ha hxa)
  · exact (min_le_right _ _).trans
      (((strictAntiOn_gammaUpperTailFactor ha).antitoneOn ha hx hax).trans
        (gammaUpperTailFactor_self_lt_gammaLowerTailFactor_self ha).le)

/-- Uniform Marsaglia tail-factor bound: for all `0 < a` and `0 < x`,
`min (gammaLowerTailFactor a x) (gammaUpperTailFactor a x) ≤ Real.sqrt (Real.pi / (2 * a)) + 1 / a`.
-/
theorem min_gammaTailFactor_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    min (gammaLowerTailFactor a x) (gammaUpperTailFactor a x) ≤
      Real.sqrt (Real.pi / (2 * a)) + 1 / a :=
  (min_gammaTailFactor_le_gammaLowerTailFactor_self ha hx).trans (gammaLowerTailFactor_self_le ha)

end MarsagliaBounds

/-! ### 4. Canonical Gamma Stein Solution, ODE, Call-Payoff Green Kernel, and Benchmarks -/

section GammaSteinSolution

/-- Canonical solution `f_{r, s, h}` to the gamma Stein equation
`x * f'(x) + (r - s * x) * f(x) = h(x) - ∫ z, h z ∂gammaMeasure r s`, extended linearly on
`(-∞, 0]` and totalized to `0` outside `0 < r ∧ 0 < s`. -/
noncomputable def gammaSteinSol (r s : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < r ∧ 0 < s then
    if 0 < x then
      x ^ (-r) * Real.exp (s * x) *
        ∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-(s * u)) *
          (h u - ∫ z, h z ∂gammaMeasure r s)
    else
      (h 0 - ∫ z, h z ∂gammaMeasure r s) / r +
        x * ((s * (h 0 - ∫ z, h z ∂gammaMeasure r s) + r * deriv h 0) / (r * (r + 1)))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.gammaSteinSol`. -/
lemma gammaSteinSol_def (r s : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    gammaSteinSol r s h x =
      if 0 < r ∧ 0 < s then
        if 0 < x then
          x ^ (-r) * Real.exp (s * x) *
            ∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-(s * u)) *
              (h u - ∫ z, h z ∂gammaMeasure r s)
        else
          (h 0 - ∫ z, h z ∂gammaMeasure r s) / r +
            x * ((s * (h 0 - ∫ z, h z ∂gammaMeasure r s) + r * deriv h 0) / (r * (r + 1)))
      else 0 := by rfl

/-- Evaluation of `gammaSteinSol r s h x` for `0 < r`, `0 < s`, and `0 < x`. -/
theorem gammaSteinSol_of_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) :
    gammaSteinSol r s h x =
      x ^ (-r) * Real.exp (s * x) *
        ∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-(s * u)) *
          (h u - ∫ z, h z ∂gammaMeasure r s) := by
  rw [gammaSteinSol_def, ite_eq_left ⟨hr, hs⟩, ite_eq_left hx]

/-- Evaluation of `gammaSteinSol r s h x` on `x ≤ 0` when `0 < r` and `0 < s`. -/
theorem gammaSteinSol_of_nonpos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : ℝ → ℝ) {x : ℝ}
    (hx : x ≤ 0) :
    gammaSteinSol r s h x =
      (h 0 - ∫ z, h z ∂gammaMeasure r s) / r +
        x * ((s * (h 0 - ∫ z, h z ∂gammaMeasure r s) + r * deriv h 0) / (r * (r + 1))) := by
  rw [gammaSteinSol_def, ite_eq_left ⟨hr, hs⟩, ite_eq_right hx.not_gt]

/-- Origin value `gammaSteinSol r s h 0 = (h 0 - ∫ z, h z ∂gammaMeasure r s) / r` (`0 < r, 0 < s`).
-/
@[grind =] theorem gammaSteinSol_zero {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : ℝ → ℝ) :
    gammaSteinSol r s h 0 = (h 0 - ∫ z, h z ∂gammaMeasure r s) / r := by
  rw [gammaSteinSol_of_nonpos hr hs h le_rfl, zero_mul, add_zero]

/-- For nonpositive shape `r ≤ 0`, `gammaSteinSol r s h x = 0`. -/
@[simp, grind =] lemma gammaSteinSol_of_nonpos_left {r : ℝ} (hr : r ≤ 0) (s : ℝ) (h : ℝ → ℝ)
    (x : ℝ) : gammaSteinSol r s h x = 0 := by
  rw [gammaSteinSol_def, ite_eq_right (fun hp ↦ hr.not_gt hp.1)]

/-- For nonpositive rate `s ≤ 0`, `gammaSteinSol r s h x = 0`. -/
@[simp, grind =] lemma gammaSteinSol_of_nonpos_right (r : ℝ) {s : ℝ} (hs : s ≤ 0) (h : ℝ → ℝ)
    (x : ℝ) : gammaSteinSol r s h x = 0 := by
  rw [gammaSteinSol_def, ite_eq_right (fun hp ↦ hs.not_gt hp.2)]

/-- `gammaSteinSol r s` vanishes on constant test functions. -/
@[simp] theorem gammaSteinSol_const (r s c x : ℝ) : gammaSteinSol r s (fun _ ↦ c) x = 0 := by
  rw [gammaSteinSol_def]; split_ifs with hp
  · have : IsProbabilityMeasure (gammaMeasure r s) := isProbabilityMeasure_gammaMeasure hp.1 hp.2
    simp
  · have : IsProbabilityMeasure (gammaMeasure r s) := isProbabilityMeasure_gammaMeasure hp.1 hp.2
    simp
  · rfl

/-- Scalar homogeneity of `gammaSteinSol r s` in the test function `h`. -/
theorem gammaSteinSol_const_mul (r s c : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    gammaSteinSol r s (fun u ↦ c * h u) x = c * gammaSteinSol r s h x := by
  rw [gammaSteinSol_def, gammaSteinSol_def]; split_ifs with hp
  · have hint : (∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-(s * u)) *
          (c * h u - ∫ z, c * h z ∂gammaMeasure r s)) =
        c * ∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-(s * u)) *
          (h u - ∫ z, h z ∂gammaMeasure r s) := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [integral_const_mul]; ring
    rw [hint]; ring
  · rw [integral_const_mul, deriv_const_mul_field']; ring
  · simp

/-- Density form `f_{r,s,h}(x) = (x * γ_{r,s}(x))⁻¹ * ∫ u in Ioc 0 x, h̃(u) * γ_{r,s}(u)`
for `0 < r`, `0 < s`, and `0 < x`. -/
theorem gammaSteinSol_eq_inv_mul_gammaPDFReal_mul_integral {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    gammaSteinSol r s h x =
      (x * gammaPDFReal r s x)⁻¹ *
        ∫ u in Ioc 0 x, (h u - ∫ z, h z ∂gammaMeasure r s) * gammaPDFReal r s u := by
  rw [gammaSteinSol_of_pos hr hs h hx, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  have hc : s ^ r / Real.Gamma r ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hs r).ne' (Real.Gamma_pos_of_pos hr).ne'
  have hint : (∫ u in Ioc 0 x, (h u - ∫ z, h z ∂gammaMeasure r s) * gammaPDFReal r s u) =
      (s ^ r / Real.Gamma r) * ∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-(s * u)) *
        (h u - ∫ z, h z ∂gammaMeasure r s) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hu.1.le]; ring
  have hxr : x * x ^ (r - 1) = x ^ r := by
    rw [mul_comm, ← Real.rpow_add_one hx.ne', sub_add_cancel]
  have hinv : (x * (s ^ r / Real.Gamma r * x ^ (r - 1) * Real.exp (-(s * x))))⁻¹ *
      (s ^ r / Real.Gamma r) = x ^ (-r) * Real.exp (s * x) := by
    rw [show x * (s ^ r / Real.Gamma r * x ^ (r - 1) * Real.exp (-(s * x))) =
        (s ^ r / Real.Gamma r) * (x * x ^ (r - 1)) * Real.exp (-(s * x)) by ring,
      hxr, mul_inv, mul_inv, ← Real.rpow_neg hx.le, ← Real.exp_neg, neg_neg]; field_simp [hc]
  rw [hint, ← mul_assoc, hinv]

/-- Unit-interval integral representation of `gammaSteinSol r s h x` (`0 < r, 0 < s, 0 < x`). -/
theorem gammaSteinSol_eq_integral_Ioo {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) :
    gammaSteinSol r s h x =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (r - 1) * Real.exp (s * x * (1 - t)) *
        (h (x * t) - ∫ z, h z ∂gammaMeasure r s) := by
  rw [gammaSteinSol_of_pos hr hs h hx]; exact mul_setIntegral_Ioc_eq_setIntegral_Ioo hx _

/-- Weighted half-line integrability of `u ^ (r - 1) * exp (-(s * u)) * (h u - E[h(Z)])` on
`Set.Ioi 0` when `Integrable h (gammaMeasure r s)`. -/
theorem integrableOn_rpow_mul_exp_mul_sub_integral_Ioi {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {h : ℝ → ℝ} (hh : Integrable h (gammaMeasure r s)) :
    IntegrableOn (fun u ↦ u ^ (r - 1) * Real.exp (-(s * u)) *
      (h u - ∫ z, h z ∂gammaMeasure r s)) (Ioi 0) := by
  have : IsProbabilityMeasure (gammaMeasure r s) := isProbabilityMeasure_gammaMeasure hr hs
  have hw := (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hr hs
      (fun z ↦ h z - ∫ w, h w ∂gammaMeasure r s)).1
    (hh.sub (integrable_const (∫ w, h w ∂gammaMeasure r s)))
  have hc : s ^ r / Real.Gamma r ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hs r).ne' (Real.Gamma_pos_of_pos hr).ne'
  refine IntegrableOn.congr_fun (hw.const_mul (s ^ r / Real.Gamma r)⁻¹) (fun _ _ ↦ ?_)
    measurableSet_Ioi
  simp only [smul_eq_mul]; field_simp [hc]

/-- Complementary upper-tail representation of `gammaSteinSol r s h x` (`0 < r, 0 < s, 0 < x`). -/
theorem gammaSteinSol_eq_neg_mul_integral_Ioi {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h : ℝ → ℝ}
    (hh : Integrable h (gammaMeasure r s)) {x : ℝ} (hx : 0 < x) :
    gammaSteinSol r s h x =
      -(x ^ (-r) * Real.exp (s * x) *
        ∫ u in Ioi x, u ^ (r - 1) * Real.exp (-(s * u)) *
          (h u - ∫ z, h z ∂gammaMeasure r s)) := by
  have : IsProbabilityMeasure (gammaMeasure r s) := isProbabilityMeasure_gammaMeasure hr hs
  let g : ℝ → ℝ := fun u ↦ u ^ (r - 1) * Real.exp (-(s * u)) * (h u - ∫ z, h z ∂gammaMeasure r s)
  have hint := integrableOn_rpow_mul_exp_mul_sub_integral_Ioi hr hs hh
  have hzero_gamma : ∫ z, (h z - ∫ w, h w ∂gammaMeasure r s) ∂gammaMeasure r s = 0 := by
    rw [integral_sub hh (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hr hs] at hzero_gamma
  have hpull : (∫ u in Ioi 0, (s ^ r / Real.Gamma r * u ^ (r - 1) * Real.exp (-(s * u))) •
      (h u - ∫ w, h w ∂gammaMeasure r s)) = (s ^ r / Real.Gamma r) * ∫ u in Ioi 0, g u := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [g, smul_eq_mul]; ring
  rw [hpull] at hzero_gamma
  have hc : s ^ r / Real.Gamma r ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos hs r).ne' (Real.Gamma_pos_of_pos hr).ne'
  have htot : ∫ u in Ioi 0, g u = 0 := (mul_eq_zero.1 hzero_gamma).resolve_left hc
  rw [← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx.le))] at htot
  rw [gammaSteinSol_of_pos hr hs h hx]
  change x ^ (-r) * Real.exp (s * x) * ∫ u in Ioc 0 x, g u = _
  rw [eq_neg_of_add_eq_zero_left htot, mul_neg]

/-- Expectation rescaling identity `∫ u, h (u / s) ∂gammaMeasure r 1 = ∫ z, h z ∂gammaMeasure r s`
for `0 < r` and `0 < s`. -/
theorem integral_div_rate_gammaMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : ℝ → ℝ) :
    ∫ u, h (u / s) ∂gammaMeasure r 1 = ∫ z, h z ∂gammaMeasure r s := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hr zero_lt_one,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hr hs]
  let k : ℝ → ℝ := fun z ↦ (s ^ r / Real.Gamma r * z ^ (r - 1) * Real.exp (-(s * z))) * h z
  have hsub := integral_comp_mul_left_Ioi k 0 (inv_pos.2 hs)
  rw [mul_zero, inv_inv, smul_eq_mul] at hsub
  have hscale : ∫ z in Ioi (0 : ℝ), k z = s⁻¹ * ∫ u in Ioi (0 : ℝ), k (s⁻¹ * u) := by
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  simp only [smul_eq_mul]; change _ = ∫ z in Ioi (0 : ℝ), k z
  rw [hscale, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_; dsimp only [k]
  have hrp : s⁻¹ * s ^ r * (s⁻¹ * u) ^ (r - 1) = 1 ^ r * u ^ (r - 1) := by
    rw [Real.one_rpow, one_mul, Real.mul_rpow (inv_nonneg.2 hs.le) hu.le,
      Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, ← Real.rpow_neg_one s, ← mul_assoc,
      ← Real.rpow_add hs, ← Real.rpow_add hs,
      show -1 + r + -(r - 1) = 0 by ring, Real.rpow_zero, one_mul]
  have hexp : Real.exp (-(s * (s⁻¹ * u))) = Real.exp (-(1 * u)) := by congr 1; field_simp [hs.ne']
  calc 1 ^ r / Real.Gamma r * u ^ (r - 1) * Real.exp (-(1 * u)) * h (u / s)
      = (1 ^ r * u ^ (r - 1)) / Real.Gamma r * Real.exp (-(1 * u)) * h (u / s) := by ring
    _ = (s⁻¹ * s ^ r * (s⁻¹ * u) ^ (r - 1)) / Real.Gamma r *
          Real.exp (-(s * (s⁻¹ * u))) * h (s⁻¹ * u) := by
        rw [hrp, hexp, show u / s = s⁻¹ * u by ring]
    _ = s⁻¹ * (s ^ r / Real.Gamma r * (s⁻¹ * u) ^ (r - 1) *
          Real.exp (-(s * (s⁻¹ * u))) * h (s⁻¹ * u)) := by ring

/-- Scale equivariance `gammaSteinSol r s h (w / s) = gammaSteinSol r 1 (fun u ↦ h (u / s)) w`
for `0 < r`, `0 < s`, and all `w : ℝ`. -/
theorem gammaSteinSol_div_rate {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : ℝ → ℝ) (w : ℝ) :
    gammaSteinSol r s h (w / s) = gammaSteinSol r 1 (fun u ↦ h (u / s)) w := by
  rcases lt_or_ge 0 w with hw | hw
  · rw [gammaSteinSol_eq_integral_Ioo hr hs h (div_pos hw hs),
      gammaSteinSol_eq_integral_Ioo hr zero_lt_one _ hw, integral_div_rate_gammaMeasure hr hs h]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [show s * (w / s) * (1 - t) = 1 * w * (1 - t) by field_simp [hs.ne'],
      show w / s * t = w * t / s by ring]
  · rw [gammaSteinSol_of_nonpos hr hs h (div_nonpos_of_nonpos_of_nonneg hw hs.le),
      gammaSteinSol_of_nonpos hr zero_lt_one _ hw, zero_div, integral_div_rate_gammaMeasure hr hs h]
    have hder : deriv (fun u ↦ h (u / s)) 0 = s⁻¹ * deriv h 0 := by
      rw [show (fun u : ℝ ↦ h (u / s)) = fun u ↦ h (s⁻¹ * u) from funext fun _ ↦ by ring_nf,
        deriv_comp_mul_left, mul_zero, smul_eq_mul]
    rw [hder]; field_simp [hr.ne', hs.ne', (by linarith : r + 1 ≠ 0)]

/-- At `x = 0`, `gammaSteinOp r s (gammaSteinSol r s h) 0 = h 0 - ∫ z, h z ∂gammaMeasure r s`. -/
theorem gammaSteinOp_gammaSteinSol_zero {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : ℝ → ℝ) :
    gammaSteinOp r s (gammaSteinSol r s h) 0 = h 0 - ∫ z, h z ∂gammaMeasure r s := by
  rw [gammaSteinOp_apply_zero, gammaSteinSol_zero hr hs h, mul_div_cancel₀ _ hr.ne']

/-- Pointwise derivative of `gammaSteinSol r s h` on `(0, ∞)` for continuous `Γ(r, s)`-integrable
test functions `h`. -/
theorem hasDerivAt_gammaSteinSol {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ioi 0)) (hh : Integrable h (gammaMeasure r s)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gammaSteinSol r s h)
      ((-r / x + s) * gammaSteinSol r s h x + (h x - ∫ z, h z ∂gammaMeasure r s) / x) x := by
  let g : ℝ → ℝ := fun u ↦ u ^ (r - 1) * Real.exp (-(s * u)) * (h u - ∫ z, h z ∂gammaMeasure r s)
  have hg_cont : ContinuousOn g (Ioi 0) := fun u hu ↦
    (((Real.continuousAt_rpow_const u (r - 1) (Or.inl hu.ne')).mul
      ((Real.continuous_exp.comp
        (continuous_neg.comp (continuous_const.mul continuous_id))).continuousAt)
          |>.continuousWithinAt)).mul ((hcont u hu).sub continuousWithinAt_const)
  have ha : 0 < x / 2 := half_pos hx
  have hax : x / 2 < x := half_lt_self hx
  have hint_g := integrableOn_rpow_mul_exp_mul_sub_integral_Ioi hr hs hh
  have hint_ax : IntervalIntegrable g volume (x / 2) x :=
    (hg_cont.mono (by rw [uIcc_of_le hax.le]; exact fun u hu ↦ ha.trans_le hu.1)).intervalIntegrable
  have hd_int : HasDerivAt (fun y ↦ ∫ u in Ioc 0 y, g u) (g x) x := by
    have hd0 : HasDerivAt (fun y ↦ ∫ u in (x / 2)..y, g u) (g x) x :=
      intervalIntegral.integral_hasDerivAt_right hint_ax
        (hg_cont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
        (hg_cont.continuousAt (isOpen_Ioi.mem_nhds hx))
    refine (hd0.const_add (∫ u in Ioc 0 (x / 2), g u)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hax] with y hy
    rw [intervalIntegral.integral_of_le hy.le,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_g.mono_set Ioc_subset_Ioi_self) (hint_g.mono_set fun u hu ↦ ha.trans hu.1),
      Ioc_union_Ioc_eq_Ioc ha.le hy.le]
  refine (((hasDerivAt_rpow_neg_mul_exp_mul r s hx).mul hd_int).congr_deriv ?_)
    |>.congr_of_eventuallyEq ?_
  · rw [gammaSteinSol_of_pos hr hs h hx]; dsimp only [g]
    have hrp : x ^ (-r) * x ^ (r - 1) = x⁻¹ := by
      rw [← Real.rpow_add hx, show -r + (r - 1) = -1 by ring, Real.rpow_neg_one]
    have hexp : Real.exp (s * x) * Real.exp (-(s * x)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [div_eq_mul_inv]
    calc (-r / x + s) * (x ^ (-r) * Real.exp (s * x)) * (∫ u in Ioc 0 x, g u) +
            x ^ (-r) * Real.exp (s * x) *
              (x ^ (r - 1) * Real.exp (-(s * x)) * (h x - ∫ z, h z ∂gammaMeasure r s))
        = (-r / x + s) * (x ^ (-r) * Real.exp (s * x) * ∫ u in Ioc 0 x, g u) +
            (x ^ (-r) * x ^ (r - 1)) * (Real.exp (s * x) * Real.exp (-(s * x))) *
              (h x - ∫ z, h z ∂gammaMeasure r s) := by ring
      _ = (-r / x + s) * (x ^ (-r) * Real.exp (s * x) * ∫ u in Ioc 0 x, g u) +
            (h x - ∫ z, h z ∂gammaMeasure r s) * x⁻¹ := by rw [hrp, hexp]; ring
  · filter_upwards [eventually_gt_nhds hx] with y hy using gammaSteinSol_of_pos hr hs h hy

/-- Derivative formula for `gammaSteinSol r s h` on `(0, ∞)`. -/
theorem deriv_gammaSteinSol {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ioi 0)) (hh : Integrable h (gammaMeasure r s)) {x : ℝ} (hx : 0 < x) :
    deriv (gammaSteinSol r s h) x =
      (-r / x + s) * gammaSteinSol r s h x + (h x - ∫ z, h z ∂gammaMeasure r s) / x :=
  (hasDerivAt_gammaSteinSol hr hs hcont hh hx).deriv

/-- `gammaSteinSol r s h` is `C¹` on `Set.Ioi 0` when `ContinuousOn h (Ioi 0)` and
`Integrable h (gammaMeasure r s)`. -/
theorem contDiffOn_one_gammaSteinSol {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ioi 0)) (hh : Integrable h (gammaMeasure r s)) :
    ContDiffOn ℝ 1 (gammaSteinSol r s h) (Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (gammaSteinSol r s h) (Ioi 0) := fun x hx ↦
    (hasDerivAt_gammaSteinSol hr hs hcont hh hx).differentiableAt.differentiableWithinAt
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨hdiff, by simp, contDiffOn_zero.2 ?_⟩
  refine ContinuousOn.congr ?_ fun x hx ↦ deriv_gammaSteinSol hr hs hcont hh hx
  exact (((continuousOn_const.div continuousOn_id fun _ hx ↦ (mem_Ioi.1 hx).ne').add
    continuousOn_const).mul hdiff.continuousOn).add
    ((hcont.sub continuousOn_const).div continuousOn_id fun _ hx ↦ (mem_Ioi.1 hx).ne')

/-- Exact gamma Stein ODE on `(0, ∞)`: `gammaSteinOp r s (gammaSteinSol r s h) x = h x - E[h(Z)]`.
-/
theorem gammaSteinOp_gammaSteinSol_of_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ioi 0)) (hh : Integrable h (gammaMeasure r s)) {x : ℝ} (hx : 0 < x) :
    gammaSteinOp r s (gammaSteinSol r s h) x = h x - ∫ z, h z ∂gammaMeasure r s := by
  rw [gammaSteinOp_apply, deriv_gammaSteinSol hr hs hcont hh hx]; field_simp [hx.ne']; ring

/-- Exact gamma Stein ODE on `[0, ∞)`: holds at `x = 0` and on `(0, ∞)`. -/
theorem gammaSteinOp_gammaSteinSol_of_nonneg {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ioi 0)) (hh : Integrable h (gammaMeasure r s)) {x : ℝ} (hx : 0 ≤ x) :
    gammaSteinOp r s (gammaSteinSol r s h) x = h x - ∫ z, h z ∂gammaMeasure r s :=
  hx.eq_or_lt.elim (fun h0 ↦ h0 ▸ gammaSteinOp_gammaSteinSol_zero hr hs h)
    (gammaSteinOp_gammaSteinSol_of_pos hr hs hcont hh)

/-- Every European call payoff `callPayoff t` is integrable under `gammaMeasure r s` (`0 < r, s`).
-/
theorem integrable_callPayoff_gammaMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    Integrable (callPayoff t) (gammaMeasure r s) := by
  have : IsProbabilityMeasure (gammaMeasure r s) := isProbabilityMeasure_gammaMeasure hr hs
  exact integrable_callPayoff_of_integrable_id
    ((TauCeti.Probability.memLp_id_gammaMeasure hr hs).integrable one_le_two) t

private lemma putPayoff_eq_callPayoff_add_sub (t w : ℝ) :
    max (t - w) 0 = callPayoff t w + (t - w) := by
  rcases le_total w t with h | h
  · rw [max_eq_left (sub_nonneg.2 h), callPayoff_of_le h, zero_add]
  · rw [max_eq_right (sub_nonpos.2 (by linarith)), callPayoff_of_ge h]; ring

private lemma integral_putPayoff_gammaMeasure_one {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∫ w, max (t - w) 0 ∂gammaMeasure r 1 = callPriceMeasure (gammaMeasure r 1) t + (t - r) := by
  have : IsProbabilityMeasure (gammaMeasure r 1) :=
    isProbabilityMeasure_gammaMeasure hr zero_lt_one
  have hid : Integrable (fun w : ℝ ↦ w) (gammaMeasure r 1) :=
    (TauCeti.Probability.memLp_id_gammaMeasure hr zero_lt_one).integrable one_le_two
  have hcall := integrable_callPayoff_gammaMeasure hr zero_lt_one t
  rw [funext (putPayoff_eq_callPayoff_add_sub t),
    integral_add (f := callPayoff t) (g := fun w ↦ t - w) hcall ((integrable_const t).sub hid),
    integral_sub (f := fun _ ↦ t) (g := fun w ↦ w) (integrable_const t) hid,
    integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_id_gammaMeasure hr zero_lt_one, div_one, callPriceMeasure_apply]

/-- Lower-branch call-payoff Green kernel formula: for `0 < r`, `0 < x`, and `x ≤ t`,
`gammaSteinSol r 1 (callPayoff t) x = -(callPriceMeasure (gammaMeasure r 1) t) * Φ_r(x)`. -/
theorem gammaSteinSol_callPayoff_of_le {r t x : ℝ} (hr : 0 < r) (hx : 0 < x) (hxt : x ≤ t) :
    gammaSteinSol r 1 (callPayoff t) x =
      -(callPriceMeasure (gammaMeasure r 1) t) * gammaLowerTailFactor r x := by
  rw [gammaSteinSol_of_pos hr zero_lt_one (callPayoff t) hx, one_mul,
    gammaLowerTailFactor_eq_integral_Ioc hr hx, ← callPriceMeasure_apply]
  have hint : (∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-(1 * u)) *
        (callPayoff t u - callPriceMeasure (gammaMeasure r 1) t)) =
      -(callPriceMeasure (gammaMeasure r 1) t) * ∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-u) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [callPayoff_of_le (hu.2.trans hxt), one_mul]; ring
  rw [hint]; ring

/-- Upper-branch call-payoff Green kernel formula: for `0 < r`, `0 < t`, and `t ≤ x`,
`gammaSteinSol r 1 (callPayoff t) x = -1 + (∫ w, max (t - w) 0 ∂gammaMeasure r 1) * Ψ_r(x)`. -/
theorem gammaSteinSol_callPayoff_of_ge {r t x : ℝ} (hr : 0 < r) (ht : 0 < t) (htx : t ≤ x) :
    gammaSteinSol r 1 (callPayoff t) x =
      -1 + (∫ w, max (t - w) 0 ∂gammaMeasure r 1) * gammaUpperTailFactor r x := by
  have hx : 0 < x := ht.trans_le htx
  rw [gammaSteinSol_eq_neg_mul_integral_Ioi hr zero_lt_one
      (integrable_callPayoff_gammaMeasure hr zero_lt_one t) hx,
    one_mul, ← callPriceMeasure_apply, integral_putPayoff_gammaMeasure_one hr t]
  have h1 := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := r + 1) hx
  have h0 := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := r) hx
  have hcongr : (∫ u in Ioi x, u ^ (r - 1) * Real.exp (-(1 * u)) *
        (callPayoff t u - callPriceMeasure (gammaMeasure r 1) t)) =
      ∫ u in Ioi x, (u ^ (r + 1 - 1) * Real.exp (-u) -
        (t + callPriceMeasure (gammaMeasure r 1) t) * (u ^ (r - 1) * Real.exp (-u))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [callPayoff_of_ge (htx.trans hu.le), one_mul,
      show r + 1 - 1 = (r - 1) + 1 by ring, Real.rpow_add_one (hx.trans hu).ne']; ring
  rw [hcongr, integral_sub h1 (h0.const_mul _), MeasureTheory.integral_const_mul,
    ← Real.upperIncompleteGamma_eq_integral hx.le, ← Real.upperIncompleteGamma_eq_integral hx.le,
    Real.upperIncompleteGamma_add_one hr hx.le, gammaUpperTailFactor_of_pos hr hx]
  calc -(x ^ (-r) * Real.exp x *
          (r * Real.upperIncompleteGamma r x + x ^ r * Real.exp (-x) -
            (t + callPriceMeasure (gammaMeasure r 1) t) * Real.upperIncompleteGamma r x))
      = -(x ^ (-r) * Real.exp x * (x ^ r * Real.exp (-x))) +
          (callPriceMeasure (gammaMeasure r 1) t + (t - r)) *
            (x ^ (-r) * Real.exp x * Real.upperIncompleteGamma r x) := by ring
    _ = -1 + (callPriceMeasure (gammaMeasure r 1) t + (t - r)) *
          (x ^ (-r) * Real.exp x * Real.upperIncompleteGamma r x) := by
        rw [rpow_neg_mul_exp_cancel hx]

/-- Green-kernel partition identity
`Φ_r(t) * C_{Γ(r,1)}(t) + Ψ_r(t) * ∫ w, max (t - w) 0 ∂Γ(r,1) = 1` for `0 < r` and `0 < t`. -/
theorem gammaLowerTailFactor_mul_callPriceMeasure_add_eq_one {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    gammaLowerTailFactor r t * callPriceMeasure (gammaMeasure r 1) t +
      gammaUpperTailFactor r t * (∫ w, max (t - w) 0 ∂gammaMeasure r 1) = 1 := by
  linarith [gammaSteinSol_callPayoff_of_le hr ht le_rfl,
    gammaSteinSol_callPayoff_of_ge hr ht le_rfl]

/-- Derivative Green-kernel cancellation
`Φ_r'(t) * C_{Γ(r,1)}(t) + Ψ_r'(t) * ∫ w, max (t - w) 0 ∂Γ(r,1) = 0` for `0 < r` and `0 < t`. -/
theorem deriv_gammaLowerTailFactor_mul_callPriceMeasure_add_eq_zero {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) :
    deriv (gammaLowerTailFactor r) t * callPriceMeasure (gammaMeasure r 1) t +
      deriv (gammaUpperTailFactor r) t * (∫ w, max (t - w) 0 ∂gammaMeasure r 1) = 0 := by
  have hsum := gammaLowerTailFactor_mul_callPriceMeasure_add_eq_one hr ht
  rw [integral_putPayoff_gammaMeasure_one hr t] at hsum ⊢
  rw [deriv_gammaLowerTailFactor hr ht, deriv_gammaUpperTailFactor hr ht]
  calc ((1 - r / t) * gammaLowerTailFactor r t + 1 / t) * callPriceMeasure (gammaMeasure r 1) t +
          ((1 - r / t) * gammaUpperTailFactor r t - 1 / t) *
            (callPriceMeasure (gammaMeasure r 1) t + (t - r))
      = (1 - r / t) * (gammaLowerTailFactor r t * callPriceMeasure (gammaMeasure r 1) t +
          gammaUpperTailFactor r t * (callPriceMeasure (gammaMeasure r 1) t + (t - r))) -
          (t - r) / t := by ring
    _ = (1 - r / t) * 1 - (t - r) / t := by rw [hsum]
    _ = 0 := by field_simp [ht.ne']; ring

private lemma integral_gammaMeasure_one_pos_of_subset {r : ℝ} (hr : 0 < r) {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : s ⊆ Ioi 0) (hvol : 0 < volume s) {g : ℝ → ℝ}
    (hg : Integrable g (gammaMeasure r 1)) (hnn : ∀ w > 0, 0 ≤ g w)
    (hpos : ∀ w ∈ s, 0 < g w) : 0 < ∫ w, g w ∂gammaMeasure r 1 := by
  have hG : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hint :=
    (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hr zero_lt_one g).1 hg
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hr zero_lt_one]
  refine lt_of_lt_of_le ?_ (setIntegral_mono_set hint ?_ hsub.eventuallySubset)
  · refine setIntegral_pos_of_forall_pos hs hvol (hint.mono_set hsub) fun w hw ↦ ?_
    have hw0 : 0 < w := hsub hw; rw [smul_eq_mul]
    exact mul_pos (mul_pos (mul_pos (div_pos (by positivity) hG) (Real.rpow_pos_of_pos hw0 _))
      (Real.exp_pos _)) (hpos w hw)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact smul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by positivity) hG.le)
      (Real.rpow_nonneg (mem_Ioi.1 hw).le _)) (Real.exp_nonneg _)) (hnn w hw)

/-- For `0 < r` and `0 < t`, the call-payoff Stein solution `gammaSteinSol r 1 (callPayoff t)` is
strictly decreasing on `Set.Ioi 0`. -/
theorem strictAntiOn_gammaSteinSol_callPayoff {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    StrictAntiOn (gammaSteinSol r 1 (callPayoff t)) (Ioi 0) := by
  have : IsProbabilityMeasure (gammaMeasure r 1) :=
    isProbabilityMeasure_gammaMeasure hr zero_lt_one
  have hc_pos : 0 < callPriceMeasure (gammaMeasure r 1) t := by
    rw [callPriceMeasure_apply]
    exact integral_gammaMeasure_one_pos_of_subset hr measurableSet_Ioi (Ioi_subset_Ioi ht.le)
      (by simp) (integrable_callPayoff_gammaMeasure hr zero_lt_one t)
      (fun w _ ↦ callPayoff_nonneg t w) fun w hw ↦ by
        rw [callPayoff_of_ge (mem_Ioi.1 hw).le]; exact sub_pos.2 hw
  have hput_int : Integrable (fun w ↦ max (t - w) 0) (gammaMeasure r 1) := by
    rw [funext (putPayoff_eq_callPayoff_add_sub t)]
    exact (integrable_callPayoff_gammaMeasure hr zero_lt_one t).add ((integrable_const t).sub
      ((TauCeti.Probability.memLp_id_gammaMeasure hr zero_lt_one).integrable one_le_two))
  have hp_pos : 0 < ∫ w, max (t - w) 0 ∂gammaMeasure r 1 :=
    integral_gammaMeasure_one_pos_of_subset hr measurableSet_Ioo Ioo_subset_Ioi_self (by simp [ht])
      hput_int (fun _ _ ↦ le_max_right _ _) fun _ hw ↦ lt_max_of_lt_left (sub_pos.2 hw.2)
  have hlo : ∀ {x y : ℝ}, 0 < x → y ≤ t → x < y →
      gammaSteinSol r 1 (callPayoff t) y < gammaSteinSol r 1 (callPayoff t) x := fun hx hyt hxy ↦ by
    rw [gammaSteinSol_callPayoff_of_le hr (hx.trans hxy) hyt,
      gammaSteinSol_callPayoff_of_le hr hx (hxy.le.trans hyt)]
    nlinarith [strictMonoOn_gammaLowerTailFactor hr hx (hx.trans hxy) hxy]
  have hhi : ∀ {x y : ℝ}, t ≤ x → x < y →
      gammaSteinSol r 1 (callPayoff t) y < gammaSteinSol r 1 (callPayoff t) x := fun htx hxy ↦ by
    rw [gammaSteinSol_callPayoff_of_ge hr ht (htx.trans hxy.le),
      gammaSteinSol_callPayoff_of_ge hr ht htx]
    nlinarith [strictAntiOn_gammaUpperTailFactor hr (ht.trans_le htx)
      ((ht.trans_le htx).trans hxy) hxy]
  intro x hx y _ hxy
  rcases le_or_gt y t with hyt | hty
  · exact hlo hx hyt hxy
  · exact (le_or_gt t x).elim (fun htx ↦ hhi htx hxy)
      (fun hxt ↦ (hhi le_rfl hty).trans (hlo hx le_rfl hxt))

/-- Linear polynomial benchmark: for `0 < r` and all `x : ℝ`, `gammaSteinSol r 1 id x = -1`. -/
@[simp, grind =] theorem gammaSteinSol_id {r : ℝ} (hr : 0 < r) (x : ℝ) :
    gammaSteinSol r 1 id x = -1 := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [gammaSteinSol_of_pos hr zero_lt_one id hx, one_mul]
    simp only [id_eq, TauCeti.Probability.integral_id_gammaMeasure hr zero_lt_one, div_one]
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < r + 1 - 1) 0 x)
    have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < r - 1) 0 x)
    have hcongr : (∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-(1 * u)) * (u - r)) =
        ∫ u in Ioc 0 x, (u ^ (r + 1 - 1) * Real.exp (-u) - r * (u ^ (r - 1) * Real.exp (-u))) :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        rw [one_mul, show r + 1 - 1 = (r - 1) + 1 by ring, Real.rpow_add_one hu.1.ne']; ring
    rw [hcongr, integral_sub h1 (h0.const_mul r), MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le hx.le, ← intervalIntegral.integral_of_le hx.le,
      ← TauCeti.lowerIncompleteGamma_eq_integral hx.le,
      ← TauCeti.lowerIncompleteGamma_eq_integral hx.le,
      TauCeti.lowerIncompleteGamma_add_one hr hx.le]
    linarith [rpow_neg_mul_exp_cancel (r := r) hx]
  · rw [gammaSteinSol_of_nonpos hr zero_lt_one id hx]
    simp only [id_eq, TauCeti.Probability.integral_id_gammaMeasure hr zero_lt_one, div_one,
      deriv_id]
    field_simp [hr.ne', (by linarith : r + 1 ≠ 0)]; ring

/-- Quadratic polynomial benchmark: for `0 < r` and all `x : ℝ`,
`gammaSteinSol r 1 (fun u ↦ u ^ 2 / 2) x = -(x + r + 1) / 2`. -/
theorem gammaSteinSol_half_sq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    gammaSteinSol r 1 (fun u ↦ u ^ 2 / 2) x = -(x + r + 1) / 2 := by
  have hmean : ∫ z, z ^ 2 / 2 ∂gammaMeasure r 1 = r * (r + 1) / 2 := by
    rw [integral_div, TauCeti.Probability.integral_sq_gammaMeasure hr zero_lt_one, one_pow, div_one]
  rcases lt_or_ge 0 x with hx | hx
  · rw [gammaSteinSol_of_pos hr zero_lt_one _ hx, one_mul, hmean]
    have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < r + 2 - 1) 0 x)
    have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < r - 1) 0 x)
    have hcongr : (∫ u in Ioc 0 x, u ^ (r - 1) * Real.exp (-(1 * u)) *
          (u ^ 2 / 2 - r * (r + 1) / 2)) =
        (1 / 2) * ∫ u in Ioc 0 x, (u ^ (r + 2 - 1) * Real.exp (-u) -
          (r * (r + 1)) * (u ^ (r - 1) * Real.exp (-u))) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [show r + 2 - 1 = (r - 1) + 2 by ring, Real.rpow_add hu.1, Real.rpow_two, one_mul]; ring
    rw [hcongr, integral_sub h2 (h0.const_mul _), MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le hx.le, ← intervalIntegral.integral_of_le hx.le,
      ← TauCeti.lowerIncompleteGamma_eq_integral hx.le,
      ← TauCeti.lowerIncompleteGamma_eq_integral hx.le, show r + 2 = (r + 1) + 1 by ring,
      TauCeti.lowerIncompleteGamma_add_one (by linarith : 0 < r + 1) hx.le,
      TauCeti.lowerIncompleteGamma_add_one hr hx.le, Real.rpow_add_one hx.ne']
    calc x ^ (-r) * Real.exp x *
            (1 / 2 * ((r + 1) * (r * TauCeti.lowerIncompleteGamma r x - x ^ r * Real.exp (-x)) -
              x ^ r * x * Real.exp (-x) - r * (r + 1) * TauCeti.lowerIncompleteGamma r x))
        = -(x + r + 1) / 2 * (x ^ (-r) * Real.exp x * (x ^ r * Real.exp (-x))) := by ring
      _ = -(x + r + 1) / 2 := by rw [rpow_neg_mul_exp_cancel hx, mul_one]
  · rw [gammaSteinSol_of_nonpos hr zero_lt_one _ hx, hmean]
    have hd0 : deriv (fun u : ℝ ↦ u ^ 2 / 2) 0 = 0 := by simp
    rw [hd0]; field_simp [hr.ne', (by linarith : r + 1 ≠ 0)]; ring

/-- `gammaSteinSol r 1 (fun u ↦ u ^ 2 / 2)` has constant derivative `-1 / 2` everywhere on `ℝ`. -/
theorem hasDerivAt_gammaSteinSol_half_sq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (gammaSteinSol r 1 (fun u ↦ u ^ 2 / 2)) (-1 / 2) x := by
  rw [funext (gammaSteinSol_half_sq hr)]
  exact ((((hasDerivAt_id' x).add_const r).add_const 1).fun_neg.div_const 2).congr_deriv (by ring)

/-- Derivative of the quadratic gamma Stein benchmark: for `0 < r` and all `x : ℝ`,
`deriv (gammaSteinSol r 1 (fun u ↦ u ^ 2 / 2)) x = -1 / 2`. -/
@[simp] theorem deriv_gammaSteinSol_half_sq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    deriv (gammaSteinSol r 1 (fun u ↦ u ^ 2 / 2)) x = -1 / 2 :=
  (hasDerivAt_gammaSteinSol_half_sq hr x).deriv

end GammaSteinSolution

end ProbabilityTheory
