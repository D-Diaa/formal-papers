module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Sobolev.WeightedSobolevInterval.WeakOperator
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Arc-Length Integrand, Parabolic Cable Length, and Shifted Arc-Length Functionals

This module develops the one-dimensional nonlinear arc-length integrand `s ↦ √(1 + s ^ 2)`, its
normalized slope `s ↦ s / √(1 + s ^ 2)`, the exact closed-form arc-length integral of symmetric
parabolic rest cables, the `L¹` Lipschitz shifted arc-length increment functional, its `L²`
Fréchet differentiability and compact-operator weak sequential continuity, and one-parameter ray
convexity and root-uniqueness properties on bounded intervals `(a, b)`.

## Main declarations

* `PaperLib.WeightedSobolevInterval.arcLengthIntegrand`,
  `PaperLib.WeightedSobolevInterval.arcLengthSlope`: the scalar arc-length density
  `s ↦ √(1 + s ^ 2)` and normalized slope `s ↦ s / √(1 + s ^ 2)`, together with sharp bounds,
  `C²`/`C¹` regularity, global `1`-Lipschitz estimates, strict convexity
  (`PaperLib.WeightedSobolevInterval.strictConvexOn_univ_arcLengthIntegrand`), and the quadratic
  Taylor remainder bound
  `PaperLib.WeightedSobolevInterval.abs_arcLengthIntegrand_add_sub_linear_le`.
* `PaperLib.WeightedSobolevInterval.add_sqrt_one_add_sq_pos`,
  `PaperLib.WeightedSobolevInterval.hasDerivAt_arcLengthPrimitive`,
  `PaperLib.WeightedSobolevInterval.integral_sqrt_one_add_parabolicSlope_sq`,
  `PaperLib.WeightedSobolevInterval.integral_one_add_parabolicSlope_sq`,
  `PaperLib.WeightedSobolevInterval.one_add_parabolicSlope_sq_le`: exact antiderivative of
  `√(1 + u ^ 2)` and closed-form integrals and endpoint maxima for symmetric parabolic cable
  slopes `y'(x) = (q / H) (L / 2 - x)`.
* `PaperLib.WeightedSobolevInterval.arcLengthIncrementLp1`,
  `PaperLib.WeightedSobolevInterval.lipschitzWith_one_arcLengthIncrementLp1`,
  `PaperLib.WeightedSobolevInterval.arcLengthIncrementLp1_eq_sub_intervalIntegral`: the
  `1`-Lipschitz shifted arc-length increment functional on `L¹(a, b)`.
* `PaperLib.WeightedSobolevInterval.arcLengthIncrementLp2`,
  `PaperLib.WeightedSobolevInterval.arcLengthDerivLp2`,
  `PaperLib.WeightedSobolevInterval.hasFDerivAt_arcLengthIncrementLp2`,
  `PaperLib.WeightedSobolevInterval.hasFDerivAt_arcLengthIncrement_comp`,
  `PaperLib.WeightedSobolevInterval.hasFDerivAt_sq_arcLengthIncrement_comp`,
  `PaperLib.WeightedSobolevInterval.tendsto_arcLengthIncrement_of_tendsto_toWeakSpace`,
  `PaperLib.WeightedSobolevInterval.tendsto_sq_arcLengthIncrement_of_tendsto_toWeakSpace`,
  `PaperLib.WeightedSobolevInterval.tendsto_arcLengthDeriv_self_of_tendsto_toWeakSpace`:
  `L²(a, b)` Fréchet differentiability, chain-rule formulas along bounded linear derivative
  operators, and weak sequential continuity along compact operators.
* `PaperLib.WeightedSobolevInterval.arcLengthRay`,
  `PaperLib.WeightedSobolevInterval.strictConvexOn_univ_arcLengthRay`,
  `PaperLib.WeightedSobolevInterval.tendsto_arcLengthRay_atTop`,
  `PaperLib.WeightedSobolevInterval.tendsto_arcLengthRay_atBot`,
  `PaperLib.WeightedSobolevInterval.arcLengthRay_zero_neg`,
  `PaperLib.WeightedSobolevInterval.existsUnique_pos_arcLengthRay_eq_zero`,
  `PaperLib.WeightedSobolevInterval.exists_neg_pos_arcLengthRay_eq_zero`: strict convexity,
  coercivity, and unique symmetric positive/negative roots of the ray functional
  `t ↦ ∫_{(a, b)} (√(1 + (t g)^2) - √(1 + η^2))`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib

namespace WeightedSobolevInterval

/-! ### Section 1: Scalar arc-length integrand and normalized slope -/

section ScalarKernel

/-- Scalar arc-length density `s ↦ √(1 + s ^ 2)`. -/
def arcLengthIntegrand (s : ℝ) : ℝ := √(1 + s ^ 2)

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.arcLengthIntegrand`. -/
theorem arcLengthIntegrand_def (s : ℝ) : arcLengthIntegrand s = √(1 + s ^ 2) := by rfl

/-- Normalized arc-length slope `s ↦ s / √(1 + s ^ 2)`. -/
def arcLengthSlope (s : ℝ) : ℝ := s / √(1 + s ^ 2)

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.arcLengthSlope`. -/
theorem arcLengthSlope_def (s : ℝ) : arcLengthSlope s = s / √(1 + s ^ 2) := by rfl

@[simp, grind =]
theorem arcLengthIntegrand_zero : arcLengthIntegrand 0 = 1 := by simp [arcLengthIntegrand_def]

@[simp, grind =]
theorem arcLengthSlope_zero : arcLengthSlope 0 = 0 := by simp [arcLengthSlope_def]

@[simp, grind =]
theorem arcLengthIntegrand_neg (s : ℝ) : arcLengthIntegrand (-s) = arcLengthIntegrand s := by
  simp [arcLengthIntegrand_def]

@[simp, grind =]
theorem arcLengthSlope_neg (s : ℝ) : arcLengthSlope (-s) = -arcLengthSlope s := by
  simp [arcLengthSlope_def, neg_div]

/-- Lower bound `1 ≤ √(1 + s ^ 2)` for all `s : ℝ`. -/
theorem one_le_arcLengthIntegrand (s : ℝ) : 1 ≤ arcLengthIntegrand s :=
  Real.one_le_sqrt_one_add_sq s

/-- Strict positivity `0 < √(1 + s ^ 2)` for all `s : ℝ`. -/
theorem arcLengthIntegrand_pos (s : ℝ) : 0 < arcLengthIntegrand s :=
  lt_of_lt_of_le zero_lt_one (one_le_arcLengthIntegrand s)

/-- Strict slope bound `|s / √(1 + s ^ 2)| < 1` for all `s : ℝ`. -/
theorem abs_arcLengthSlope_lt_one (s : ℝ) : |arcLengthSlope s| < 1 := by
  have hpos : 0 < √(1 + s ^ 2) := arcLengthIntegrand_pos s
  rw [arcLengthSlope_def, abs_div, abs_of_pos hpos, div_lt_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)

/-- Slope bound `|s / √(1 + s ^ 2)| ≤ 1` for all `s : ℝ`. -/
theorem abs_arcLengthSlope_le_one (s : ℝ) : |arcLengthSlope s| ≤ 1 :=
  (abs_arcLengthSlope_lt_one s).le

/-- Strict coercive bound `|s| < √(1 + s ^ 2)` for all `s : ℝ`. -/
theorem abs_lt_arcLengthIntegrand (s : ℝ) : |s| < arcLengthIntegrand s := by
  rw [arcLengthIntegrand_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)

/-- Coercive lower bound `|s| ≤ √(1 + s ^ 2)`. -/
theorem abs_s_le_arcLengthIntegrand (s : ℝ) : |s| ≤ arcLengthIntegrand s :=
  (abs_lt_arcLengthIntegrand s).le

/-- Linear growth bound `√(1 + s ^ 2) ≤ 1 + |s|` for all `s : ℝ`. -/
theorem arcLengthIntegrand_le_one_add_abs (s : ℝ) : arcLengthIntegrand s ≤ 1 + |s| := by
  rw [arcLengthIntegrand_def]; linarith [Real.sqrt_one_add_sq_sub_one_le_abs s]

/-- Equivalence of `(1 + s ^ 2) ^ (-(3 / 2 : ℝ))` and `1 / (√(1 + s ^ 2)) ^ 3`. -/
theorem one_add_sq_rpow_neg_three_halves_eq_div_pow (s : ℝ) :
    (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / (√(1 + s ^ 2)) ^ 3 := by
  have h1 : 0 < 1 + s ^ 2 := by positivity
  rw [show -(3 / 2 : ℝ) = -((1 / 2 : ℝ) * (3 : ℕ)) by norm_num, Real.rpow_neg h1.le,
    Real.rpow_mul h1.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow, one_div]

/-- Equivalence of `(1 + s ^ 2) ^ (-(3 / 2 : ℝ))` and `(1 + s ^ 2)⁻¹ * (√(1 + s ^ 2))⁻¹`. -/
theorem one_add_sq_rpow_neg_three_halves_eq_inv_mul_inv_sqrt (s : ℝ) :
    (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + s ^ 2)⁻¹ * (√(1 + s ^ 2))⁻¹ := by
  rw [one_add_sq_rpow_neg_three_halves_eq_div_pow, pow_succ, Real.sq_sqrt (by positivity), one_div,
    mul_inv]

/-- First derivative of `arcLengthIntegrand`: `(d/ds) √(1 + s ^ 2) = s / √(1 + s ^ 2)`. -/
theorem hasDerivAt_arcLengthIntegrand (s : ℝ) :
    HasDerivAt arcLengthIntegrand (arcLengthSlope s) s := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  change HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) (arcLengthSlope s) s
  exact (hd.sqrt (by positivity)).congr_deriv (by rw [arcLengthSlope_def]; field_simp)

@[simp, grind =]
theorem deriv_arcLengthIntegrand (s : ℝ) : deriv arcLengthIntegrand s = arcLengthSlope s :=
  (hasDerivAt_arcLengthIntegrand s).deriv

/-- `arcLengthIntegrand` is `C²` on `ℝ`. -/
theorem contDiff_arcLengthIntegrand : ContDiff ℝ 2 arcLengthIntegrand := by
  rw [show arcLengthIntegrand = fun s : ℝ ↦ (1 + s ^ 2) ^ (1 / 2 : ℝ) from
    funext fun s ↦ by rw [arcLengthIntegrand_def, Real.sqrt_eq_rpow]]
  exact (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun s ↦ by positivity

/-- First derivative of `arcLengthSlope`: `(d/ds) (s / √(1 + s ^ 2)) = (1 + s ^ 2) ^ (-3/2)`. -/
theorem hasDerivAt_arcLengthSlope (s : ℝ) :
    HasDerivAt arcLengthSlope ((1 + s ^ 2) ^ (-(3 / 2 : ℝ))) s := by
  have hpos : 0 < √(1 + s ^ 2) := arcLengthIntegrand_pos s
  have h1 : 0 < 1 + s ^ 2 := by positivity
  change HasDerivAt (fun x : ℝ ↦ x / arcLengthIntegrand x) ((1 + s ^ 2) ^ (-(3 / 2 : ℝ))) s
  refine ((hasDerivAt_id' s).div (hasDerivAt_arcLengthIntegrand s) hpos.ne').congr_deriv ?_
  rw [arcLengthIntegrand_def, arcLengthSlope_def,
    one_add_sq_rpow_neg_three_halves_eq_inv_mul_inv_sqrt]
  field_simp [hpos.ne', h1.ne']; nlinarith [Real.sq_sqrt h1.le]

@[simp, grind =]
theorem deriv_arcLengthSlope (s : ℝ) : deriv arcLengthSlope s = (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) :=
  (hasDerivAt_arcLengthSlope s).deriv

/-- `arcLengthSlope` is `C¹` on `ℝ`. -/
theorem contDiff_arcLengthSlope : ContDiff ℝ 1 arcLengthSlope := by
  rw [show arcLengthSlope = fun s : ℝ ↦ s * (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) from funext fun s ↦ by
    rw [arcLengthSlope_def, div_eq_mul_inv, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]]
  exact contDiff_id.mul
    ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun s ↦ by positivity)

/-- Strict positivity `0 < deriv arcLengthSlope s` for all `s : ℝ`. -/
theorem deriv_arcLengthSlope_pos (s : ℝ) : 0 < deriv arcLengthSlope s := by
  rw [deriv_arcLengthSlope]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Upper bound `deriv arcLengthSlope s ≤ 1` for all `s : ℝ`. -/
theorem deriv_arcLengthSlope_le_one (s : ℝ) : deriv arcLengthSlope s ≤ 1 := by
  rw [deriv_arcLengthSlope, one_add_sq_rpow_neg_three_halves_eq_div_pow]
  exact div_le_one_of_le₀ (one_le_pow₀ (one_le_arcLengthIntegrand s)) (by positivity)

/-- Uniform `ℝ≥0`-norm bound `‖deriv arcLengthSlope s‖₊ ≤ 1` for all `s : ℝ`. -/
theorem nnnorm_deriv_arcLengthSlope_le_one (s : ℝ) : ‖deriv arcLengthSlope s‖₊ ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_of_nonneg (deriv_arcLengthSlope_pos s).le]
  exact deriv_arcLengthSlope_le_one s

/-- Global `1`-Lipschitz property of `arcLengthIntegrand`. -/
theorem lipschitzWith_one_arcLengthIntegrand : LipschitzWith 1 arcLengthIntegrand := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun s ↦ (hasDerivAt_arcLengthIntegrand s).differentiableAt) fun s ↦ ?_
  rw [deriv_arcLengthIntegrand, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
  exact abs_arcLengthSlope_le_one s

/-- Shifted scalar `1`-Lipschitz inequality `|√(1 + (lam + mu) ^ 2) - √(1 + mu ^ 2)| ≤ |lam|`. -/
theorem abs_arcLengthIntegrand_add_sub_le (lam mu : ℝ) :
    |√(1 + (lam + mu) ^ 2) - √(1 + mu ^ 2)| ≤ |lam| := by
  simpa only [ENNReal.coe_one, NNReal.coe_one, one_mul, Real.dist_eq, arcLengthIntegrand_def,
    add_sub_cancel_right] using lipschitzWith_one_arcLengthIntegrand.dist_le_mul (lam + mu) mu

/-- Global `1`-Lipschitz property of `arcLengthSlope`. -/
theorem lipschitzWith_one_arcLengthSlope : LipschitzWith 1 arcLengthSlope :=
  lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_arcLengthSlope s).differentiableAt)
    nnnorm_deriv_arcLengthSlope_le_one

/-- Scalar `1`-Lipschitz inequality for normalized slopes:
`|s₁ / √(1 + s₁ ^ 2) - s₂ / √(1 + s₂ ^ 2)| ≤ |s₁ - s₂|`. -/
theorem abs_arcLengthSlope_sub_le (s₁ s₂ : ℝ) :
    |s₁ / √(1 + s₁ ^ 2) - s₂ / √(1 + s₂ ^ 2)| ≤ |s₁ - s₂| := by
  simpa only [ENNReal.coe_one, NNReal.coe_one, one_mul, Real.dist_eq, arcLengthSlope_def] using
    lipschitzWith_one_arcLengthSlope.dist_le_mul s₁ s₂

/-- Quadratic Taylor remainder bound for `arcLengthIntegrand`:
`|arcLengthIntegrand (s + h) - arcLengthIntegrand s - arcLengthSlope s * h| ≤ (1 / 2) * h ^ 2`. -/
theorem abs_arcLengthIntegrand_add_sub_linear_le (s h : ℝ) :
    |arcLengthIntegrand (s + h) - arcLengthIntegrand s - arcLengthSlope s * h| ≤
      (1 / 2) * h ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦
    arcLengthIntegrand (s + t * h) - arcLengthIntegrand s - arcLengthSlope s * (t * h)
  let ψ : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2 * h ^ 2
  have hφ_deriv (t : ℝ) : HasDerivAt φ ((arcLengthSlope (s + t * h) - arcLengthSlope s) * h) t := by
    have ht : HasDerivAt (fun u : ℝ ↦ s + u * h) h t := by
      simpa using ((hasDerivAt_id' t).mul_const h).const_add s
    have h1 : HasDerivAt (arcLengthIntegrand ∘ fun u : ℝ ↦ s + u * h)
        (arcLengthSlope (s + t * h) * h) t :=
      (hasDerivAt_arcLengthIntegrand (s + t * h)).comp t ht
    have h2 : HasDerivAt (fun u : ℝ ↦ arcLengthSlope s * (u * h)) (arcLengthSlope s * h) t := by
      simpa [mul_assoc] using ((hasDerivAt_id' t).mul_const h).const_mul (arcLengthSlope s)
    exact ((h1.sub_const (arcLengthIntegrand s)).sub h2).congr_deriv (by ring)
  have hψ_deriv (t : ℝ) : HasDerivAt ψ (t * h ^ 2) t := by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact ((hp.const_mul (1 / 2 : ℝ)).mul_const (h ^ 2)).congr_deriv (by ring)
  have habs_slope (t : ℝ) (ht : 0 ≤ t) :
      |(arcLengthSlope (s + t * h) - arcLengthSlope s) * h| ≤ t * h ^ 2 := by
    have hlip := abs_arcLengthSlope_sub_le (s + t * h) s
    simp only [← arcLengthSlope_def, add_sub_cancel_left, abs_mul, abs_of_nonneg ht] at hlip
    rw [abs_mul, sq, ← abs_mul_abs_self h, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlip (abs_nonneg h)
  have hmono1 : MonotoneOn (fun t ↦ ψ t - φ t) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t _ ↦ ((hψ_deriv t).sub (hφ_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hψ_deriv t).sub (hφ_deriv t)).hasDerivWithinAt) fun t ht ↦ by
        linarith [habs_slope t (interior_subset ht).1,
          le_abs_self ((arcLengthSlope (s + t * h) - arcLengthSlope s) * h)]
  have hmono2 : MonotoneOn (fun t ↦ ψ t + φ t) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t _ ↦ ((hψ_deriv t).add (hφ_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hψ_deriv t).add (hφ_deriv t)).hasDerivWithinAt) fun t ht ↦ by
        linarith [habs_slope t (interior_subset ht).1,
          neg_le_abs ((arcLengthSlope (s + t * h) - arcLengthSlope s) * h)]
  have hle1 := hmono1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hle2 := hmono2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only at hle1 hle2
  have h0 : φ 0 = 0 ∧ ψ 0 = 0 := ⟨by simp [φ], by simp [ψ]⟩
  have h1 : φ 1 = arcLengthIntegrand (s + h) - arcLengthIntegrand s - arcLengthSlope s * h ∧
      ψ 1 = (1 / 2) * h ^ 2 := ⟨by simp [φ], by simp [ψ]⟩
  rw [h0.1, h0.2, h1.1, h1.2] at hle1 hle2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Strict convexity of `arcLengthIntegrand` on `ℝ`. -/
theorem strictConvexOn_univ_arcLengthIntegrand :
    StrictConvexOn ℝ Set.univ arcLengthIntegrand := by
  refine StrictMono.strictConvexOn_univ_of_deriv contDiff_arcLengthIntegrand.continuous ?_
  rw [show deriv arcLengthIntegrand = arcLengthSlope from funext deriv_arcLengthIntegrand]
  exact strictMono_of_deriv_pos deriv_arcLengthSlope_pos

end ScalarKernel

/-! ### Section 2: Exact parabolic rest-cable arc-length integral -/

section ParabolicCable

open scoped intervalIntegral

/-- For every `t : ℝ`, `0 < t + √(1 + t ^ 2)`. -/
theorem add_sqrt_one_add_sq_pos (t : ℝ) : 0 < t + √(1 + t ^ 2) := by
  simpa only [add_comm (1 : ℝ) (t ^ 2)] using Real.add_sqrt_sq_add_pos zero_lt_one t

private lemma neg_add_sqrt_mul_add_sqrt (u : ℝ) :
    (-u + √(1 + u ^ 2)) * (u + √(1 + u ^ 2)) = 1 := by
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + u ^ 2)]

/-- Oddness of `u ↦ Real.log (u + √(1 + u ^ 2))`. -/
theorem log_neg_add_sqrt_one_add_sq (u : ℝ) :
    Real.log (-u + √(1 + u ^ 2)) = -Real.log (u + √(1 + u ^ 2)) := by
  have hpos1 : 0 < -u + √(1 + u ^ 2) := by simpa only [neg_sq] using add_sqrt_one_add_sq_pos (-u)
  have hlog := congrArg Real.log (neg_add_sqrt_mul_add_sqrt u)
  rw [Real.log_mul hpos1.ne' (add_sqrt_one_add_sq_pos u).ne', Real.log_one] at hlog
  linarith

/-- Antiderivative identity for `u ↦ √(1 + u ^ 2)`:
`d/dt ((1 / 2) * t * √(1 + t ^ 2) + (1 / 2) * log (t + √(1 + t ^ 2))) = √(1 + t ^ 2)`. -/
theorem hasDerivAt_arcLengthPrimitive (u : ℝ) :
    HasDerivAt
      (fun t ↦ (1 / 2) * t * √(1 + t ^ 2) + (1 / 2) * Real.log (t + √(1 + t ^ 2)))
      (√(1 + u ^ 2)) u := by
  have hsqrt_pos : 0 < √(1 + u ^ 2) := arcLengthIntegrand_pos u
  have harg_pos : 0 < u + √(1 + u ^ 2) := add_sqrt_one_add_sq_pos u
  have hd_sqrt : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) (u / √(1 + u ^ 2)) u :=
    hasDerivAt_arcLengthIntegrand u
  have hd_lin : HasDerivAt (fun t : ℝ ↦ (1 / 2) * t) (1 / 2) u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul (1 / 2 : ℝ)
  have hd_log : HasDerivAt (fun t : ℝ ↦ (1 / 2) * Real.log (t + √(1 + t ^ 2)))
      ((1 / 2) * ((1 + u / √(1 + u ^ 2)) / (u + √(1 + u ^ 2)))) u :=
    (((hasDerivAt_id' u).add hd_sqrt).log harg_pos.ne').const_mul (1 / 2 : ℝ)
  refine (HasDerivAt.add (HasDerivAt.mul hd_lin hd_sqrt) hd_log).congr_deriv ?_
  have hcancel : (1 + u / √(1 + u ^ 2)) / (u + √(1 + u ^ 2)) = 1 / √(1 + u ^ 2) := by
    rw [div_eq_div_iff harg_pos.ne' hsqrt_pos.ne']; field_simp [hsqrt_pos.ne']; ring
  rw [hcancel]; field_simp [hsqrt_pos.ne']
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + u ^ 2)]

/-- Closed-form arc-length integral for a symmetric parabolic cable slope
`y'(x) = (q / H) * (L / 2 - x)` over `[0, L]`. -/
theorem integral_sqrt_one_add_parabolicSlope_sq {L q H : ℝ}
    (hL : 0 ≤ L) (hq : 0 < q) (hH : 0 < H) :
    ∫ x in (0 : ℝ)..L, √(1 + (q / H * (L / 2 - x)) ^ 2) =
      (L / 2) * √(1 + q ^ 2 * L ^ 2 / (4 * H ^ 2)) +
        (H / q) * Real.log (q * L / (2 * H) + √(1 + q ^ 2 * L ^ 2 / (4 * H ^ 2))) := by
  let P : ℝ → ℝ := fun u ↦ (1 / 2) * u * √(1 + u ^ 2) + (1 / 2) * Real.log (u + √(1 + u ^ 2))
  let φ : ℝ → ℝ := fun x ↦ q / H * (L / 2 - x)
  let F : ℝ → ℝ := fun x ↦ -(H / q) * P (φ x)
  have hF_deriv (x : ℝ) : HasDerivAt F (√(1 + (φ x) ^ 2)) x := by
    have hφ : HasDerivAt φ (-(q / H)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ L / 2 - y) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (L / 2)
      simpa only [mul_neg, mul_one] using h1.const_mul (q / H)
    have hcomp : HasDerivAt (fun y : ℝ ↦ P (φ y)) (√(1 + (φ x) ^ 2) * -(q / H)) x :=
      (hasDerivAt_arcLengthPrimitive (φ x)).comp x hφ
    exact (hcomp.const_mul (-(H / q))).congr_deriv (by field_simp [hq.ne', hH.ne'])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL
    (fun x _ ↦ (hF_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hF_deriv x)
    (Continuous.intervalIntegrable (by fun_prop) 0 L)
  change ∫ x in (0 : ℝ)..L, √(1 + (φ x) ^ 2) = _
  rw [hftc]
  have hφ0 : φ 0 = q * L / (2 * H) := by dsimp [φ]; field_simp [hH.ne']; ring
  have hφL : φ L = -(q * L / (2 * H)) := by dsimp [φ]; field_simp [hH.ne']; ring
  have hu₀_sq : (q * L / (2 * H)) ^ 2 = q ^ 2 * L ^ 2 / (4 * H ^ 2) := by field_simp [hH.ne']; ring
  dsimp [F]; rw [hφ0, hφL]; dsimp [P]
  rw [neg_sq, log_neg_add_sqrt_one_add_sq (q * L / (2 * H)), hu₀_sq]
  set S : ℝ := √(1 + q ^ 2 * L ^ 2 / (4 * H ^ 2))
  set Lg : ℝ := Real.log (q * L / (2 * H) + S)
  field_simp [hq.ne', hH.ne']; ring

/-- Exact definite integral of `1 + (q / H * (L / 2 - x)) ^ 2` on `0..L`. -/
theorem integral_one_add_parabolicSlope_sq (L q H : ℝ) (hH : H ≠ 0) :
    ∫ x in (0 : ℝ)..L, (1 + (q / H * (L / 2 - x)) ^ 2) =
      (1 + q ^ 2 * L ^ 2 / (12 * H ^ 2)) * L := by
  let G : ℝ → ℝ := fun x ↦ x - (q / H) ^ 2 * ((L / 2 - x) ^ 3 / 3)
  have hG_deriv : ∀ x ∈ uIcc 0 L, HasDerivAt G (1 + (q / H * (L / 2 - x)) ^ 2) x := fun x _ ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ L / 2 - t) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (L / 2)
    have hpow : HasDerivAt (fun t : ℝ ↦ (L / 2 - t) ^ 3) ((3 : ℕ) * (L / 2 - x) ^ (3 - 1) * (-1))
        x := HasDerivAt.pow hsub 3
    refine (HasDerivAt.sub (hasDerivAt_id' x)
      ((hpow.div_const 3).const_mul ((q / H) ^ 2))).congr_deriv ?_
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (Continuous.intervalIntegrable (by fun_prop) 0 L)]
  dsimp [G]; field_simp [hH]; ring

/-- Uniform upper bound for `1 + (q / H * (L / 2 - x)) ^ 2` on `[0, L]`. -/
theorem one_add_parabolicSlope_sq_le {L q H x : ℝ} (hx : x ∈ Icc 0 L) :
    1 + (q / H * (L / 2 - x)) ^ 2 ≤ 1 + q ^ 2 * L ^ 2 / (4 * H ^ 2) := by
  rcases eq_or_ne H 0 with rfl | hH
  · simp
  · have hmul : (q / H) ^ 2 * (L / 2 - x) ^ 2 ≤ (q / H) ^ 2 * (L / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [hx.1, hx.2]) (sq_nonneg _)
    calc 1 + (q / H * (L / 2 - x)) ^ 2 = 1 + (q / H) ^ 2 * (L / 2 - x) ^ 2 := by ring
      _ ≤ 1 + (q / H) ^ 2 * (L / 2) ^ 2 := by linarith
      _ = 1 + q ^ 2 * L ^ 2 / (4 * H ^ 2) := by field_simp [hH]; ring

/-- Equality at the left endpoint `x = 0` in
`PaperLib.WeightedSobolevInterval.one_add_parabolicSlope_sq_le`. -/
theorem one_add_parabolicSlope_sq_zero (L q H : ℝ) (hH : H ≠ 0) :
    1 + (q / H * (L / 2 - 0)) ^ 2 = 1 + q ^ 2 * L ^ 2 / (4 * H ^ 2) := by field_simp [hH]; ring

/-- Equality at the right endpoint `x = L` in
`PaperLib.WeightedSobolevInterval.one_add_parabolicSlope_sq_le`. -/
theorem one_add_parabolicSlope_sq_right (L q H : ℝ) (hH : H ≠ 0) :
    1 + (q / H * (L / 2 - L)) ^ 2 = 1 + q ^ 2 * L ^ 2 / (4 * H ^ 2) := by field_simp [hH]; ring

end ParabolicCable

/-! ### Section 3: Shifted arc-length increment functional on `L¹(a, b)` and `L²(a, b)` -/

section LpFunctionals

open scoped intervalIntegral

/-- Shifted arc-length increment functional on `L¹(a, b)`:
`f ↦ ∫ x in Ioo a b, (√(1 + (f x + η x) ^ 2) - √(1 + (η x) ^ 2))`. -/
def arcLengthIncrementLp1 (a b : ℝ) (η : ℝ → ℝ)
    (f : Lp ℝ 1 (volume.restrict (Ioo a b))) : ℝ :=
  ∫ x in Ioo a b, (√(1 + (f x + η x) ^ 2) - √(1 + (η x) ^ 2))

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.arcLengthIncrementLp1`. -/
theorem arcLengthIncrementLp1_def (a b : ℝ) (η : ℝ → ℝ)
    (f : Lp ℝ 1 (volume.restrict (Ioo a b))) :
    arcLengthIncrementLp1 a b η f =
      ∫ x in Ioo a b, (√(1 + (f x + η x) ^ 2) - √(1 + (η x) ^ 2)) := by rfl

private lemma aestronglyMeasurable_sqrt_one_add_sq {a b : ℝ} {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo a b))) :
    AEStronglyMeasurable (fun x ↦ √(1 + (g x) ^ 2)) (volume.restrict (Ioo a b)) :=
  (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).comp_aestronglyMeasurable hg

private lemma integrable_arcLengthIncrement_integrand {a b : ℝ} {η f : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (hf : Integrable f (volume.restrict (Ioo a b))) :
    Integrable (fun x ↦ √(1 + (f x + η x) ^ 2) - √(1 + (η x) ^ 2))
      (volume.restrict (Ioo a b)) := by
  refine hf.norm.mono' ((aestronglyMeasurable_sqrt_one_add_sq (hf.aestronglyMeasurable.add hη)).sub
    (aestronglyMeasurable_sqrt_one_add_sq hη)) (Eventually.of_forall fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_arcLengthIntegrand_add_sub_le (f x) (η x)

private lemma integrableOn_sqrt_one_add_sq {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    IntegrableOn (fun x ↦ √(1 + (g x) ^ 2)) (Ioo a b) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  refine ((integrable_const (1 : ℝ)).add hg.norm).mono'
    (aestronglyMeasurable_sqrt_one_add_sq hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  exact arcLengthIntegrand_le_one_add_abs (g x)

@[simp, grind =]
theorem arcLengthIncrementLp1_zero (a b : ℝ) (η : ℝ → ℝ) :
    arcLengthIncrementLp1 a b η 0 = 0 := by
  rw [arcLengthIncrementLp1_def, integral_congr_ae (g := fun _ ↦ (0 : ℝ))]
  · simp
  · filter_upwards [Lp.coeFn_zero ℝ 1 (volume.restrict (Ioo a b))] with x hx
    rw [hx, Pi.zero_apply, zero_add, sub_self]

/-- On `[a, b]` with `a ≤ b` and integrable baseline slope `η`, the shifted arc-length increment
splits into the difference of the interval arc-length integrals. -/
theorem arcLengthIncrementLp1_eq_sub_intervalIntegral {a b : ℝ} (hab : a ≤ b) {η : ℝ → ℝ}
    (hη : IntegrableOn η (Ioo a b) volume) (f : Lp ℝ 1 (volume.restrict (Ioo a b))) :
    arcLengthIncrementLp1 a b η f =
      (∫ x in a..b, √(1 + (f x + η x) ^ 2)) - ∫ x in a..b, √(1 + (η x) ^ 2) := by
  have h1 : IntegrableOn (fun x ↦ √(1 + (f x + η x) ^ 2)) (Ioo a b) volume :=
    integrableOn_sqrt_one_add_sq ((L1.integrable_coeFn f).add hη)
  rw [arcLengthIncrementLp1_def, MeasureTheory.integral_sub h1 (integrableOn_sqrt_one_add_sq hη),
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- Norm bound `|arcLengthIncrementLp1 a b η f| ≤ ‖f‖` on `L¹(a, b)`. -/
theorem abs_arcLengthIncrementLp1_le_norm (a b : ℝ) (η : ℝ → ℝ)
    (f : Lp ℝ 1 (volume.restrict (Ioo a b))) :
    |arcLengthIncrementLp1 a b η f| ≤ ‖f‖ := by
  rw [arcLengthIncrementLp1_def, L1.norm_eq_integral_norm]
  refine abs_integral_le_integral_abs.trans ?_
  by_cases hmeas : Integrable (fun x ↦ |√(1 + (f x + η x) ^ 2) - √(1 + (η x) ^ 2)|)
    (volume.restrict (Ioo a b))
  · refine integral_mono_ae hmeas (L1.integrable_coeFn f).norm (Eventually.of_forall fun x ↦ ?_)
    simpa only [Real.norm_eq_abs] using abs_arcLengthIntegrand_add_sub_le (f x) (η x)
  · rw [integral_undef hmeas]; exact integral_nonneg fun x ↦ norm_nonneg _

/-- Global `1`-Lipschitz estimate on `L¹(a, b)` when `η` is a.e. strongly measurable:
`|arcLengthIncrementLp1 a b η f - arcLengthIncrementLp1 a b η g| ≤ ‖f - g‖`. -/
theorem abs_arcLengthIncrementLp1_sub_le_norm {a b : ℝ} {η : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (f g : Lp ℝ 1 (volume.restrict (Ioo a b))) :
    |arcLengthIncrementLp1 a b η f - arcLengthIncrementLp1 a b η g| ≤ ‖f - g‖ := by
  have hf := integrable_arcLengthIncrement_integrand hη (L1.integrable_coeFn f)
  have hg := integrable_arcLengthIncrement_integrand hη (L1.integrable_coeFn g)
  rw [arcLengthIncrementLp1_def, arcLengthIncrementLp1_def, ← MeasureTheory.integral_sub hf hg,
    L1.norm_eq_integral_norm]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hf.sub hg).abs (L1.integrable_coeFn (f - g)).norm ?_)
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [Pi.sub_apply] at hx
  change |√(1 + (f x + η x) ^ 2) - √(1 + (η x) ^ 2) -
    (√(1 + (g x + η x) ^ 2) - √(1 + (η x) ^ 2))| ≤ ‖(f - g) x‖
  rw [hx, Real.norm_eq_abs, sub_sub_sub_cancel_right]
  have h := abs_arcLengthIntegrand_add_sub_le (f x - g x) (g x + η x)
  rwa [show f x - g x + (g x + η x) = f x + η x by ring] at h

/-- `arcLengthIncrementLp1 a b η` is `1`-Lipschitz on `L¹(a, b)` for a.e. strongly measurable
`η`. -/
theorem lipschitzWith_one_arcLengthIncrementLp1 {a b : ℝ} {η : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b))) :
    LipschitzWith 1 (arcLengthIncrementLp1 a b η) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  simpa only [ENNReal.coe_one, NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
    Real.norm_eq_abs] using abs_arcLengthIncrementLp1_sub_le_norm hη f g

/-- Shifted arc-length increment functional on `L²(a, b)`:
`f ↦ ∫ x in Ioo a b, (√(1 + (f x + η x) ^ 2) - √(1 + (η x) ^ 2))`. -/
def arcLengthIncrementLp2 (a b : ℝ) (η : ℝ → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ :=
  ∫ x in Ioo a b, (√(1 + (f x + η x) ^ 2) - √(1 + (η x) ^ 2))

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.arcLengthIncrementLp2`. -/
theorem arcLengthIncrementLp2_def (a b : ℝ) (η : ℝ → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    arcLengthIncrementLp2 a b η f =
      ∫ x in Ioo a b, (√(1 + (f x + η x) ^ 2) - √(1 + (η x) ^ 2)) := by rfl

@[simp, grind =]
theorem arcLengthIncrementLp2_zero (a b : ℝ) (η : ℝ → ℝ) :
    arcLengthIncrementLp2 a b η 0 = 0 := by
  rw [arcLengthIncrementLp2_def, integral_congr_ae (g := fun _ ↦ (0 : ℝ))]
  · simp
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x hx
    rw [hx, Pi.zero_apply, zero_add, sub_self]

private lemma measureUniv_rpow_half_eq_sqrt' (a b : ℝ) :
    ((volume.restrict (Ioo a b) univ) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      √(max (b - a) 0) := by
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rcases le_or_gt a b with hab | hba
  · rw [Real.volume_Ioo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.2 hab),
      max_eq_left (sub_nonneg.2 hab)]
  · rw [Ioo_eq_empty_of_le hba.le, measure_empty, ENNReal.zero_rpow_of_pos (by norm_num),
      ENNReal.toReal_zero, max_eq_right (sub_nonpos.2 hba.le), Real.zero_rpow (by norm_num)]

private lemma integrable_lp2_Ioo {a b : ℝ} (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    Integrable f (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  exact L1.integrable_coeFn ⟨f.1, Lp.antitone (by norm_num) f.2⟩

private lemma integral_norm_lp2_le {a b : ℝ} (h : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ x in Ioo a b, ‖h x‖ ≤ √(max (b - a) 0) * ‖h‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  simpa only [measureUniv_rpow_half_eq_sqrt'] using Lp.integral_norm_le_mul_norm h

/-- Agreement between `arcLengthIncrementLp2` and `arcLengthIncrementLp1` under the canonical
embedding `L²(a, b) ↪ L¹(a, b)`. -/
theorem arcLengthIncrementLp2_eq_lp1 (a b : ℝ) (η : ℝ → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    arcLengthIncrementLp2 a b η f =
      let _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
      arcLengthIncrementLp1 a b η ⟨f.1, Lp.antitone (by norm_num) f.2⟩ := by rfl

/-- Lipschitz bound on `L²(a, b)`:
`|arcLengthIncrementLp2 a b η f - arcLengthIncrementLp2 a b η g| ≤ √(max (b - a) 0) * ‖f - g‖`. -/
theorem abs_arcLengthIncrementLp2_sub_le {a b : ℝ} {η : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    |arcLengthIncrementLp2 a b η f - arcLengthIncrementLp2 a b η g| ≤
      √(max (b - a) 0) * ‖f - g‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  let f1 : Lp ℝ 1 (volume.restrict (Ioo a b)) := ⟨f.1, Lp.antitone (by norm_num) f.2⟩
  let g1 : Lp ℝ 1 (volume.restrict (Ioo a b)) := ⟨g.1, Lp.antitone (by norm_num) g.2⟩
  have hfg : ‖f1 - g1‖ = ∫ x in Ioo a b, ‖(f - g) x‖ := by
    rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f1 g1, Lp.coeFn_sub f g] with x hx1 hx2; rw [hx1, hx2]
  exact (abs_arcLengthIncrementLp1_sub_le_norm hη f1 g1).trans (hfg ▸ integral_norm_lp2_le (f - g))

private lemma integrable_slope_mul_lp2 {a b : ℝ} {s : ℝ → ℝ}
    (hs : AEStronglyMeasurable s (volume.restrict (Ioo a b)))
    (h : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    Integrable (fun x ↦ arcLengthSlope (s x) * h x) (volume.restrict (Ioo a b)) := by
  have hm := contDiff_arcLengthSlope.continuous.comp_aestronglyMeasurable hs
  refine (integrable_lp2_Ioo h).norm.mono' (hm.mul (Lp.aestronglyMeasurable h))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_arcLengthSlope_le_one _)

private lemma memLp_arcLengthSlope_comp {a b : ℝ} {η : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    MemLp (fun x ↦ arcLengthSlope (f x + η x)) 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hm := contDiff_arcLengthSlope.continuous.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable f).add hη)
  exact MemLp.of_bound hm 1 (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_arcLengthSlope_le_one _)

/-- Candidate Fréchet derivative of `arcLengthIncrementLp2 a b η` at `f ∈ L²(a, b)`:
`h ↦ ∫ x in Ioo a b, arcLengthSlope (f x + η x) * h x`. -/
def arcLengthDerivLp2 (a b : ℝ) (η : ℝ → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] ℝ := by
  classical
  exact if hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)) then
    innerSL ℝ ((memLp_arcLengthSlope_comp hη f).toLp (fun x ↦ arcLengthSlope (f x + η x)))
  else 0

/-- Definitional characterization of `PaperLib.WeightedSobolevInterval.arcLengthDerivLp2`: for
a.e. strongly measurable `η`, it acts by integration against `arcLengthSlope (f + η)`, and vanishes
otherwise. -/
theorem arcLengthDerivLp2_def (a b : ℝ) (η : ℝ → ℝ)
    (f h : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    arcLengthDerivLp2 a b η f h =
      have := Classical.propDecidable (AEStronglyMeasurable η (volume.restrict (Ioo a b)))
      if AEStronglyMeasurable η (volume.restrict (Ioo a b)) then
        ∫ x in Ioo a b, arcLengthSlope (f x + η x) * h x
      else 0 := by
  classical
  by_cases hη : AEStronglyMeasurable η (volume.restrict (Ioo a b))
  · simp only [arcLengthDerivLp2, hη, ↓reduceDIte, ↓reduceIte, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_arcLengthSlope_comp hη f).coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  · simp [arcLengthDerivLp2, hη]

@[simp, grind =]
theorem arcLengthDerivLp2_apply {a b : ℝ} {η : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (f h : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    arcLengthDerivLp2 a b η f h =
      ∫ x in Ioo a b, ((f x + η x) / √(1 + (f x + η x) ^ 2)) * h x := by
  classical
  simp only [arcLengthDerivLp2_def, hη, ↓reduceIte, arcLengthSlope_def]

/-- Operator-norm bound `‖arcLengthDerivLp2 a b η f‖ ≤ √(max (b - a) 0)`. -/
theorem norm_arcLengthDerivLp2_le (a b : ℝ) (η : ℝ → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ‖arcLengthDerivLp2 a b η f‖ ≤ √(max (b - a) 0) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h ↦ ?_
  classical
  by_cases hη : AEStronglyMeasurable η (volume.restrict (Ioo a b))
  · rw [arcLengthDerivLp2_apply hη, Real.norm_eq_abs]
    have hi : Integrable (fun x ↦ ((f x + η x) / √(1 + (f x + η x) ^ 2)) * h x)
        (volume.restrict (Ioo a b)) :=
      integrable_slope_mul_lp2 ((Lp.aestronglyMeasurable f).add hη) h
    refine (abs_integral_le_integral_abs.trans
      (integral_mono_ae hi.abs (integrable_lp2_Ioo h).norm (Eventually.of_forall fun x ↦ ?_))).trans
      (integral_norm_lp2_le h)
    change |((f x + η x) / √(1 + (f x + η x) ^ 2)) * h x| ≤ ‖h x‖
    rw [abs_mul, Real.norm_eq_abs, ← arcLengthSlope_def]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_arcLengthSlope_le_one _)
  · rw [show arcLengthDerivLp2 a b η f = 0 by rw [arcLengthDerivLp2]; simp [hη], zero_apply,
      norm_zero]; positivity

/-- Quadratic Fréchet remainder estimate on `L²(a, b)`:
`|arcLengthIncrementLp2 (f + h) - arcLengthIncrementLp2 f - arcLengthDerivLp2 f h| ≤ (1/2) ‖h‖²`. -/
theorem abs_arcLengthIncrementLp2_add_sub_deriv_le {a b : ℝ} {η : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (f h : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    |arcLengthIncrementLp2 a b η (f + h) - arcLengthIncrementLp2 a b η f -
        arcLengthDerivLp2 a b η f h| ≤ (1 / 2) * ‖h‖ ^ 2 := by
  let g₁ : ℝ → ℝ := fun x ↦ √(1 + ((f + h) x + η x) ^ 2) - √(1 + (η x) ^ 2)
  let g₂ : ℝ → ℝ := fun x ↦ √(1 + (f x + η x) ^ 2) - √(1 + (η x) ^ 2)
  let g₃ : ℝ → ℝ := fun x ↦ arcLengthSlope (f x + η x) * h x
  have hi₁ : Integrable g₁ (volume.restrict (Ioo a b)) :=
    integrable_arcLengthIncrement_integrand hη (integrable_lp2_Ioo (f + h))
  have hi₂ : Integrable g₂ (volume.restrict (Ioo a b)) :=
    integrable_arcLengthIncrement_integrand hη (integrable_lp2_Ioo f)
  have hi₃ : Integrable g₃ (volume.restrict (Ioo a b)) :=
    integrable_slope_mul_lp2 ((Lp.aestronglyMeasurable f).add hη) h
  have hi₁₂ : Integrable (fun x ↦ g₁ x - g₂ x) (volume.restrict (Ioo a b)) := hi₁.sub hi₂
  rw [arcLengthIncrementLp2_def, arcLengthIncrementLp2_def, arcLengthDerivLp2_apply hη]
  change |(∫ x in Ioo a b, g₁ x) - (∫ x in Ioo a b, g₂ x) - ∫ x in Ioo a b, g₃ x| ≤
    (1 / 2) * ‖h‖ ^ 2
  rw [← MeasureTheory.integral_sub hi₁ hi₂, ← MeasureTheory.integral_sub hi₁₂ hi₃]
  have hsq_int : Integrable (fun x ↦ (1 / 2 : ℝ) * ‖h x‖ ^ 2) (volume.restrict (Ioo a b)) :=
    (Lp.memLp h).integrable_norm_pow (by norm_num) |>.const_mul (1 / 2)
  refine (abs_integral_le_integral_abs.trans
    (integral_mono_ae (hi₁₂.sub hi₃).abs hsq_int ?_)).trans_eq
    (by rw [MeasureTheory.integral_const_mul, Lp.integral_norm_sq_eq_norm_sq])
  filter_upwards [Lp.coeFn_add f h] with x hx
  dsimp only [g₁, g₂, g₃, Pi.sub_apply]
  rw [hx, Pi.add_apply, sub_sub_sub_cancel_right, Real.norm_eq_abs, sq_abs]
  simpa only [arcLengthIntegrand_def, show f x + h x + η x = f x + η x + h x by ring] using
    abs_arcLengthIntegrand_add_sub_linear_le (f x + η x) (h x)

/-- **Fréchet differentiability of `arcLengthIncrementLp2` on `L²(a, b)`**:
for any a.e. strongly measurable baseline slope `η`, `arcLengthIncrementLp2 a b η` is everywhere
Fréchet differentiable with derivative `arcLengthDerivLp2 a b η f`. -/
theorem hasFDerivAt_arcLengthIncrementLp2 {a b : ℝ} {η : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    HasFDerivAt (arcLengthIncrementLp2 a b η) (arcLengthDerivLp2 a b η f) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (mul_pos two_pos hc)] with h hh
  rw [mem_ball_zero_iff] at hh; rw [Real.norm_eq_abs]
  calc |arcLengthIncrementLp2 a b η (f + h) - arcLengthIncrementLp2 a b η f -
          arcLengthDerivLp2 a b η f h|
      ≤ (1 / 2) * ‖h‖ ^ 2 := abs_arcLengthIncrementLp2_add_sub_deriv_le hη f h
    _ = ((1 / 2) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)

/-- Chain rule for `Γ(w) = arcLengthIncrementLp2 a b η (D w)` along any continuous linear operator
`D : V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b))`. -/
theorem hasFDerivAt_arcLengthIncrement_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {η : ℝ → ℝ} (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (D : V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b))) (w : V) :
    HasFDerivAt (fun u ↦ arcLengthIncrementLp2 a b η (D u))
      ((arcLengthDerivLp2 a b η (D w)).comp D) w :=
  (hasFDerivAt_arcLengthIncrementLp2 hη (D w)).comp w D.hasFDerivAt

/-- Explicit directional formula for `fderiv ℝ (fun u ↦ arcLengthIncrementLp2 a b η (D u)) w v`. -/
theorem fderiv_arcLengthIncrement_comp_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {η : ℝ → ℝ} (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (D : V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b))) (w v : V) :
    fderiv ℝ (fun u ↦ arcLengthIncrementLp2 a b η (D u)) w v =
      ∫ x in Ioo a b, ((D w x + η x) / √(1 + (D w x + η x) ^ 2)) * D v x := by
  rw [(hasFDerivAt_arcLengthIncrement_comp hη D w).fderiv, ContinuousLinearMap.comp_apply,
    arcLengthDerivLp2_apply hη]

/-- Chain rule for the squared arc-length penalty `w ↦ (arcLengthIncrementLp2 a b η (D w)) ^ 2`. -/
theorem hasFDerivAt_sq_arcLengthIncrement_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {η : ℝ → ℝ} (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (D : V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b))) (w : V) :
    HasFDerivAt (fun u ↦ (arcLengthIncrementLp2 a b η (D u)) ^ 2)
      ((2 * arcLengthIncrementLp2 a b η (D w)) • ((arcLengthDerivLp2 a b η (D w)).comp D)) w := by
  refine ((hasFDerivAt_arcLengthIncrement_comp hη D w).pow 2).congr_fderiv ?_
  ext v; simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- Explicit directional formula for the Fréchet derivative of the squared arc-length penalty. -/
theorem fderiv_sq_arcLengthIncrement_comp_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {η : ℝ → ℝ} (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    (D : V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b))) (w v : V) :
    fderiv ℝ (fun u ↦ (arcLengthIncrementLp2 a b η (D u)) ^ 2) w v =
      2 * arcLengthIncrementLp2 a b η (D w) *
        ∫ x in Ioo a b, ((D w x + η x) / √(1 + (D w x + η x) ^ 2)) * D v x := by
  rw [(hasFDerivAt_sq_arcLengthIncrement_comp hη D w).fderiv, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, arcLengthDerivLp2_apply hη]

/-- **Weak sequential continuity of `Γ(w) = arcLengthIncrementLp2 a b η (D w)`**:
if `D : V →L[ℝ] L²(a, b)` is a compact operator, then `w_n ⇀ w` implies `Γ(w_n) → Γ(w)`. -/
theorem tendsto_arcLengthIncrement_of_tendsto_toWeakSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a b : ℝ} {η : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    {D : V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b))} (hD : IsCompactOperator D)
    {u : ℕ → V} {w : V}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V w))) :
    Tendsto (fun n ↦ arcLengthIncrementLp2 a b η (D (u n))) atTop
      (𝓝 (arcLengthIncrementLp2 a b η (D w))) := by
  have hstrong := PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace hD hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ √(max (b - a) 0) * ‖D (u n) - D w‖)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs]; exact abs_arcLengthIncrementLp2_sub_le hη (D (u n)) (D w)
  · simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 hstrong).const_mul
      (√(max (b - a) 0))

/-- **Weak sequential continuity of `(Γ(w)) ^ 2`** along a compact derivative operator `D`. -/
theorem tendsto_sq_arcLengthIncrement_of_tendsto_toWeakSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a b : ℝ} {η : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    {D : V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b))} (hD : IsCompactOperator D)
    {u : ℕ → V} {w : V}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V w))) :
    Tendsto (fun n ↦ (arcLengthIncrementLp2 a b η (D (u n))) ^ 2) atTop
      (𝓝 ((arcLengthIncrementLp2 a b η (D w)) ^ 2)) :=
  (tendsto_arcLengthIncrement_of_tendsto_toWeakSpace hη hD hu).pow 2

/-- **Weak sequential continuity of `fderiv ℝ Γ (w_n) (w_n)`** along a compact operator `D`:
when `u n ⇀ w` in `V` and `D : V →L[ℝ] L²(a, b)` is compact,
`fderiv ℝ (fun v ↦ arcLengthIncrementLp2 a b η (D v)) (u n) (u n)` converges to
`fderiv ℝ (fun v ↦ arcLengthIncrementLp2 a b η (D v)) w w`. -/
theorem tendsto_arcLengthDeriv_self_of_tendsto_toWeakSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a b : ℝ} {η : ℝ → ℝ}
    (hη : AEStronglyMeasurable η (volume.restrict (Ioo a b)))
    {D : V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b))} (hD : IsCompactOperator D)
    {u : ℕ → V} {w : V}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ V (u n)) atTop (𝓝 (toWeakSpace ℝ V w))) :
    Tendsto (fun n ↦ fderiv ℝ (fun v ↦ arcLengthIncrementLp2 a b η (D v)) (u n) (u n)) atTop
      (𝓝 (fderiv ℝ (fun v ↦ arcLengthIncrementLp2 a b η (D v)) w w)) := by
  have hstrong := PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace hD hu
  simp_rw [fderiv_arcLengthIncrement_comp_apply hη D]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
      |(∫ x in Ioo a b, ((f x + η x) / √(1 + (f x + η x) ^ 2)) * f x) -
        ∫ x in Ioo a b, ((g x + η x) / √(1 + (g x + η x) ^ 2)) * g x| ≤
        √(max (b - a) 0) * ‖f - g‖ + ‖f - g‖ * ‖g‖ := by
    have hif : Integrable (fun x ↦ arcLengthSlope (f x + η x) * f x) (volume.restrict (Ioo a b)) :=
      integrable_slope_mul_lp2 ((Lp.aestronglyMeasurable f).add hη) f
    have hig : Integrable (fun x ↦ arcLengthSlope (g x + η x) * g x) (volume.restrict (Ioo a b)) :=
      integrable_slope_mul_lp2 ((Lp.aestronglyMeasurable g).add hη) g
    have hi1 : Integrable (fun x ↦ ‖(f - g) x‖) (volume.restrict (Ioo a b)) :=
      (integrable_lp2_Ioo (f - g)).norm
    have hi2 : Integrable (fun x ↦ ‖(f - g) x‖ * ‖g x‖) (volume.restrict (Ioo a b)) :=
      (Lp.memLp (f - g)).norm.integrable_mul (Lp.memLp g).norm
    have hcs : ∫ x in Ioo a b, ‖(f - g) x‖ * ‖g x‖ ≤ ‖f - g‖ * ‖g‖ := by
      have hsq := sq_integral_mul_le_integral_sq_mul_integral_sq
        (Lp.memLp (f - g)).norm (Lp.memLp g).norm
      rw [Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq, ← mul_pow] at hsq
      exact (abs_le_of_sq_le_sq hsq (by positivity)).trans' (le_abs_self _)
    change |(∫ x in Ioo a b, arcLengthSlope (f x + η x) * f x) -
      ∫ x in Ioo a b, arcLengthSlope (g x + η x) * g x| ≤ _
    rw [← MeasureTheory.integral_sub hif hig]
    refine (abs_integral_le_integral_abs.trans (integral_mono_ae (hif.sub hig).abs (hi1.add hi2)
      ?_)).trans ((MeasureTheory.integral_add hi1 hi2).trans_le
      (add_le_add (integral_norm_lp2_le (f - g)) hcs))
    filter_upwards [Lp.coeFn_sub f g] with x hx
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [hx, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      show arcLengthSlope (f x + η x) * f x - arcLengthSlope (g x + η x) * g x =
        arcLengthSlope (f x + η x) * (f x - g x) +
          (arcLengthSlope (f x + η x) - arcLengthSlope (g x + η x)) * g x by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_arcLengthSlope_le_one _)
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simpa only [← arcLengthSlope_def, add_sub_add_right_eq_sub] using
        abs_arcLengthSlope_sub_le (f x + η x) (g x + η x)
  refine squeeze_zero
    (g := fun n ↦ √(max (b - a) 0) * ‖D (u n) - D w‖ + ‖D (u n) - D w‖ * ‖D w‖)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs]; exact hbound (D (u n)) (D w)
  · have hd0 := tendsto_iff_norm_sub_tendsto_zero.1 hstrong
    simpa using (hd0.const_mul (√(max (b - a) 0))).add (hd0.mul_const ‖D w‖)

end LpFunctionals

/-! ### Section 4: One-parameter ray convexity, coercivity, and unique roots -/

section RayAnalysis

/-- One-parameter arc-length ray functional:
`t ↦ ∫ x in Ioo a b, (√(1 + (t * g x) ^ 2) - √(1 + (η x) ^ 2))`. -/
def arcLengthRay (a b : ℝ) (η g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ioo a b, (√(1 + (t * g x) ^ 2) - √(1 + (η x) ^ 2))

/-- Definitional formula for `PaperLib.WeightedSobolevInterval.arcLengthRay`. -/
theorem arcLengthRay_def (a b : ℝ) (η g : ℝ → ℝ) (t : ℝ) :
    arcLengthRay a b η g t =
      ∫ x in Ioo a b, (√(1 + (t * g x) ^ 2) - √(1 + (η x) ^ 2)) := by rfl

/-- Evenness of `arcLengthRay`: `arcLengthRay a b η g (-t) = arcLengthRay a b η g t`. -/
@[simp, grind =]
theorem arcLengthRay_even (a b : ℝ) (η g : ℝ → ℝ) (t : ℝ) :
    arcLengthRay a b η g (-t) = arcLengthRay a b η g t := by
  simp only [arcLengthRay_def, neg_mul, neg_sq]

private lemma integrable_ray_integrand {a b : ℝ} {η g : ℝ → ℝ}
    (hη : IntegrableOn η (Ioo a b) volume) (hg : IntegrableOn g (Ioo a b) volume) (t : ℝ) :
    IntegrableOn (fun x ↦ √(1 + (t * g x) ^ 2) - √(1 + (η x) ^ 2)) (Ioo a b) volume :=
  (integrableOn_sqrt_one_add_sq (hg.const_mul t)).sub (integrableOn_sqrt_one_add_sq hη)

/-- `arcLengthRay a b η g` is continuous when `η` and `g` are integrable on `(a, b)`. -/
theorem continuous_arcLengthRay {a b : ℝ} {η g : ℝ → ℝ}
    (hη : IntegrableOn η (Ioo a b) volume) (hg : IntegrableOn g (Ioo a b) volume) :
    Continuous (arcLengthRay a b η g) := by
  have hlip (t s : ℝ) : |arcLengthRay a b η g t - arcLengthRay a b η g s| ≤
      |t - s| * ∫ x in Ioo a b, |g x| := by
    have hit := integrable_ray_integrand hη hg t
    have his := integrable_ray_integrand hη hg s
    rw [arcLengthRay_def, arcLengthRay_def, ← integral_sub hit his, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (hit.sub his).abs
      (hg.abs.const_mul |t - s|) (Eventually.of_forall fun x ↦ ?_))
    dsimp only [Pi.sub_apply]; rw [sub_sub_sub_cancel_right]
    simpa only [show (t - s) * g x + s * g x = t * g x by ring, abs_mul] using
      abs_arcLengthIntegrand_add_sub_le ((t - s) * g x) (s * g x)
  rw [continuous_iff_continuousAt]; intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun t ↦ |t - s| * ∫ x in Ioo a b, |g x|)
    (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_
  · rw [Real.norm_eq_abs]; exact hlip t s
  · have hc : Continuous fun t : ℝ ↦ |t - s| * ∫ x in Ioo a b, |g x| := by fun_prop
    simpa using hc.tendsto s

/-- Strict convexity of `arcLengthRay a b η g` on `ℝ` when `η, g` are integrable on `(a, b)`
and `g` is not a.e. zero on `(a, b)`. -/
theorem strictConvexOn_univ_arcLengthRay_of_integrableOn {a b : ℝ} {η g : ℝ → ℝ}
    (hη : IntegrableOn η (Ioo a b) volume) (hg : IntegrableOn g (Ioo a b) volume)
    (hg_ne : ¬ (g =ᵐ[volume.restrict (Ioo a b)] 0)) :
    StrictConvexOn ℝ Set.univ (arcLengthRay a b η g) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ ht α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  let lhs : ℝ → ℝ := fun x ↦ √(1 + ((α * t₁ + β * t₂) * g x) ^ 2) - √(1 + (η x) ^ 2)
  let rhs : ℝ → ℝ := fun x ↦
    α * (√(1 + (t₁ * g x) ^ 2) - √(1 + (η x) ^ 2)) +
      β * (√(1 + (t₂ * g x) ^ 2) - √(1 + (η x) ^ 2))
  have hlhs_int : Integrable lhs (volume.restrict (Ioo a b)) :=
    integrable_ray_integrand hη hg (α * t₁ + β * t₂)
  have hrhs_int : Integrable rhs (volume.restrict (Ioo a b)) :=
    ((integrable_ray_integrand hη hg t₁).const_mul α).add
      ((integrable_ray_integrand hη hg t₂).const_mul β)
  have hη_split (x : ℝ) : √(1 + (η x) ^ 2) = (α + β) * √(1 + (η x) ^ 2) := by rw [hαβ, one_mul]
  have hle (x : ℝ) : lhs x ≤ rhs x := by
    have hc := strictConvexOn_univ_arcLengthIntegrand.convexOn.2
      (mem_univ (t₁ * g x)) (mem_univ (t₂ * g x)) hα.le hβ.le hαβ
    simp only [smul_eq_mul, arcLengthIntegrand_def] at hc; dsimp [lhs, rhs]
    rw [show (α * t₁ + β * t₂) * g x = α * (t₁ * g x) + β * (t₂ * g x) by ring]
    linarith [hη_split x]
  have hstrict (x : ℝ) (hgx : g x ≠ 0) : lhs x < rhs x := by
    have hc := strictConvexOn_univ_arcLengthIntegrand.2
      (mem_univ (t₁ * g x)) (mem_univ (t₂ * g x)) (mul_left_injective₀ hgx |>.ne ht) hα hβ hαβ
    simp only [smul_eq_mul, arcLengthIntegrand_def] at hc; dsimp [lhs, rhs]
    rw [show (α * t₁ + β * t₂) * g x = α * (t₁ * g x) + β * (t₂ * g x) by ring]
    linarith [hη_split x]
  change ∫ x in Ioo a b, lhs x < _
  rw [arcLengthRay_def, arcLengthRay_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_ray_integrand hη hg t₁).const_mul α)
      ((integrable_ray_integrand hη hg t₂).const_mul β)]
  change ∫ x in Ioo a b, lhs x < ∫ x in Ioo a b, rhs x
  rw [← sub_pos, ← integral_sub hrhs_int hlhs_int,
    integral_pos_iff_support_of_nonneg (fun x ↦ sub_nonneg.2 (hle x)) (hrhs_int.sub hlhs_int),
    pos_iff_ne_zero]
  intro hzero; apply hg_ne; rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hzero
  rw [Function.mem_support, sub_ne_zero]; exact (hstrict x hx).ne'

/-- Strict convexity of `arcLengthRay a b η g` on `ℝ` for `L²(a, b)` slopes `η, g` with `g` not
almost everywhere zero. -/
theorem strictConvexOn_univ_arcLengthRay {a b : ℝ} {η g : ℝ → ℝ}
    (hη : MemLp η 2 (volume.restrict (Ioo a b)))
    (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hg_ne : ¬ (g =ᵐ[volume.restrict (Ioo a b)] 0)) :
    StrictConvexOn ℝ Set.univ (arcLengthRay a b η g) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  exact strictConvexOn_univ_arcLengthRay_of_integrableOn
    (hη.integrable (by norm_num)) (hg.integrable (by norm_num)) hg_ne

private lemma integral_abs_pos_of_not_ae_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume)
    (hg_ne : ¬ (g =ᵐ[volume.restrict (Ioo a b)] 0)) :
    0 < ∫ x in Ioo a b, |g x| := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ abs_nonneg _) hg.abs, pos_iff_ne_zero]
  intro hzero; apply hg_ne; rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun x hx ↦ by rwa [Function.mem_support, ne_eq, abs_eq_zero]) hzero

/-- Coercive lower bound on `arcLengthRay`:
`arcLengthRay a b η g t ≥ |t| * ∫_{(a, b)} |g| - ∫_{(a, b)} √(1 + η²)`. -/
theorem mul_integral_abs_sub_le_arcLengthRay {a b : ℝ} {η g : ℝ → ℝ}
    (hη : IntegrableOn η (Ioo a b) volume) (hg : IntegrableOn g (Ioo a b) volume) (t : ℝ) :
    |t| * (∫ x in Ioo a b, |g x|) - (∫ x in Ioo a b, √(1 + (η x) ^ 2)) ≤
      arcLengthRay a b η g t := by
  have h1 := integrableOn_sqrt_one_add_sq (hg.const_mul t)
  rw [arcLengthRay_def, integral_sub h1 (integrableOn_sqrt_one_add_sq hη),
    sub_le_sub_iff_right, ← integral_const_mul]
  refine integral_mono_ae (hg.abs.const_mul |t|) h1 (Eventually.of_forall fun x ↦ ?_)
  change |t| * |g x| ≤ √(1 + (t * g x) ^ 2)
  rw [← abs_mul, ← arcLengthIntegrand_def]; exact abs_s_le_arcLengthIntegrand (t * g x)

/-- Coercivity at `+∞`: `arcLengthRay a b η g t → +∞` as `t → +∞` whenever `η, g` are integrable on
`(a, b)` and `g` is not a.e. zero on `(a, b)`. -/
theorem tendsto_arcLengthRay_atTop {a b : ℝ} {η g : ℝ → ℝ}
    (hη : IntegrableOn η (Ioo a b) volume) (hg : IntegrableOn g (Ioo a b) volume)
    (hg_ne : ¬ (g =ᵐ[volume.restrict (Ioo a b)] 0)) :
    Tendsto (arcLengthRay a b η g) atTop atTop := by
  have hc : 0 < ∫ x in Ioo a b, |g x| := integral_abs_pos_of_not_ae_zero hg hg_ne
  have hlow : Tendsto (fun t : ℝ ↦ t * (∫ x in Ioo a b, |g x|) -
      ∫ x in Ioo a b, √(1 + (η x) ^ 2)) atTop atTop :=
    (tendsto_id.atTop_mul_const hc).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [abs_of_nonneg ht] using mul_integral_abs_sub_le_arcLengthRay hη hg t

/-- Coercivity at `-∞`: `arcLengthRay a b η g t → +∞` as `t → -∞` whenever `η, g` are integrable on
`(a, b)` and `g` is not a.e. zero on `(a, b)`. -/
theorem tendsto_arcLengthRay_atBot {a b : ℝ} {η g : ℝ → ℝ}
    (hη : IntegrableOn η (Ioo a b) volume) (hg : IntegrableOn g (Ioo a b) volume)
    (hg_ne : ¬ (g =ᵐ[volume.restrict (Ioo a b)] 0)) :
    Tendsto (arcLengthRay a b η g) atBot atTop := by
  simpa only [Function.comp_def, arcLengthRay_even] using
    (tendsto_arcLengthRay_atTop hη hg hg_ne).comp tendsto_neg_atBot_atTop

/-- Strict negativity at `t = 0`: when `η` is integrable on `(a, b)` and not a.e. zero on `(a, b)`,
`arcLengthRay a b η g 0 < 0`. -/
theorem arcLengthRay_zero_neg {a b : ℝ} {η : ℝ → ℝ} (g : ℝ → ℝ)
    (hη : IntegrableOn η (Ioo a b) volume)
    (hη_ne : ¬ (η =ᵐ[volume.restrict (Ioo a b)] 0)) :
    arcLengthRay a b η g 0 < 0 := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hint : Integrable (fun x ↦ √(1 + (η x) ^ 2) - 1) (volume.restrict (Ioo a b)) :=
    (integrableOn_sqrt_one_add_sq hη).sub (integrable_const 1)
  have h0 : arcLengthRay a b η g 0 = -∫ x in Ioo a b, (√(1 + (η x) ^ 2) - 1) := by
    rw [arcLengthRay_def, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  rw [h0, neg_lt_zero,
    integral_pos_iff_support_of_nonneg
      (fun x ↦ sub_nonneg.2 (Real.one_le_sqrt_one_add_sq (η x))) hint,
    pos_iff_ne_zero]
  intro hzero; apply hη_ne; rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hzero
  rw [Function.mem_support, sub_ne_zero]
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by positivity), one_pow] at hsq
  exact hx (sq_eq_zero_iff.1 (by linarith))

/-- Strict monotonicity of `arcLengthRay a b η g` on `[0, ∞)` when `g` is not a.e. zero. -/
theorem strictMonoOn_Ici_arcLengthRay {a b : ℝ} {η g : ℝ → ℝ}
    (hη : IntegrableOn η (Ioo a b) volume) (hg : IntegrableOn g (Ioo a b) volume)
    (hg_ne : ¬ (g =ᵐ[volume.restrict (Ioo a b)] 0)) :
    StrictMonoOn (arcLengthRay a b η g) (Ici 0) := by
  have hsc := strictConvexOn_univ_arcLengthRay_of_integrableOn hη hg hg_ne
  have h0_lt (s : ℝ) (hs : 0 < s) : arcLengthRay a b η g 0 < arcLengthRay a b η g s := by
    have hmid := hsc.2 (mem_univ (-s)) (mem_univ s) (by linarith)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, arcLengthRay_even, show (1 / 2 : ℝ) * -s + (1 / 2) * s = 0 by ring]
      at hmid
    linarith
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [mem_Ici] at ht₁ ht₂
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt ht₁ hlt
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · exact h0_lt t₂ ht₂_pos
  · have hβ : 0 < 1 - t₁ / t₂ := sub_pos.2 ((div_lt_one ht₂_pos).2 hlt)
    have hconv := hsc.2 (mem_univ t₂) (mem_univ 0) ht₂_pos.ne' (div_pos ht₁_pos ht₂_pos)
      hβ (add_sub_cancel _ _)
    simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ ht₂_pos.ne'] at hconv
    nlinarith [h0_lt t₂ ht₂_pos]

/-- **Existence and uniqueness of the positive ray root**:
when `arcLengthRay a b η g 0 < 0` and `0 < ∫_{(a, b)} |g|` (with `η, g` integrable on `(a, b)`),
there exists a unique `t_pos > 0` such that `arcLengthRay a b η g t_pos = 0`. -/
theorem existsUnique_pos_arcLengthRay_eq_zero {a b : ℝ} {η g : ℝ → ℝ}
    (hη : IntegrableOn η (Ioo a b) volume) (hg : IntegrableOn g (Ioo a b) volume)
    (h0 : arcLengthRay a b η g 0 < 0) (hg_pos : 0 < ∫ x in Ioo a b, |g x|) :
    ∃! t : ℝ, 0 < t ∧ arcLengthRay a b η g t = 0 := by
  have hg_ne : ¬ (g =ᵐ[volume.restrict (Ioo a b)] 0) := fun hzero ↦ by
    have hae : (fun x ↦ |g x|) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (0 : ℝ) :=
      hzero.mono fun x hx ↦ by rw [Pi.zero_apply] at hx; simp [hx]
    rw [integral_congr_ae hae] at hg_pos; simp at hg_pos
  have hlim := tendsto_arcLengthRay_atTop hη hg hg_ne
  obtain ⟨M, hM⟩ := (tendsto_atTop.1 hlim 0).exists_forall_of_atTop
  let T : ℝ := max M 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hcont : ContinuousOn (arcLengthRay a b η g) (Icc 0 T) :=
    (continuous_arcLengthRay hη hg).continuousOn
  obtain ⟨t_pos, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc hT_pos.le hcont ⟨h0.le, hM T (le_max_left M 1)⟩
  have ht_pos : 0 < t_pos :=
    (eq_or_lt_of_le ht_mem.1).elim (fun h ↦ absurd (h ▸ ht_eq) h0.ne) id
  have hmono := strictMonoOn_Ici_arcLengthRay hη hg hg_ne
  refine ⟨t_pos, ⟨ht_pos, ht_eq⟩, fun t' ⟨ht'_pos, ht'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy t' t_pos with hlt | rfl | hgt
  · linarith [hmono (mem_Ici.2 ht'_pos.le) (mem_Ici.2 ht_pos.le) hlt]
  · rfl
  · linarith [hmono (mem_Ici.2 ht_pos.le) (mem_Ici.2 ht'_pos.le) hgt]

/-- **Symmetric negative and positive roots of `arcLengthRay`**:
when `arcLengthRay a b η g 0 < 0` and `0 < ∫_{(a, b)} |g|`, there exist `t_neg < 0 < t_pos`
(with `t_neg = -t_pos`, uniquely determined on `(-∞, 0)` and `(0, ∞)` respectively) at which
`arcLengthRay a b η g` vanishes. -/
theorem exists_neg_pos_arcLengthRay_eq_zero {a b : ℝ} {η g : ℝ → ℝ}
    (hη : IntegrableOn η (Ioo a b) volume) (hg : IntegrableOn g (Ioo a b) volume)
    (h0 : arcLengthRay a b η g 0 < 0) (hg_pos : 0 < ∫ x in Ioo a b, |g x|) :
    ∃ t_neg t_pos : ℝ,
      t_neg < 0 ∧ 0 < t_pos ∧ t_neg = -t_pos ∧
        arcLengthRay a b η g t_neg = 0 ∧ arcLengthRay a b η g t_pos = 0 ∧
        (∀ t < 0, arcLengthRay a b η g t = 0 → t = t_neg) ∧
        (∀ t > 0, arcLengthRay a b η g t = 0 → t = t_pos) := by
  obtain ⟨t_pos, ⟨ht_pos, ht_eq⟩, huniq⟩ := existsUnique_pos_arcLengthRay_eq_zero hη hg h0 hg_pos
  refine ⟨-t_pos, t_pos, neg_lt_zero.2 ht_pos, ht_pos, rfl, by rw [arcLengthRay_even, ht_eq],
    ht_eq, fun t ht_neg ht0 ↦ ?_, fun t ht_pos' ht0 ↦ huniq t ⟨ht_pos', ht0⟩⟩
  linarith [huniq (-t) ⟨neg_pos.2 ht_neg, by rw [arcLengthRay_even, ht0]⟩]

end RayAnalysis

end WeightedSobolevInterval

end PaperLib
