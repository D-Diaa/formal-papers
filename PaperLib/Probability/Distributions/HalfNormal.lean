module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Moments and Variance of the Half-Normal Distribution

This module establishes `L^p` membership, second moment, and variance of the folded centered
normal (half-normal) random variable `|X|` for `X ~ gaussianReal 0 v`.

## Main declarations

* `ProbabilityTheory.memLp_abs_gaussianReal`: `L^p` membership of `fun x ↦ |x|` under
  `gaussianReal 0 v` for all `p : ℝ≥0`.
* `ProbabilityTheory.integral_sq_abs_gaussianReal`: second moment
  `∫ x, |x| ^ 2 ∂gaussianReal 0 v = v`.
* `ProbabilityTheory.variance_abs_gaussianReal`: variance
  `Var[fun x ↦ |x|; gaussianReal 0 v] = (1 - 2 / Real.pi) * v`.
-/

public section

open MeasureTheory
open scoped NNReal ProbabilityTheory Real

namespace ProbabilityTheory

/-- The folded variable `fun x ↦ |x|` belongs to `L^p` under `gaussianReal 0 v` for every
`p : ℝ≥0`. -/
theorem memLp_abs_gaussianReal (v : ℝ≥0) (p : ℝ≥0) :
    MemLp (fun x : ℝ ↦ |x|) p (gaussianReal 0 v) := by
  refine (memLp_id_gaussianReal p).mono continuous_abs.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by simp

/-- The second moment of `|X|` for `X ~ gaussianReal 0 v` equals `v`. -/
theorem integral_sq_abs_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, |x| ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  simp_rw [sq_abs]
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v

/-- The variance of `|X|` for `X ~ gaussianReal 0 v` equals `(1 - 2 / Real.pi) * v`. -/
theorem variance_abs_gaussianReal (v : ℝ≥0) :
    Var[fun x : ℝ ↦ |x|; gaussianReal 0 v] = (1 - 2 / Real.pi) * (v : ℝ) := by
  rw [variance_eq_sub (memLp_abs_gaussianReal v 2)]
  have hsq : (gaussianReal 0 v)[(fun x : ℝ ↦ |x|) ^ 2] = (v : ℝ) := by
    simpa [Pi.pow_apply] using integral_sq_abs_gaussianReal v
  rw [hsq, TauCeti.Probability.integral_abs_gaussianReal v, Real.sq_sqrt (by positivity)]
  ring

end ProbabilityTheory

end
