module

public import PaperLib.Probability.LogSobolev.Herbst

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Log-Lipschitz Moments, Hypercontractivity, and Semiconvex Gradient Bounds

This module develops moment-ratio and hypercontractivity bounds for positive observables with
sub-Gaussian logarithm, introduces `IsLogLipschitz` on pseudometric spaces together with its
logarithmic Sobolev specializations, and proves gradient and Lipschitz bounds for semiconvex
functions and log-mixtures of isotropic Gaussians:

1. **Abstract sub-Gaussian log-moment ratios and hypercontractivity**: for any probability measure
   `μ` and positive `f : Ω → ℝ` whose centered logarithm `log ∘ f - ∫ log ∘ f dμ` has
   `v`-sub-Gaussian MGF, every real power `f ^ t` is integrable with upper bound
   `∫ f ^ t dμ ≤ exp (t * ∫ log f dμ + v * t ^ 2 / 2)` and Jensen lower bound
   `exp (t * ∫ log f dμ) ≤ ∫ f ^ t dμ`, yielding `(∫ f ^ 2 dμ) / (∫ f dμ) ^ 2 ≤ exp (2 * v)`,
   `variance f μ ≤ (exp (2 * v) - 1) * (∫ f dμ) ^ 2`, and the `L⁴`/`L²` hypercontractivity bound
   `(∫ f ^ 4 dμ) ^ (1 / 4) / (∫ f ^ 2 dμ) ^ (1 / 2) ≤ exp (2 * v)` (and `≤ exp (3 * v)`).
2. **Log-Lipschitz observables and LSI specializations**: defines `IsLogLipschitz L f` on
   pseudometric spaces (`∀ x, 0 < f x` and `LipschitzWith L (Real.log ∘ f)`), develops its closure
   API (`const`, `exp`, `mul`, `inv`, `div`, `pow`, `rpow`, `exp (-λ * infDist · S)`), and combines
   it with `MeasureTheory.Measure.LogSobolevInequality` via Herbst's theorem.
3. **Semiconvexity gradient bounds and log-sum of isotropic Gaussians**: any globally upper-bounded
   `a`-semiconvex function `f : E → ℝ` (`f (x + t • u) ≥ f x + Df(x) u * t - (a / 2) * t ^ 2` for
   all unit `u` and `t : ℝ`) satisfies `‖fderiv ℝ f x‖ ^ 2 ≤ 2 * a * (f_max - f_min)` wherever
   `f_min ≤ f x`, yielding a `√(2 * a * (f_max - f_min))`-Lipschitz bound on convex domains, along
   with `C²` Hessian-lower-bound and inner-product convexity versions. For finite positive-weight
   isotropic Gaussian mixtures `S z = ∑ k, c k * exp (-β / 2 * ‖z - y k‖ ^ 2)`, discrete Hölder's
   inequality shows `z ↦ log (S z) + (β / 2) * ‖z‖ ^ 2` is convex, giving
   `‖fderiv ℝ (log ∘ S) z‖ ^ 2 ≤ 2 * β * log (S_max / S_min)`.
4. **Domain-authentic `[Nontrivial]` witnesses**: separates `IsLogLipschitz` from strict positivity
   on `ℝ` (`exp` vs `exp (x ^ 2)`) and evaluates exact moment ratios for `x ↦ exp (L * x)` under
   `gaussianReal 0 1`.

## Main declarations

* `ProbabilityTheory.HasSubgaussianMGF`: `integrable_rpow_of_log`, `integrable_of_log`,
  `integrable_sq_of_log`, `integrable_pow_four_of_log`, `memLp_two_of_log`, `memLp_sq_two_of_log`,
  `integral_rpow_le_of_log`, `exp_mul_integral_log_le_integral_rpow`,
  `exp_mul_integral_log_sub_le_integral_rpow`, `integral_sq_le_exp_mul_sq_integral`,
  `integral_sq_div_sq_integral_le_exp`, `variance_le_exp_sub_one_mul_sq_integral`,
  `integral_pow_four_le_exp_mul_sq_integral_sq`, `integral_pow_four_div_sq_integral_sq_le_exp`,
  `l4_div_l2_le_exp`, `l4_div_l2_le_exp_three_mul`
* `IsLogLipschitz`, `isLogLipschitz_def`, `isLogLipschitz_iff`, `IsLogLipschitz.exp`,
  `isLogLipschitz_const`, `IsLogLipschitz.mul`, `IsLogLipschitz.inv`, `IsLogLipschitz.div`,
  `IsLogLipschitz.pow`, `IsLogLipschitz.rpow`, `IsLogLipschitz.exp_neg_infDist`
* `MeasureTheory.Measure.LogSobolevInequality`: `integrable_rpow_of_isLogLipschitz`,
  `integral_rpow_le_of_isLogLipschitz`, `exp_mul_integral_log_le_integral_rpow_of_isLogLipschitz`,
  `integral_sq_div_sq_integral_le_of_isLogLipschitz`, `variance_le_of_isLogLipschitz`,
  `integral_pow_four_div_sq_integral_sq_le_of_isLogLipschitz`, `l4_div_l2_le_of_isLogLipschitz`
* `semiconvex_line_of_second_deriv_ge`, `semiconvex_line_of_fderiv2_ge`,
  `semiconvex_line_of_convexOn_add_norm_sq`, `norm_fderiv_sq_le_of_semiconvex_bdd`,
  `norm_fderiv_sq_le_of_fderiv2_ge`, `lipschitzOnWith_of_semiconvex_bdd`,
  `lipschitzOnWith_of_fderiv2_ge`, `convexOn_log_gaussianSum_add_norm_sq`,
  `norm_fderiv_log_gaussianSum_sq_le`, `lipschitzOnWith_log_gaussianSum`
* `ProbabilityTheory.exists_isLogLipschitz_and_not_isLogLipschitz`,
  `ProbabilityTheory.integral_sq_div_sq_integral_exp_mul_gaussianReal`,
  `ProbabilityTheory.exists_gaussian_logLipschitz_witness`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff NNReal RealInnerProductSpace

/-! ### Part 1: Abstract sub-Gaussian log-moment ratios and hypercontractivity -/

namespace ProbabilityTheory

section SubgaussianLogMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {v : ℝ≥0}

/-- If `f > 0` everywhere and `log ∘ f - ∫ log ∘ f dμ` has `v`-sub-Gaussian MGF under `μ`, then
`f ^ t` is `μ`-integrable for every real exponent `t : ℝ`. -/
theorem HasSubgaussianMGF.integrable_rpow_of_log
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (t : ℝ) : Integrable (fun x ↦ f x ^ t) μ := by
  set m := ∫ y, Real.log (f y) ∂μ
  refine ((hsub.integrable_exp_mul t).const_mul (exp (t * m))).congr (.of_forall fun x ↦ ?_)
  change exp (t * m) * exp (t * (Real.log (f x) - m)) = f x ^ t
  rw [← exp_add, Real.rpow_def_of_pos (hf_pos x)]; congr 1; ring

/-- Under the hypotheses of `integrable_rpow_of_log`, `f` itself is `μ`-integrable. -/
theorem HasSubgaussianMGF.integrable_of_log
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) : Integrable f μ := by
  simpa only [Real.rpow_one] using hsub.integrable_rpow_of_log hf_pos 1

/-- Under the hypotheses of `integrable_rpow_of_log`, `f ^ 2` is `μ`-integrable. -/
theorem HasSubgaussianMGF.integrable_sq_of_log
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) : Integrable (fun x ↦ f x ^ 2) μ := by
  simpa only [Real.rpow_two] using hsub.integrable_rpow_of_log hf_pos 2

/-- Under the hypotheses of `integrable_rpow_of_log`, `f ^ 4` is `μ`-integrable. -/
theorem HasSubgaussianMGF.integrable_pow_four_of_log
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) : Integrable (fun x ↦ f x ^ 4) μ := by
  simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
    hsub.integrable_rpow_of_log hf_pos 4

/-- Under the hypotheses of `integrable_rpow_of_log`, `f` belongs to `L²(μ)`. -/
theorem HasSubgaussianMGF.memLp_two_of_log
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq (hsub.integrable_of_log hf_pos).aestronglyMeasurable).mpr
    (hsub.integrable_sq_of_log hf_pos)

/-- Under the hypotheses of `integrable_rpow_of_log`, `f ^ 2` belongs to `L²(μ)`. -/
theorem HasSubgaussianMGF.memLp_sq_two_of_log
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) : MemLp (fun x ↦ f x ^ 2) 2 μ :=
  (memLp_two_iff_integrable_sq (hsub.integrable_sq_of_log hf_pos).aestronglyMeasurable).mpr <| by
    simpa only [show ∀ x, (f x ^ 2) ^ 2 = f x ^ 4 by intro x; ring] using
      hsub.integrable_pow_four_of_log hf_pos

/-- **Upper real-power moment bound from sub-Gaussian logarithm.** If `f > 0` everywhere and
`log ∘ f - ∫ log ∘ f dμ` has `v`-sub-Gaussian MGF, then for every `t : ℝ`,
`∫ f ^ t dμ ≤ exp (t * ∫ log f dμ + v * t ^ 2 / 2)`. -/
theorem HasSubgaussianMGF.integral_rpow_le_of_log
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (t : ℝ) :
    ∫ x, f x ^ t ∂μ ≤ exp (t * ∫ x, Real.log (f x) ∂μ + (v : ℝ) * t ^ 2 / 2) := by
  set m := ∫ y, Real.log (f y) ∂μ
  have heq : ∫ x, f x ^ t ∂μ = exp (t * m) * mgf (fun x ↦ Real.log (f x) - m) μ t := by
    rw [mgf, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change f x ^ t = exp (t * m) * exp (t * (Real.log (f x) - m))
    rw [← exp_add, Real.rpow_def_of_pos (hf_pos x)]; congr 1; ring
  rw [heq, exp_add]
  exact mul_le_mul_of_nonneg_left (hsub.mgf_le t) (exp_pos _).le

variable [IsProbabilityMeasure μ]

/-- **Jensen lower bound for real-power moments.** On a probability space, if `f > 0`,
`log ∘ f` is `μ`-integrable, and `log ∘ f - ∫ log ∘ f dμ` has `v`-sub-Gaussian MGF, then
`exp (t * ∫ log f dμ) ≤ ∫ f ^ t dμ` for every `t : ℝ`. -/
theorem HasSubgaussianMGF.exp_mul_integral_log_le_integral_rpow
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (hlog_int : Integrable (fun x ↦ Real.log (f x)) μ) (t : ℝ) :
    exp (t * ∫ x, Real.log (f x) ∂μ) ≤ ∫ x, f x ^ t ∂μ := by
  have hgi : Integrable (exp ∘ fun x ↦ t * Real.log (f x)) μ :=
    (hsub.integrable_rpow_of_log hf_pos t).congr (.of_forall fun x ↦ by
      dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos (hf_pos x), mul_comm])
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ ↦ mem_univ _) (hlog_int.const_mul t) hgi
  rw [integral_const_mul] at hj
  refine hj.trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
  change exp (t * Real.log (f x)) = f x ^ t
  rw [Real.rpow_def_of_pos (hf_pos x), mul_comm]

/-- **Symmetric two-sided lower moment bound.** Immediate weakening of
`exp_mul_integral_log_le_integral_rpow`:
`exp (t * ∫ log f dμ - v * t ^ 2 / 2) ≤ ∫ f ^ t dμ` for all `t : ℝ`. -/
theorem HasSubgaussianMGF.exp_mul_integral_log_sub_le_integral_rpow
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (hlog_int : Integrable (fun x ↦ Real.log (f x)) μ) (t : ℝ) :
    exp (t * ∫ x, Real.log (f x) ∂μ - (v : ℝ) * t ^ 2 / 2) ≤ ∫ x, f x ^ t ∂μ :=
  (exp_le_exp.mpr (by linarith [show 0 ≤ (v : ℝ) * t ^ 2 / 2 by positivity])).trans
    (hsub.exp_mul_integral_log_le_integral_rpow hf_pos hlog_int t)

/-- **Second-moment-to-first-moment-squared bound.** For positive `f` with `v`-sub-Gaussian
centered logarithm on a probability space, `∫ f ^ 2 dμ ≤ exp (2 * v) * (∫ f dμ) ^ 2`. -/
theorem HasSubgaussianMGF.integral_sq_le_exp_mul_sq_integral
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (hlog_int : Integrable (fun x ↦ Real.log (f x)) μ) :
    ∫ x, f x ^ 2 ∂μ ≤ exp (2 * (v : ℝ)) * (∫ x, f x ∂μ) ^ 2 := by
  set m := ∫ x, Real.log (f x) ∂μ
  have hup : ∫ x, f x ^ 2 ∂μ ≤ exp (2 * m + 2 * (v : ℝ)) := by
    simpa only [Real.rpow_two] using
      (hsub.integral_rpow_le_of_log hf_pos 2).trans_eq (by congr 1; ring)
  have hlo : exp m ≤ ∫ x, f x ∂μ := by
    simpa only [one_mul, Real.rpow_one] using
      hsub.exp_mul_integral_log_le_integral_rpow hf_pos hlog_int 1
  calc ∫ x, f x ^ 2 ∂μ ≤ exp (2 * m + 2 * (v : ℝ)) := hup
    _ = exp (2 * (v : ℝ)) * (exp m) ^ 2 := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring
    _ ≤ exp (2 * (v : ℝ)) * (∫ x, f x ∂μ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hlo 2) (exp_pos _).le

/-- **Second-to-first moment ratio bound.** Under the hypotheses of
`integral_sq_le_exp_mul_sq_integral`, `(∫ f ^ 2 dμ) / (∫ f dμ) ^ 2 ≤ exp (2 * v)`. -/
theorem HasSubgaussianMGF.integral_sq_div_sq_integral_le_exp
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (hlog_int : Integrable (fun x ↦ Real.log (f x)) μ) :
    (∫ x, f x ^ 2 ∂μ) / (∫ x, f x ∂μ) ^ 2 ≤ exp (2 * (v : ℝ)) := by
  have hint_pos : 0 < ∫ x, f x ∂μ := (exp_pos _).trans_le <| by
    simpa only [one_mul, Real.rpow_one] using
      hsub.exp_mul_integral_log_le_integral_rpow hf_pos hlog_int 1
  exact (div_le_iff₀ (sq_pos_of_pos hint_pos)).mpr
    (hsub.integral_sq_le_exp_mul_sq_integral hf_pos hlog_int)

/-- **Relative variance bound from sub-Gaussian logarithm.** Under the hypotheses of
`integral_sq_le_exp_mul_sq_integral`, `variance f μ ≤ (exp (2 * v) - 1) * (∫ f dμ) ^ 2`. -/
theorem HasSubgaussianMGF.variance_le_exp_sub_one_mul_sq_integral
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (hlog_int : Integrable (fun x ↦ Real.log (f x)) μ) :
    variance f μ ≤ (exp (2 * (v : ℝ)) - 1) * (∫ x, f x ∂μ) ^ 2 := by
  rw [variance_eq_sub (hsub.memLp_two_of_log hf_pos)]
  have hsq := hsub.integral_sq_le_exp_mul_sq_integral hf_pos hlog_int
  change ∫ x, f x ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2 ≤ _
  linarith

/-- **Fourth-moment-to-second-moment-squared bound.** For positive `f` with `v`-sub-Gaussian
centered logarithm on a probability space, `∫ f ^ 4 dμ ≤ exp (8 * v) * (∫ f ^ 2 dμ) ^ 2`. -/
theorem HasSubgaussianMGF.integral_pow_four_le_exp_mul_sq_integral_sq
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (hlog_int : Integrable (fun x ↦ Real.log (f x)) μ) :
    ∫ x, f x ^ 4 ∂μ ≤ exp (8 * (v : ℝ)) * (∫ x, f x ^ 2 ∂μ) ^ 2 := by
  set m := ∫ x, Real.log (f x) ∂μ
  have hup : ∫ x, f x ^ 4 ∂μ ≤ exp (4 * m + 8 * (v : ℝ)) := by
    have h4 := hsub.integral_rpow_le_of_log hf_pos 4
    simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
    exact h4.trans_eq (by congr 1; ring)
  have hlo : exp (2 * m) ≤ ∫ x, f x ^ 2 ∂μ := by
    simpa only [Real.rpow_two] using hsub.exp_mul_integral_log_le_integral_rpow hf_pos hlog_int 2
  calc ∫ x, f x ^ 4 ∂μ ≤ exp (4 * m + 8 * (v : ℝ)) := hup
    _ = exp (8 * (v : ℝ)) * (exp (2 * m)) ^ 2 := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring
    _ ≤ exp (8 * (v : ℝ)) * (∫ x, f x ^ 2 ∂μ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hlo 2) (exp_pos _).le

/-- **Fourth-to-squared-second moment ratio bound.** Under the hypotheses of
`integral_pow_four_le_exp_mul_sq_integral_sq`, `(∫ f ^ 4 dμ) / (∫ f ^ 2 dμ) ^ 2 ≤ exp (8 * v)`. -/
theorem HasSubgaussianMGF.integral_pow_four_div_sq_integral_sq_le_exp
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (hlog_int : Integrable (fun x ↦ Real.log (f x)) μ) :
    (∫ x, f x ^ 4 ∂μ) / (∫ x, f x ^ 2 ∂μ) ^ 2 ≤ exp (8 * (v : ℝ)) := by
  have hint2_pos : 0 < ∫ x, f x ^ 2 ∂μ := (exp_pos _).trans_le <| by
    simpa only [Real.rpow_two] using hsub.exp_mul_integral_log_le_integral_rpow hf_pos hlog_int 2
  exact (div_le_iff₀ (sq_pos_of_pos hint2_pos)).mpr
    (hsub.integral_pow_four_le_exp_mul_sq_integral_sq hf_pos hlog_int)

/-- **Hypercontractivity `L⁴`/`L²` ratio bound from sub-Gaussian logarithm.** For positive `f`
with `v`-sub-Gaussian centered logarithm on a probability space,
`(∫ f ^ 4 dμ) ^ (1 / 4) / (∫ f ^ 2 dμ) ^ (1 / 2) ≤ exp (2 * v)`. -/
theorem HasSubgaussianMGF.l4_div_l2_le_exp
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (hlog_int : Integrable (fun x ↦ Real.log (f x)) μ) :
    (∫ x, f x ^ 4 ∂μ) ^ ((1 : ℝ) / 4) / (∫ x, f x ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤ exp (2 * (v : ℝ)) := by
  have hint2_pos : 0 < ∫ x, f x ^ 2 ∂μ := (exp_pos _).trans_le <| by
    simpa only [Real.rpow_two] using hsub.exp_mul_integral_log_le_integral_rpow hf_pos hlog_int 2
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hint2_pos _)]
  calc (∫ x, f x ^ 4 ∂μ) ^ ((1 : ℝ) / 4)
      ≤ (exp (8 * (v : ℝ)) * (∫ x, f x ^ 2 ∂μ) ^ 2) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
          (hsub.integral_pow_four_le_exp_mul_sq_integral_sq hf_pos hlog_int) (by norm_num)
    _ = exp (8 * (v : ℝ)) ^ ((1 : ℝ) / 4) * ((∫ x, f x ^ 2 ∂μ) ^ 2) ^ ((1 : ℝ) / 4) :=
        Real.mul_rpow (exp_pos _).le (sq_nonneg _)
    _ = exp (2 * (v : ℝ)) * (∫ x, f x ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.exp_mul, ← Real.rpow_natCast (∫ x, f x ^ 2 ∂μ) 2, ← Real.rpow_mul hint2_pos.le]
        congr 1 <;> (congr 1; ring)

/-- Weakened `exp (3 * v)` form of `l4_div_l2_le_exp`. -/
theorem HasSubgaussianMGF.l4_div_l2_le_exp_three_mul
    (hsub : HasSubgaussianMGF (fun x ↦ Real.log (f x) - ∫ y, Real.log (f y) ∂μ) v μ)
    (hf_pos : ∀ x, 0 < f x) (hlog_int : Integrable (fun x ↦ Real.log (f x)) μ) :
    (∫ x, f x ^ 4 ∂μ) ^ ((1 : ℝ) / 4) / (∫ x, f x ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤ exp (3 * (v : ℝ)) :=
  (hsub.l4_div_l2_le_exp hf_pos hlog_int).trans (exp_le_exp.mpr (by linarith [v.coe_nonneg]))

end SubgaussianLogMoments

end ProbabilityTheory

/-! ### Part 2: The `IsLogLipschitz` predicate and logarithmic Sobolev specializations -/

section IsLogLipschitzAPI

variable {E : Type*} [PseudoMetricSpace E]

/-- A real-valued function `f : E → ℝ` on a pseudometric space is `L`-log-Lipschitz (`L : ℝ≥0`) if
it is strictly positive everywhere and `x ↦ Real.log (f x)` is `L`-Lipschitz. -/
def IsLogLipschitz (L : ℝ≥0) (f : E → ℝ) : Prop :=
  (∀ x, 0 < f x) ∧ LipschitzWith L (fun x ↦ Real.log (f x))

/-- Definitional unfolding of `IsLogLipschitz`. -/
theorem isLogLipschitz_def {L : ℝ≥0} {f : E → ℝ} :
    IsLogLipschitz L f ↔ (∀ x, 0 < f x) ∧ LipschitzWith L (fun x ↦ Real.log (f x)) :=
  Iff.rfl

@[simp, grind =]
theorem isLogLipschitz_iff {L : ℝ≥0} {f : E → ℝ} :
    IsLogLipschitz L f ↔ (∀ x, 0 < f x) ∧ LipschitzWith L (fun x ↦ Real.log (f x)) :=
  Iff.rfl

/-- An `L`-log-Lipschitz function is strictly positive everywhere. -/
theorem IsLogLipschitz.pos {L : ℝ≥0} {f : E → ℝ} (hf : IsLogLipschitz L f) (x : E) : 0 < f x :=
  hf.1 x

/-- The logarithm of an `L`-log-Lipschitz function is `L`-Lipschitz. -/
theorem IsLogLipschitz.lipschitzWith_log {L : ℝ≥0} {f : E → ℝ} (hf : IsLogLipschitz L f) :
    LipschitzWith L (fun x ↦ Real.log (f x)) :=
  hf.2

/-- Monotonicity of `IsLogLipschitz` in the Lipschitz constant. -/
theorem IsLogLipschitz.mono {L L' : ℝ≥0} {f : E → ℝ} (hf : IsLogLipschitz L f) (hL : L ≤ L') :
    IsLogLipschitz L' f :=
  ⟨hf.1, hf.2.weaken hL⟩

/-- Congruence of `IsLogLipschitz` under pointwise equality. -/
theorem IsLogLipschitz.congr {L : ℝ≥0} {f g : E → ℝ} (hf : IsLogLipschitz L f)
    (h : ∀ x, f x = g x) : IsLogLipschitz L g :=
  funext h ▸ hf

/-- Every `L`-log-Lipschitz function is continuous. -/
theorem IsLogLipschitz.continuous {L : ℝ≥0} {f : E → ℝ} (hf : IsLogLipschitz L f) :
    Continuous f := by
  rw [show f = fun x ↦ exp (Real.log (f x)) from funext fun x ↦ (exp_log (hf.pos x)).symm]
  exact continuous_exp.comp hf.lipschitzWith_log.continuous

/-- Every `L`-log-Lipschitz function on a Borel pseudometric space is measurable. -/
theorem IsLogLipschitz.measurable [MeasurableSpace E] [OpensMeasurableSpace E]
    {L : ℝ≥0} {f : E → ℝ} (hf : IsLogLipschitz L f) : Measurable f :=
  hf.continuous.measurable

/-- The exponential of any `L`-Lipschitz function is `L`-log-Lipschitz. -/
theorem IsLogLipschitz.exp {L : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith L g) :
    IsLogLipschitz L (fun x ↦ Real.exp (g x)) :=
  ⟨fun x ↦ exp_pos (g x), by simpa only [Real.log_exp] using hg⟩

/-- Every positive constant function is `0`-log-Lipschitz. -/
theorem isLogLipschitz_const {c : ℝ} (hc : 0 < c) : IsLogLipschitz 0 (fun _ : E ↦ c) :=
  ⟨fun _ ↦ hc, LipschitzWith.const _⟩

/-- Multiplying an `L`-log-Lipschitz function by a positive constant preserves
`L`-log-Lipschitzness. -/
theorem IsLogLipschitz.const_mul {L : ℝ≥0} {f : E → ℝ} (hf : IsLogLipschitz L f)
    {c : ℝ} (hc : 0 < c) : IsLogLipschitz L (fun x ↦ c * f x) := by
  refine ⟨fun x ↦ mul_pos hc (hf.pos x), ?_⟩
  rw [show (fun x ↦ Real.log (c * f x)) = fun x ↦ Real.log c + Real.log (f x) from
    funext fun x ↦ Real.log_mul hc.ne' (hf.pos x).ne']
  simpa using (LipschitzWith.const (Real.log c)).add hf.lipschitzWith_log

/-- The pointwise product of an `L₁`- and an `L₂`-log-Lipschitz function is
`(L₁ + L₂)`-log-Lipschitz. -/
theorem IsLogLipschitz.mul {L₁ L₂ : ℝ≥0} {f g : E → ℝ}
    (hf : IsLogLipschitz L₁ f) (hg : IsLogLipschitz L₂ g) :
    IsLogLipschitz (L₁ + L₂) (fun x ↦ f x * g x) := by
  refine ⟨fun x ↦ mul_pos (hf.pos x) (hg.pos x), ?_⟩
  rw [show (fun x ↦ Real.log (f x * g x)) = fun x ↦ Real.log (f x) + Real.log (g x) from
    funext fun x ↦ Real.log_mul (hf.pos x).ne' (hg.pos x).ne']
  exact hf.lipschitzWith_log.add hg.lipschitzWith_log

/-- The pointwise reciprocal of an `L`-log-Lipschitz function is `L`-log-Lipschitz. -/
theorem IsLogLipschitz.inv {L : ℝ≥0} {f : E → ℝ} (hf : IsLogLipschitz L f) :
    IsLogLipschitz L (fun x ↦ (f x)⁻¹) := by
  refine ⟨fun x ↦ inv_pos.mpr (hf.pos x), ?_⟩
  rw [show (fun x ↦ Real.log (f x)⁻¹) = fun x ↦ -Real.log (f x) from funext fun x ↦ Real.log_inv _]
  exact hf.lipschitzWith_log.neg

/-- The pointwise quotient of an `L₁`- and an `L₂`-log-Lipschitz function is
`(L₁ + L₂)`-log-Lipschitz. -/
theorem IsLogLipschitz.div {L₁ L₂ : ℝ≥0} {f g : E → ℝ}
    (hf : IsLogLipschitz L₁ f) (hg : IsLogLipschitz L₂ g) :
    IsLogLipschitz (L₁ + L₂) (fun x ↦ f x / g x) :=
  (hf.mul hg.inv).congr fun x ↦ (div_eq_mul_inv (f x) (g x)).symm

/-- Any natural power `f ^ n` of an `L`-log-Lipschitz function is `(n * L)`-log-Lipschitz. -/
theorem IsLogLipschitz.pow {L : ℝ≥0} {f : E → ℝ} (hf : IsLogLipschitz L f) (n : ℕ) :
    IsLogLipschitz (n * L) (fun x ↦ f x ^ n) := by
  refine ⟨fun x ↦ pow_pos (hf.pos x) n, ?_⟩
  rw [show (fun x ↦ Real.log (f x ^ n)) = fun x ↦ (n : ℝ) * Real.log (f x) from
    funext fun x ↦ Real.log_pow (f x) n]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), ← Real.dist_eq]
  push_cast; rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.lipschitzWith_log.dist_le_mul x y) (Nat.cast_nonneg n)

/-- Any real power `f ^ t` of an `L`-log-Lipschitz function is `(‖t‖₊ * L)`-log-Lipschitz. -/
theorem IsLogLipschitz.rpow {L : ℝ≥0} {f : E → ℝ} (hf : IsLogLipschitz L f) (t : ℝ) :
    IsLogLipschitz (‖t‖₊ * L) (fun x ↦ f x ^ t) := by
  refine ⟨fun x ↦ Real.rpow_pos_of_pos (hf.pos x) t, ?_⟩
  rw [show (fun x ↦ Real.log (f x ^ t)) = fun x ↦ t * Real.log (f x) from
    funext fun x ↦ Real.log_rpow (hf.pos x) t]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
  push_cast; rw [Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.lipschitzWith_log.dist_le_mul x y) (abs_nonneg t)

/-- The exponential distance weight `x ↦ exp (-λ * Metric.infDist x S)` (`λ : ℝ≥0`) is
`λ`-log-Lipschitz for every subset `S : Set E`. -/
theorem IsLogLipschitz.exp_neg_infDist (lam : ℝ≥0) (S : Set E) :
    IsLogLipschitz lam (fun x ↦ Real.exp (-(lam : ℝ) * Metric.infDist x S)) := by
  refine IsLogLipschitz.exp (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_neg, abs_of_nonneg lam.coe_nonneg, ← Real.dist_eq]
  have h1 := (Metric.lipschitz_infDist_pt S).dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at h1
  exact mul_le_mul_of_nonneg_left h1 lam.coe_nonneg

end IsLogLipschitzAPI

namespace MeasureTheory.Measure

section LogLipschitzLSI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **Real-power integrability for log-Lipschitz observables under LSI.** Under
`LogSobolevInequality μ C` on a finite-dimensional real Borel normed space, every real power `f ^ t`
of an `L`-log-Lipschitz function `f` is `μ`-integrable. -/
theorem LogSobolevInequality.integrable_rpow_of_isLogLipschitz {C L : ℝ≥0}
    (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : IsLogLipschitz L f) (t : ℝ) :
    Integrable (fun x ↦ f x ^ t) μ :=
  (hLSI.hasSubgaussianMGF_sub_integral_of_lipschitzWith hf.lipschitzWith_log).integrable_rpow_of_log
    hf.pos t

/-- **Upper real-power moment bound for log-Lipschitz observables under LSI.** Under
`LogSobolevInequality μ C`, every `L`-log-Lipschitz `f` satisfies
`∫ f ^ t dμ ≤ exp (t * ∫ log f dμ + C * L ^ 2 * t ^ 2 / 2)` for all `t : ℝ`. -/
theorem LogSobolevInequality.integral_rpow_le_of_isLogLipschitz {C L : ℝ≥0}
    (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : IsLogLipschitz L f) (t : ℝ) :
    ∫ x, f x ^ t ∂μ ≤ exp (t * ∫ x, Real.log (f x) ∂μ + (C : ℝ) * (L : ℝ) ^ 2 * t ^ 2 / 2) := by
  simpa only [NNReal.coe_mul, NNReal.coe_pow] using
    (hLSI.hasSubgaussianMGF_sub_integral_of_lipschitzWith
      hf.lipschitzWith_log).integral_rpow_le_of_log hf.pos t

/-- **Jensen lower bound for log-Lipschitz observables under LSI.** Under
`LogSobolevInequality μ C`, every `L`-log-Lipschitz `f` satisfies
`exp (t * ∫ log f dμ) ≤ ∫ f ^ t dμ` for all `t : ℝ`. -/
theorem LogSobolevInequality.exp_mul_integral_log_le_integral_rpow_of_isLogLipschitz {C L : ℝ≥0}
    (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : IsLogLipschitz L f) (t : ℝ) :
    exp (t * ∫ x, Real.log (f x) ∂μ) ≤ ∫ x, f x ^ t ∂μ :=
  (hLSI.hasSubgaussianMGF_sub_integral_of_lipschitzWith
    hf.lipschitzWith_log).exp_mul_integral_log_le_integral_rpow hf.pos
    (hLSI.integrable_of_lipschitzWith hf.lipschitzWith_log) t

/-- **Second-to-first moment ratio bound for log-Lipschitz observables under LSI.** Under
`LogSobolevInequality μ C`, every `L`-log-Lipschitz `f` satisfies
`(∫ f ^ 2 dμ) / (∫ f dμ) ^ 2 ≤ exp (2 * C * L ^ 2)`. -/
theorem LogSobolevInequality.integral_sq_div_sq_integral_le_of_isLogLipschitz {C L : ℝ≥0}
    (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : IsLogLipschitz L f) :
    (∫ x, f x ^ 2 ∂μ) / (∫ x, f x ∂μ) ^ 2 ≤ exp (2 * (C : ℝ) * (L : ℝ) ^ 2) := by
  simpa only [NNReal.coe_mul, NNReal.coe_pow, mul_assoc] using
    (hLSI.hasSubgaussianMGF_sub_integral_of_lipschitzWith
      hf.lipschitzWith_log).integral_sq_div_sq_integral_le_exp hf.pos
      (hLSI.integrable_of_lipschitzWith hf.lipschitzWith_log)

/-- **Relative variance bound for log-Lipschitz observables under LSI.** Under
`LogSobolevInequality μ C`, every `L`-log-Lipschitz `f` satisfies
`variance f μ ≤ (exp (2 * C * L ^ 2) - 1) * (∫ f dμ) ^ 2`. -/
theorem LogSobolevInequality.variance_le_of_isLogLipschitz {C L : ℝ≥0}
    (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : IsLogLipschitz L f) :
    variance f μ ≤ (exp (2 * (C : ℝ) * (L : ℝ) ^ 2) - 1) * (∫ x, f x ∂μ) ^ 2 := by
  simpa only [NNReal.coe_mul, NNReal.coe_pow, mul_assoc] using
    (hLSI.hasSubgaussianMGF_sub_integral_of_lipschitzWith
      hf.lipschitzWith_log).variance_le_exp_sub_one_mul_sq_integral hf.pos
      (hLSI.integrable_of_lipschitzWith hf.lipschitzWith_log)

/-- **Fourth-to-squared-second moment ratio bound for log-Lipschitz observables under LSI.** Under
`LogSobolevInequality μ C`, every `L`-log-Lipschitz `f` satisfies
`(∫ f ^ 4 dμ) / (∫ f ^ 2 dμ) ^ 2 ≤ exp (8 * C * L ^ 2)`. -/
theorem LogSobolevInequality.integral_pow_four_div_sq_integral_sq_le_of_isLogLipschitz {C L : ℝ≥0}
    (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : IsLogLipschitz L f) :
    (∫ x, f x ^ 4 ∂μ) / (∫ x, f x ^ 2 ∂μ) ^ 2 ≤ exp (8 * (C : ℝ) * (L : ℝ) ^ 2) := by
  simpa only [NNReal.coe_mul, NNReal.coe_pow, mul_assoc] using
    (hLSI.hasSubgaussianMGF_sub_integral_of_lipschitzWith
      hf.lipschitzWith_log).integral_pow_four_div_sq_integral_sq_le_exp hf.pos
      (hLSI.integrable_of_lipschitzWith hf.lipschitzWith_log)

/-- **Hypercontractivity `L⁴`/`L²` ratio bound for log-Lipschitz observables under LSI.** Under
`LogSobolevInequality μ C`, every `L`-log-Lipschitz `f` satisfies
`(∫ f ^ 4 dμ) ^ (1 / 4) / (∫ f ^ 2 dμ) ^ (1 / 2) ≤ exp (2 * C * L ^ 2)` (and hence also
`≤ exp (3 * C * L ^ 2)`). -/
theorem LogSobolevInequality.l4_div_l2_le_of_isLogLipschitz {C L : ℝ≥0}
    (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : IsLogLipschitz L f) :
    (∫ x, f x ^ 4 ∂μ) ^ ((1 : ℝ) / 4) / (∫ x, f x ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      exp (2 * (C : ℝ) * (L : ℝ) ^ 2) := by
  simpa only [NNReal.coe_mul, NNReal.coe_pow, mul_assoc] using
    (hLSI.hasSubgaussianMGF_sub_integral_of_lipschitzWith
      hf.lipschitzWith_log).l4_div_l2_le_exp hf.pos
      (hLSI.integrable_of_lipschitzWith hf.lipschitzWith_log)

end LogLipschitzLSI

end MeasureTheory.Measure

/-! ### Part 3: Semiconvexity gradient bounds and log-sums of isotropic Gaussians -/

section SemiconvexBounds

private lemma tangent_le_of_convexOn_univ {ψ : ℝ → ℝ} {ψ' : ℝ}
    (hψ : ConvexOn ℝ univ ψ) (hderiv : HasDerivAt ψ ψ' 0) (t : ℝ) :
    ψ 0 + ψ' * t ≤ ψ t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := hψ.slope_le_of_hasDerivAt (mem_univ t) (mem_univ 0) ht hderiv
    rw [slope_def_field] at h
    linarith [(div_le_iff₀ (by linarith : 0 < 0 - t)).mp h]
  · simp
  · have h := hψ.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ t) ht hderiv
    rw [slope_def_field, sub_zero] at h
    linarith [(le_div_iff₀ ht).mp h]

/-- **One-dimensional semiconvexity from a second-derivative lower bound.** If `φ : ℝ → ℝ` is
twice differentiable everywhere with `∀ s, -a ≤ deriv (deriv φ) s`, then for every `t : ℝ`,
`φ 0 + deriv φ 0 * t - (a / 2) * t ^ 2 ≤ φ t`. -/
theorem semiconvex_line_of_second_deriv_ge {φ : ℝ → ℝ} {a : ℝ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (hφ'' : ∀ s, -a ≤ deriv (deriv φ) s) (t : ℝ) :
    φ 0 + deriv φ 0 * t - (a / 2) * t ^ 2 ≤ φ t := by
  let ψ : ℝ → ℝ := fun s ↦ φ s + (a / 2) * s ^ 2
  have hψ_deriv (s : ℝ) : HasDerivAt ψ (deriv φ s + a * s) s :=
    (hφ s).hasDerivAt.add
      ((((hasDerivAt_id' s).pow 2).const_mul (a / 2)).congr_deriv (by ring))
  have hψ_deriv_eq : deriv ψ = fun s ↦ deriv φ s + a * s := funext fun s ↦ (hψ_deriv s).deriv
  have hψ_deriv2 (s : ℝ) : HasDerivAt (deriv ψ) (deriv (deriv φ) s + a) s := by
    rw [hψ_deriv_eq]
    exact (hφ' s).hasDerivAt.add (by simpa using (hasDerivAt_id' s).const_mul a)
  have hψ_conv : ConvexOn ℝ univ ψ :=
    convexOn_of_deriv2_nonneg' convex_univ
      (fun s _ ↦ (hψ_deriv s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ (hψ_deriv2 s).differentiableAt.differentiableWithinAt)
      fun s _ ↦ by
        change 0 ≤ deriv (deriv ψ) s
        rw [(hψ_deriv2 s).deriv]; linarith [hφ'' s]
  have htan := tangent_le_of_convexOn_univ hψ_conv (by simpa using hψ_deriv 0) t
  dsimp only [ψ] at htan; linarith

/-- **Directional semiconvexity from a `C²` Hessian lower bound.** On any real normed space `E`,
if `f : E → ℝ` is `C²` and satisfies `-a ≤ fderiv ℝ (fderiv ℝ f) y u u` for all `y : E` and unit
vectors `‖u‖ = 1`, then `f x + fderiv ℝ f x u * t - (a / 2) * t ^ 2 ≤ f (x + t • u)` for all
`x : E`, `‖u‖ = 1`, and `t : ℝ`. -/
theorem semiconvex_line_of_fderiv2_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a : ℝ} (hf : ContDiff ℝ 2 f)
    (hhess : ∀ y u : E, ‖u‖ = 1 → -a ≤ fderiv ℝ (fderiv ℝ f) y u u)
    (x : E) {u : E} (hu : ‖u‖ = 1) (t : ℝ) :
    f x + fderiv ℝ f x u * t - (a / 2) * t ^ 2 ≤ f (x + t • u) := by
  let γ : ℝ → E := fun s ↦ x + s • u
  let φ : ℝ → ℝ := fun s ↦ f (γ s)
  have hγ_deriv (s : ℝ) : HasDerivAt γ u s :=
    (((hasDerivAt_id' s).smul_const u).const_add x).congr_deriv (one_smul ℝ u)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfd_diff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hφ_deriv (s : ℝ) : HasDerivAt φ (fderiv ℝ f (γ s) u) s :=
    (hf1 (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  have hφ_deriv_eq : deriv φ = fun s ↦ fderiv ℝ f (γ s) u := funext fun s ↦ (hφ_deriv s).deriv
  have hφ_deriv2 (s : ℝ) : HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ f) (γ s) u u) s := by
    rw [hφ_deriv_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt s
      ((hfd_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s))
  have hline := semiconvex_line_of_second_deriv_ge
    (fun s ↦ (hφ_deriv s).differentiableAt) (fun s ↦ (hφ_deriv2 s).differentiableAt)
    (fun s ↦ by rw [(hφ_deriv2 s).deriv]; exact hhess (γ s) u hu) t
  simpa only [φ, γ, zero_smul, add_zero, hφ_deriv_eq] using hline

/-- **Directional semiconvexity from global quadratic-shift convexity.** On a real inner product
space `E`, if `z ↦ f z + (a / 2) * ‖z‖ ^ 2` is convex on `univ` and `f` is differentiable at `x`,
then `f x + fderiv ℝ f x u * t - (a / 2) * t ^ 2 ≤ f (x + t • u)` for all `‖u‖ = 1` and `t : ℝ`. -/
theorem semiconvex_line_of_convexOn_add_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {a : ℝ}
    (hconv : ConvexOn ℝ univ (fun z ↦ f z + (a / 2) * ‖z‖ ^ 2))
    {x : E} (hdiff : DifferentiableAt ℝ f x) {u : E} (hu : ‖u‖ = 1) (t : ℝ) :
    f x + fderiv ℝ f x u * t - (a / 2) * t ^ 2 ≤ f (x + t • u) := by
  let ψ : ℝ → ℝ := fun s ↦ f (x + s • u) + (a / 2) * ‖x + s • u‖ ^ 2
  have hnorm_sq (s : ℝ) : ‖x + s • u‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x u * s + s ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
    ring
  have hψ_conv : ConvexOn ℝ univ ψ := by
    refine ⟨convex_univ, fun s₁ _ s₂ _ c₁ c₂ hc₁ hc₂ hc12 ↦ ?_⟩
    have hpt : x + (c₁ * s₁ + c₂ * s₂) • u = c₁ • (x + s₁ • u) + c₂ • (x + s₂ • u) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul,
        hc12, one_smul]
    simpa only [ψ, smul_eq_mul, hpt] using hconv.2 (mem_univ _) (mem_univ _) hc₁ hc₂ hc12
  have hγ_deriv : HasDerivAt (fun s : ℝ ↦ x + s • u) u 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x).congr_deriv (one_smul ℝ u)
  have hf_deriv : HasDerivAt (fun s : ℝ ↦ f (x + s • u)) (fderiv ℝ f x u) 0 := by
    have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    exact hfx.comp_hasDerivAt 0 hγ_deriv
  have hq_deriv : HasDerivAt (fun s : ℝ ↦ (a / 2) * ‖x + s • u‖ ^ 2) (a * inner ℝ x u) 0 := by
    rw [show (fun s : ℝ ↦ (a / 2) * ‖x + s • u‖ ^ 2) =
      fun s : ℝ ↦ (a / 2) * (‖x‖ ^ 2 + 2 * inner ℝ x u * s + s ^ 2) from
      funext fun s ↦ by rw [hnorm_sq s]]
    have ha : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 + 2 * inner ℝ x u * s) (2 * inner ℝ x u) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * inner ℝ x u)).const_add (‖x‖ ^ 2)).congr_deriv
        (by ring)
    have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 :=
      ((hasDerivAt_id' (0 : ℝ)).pow 2).congr_deriv (by ring)
    exact ((ha.add hb).const_mul (a / 2)).congr_deriv (by ring)
  have htan := tangent_le_of_convexOn_univ hψ_conv (hf_deriv.add hq_deriv) t
  dsimp only [ψ] at htan
  rw [zero_smul, add_zero, hnorm_sq t] at htan
  linarith

/-- **Pointwise gradient norm bound for bounded semiconvex functions.** On any real normed space
`E`, if `0 ≤ a`, `f y ≤ f_max` for all `y : E`, `f_min ≤ f x`, and `f` satisfies the
`a`-semiconvexity inequality along every unit line through `x`, then
`‖fderiv ℝ f x‖ ^ 2 ≤ 2 * a * (f_max - f_min)`. -/
theorem norm_fderiv_sq_le_of_semiconvex_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a f_min f_max : ℝ} {x : E} (ha : 0 ≤ a)
    (hmax : ∀ y, f y ≤ f_max) (hmin : f_min ≤ f x)
    (hsemi : ∀ u : E, ‖u‖ = 1 → ∀ t : ℝ,
      f x + fderiv ℝ f x u * t - (a / 2) * t ^ 2 ≤ f (x + t • u)) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ 2 * a * (f_max - f_min) := by
  have hgap : 0 ≤ f_max - f_min := by linarith [hmax x]
  have hrad_nn : 0 ≤ 2 * a * (f_max - f_min) := by positivity
  set M := √(2 * a * (f_max - f_min))
  have hdir (u : E) (hu : ‖u‖ = 1) : |fderiv ℝ f x u| ≤ M := by
    set d := fderiv ℝ f x u
    have hquad (t : ℝ) : d * t - (a / 2) * t ^ 2 ≤ f_max - f_min := by
      linarith [hsemi u hu t, hmax (x + t • u)]
    have hd2 : d ^ 2 ≤ 2 * a * (f_max - f_min) := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hd0 : d = 0 := by
          by_contra hd_ne
          linarith [hquad ((f_max - f_min + 1) / d), mul_div_cancel₀ (f_max - f_min + 1) hd_ne]
        simp [hd0]
      · have hopt := hquad (d / a)
        rw [show d * (d / a) - (a / 2) * (d / a) ^ 2 = d ^ 2 / (2 * a) by
          field_simp [ha_pos.ne']; ring, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * a)] at hopt
        linarith
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hd2
  have hop : ‖fderiv ℝ f x‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : E := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
      have hv_eq : ‖v‖ • u = v := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
      calc ‖fderiv ℝ f x v‖ = ‖fderiv ℝ f x (‖v‖ • u)‖ := by rw [hv_eq]
        _ = ‖v‖ * |fderiv ℝ f x u| := by
            rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hnv, Real.norm_eq_abs]
        _ ≤ ‖v‖ * M := mul_le_mul_of_nonneg_left (hdir u hu) hnv.le
        _ = M * ‖v‖ := mul_comm _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hrad_nn)

/-- **Pointwise gradient norm bound for `C²` functions with Hessian lower bound.** -/
theorem norm_fderiv_sq_le_of_fderiv2_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a f_min f_max : ℝ} {x : E} (ha : 0 ≤ a) (hf : ContDiff ℝ 2 f)
    (hhess : ∀ y u : E, ‖u‖ = 1 → -a ≤ fderiv ℝ (fderiv ℝ f) y u u)
    (hmax : ∀ y, f y ≤ f_max) (hmin : f_min ≤ f x) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ 2 * a * (f_max - f_min) :=
  norm_fderiv_sq_le_of_semiconvex_bdd ha hmax hmin fun _ hu t ↦
    semiconvex_line_of_fderiv2_ge hf hhess x hu t

/-- **Lipschitz bound on a convex domain for bounded semiconvex functions.** On a convex set `A`
in a real normed space `E`, if `0 ≤ a`, `f` is differentiable at every point of `A`, `f ≤ f_max`
globally, `f_min ≤ f` on `A`, and `f` satisfies the `a`-semiconvexity inequality along every unit
line through each `x ∈ A`, then `f` is `√(2 * a * (f_max - f_min))`-Lipschitz on `A`. -/
theorem lipschitzOnWith_of_semiconvex_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a f_min f_max : ℝ} {A : Set E} (hA : Convex ℝ A) (ha : 0 ≤ a)
    (hdiff : ∀ x ∈ A, DifferentiableAt ℝ f x) (hmax : ∀ y, f y ≤ f_max)
    (hmin : ∀ x ∈ A, f_min ≤ f x)
    (hsemi : ∀ x ∈ A, ∀ u : E, ‖u‖ = 1 → ∀ t : ℝ,
      f x + fderiv ℝ f x u * t - (a / 2) * t ^ 2 ≤ f (x + t • u)) :
    LipschitzOnWith (Real.toNNReal √(2 * a * (f_max - f_min))) f A := by
  refine hA.lipschitzOnWith_of_nnNorm_fderiv_le hdiff fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact Real.le_sqrt_of_sq_le
    (norm_fderiv_sq_le_of_semiconvex_bdd ha hmax (hmin x hx) (hsemi x hx))

/-- **Lipschitz bound on a convex domain for `C²` functions with Hessian lower bound.** -/
theorem lipschitzOnWith_of_fderiv2_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a f_min f_max : ℝ} {A : Set E} (hA : Convex ℝ A) (ha : 0 ≤ a)
    (hf : ContDiff ℝ 2 f) (hhess : ∀ y u : E, ‖u‖ = 1 → -a ≤ fderiv ℝ (fderiv ℝ f) y u u)
    (hmax : ∀ y, f y ≤ f_max) (hmin : ∀ x ∈ A, f_min ≤ f x) :
    LipschitzOnWith (Real.toNNReal √(2 * a * (f_max - f_min))) f A :=
  lipschitzOnWith_of_semiconvex_bdd hA ha
    (fun x _ ↦ (hf.differentiable (by norm_num)).differentiableAt) hmax hmin
    fun x _ _ hu t ↦ semiconvex_line_of_fderiv2_ge hf hhess x hu t

end SemiconvexBounds

section LogGaussianSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma gaussianSum_pos {F : Type*} [SeminormedAddCommGroup F] {c : ι → ℝ}
    (hc : ∀ k, 0 < c k) (y : ι → F) (β : ℝ) (z : F) :
    0 < ∑ k, c k * exp (-β / 2 * ‖z - y k‖ ^ 2) :=
  Finset.sum_pos (fun k _ ↦ mul_pos (hc k) (exp_pos _)) Finset.univ_nonempty

private lemma differentiable_log_gaussianSum {c : ι → ℝ} (hc : ∀ k, 0 < c k) (y : ι → E) (β : ℝ) :
    Differentiable ℝ (fun z : E ↦ Real.log (∑ k, c k * exp (-β / 2 * ‖z - y k‖ ^ 2))) := by
  have hS : Differentiable ℝ (fun z : E ↦ ∑ k, c k * exp (-β / 2 * ‖z - y k‖ ^ 2)) :=
    Differentiable.fun_sum fun k _ ↦
      ((((contDiff_norm_sq ℝ (E := E) (n := ∞)).differentiable (by simp)).comp
        (differentiable_id.sub (differentiable_const (y k)))).const_mul (-β / 2)).exp.const_mul
          (c k)
  exact fun z ↦ (hS z).log (gaussianSum_pos hc y β z).ne'

/-- **Convexity of quadratically shifted log-sums of isotropic Gaussians.** On any real inner
product space `E`, for any finite nonempty family of positive weights `c : ι → ℝ`, centers
`y : ι → E`, and inverse temperature `β : ℝ`, the function
`z ↦ Real.log (∑ k, c k * exp (-β / 2 * ‖z - y k‖ ^ 2)) + (β / 2) * ‖z‖ ^ 2` is convex on `univ`.
-/
theorem convexOn_log_gaussianSum_add_norm_sq {c : ι → ℝ} (hc : ∀ k, 0 < c k)
    (y : ι → E) (β : ℝ) :
    ConvexOn ℝ univ (fun z : E ↦
      Real.log (∑ k, c k * exp (-β / 2 * ‖z - y k‖ ^ 2)) + (β / 2) * ‖z‖ ^ 2) := by
  let a : ι → E → ℝ := fun k z ↦ Real.log (c k) - (β / 2) * ‖y k‖ ^ 2 + β * inner ℝ z (y k)
  have hrew (z : E) :
      Real.log (∑ k, c k * exp (-β / 2 * ‖z - y k‖ ^ 2)) + (β / 2) * ‖z‖ ^ 2 =
        Real.log (∑ k, exp (a k z)) := by
    rw [← Real.log_exp ((β / 2) * ‖z‖ ^ 2),
      ← Real.log_mul (gaussianSum_pos hc y β z).ne' (exp_pos _).ne', Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← exp_add, ← exp_log (hc k), ← exp_add, norm_sub_sq_real]
    congr 1; dsimp only [a]; ring
  simp_rw [hrew]
  refine ⟨convex_univ, fun z₁ _ z₂ _ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · simp [show t₂ = 1 by linarith]
  rcases ht₂.eq_or_lt with rfl | ht₂_pos
  · simp [show t₁ = 1 by linarith]
  have hpq : (1 / t₁).HolderConjugate (1 / t₂) :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div ht₁_pos]; linarith, by simp [ht12]⟩
  have haff (k : ι) : a k (t₁ • z₁ + t₂ • z₂) = t₁ * a k z₁ + t₂ * a k z₂ := by
    dsimp only [a]
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    linarith [show Real.log (c k) - (β / 2) * ‖y k‖ ^ 2 =
      (t₁ + t₂) * (Real.log (c k) - (β / 2) * ‖y k‖ ^ 2) by rw [ht12, one_mul]]
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun k ↦ exp (t₁ * a k z₁)) (g := fun k ↦ exp (t₂ * a k z₂)) hpq
    (fun _ _ ↦ (exp_pos _).le) (fun _ _ ↦ (exp_pos _).le)
  have hsum_le : ∑ k, exp (a k (t₁ • z₁ + t₂ • z₂)) ≤
      (∑ k, exp (a k z₁)) ^ t₁ * (∑ k, exp (a k z₂)) ^ t₂ := by
    rw [show ∑ k, exp (a k (t₁ • z₁ + t₂ • z₂)) = ∑ k, exp (t₁ * a k z₁) * exp (t₂ * a k z₂) from
      Finset.sum_congr rfl fun k _ ↦ by rw [haff k, exp_add]]
    have hp1 (k : ι) : exp (t₁ * a k z₁) ^ (1 / t₁) = exp (a k z₁) := by
      rw [← exp_mul]; congr 1; field_simp [ht₁_pos.ne']
    have hp2 (k : ι) : exp (t₂ * a k z₂) ^ (1 / t₂) = exp (a k z₂) := by
      rw [← exp_mul]; congr 1; field_simp [ht₂_pos.ne']
    simpa only [hp1, hp2, one_div_one_div] using hholder
  have hpos (w : E) : 0 < ∑ k : ι, exp (a k w) :=
    Finset.sum_pos (fun _ _ ↦ exp_pos _) Finset.univ_nonempty
  calc Real.log (∑ k, exp (a k (t₁ • z₁ + t₂ • z₂)))
      ≤ Real.log ((∑ k, exp (a k z₁)) ^ t₁ * (∑ k, exp (a k z₂)) ^ t₂) :=
        Real.log_le_log (hpos _) hsum_le
    _ = t₁ • Real.log (∑ k, exp (a k z₁)) + t₂ • Real.log (∑ k, exp (a k z₂)) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (hpos z₁) _).ne'
          (Real.rpow_pos_of_pos (hpos z₂) _).ne', Real.log_rpow (hpos z₁), Real.log_rpow (hpos z₂)]
        rfl

/-- **Pointwise gradient norm bound for log-sums of isotropic Gaussians.** Let
`S z = ∑ k, c k * exp (-β / 2 * ‖z - y k‖ ^ 2)` (`c k > 0`, `0 ≤ β`) on a real inner product space
`E`. If `0 < S_min`, `S_min ≤ S z`, and `∀ w, S w ≤ S_max`, then
`‖fderiv ℝ (fun w ↦ Real.log (S w)) z‖ ^ 2 ≤ 2 * β * Real.log (S_max / S_min)`. -/
theorem norm_fderiv_log_gaussianSum_sq_le {c : ι → ℝ} (hc : ∀ k, 0 < c k)
    (y : ι → E) {β S_min S_max : ℝ} (hβ : 0 ≤ β) (hSmin_pos : 0 < S_min)
    {z : E} (hmin : S_min ≤ ∑ k, c k * exp (-β / 2 * ‖z - y k‖ ^ 2))
    (hmax : ∀ w, ∑ k, c k * exp (-β / 2 * ‖w - y k‖ ^ 2) ≤ S_max) :
    ‖fderiv ℝ (fun w ↦ Real.log (∑ k, c k * exp (-β / 2 * ‖w - y k‖ ^ 2))) z‖ ^ 2 ≤
      2 * β * Real.log (S_max / S_min) := by
  rw [Real.log_div (hSmin_pos.trans_le (hmin.trans (hmax z))).ne' hSmin_pos.ne']
  exact norm_fderiv_sq_le_of_semiconvex_bdd hβ
    (fun w ↦ Real.log_le_log (gaussianSum_pos hc y β w) (hmax w))
    (Real.log_le_log hSmin_pos hmin) fun _ hu t ↦
      semiconvex_line_of_convexOn_add_norm_sq (convexOn_log_gaussianSum_add_norm_sq hc y β)
        (differentiable_log_gaussianSum hc y β z) hu t

/-- **Lipschitz bound on a convex domain for log-sums of isotropic Gaussians.** Under the
hypotheses of `norm_fderiv_log_gaussianSum_sq_le` on a convex set `A : Set E` (with
`0 < S_min ≤ S_max`), `w ↦ Real.log (∑ k, c k * exp (-β / 2 * ‖w - y k‖ ^ 2))` is
`√(2 * β * Real.log (S_max / S_min))`-Lipschitz on `A`. -/
theorem lipschitzOnWith_log_gaussianSum {c : ι → ℝ} (hc : ∀ k, 0 < c k)
    (y : ι → E) {β S_min S_max : ℝ} {A : Set E} (hA : Convex ℝ A)
    (hβ : 0 ≤ β) (hSmin_pos : 0 < S_min) (hS_le : S_min ≤ S_max)
    (hmin : ∀ z ∈ A, S_min ≤ ∑ k, c k * exp (-β / 2 * ‖z - y k‖ ^ 2))
    (hmax : ∀ w, ∑ k, c k * exp (-β / 2 * ‖w - y k‖ ^ 2) ≤ S_max) :
    LipschitzOnWith (Real.toNNReal √(2 * β * Real.log (S_max / S_min)))
      (fun w ↦ Real.log (∑ k, c k * exp (-β / 2 * ‖w - y k‖ ^ 2))) A := by
  rw [Real.log_div (hSmin_pos.trans_le hS_le).ne' hSmin_pos.ne']
  exact lipschitzOnWith_of_semiconvex_bdd hA hβ
    (fun z _ ↦ differentiable_log_gaussianSum hc y β z)
    (fun w ↦ Real.log_le_log (gaussianSum_pos hc y β w) (hmax w))
    (fun z hz ↦ Real.log_le_log hSmin_pos (hmin z hz)) fun z _ _ hu t ↦
      semiconvex_line_of_convexOn_add_norm_sq (convexOn_log_gaussianSum_add_norm_sq hc y β)
        (differentiable_log_gaussianSum hc y β z) hu t

end LogGaussianSum

/-! ### Part 4: Concrete `[Nontrivial]` witnesses -/

namespace ProbabilityTheory

section Witnesses

/-- **Non-vacuity and non-tautology witness for `IsLogLipschitz` on `ℝ`.** The exponential function
is `1`-log-Lipschitz, whereas `x ↦ exp (x ^ 2)` is strictly positive everywhere yet fails
`IsLogLipschitz L` for every `L : ℝ≥0`. -/
theorem exists_isLogLipschitz_and_not_isLogLipschitz :
    (∃ f : ℝ → ℝ, IsLogLipschitz 1 f) ∧
      ∃ g : ℝ → ℝ, (∀ x, 0 < g x) ∧ ∀ L : ℝ≥0, ¬ IsLogLipschitz L g := by
  refine ⟨⟨exp, IsLogLipschitz.exp LipschitzWith.id⟩,
    fun x ↦ exp (x ^ 2), fun x ↦ exp_pos _, fun L hL ↦ ?_⟩
  have hdist := hL.lipschitzWith_log.dist_le_mul ((L : ℝ) + 1) 0
  simp only [Real.log_exp, Real.dist_eq, sub_zero, zero_pow two_ne_zero] at hdist
  rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity : 0 < (L : ℝ) + 1)] at hdist
  nlinarith [L.coe_nonneg]

/-- **Exact Gaussian moment ratio for exponential linear observables.** Under the standard
Gaussian measure `gaussianReal 0 1` on `ℝ`, `f x = exp (L * x)` (`L : ℝ≥0`) satisfies
`(∫ f ^ 2 dγ) / (∫ f dγ) ^ 2 = exp (L ^ 2)`. -/
theorem integral_sq_div_sq_integral_exp_mul_gaussianReal (L : ℝ≥0) :
    (∫ x, (exp ((L : ℝ) * x)) ^ 2 ∂gaussianReal 0 1) /
        (∫ x, exp ((L : ℝ) * x) ∂gaussianReal 0 1) ^ 2 = exp ((L : ℝ) ^ 2) := by
  have hmgf (t : ℝ) : ∫ x, exp (t * x) ∂gaussianReal 0 1 = exp (t ^ 2 / 2) := by
    simpa [mgf] using congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  have h2 : ∫ x, (exp ((L : ℝ) * x)) ^ 2 ∂gaussianReal 0 1 = exp (2 * (L : ℝ) ^ 2) := by
    rw [show (fun x : ℝ ↦ (exp ((L : ℝ) * x)) ^ 2) = fun x ↦ exp ((2 * (L : ℝ)) * x) from
      funext fun x ↦ by rw [← exp_nat_mul]; congr 1; ring, hmgf (2 * (L : ℝ))]
    congr 1; ring
  rw [hmgf L, h2, ← exp_nat_mul, ← exp_sub]; congr 1; ring

/-- **Non-vacuity witness for log-Lipschitz LSI moment bounds on `ℝ`.** Under `gaussianReal 0 1`
(which satisfies `LogSobolevInequality 1`), `f x = exp (L * x)` is `L`-log-Lipschitz with exact
ratio `(∫ f ^ 2 dγ) / (∫ f dγ) ^ 2 = exp (L ^ 2) ≤ exp (2 * 1 * L ^ 2)`. -/
theorem exists_gaussian_logLipschitz_witness (L : ℝ≥0) :
    (gaussianReal 0 1).LogSobolevInequality 1 ∧
      ∃ f : ℝ → ℝ, IsLogLipschitz L f ∧
        (∫ x, f x ^ 2 ∂gaussianReal 0 1) / (∫ x, f x ∂gaussianReal 0 1) ^ 2 = exp ((L : ℝ) ^ 2) ∧
        (∫ x, f x ^ 2 ∂gaussianReal 0 1) / (∫ x, f x ∂gaussianReal 0 1) ^ 2 ≤
          exp (2 * ((1 : ℝ≥0) : ℝ) * (L : ℝ) ^ 2) := by
  have hlip : IsLogLipschitz L (fun x : ℝ ↦ exp ((L : ℝ) * x)) :=
    IsLogLipschitz.exp (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg, ← Real.dist_eq])
  exact ⟨logSobolevInequality_gaussianReal_zero_one, fun x ↦ exp ((L : ℝ) * x), hlip,
    integral_sq_div_sq_integral_exp_mul_gaussianReal L,
    logSobolevInequality_gaussianReal_zero_one.integral_sq_div_sq_integral_le_of_isLogLipschitz
      hlip⟩

end Witnesses

end ProbabilityTheory
