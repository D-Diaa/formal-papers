/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.DualNormMoments
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# One-Point Spherical Gradient Estimation for Randomized Ball Smoothing

This module packages the core analytic properties of uniform unit-ball randomized smoothing for
globally Lipschitz convex objectives on any finite-dimensional real inner product space of positive
dimension (convexity preservation, Lipschitz preservation, uniform approximation, and everywhere
Fréchet differentiability with gradient given by the expected one-point spherical estimator), and
exhibits an explicit one-dimensional quartic counterexample (`f t = t ^ 4`, `δ = 1`) separating
sphere smoothing from ball smoothing. Every result is proved under standard Lean axioms.

## Main declarations

* `PaperLib.Optimization.ballSmoothedFun_properties`: for `1 ≤ Module.finrank ℝ E`, `0 < δ`, and
  convex `L₀`-Lipschitz `f : E → ℝ`, `NonsmoothOptimization.ballSmoothedFun δ f` is convex,
  `L₀`-Lipschitz, uniformly within `δ * L₀` of `f`, and everywhere Fréchet differentiable with
  gradient equal to the expected one-point spherical estimator.
* `PaperLib.Optimization.sphereSmoothedFun_one_quartic_eq`: closed form
  `((x + 1) ^ 4 + (x - 1) ^ 4) / 2` for unit-sphere smoothing of `t ↦ t ^ 4` on `ℝ`.
* `PaperLib.Optimization.deriv_sphereSmoothedFun_one_quartic_at_one`: derivative `16` of the
  unit-sphere smoothing of `t ↦ t ^ 4` at `x = 1`.
* `PaperLib.Optimization.onePointEstimator_quartic_at_one`: the expected one-point spherical
  estimator of `t ↦ t ^ 4` at `x = 1` and `δ = 1` equals `8`.
* `PaperLib.Optimization.deriv_sphereSmoothedFun_quartic_ne_onePointEstimator`: strict separation
  (`16 ≠ 8`) showing the one-point spherical estimator is not unbiased for sphere smoothing.
* `PaperLib.Optimization.ballSmoothedFun_one_quartic_eq`: closed form
  `((x + 1) ^ 5 - (x - 1) ^ 5) / 10` for unit-ball smoothing of `t ↦ t ^ 4` on `ℝ`.
* `PaperLib.Optimization.deriv_ballSmoothedFun_one_quartic_at_one`: derivative `8` of the
  unit-ball smoothing of `t ↦ t ^ 4` at `x = 1`, matching the expected one-point estimator.

## References

* Abraham D. Flaxman, Adam Tauman Kalai, and H. Brendan McMahan, *Online convex optimization in
  the bandit setting: gradient descent without a gradient*, Proceedings of the 16th Annual
  ACM–SIAM Symposium on Discrete Algorithms (SODA 2005), pp. 385–394, arXiv:cs/0408007.
* John C. Duchi, Peter L. Bartlett, and Martin J. Wainwright, *Randomized smoothing for (parallel)
  stochastic optimization*, 2012 IEEE 51st IEEE Conference on Decision and Control (CDC),
  pp. 5442–5444, DOI: 10.1109/cdc.2012.6426698.
* Ohad Shamir, *An Optimal Algorithm for Bandit and Zero-Order Convex Optimization with Two-Point
  Feedback*, Journal of Machine Learning Research 18 (2017), no. 52, 1–11, arXiv:1507.08752.
* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications, vol. 137, Springer, 2018, DOI: 10.1007/978-3-319-91578-4.
-/

public section

noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped NNReal

namespace PaperLib.Optimization

/-! ### 1. One-Dimensional Spherical Integration Helper -/

private lemma integral_uniformSphereMeasure_real {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ u : Metric.sphere (0 : ℝ) 1, g (u : ℝ) ∂TauCeti.Probability.uniformSphereMeasure ℝ =
      (g 1 + g (-1)) / 2 := by
  set μS := TauCeti.Probability.uniformSphereMeasure ℝ
  let f : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  let φ : Metric.sphere (0 : ℝ) 1 → Metric.sphere (0 : ℝ) 1 :=
    Subtype.map f fun u hu ↦ by simpa [f] using hu
  have hφ_meas : Measurable φ := f.continuous.measurable.subtype_map _
  have hg_cont : Continuous (fun u : Metric.sphere (0 : ℝ) 1 ↦ g (u : ℝ)) :=
    hg.comp continuous_subtype_val
  have hg_neg_cont : Continuous (fun u : Metric.sphere (0 : ℝ) 1 ↦ g (-(u : ℝ))) :=
    hg.comp continuous_subtype_val.neg
  have hmap := integral_map (μ := μS) hφ_meas.aemeasurable hg_cont.aestronglyMeasurable
  rw [f.map_uniformSphereMeasure] at hmap
  have hneg : ∫ u : Metric.sphere (0 : ℝ) 1, g (-(u : ℝ)) ∂μS =
      ∫ u : Metric.sphere (0 : ℝ) 1, g (u : ℝ) ∂μS := by
    have hcomp (u : Metric.sphere (0 : ℝ) 1) :
        g ((φ u : Metric.sphere (0 : ℝ) 1) : ℝ) = g (-(u : ℝ)) := by
      simp only [φ, Subtype.map_coe]
      simp [f]
    simpa only [hcomp] using hmap.symm
  have hpt (u : Metric.sphere (0 : ℝ) 1) : g (u : ℝ) + g (-(u : ℝ)) = g 1 + g (-1) := by
    have hu : |(u : ℝ)| = 1 := by
      rw [← Real.norm_eq_abs]
      exact norm_eq_of_mem_sphere u
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hu with h1 | hm1
    · rw [h1]
    · rw [hm1, neg_neg, add_comm]
  have hint1 : Integrable (fun u : Metric.sphere (0 : ℝ) 1 ↦ g (u : ℝ)) μS :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun u : Metric.sphere (0 : ℝ) 1 ↦ g (-(u : ℝ))) μS :=
    hg_neg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ u : Metric.sphere (0 : ℝ) 1, (g (u : ℝ) + g (-(u : ℝ))) ∂μS = g 1 + g (-1) := by
    simp_rw [hpt]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [integral_add hint1 hint2, hneg] at hsum
  linarith

/-! ### 2. Properties of Randomized Ball Smoothing and One-Point Unbiasedness -/

/-- **Properties of randomized ball smoothing and one-point spherical unbiasedness.**
On any finite-dimensional real inner product space `E` with `1 ≤ Module.finrank ℝ E`, for `0 < δ`
and a globally convex `L₀`-Lipschitz objective `f : E → ℝ`, the ball-smoothed function
`NonsmoothOptimization.ballSmoothedFun δ f` is convex, `L₀`-Lipschitz, uniformly within
`δ * (L₀ : ℝ)` of `f`, and everywhere Fréchet differentiable with gradient equal to the expectation
of the one-point spherical estimator
`u ↦ ((Module.finrank ℝ E : ℝ) / δ * f (x + δ • u)) • u`. -/
theorem ballSmoothedFun_properties
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {L₀ : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hconv : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith L₀ f) :
    ConvexOn ℝ Set.univ (NonsmoothOptimization.ballSmoothedFun δ f) ∧
      LipschitzWith L₀ (NonsmoothOptimization.ballSmoothedFun δ f) ∧
      (∀ x : E, |NonsmoothOptimization.ballSmoothedFun δ f x - f x| ≤ δ * (L₀ : ℝ)) ∧
      (∀ x : E, HasGradientAt (NonsmoothOptimization.ballSmoothedFun δ f)
        (∫ u : Metric.sphere (0 : E) 1,
          ((Module.finrank ℝ E : ℝ) / δ * f (x + δ • (u : E))) • (u : E)
            ∂TauCeti.Probability.uniformSphereMeasure E) x) := by
  refine ⟨NonsmoothOptimization.convexOn_ballSmoothedFun hlip.continuous hconv δ,
    NonsmoothOptimization.lipschitzWith_ballSmoothedFun hlip δ,
    fun x ↦ NonsmoothOptimization.abs_ballSmoothedFun_sub_le hlip hδ.le x, fun x ↦ ?_⟩
  have hgrad := NonsmoothOptimization.hasGradientAt_ballSmoothedFun h1 hlip hδ x
  have heq := NonsmoothOptimization.integral_onePointEstimator_eq_gradient_ballSmoothedFun
    h1 hlip hδ x
  rw [hgrad.gradient] at heq
  rw [heq]
  exact hgrad

/-! ### 3. One-Dimensional Quartic Counterexample Separating Sphere and Ball Smoothing -/

/-- Closed-form evaluation of unit-radius sphere smoothing of the quartic `t ↦ t ^ 4` on `ℝ`:
`NonsmoothOptimization.sphereSmoothedFun 1 (fun t : ℝ ↦ t ^ 4) x = ((x + 1) ^ 4 + (x - 1) ^ 4) / 2`.
-/
theorem sphereSmoothedFun_one_quartic_eq (x : ℝ) :
    NonsmoothOptimization.sphereSmoothedFun 1 (fun t : ℝ ↦ t ^ 4) x =
      ((x + 1) ^ 4 + (x - 1) ^ 4) / 2 := by
  rw [NonsmoothOptimization.sphereSmoothedFun_def]
  have h := integral_uniformSphereMeasure_real (g := fun t : ℝ ↦ (x + t) ^ 4) (by fun_prop)
  simpa only [one_smul, ← sub_eq_add_neg] using h

/-- The derivative at `x = 1` of the unit-radius sphere smoothing of `t ↦ t ^ 4` on `ℝ` equals
`16`. -/
theorem deriv_sphereSmoothedFun_one_quartic_at_one :
    deriv (NonsmoothOptimization.sphereSmoothedFun 1 (fun t : ℝ ↦ t ^ 4)) 1 = 16 := by
  rw [show NonsmoothOptimization.sphereSmoothedFun 1 (fun t : ℝ ↦ t ^ 4) =
      fun x : ℝ ↦ ((x + 1) ^ 4 + (x - 1) ^ 4) / 2 from
    funext sphereSmoothedFun_one_quartic_eq]
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 4) (4 * (1 + 1) ^ 3 * 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).add_const 1).pow 4
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 4) (4 * (1 - 1) ^ 3 * 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 4
  have h : HasDerivAt (fun x : ℝ ↦ ((x + 1) ^ 4 + (x - 1) ^ 4) / 2)
      ((4 * (1 + 1) ^ 3 * 1 + 4 * (1 - 1) ^ 3 * 1) / 2) 1 :=
    (h1.add h2).div_const 2
  rw [h.deriv]
  norm_num

/-- The expected one-point spherical gradient estimator for `t ↦ t ^ 4` on `ℝ` at `x = 1` and
`δ = 1` equals `8`. -/
theorem onePointEstimator_quartic_at_one :
    ∫ u : Metric.sphere (0 : ℝ) 1,
        ((1 : ℝ) / 1 * (1 + (1 : ℝ) • (u : ℝ)) ^ 4) • (u : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure ℝ = 8 := by
  have h := integral_uniformSphereMeasure_real (g := fun t : ℝ ↦ (1 + t) ^ 4 * t) (by fun_prop)
  have heq : (fun u : Metric.sphere (0 : ℝ) 1 ↦
      ((1 : ℝ) / 1 * (1 + (1 : ℝ) • (u : ℝ)) ^ 4) • (u : ℝ)) =
      fun u : Metric.sphere (0 : ℝ) 1 ↦ (1 + (u : ℝ)) ^ 4 * (u : ℝ) := by
    ext u
    simp only [div_one, one_mul, smul_eq_mul]
  rw [heq, h]
  norm_num

/-- **Counterexample to sphere-smoothing unbiasedness.** On `ℝ`, the derivative at `x = 1` of the
unit-sphere smoothing of `t ↦ t ^ 4` (`16`) does not equal the expected one-point spherical
estimator at `x = 1` (`8`). -/
theorem deriv_sphereSmoothedFun_quartic_ne_onePointEstimator :
    deriv (NonsmoothOptimization.sphereSmoothedFun 1 (fun t : ℝ ↦ t ^ 4)) 1 ≠
      ∫ u : Metric.sphere (0 : ℝ) 1,
        ((1 : ℝ) / 1 * (1 + (1 : ℝ) • (u : ℝ)) ^ 4) • (u : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure ℝ := by
  rw [deriv_sphereSmoothedFun_one_quartic_at_one, onePointEstimator_quartic_at_one]
  norm_num

/-- Closed-form evaluation of unit-radius ball smoothing of the quartic `t ↦ t ^ 4` on `ℝ`:
`NonsmoothOptimization.ballSmoothedFun 1 (fun t : ℝ ↦ t ^ 4) x = ((x + 1) ^ 5 - (x - 1) ^ 5) / 10`.
-/
theorem ballSmoothedFun_one_quartic_eq (x : ℝ) :
    NonsmoothOptimization.ballSmoothedFun 1 (fun t : ℝ ↦ t ^ 4) x =
      ((x + 1) ^ 5 - (x - 1) ^ 5) / 10 := by
  rw [NonsmoothOptimization.ballSmoothedFun_def, uniformBallMeasure_of_ne_zero one_ne_zero]
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    one_mul]
  rw [Real.ball_eq_Ioo, zero_sub, zero_add, Real.volume_Ioo,
    show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_left (fun t : ℝ ↦ t ^ 4),
    integral_pow]
  ring

/-- The derivative at `x = 1` of the unit-radius ball smoothing of `t ↦ t ^ 4` on `ℝ` equals `8`,
matching the expected one-point spherical estimator at `x = 1`. -/
theorem deriv_ballSmoothedFun_one_quartic_at_one :
    deriv (NonsmoothOptimization.ballSmoothedFun 1 (fun t : ℝ ↦ t ^ 4)) 1 = 8 := by
  rw [show NonsmoothOptimization.ballSmoothedFun 1 (fun t : ℝ ↦ t ^ 4) =
      fun x : ℝ ↦ ((x + 1) ^ 5 - (x - 1) ^ 5) / 10 from
    funext ballSmoothedFun_one_quartic_eq]
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 5) (5 * (1 + 1) ^ 4 * 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).add_const 1).pow 5
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 5) (5 * (1 - 1) ^ 4 * 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 5
  have h : HasDerivAt (fun x : ℝ ↦ ((x + 1) ^ 5 - (x - 1) ^ 5) / 10)
      ((5 * (1 + 1) ^ 4 * 1 - 5 * (1 - 1) ^ 4 * 1) / 10) 1 :=
    (h1.sub h2).div_const 10
  rw [h.deriv]
  norm_num

end PaperLib.Optimization
