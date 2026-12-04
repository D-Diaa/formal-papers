module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.Decision.GaussianThreshold
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Inverse Gaussian Tail Calculus and Heteroscedastic Bayes Threshold Theory

This module develops the inverse standard normal upper tail calculus for
`ProbabilityTheory.gaussianQ` and `ProbabilityTheory.stdNormalUpperQuantile`, together with
equiprobable two-Gaussian Bayes error probability and closed-form heteroscedastic Bayes optimal
threshold theory:

1. **Two-sided inversion, symmetry, and measure bridges**: exact left- and right-inversion
   identities `gaussianQ (stdNormalUpperQuantile y) = y` on `(0, 1)` and
   `stdNormalUpperQuantile (gaussianQ x) = x` on `ℝ`, equivalence characterization, strict
   antitonicity on `(0, 1)`, reflection symmetry `stdNormalUpperQuantile (1 - y) =
   -stdNormalUpperQuantile y`, median value `0` at `1 / 2`, inverse-error-function formula
   `√2 * erfInv (1 - 2 * y)`, and location–scale Gaussian half-line probability identities.
2. **Quantile derivative, second-order Taylor remainder, and sensitivity minimization**: strict
   derivative `-√(2π) * exp (stdNormalUpperQuantile y ^ 2 / 2)` on `(0, 1)`, second-order Taylor
   remainder `=O[𝓝 0] (fun h ↦ h ^ 2)`, and global sensitivity minimization showing that the
   derivative magnitude is at least `√(2π)` on `(0, 1)` with equality uniquely at `y = 1 / 2`.
3. **Equiprobable two-Gaussian Bayes error and closed-form optimal threshold**:
   `ProbabilityTheory.twoGaussianErrorProb` and its Gaussian measure representation, derivative
   `(1 / 2) * (φ₂(t) - φ₁(t))`, quadratic log-likelihood ratio characterization, closed-form
   `ProbabilityTheory.gaussianBayesThreshold`, equal-density and critical-point properties,
   unconditional global strict optimality whenever `σ₁ ≠ σ₂` or `μ₁ < μ₂`, second-order excess
   error bound `=O[𝓝 0] (fun e ↦ e ^ 2)`, homoscedastic reduction to
   `ProbabilityTheory.gaussianScaleThreshold`, and concrete heteroscedastic, homoscedastic, and
   sharpness witnesses.

## Main declarations

- `ProbabilityTheory.gaussianQ_stdNormalUpperQuantile`,
  `ProbabilityTheory.stdNormalUpperQuantile_gaussianQ`,
  `ProbabilityTheory.stdNormalUpperQuantile_eq_iff`,
  `ProbabilityTheory.strictAntiOn_stdNormalUpperQuantile`,
  `ProbabilityTheory.stdNormalUpperQuantile_le_iff`,
  `ProbabilityTheory.le_stdNormalUpperQuantile_iff`,
  `ProbabilityTheory.stdNormalUpperQuantile_lt_iff`,
  `ProbabilityTheory.lt_stdNormalUpperQuantile_iff`,
  `ProbabilityTheory.stdNormalUpperQuantile_one_sub`,
  `ProbabilityTheory.stdNormalUpperQuantile_inv_two`,
  `ProbabilityTheory.stdNormalUpperQuantile_eq_erfInv`,
  `ProbabilityTheory.gaussianReal_Iic_eq_gaussianQ`,
  `ProbabilityTheory.gaussianReal_Ioi_eq_one_sub_gaussianQ`: two-sided upper-tail inversion,
  order equivalences, reflection symmetry, inverse-error-function formula, and measure bridges.
- `ProbabilityTheory.hasStrictDerivAt_stdNormalUpperQuantile`,
  `ProbabilityTheory.hasDerivAt_stdNormalUpperQuantile`,
  `ProbabilityTheory.isBigO_stdNormalUpperQuantile_taylor`,
  `ProbabilityTheory.sqrt_two_pi_le_abs_deriv_stdNormalUpperQuantile`,
  `ProbabilityTheory.abs_deriv_stdNormalUpperQuantile_eq_iff`: strict derivative, second-order
  Taylor remainder, and median sensitivity minimization.
- `ProbabilityTheory.twoGaussianErrorProb`, `ProbabilityTheory.twoGaussianErrorProb_def`,
  `ProbabilityTheory.twoGaussianErrorProb_eq_measureReal`,
  `ProbabilityTheory.hasStrictDerivAt_twoGaussianErrorProb`,
  `ProbabilityTheory.hasDerivAt_twoGaussianErrorProb`,
  `ProbabilityTheory.continuous_twoGaussianErrorProb`,
  `ProbabilityTheory.tendsto_twoGaussianErrorProb_atTop`,
  `ProbabilityTheory.tendsto_twoGaussianErrorProb_atBot`,
  `ProbabilityTheory.gaussianPDFReal_eq_iff_quadratic`,
  `ProbabilityTheory.gaussianPDFReal_lt_iff_quadratic`: equiprobable two-Gaussian Bayes error
  probability, calculus, limits, and quadratic log-likelihood ratio characterization.
- `ProbabilityTheory.gaussianBayesThreshold`, `ProbabilityTheory.gaussianBayesThreshold_def`,
  `ProbabilityTheory.gaussianBayesThreshold_same_scale`,
  `ProbabilityTheory.gaussianBayesThreshold_eq_quadratic`,
  `ProbabilityTheory.gaussianPDFReal_gaussianBayesThreshold_eq`,
  `ProbabilityTheory.hasDerivAt_twoGaussianErrorProb_gaussianBayesThreshold`,
  `ProbabilityTheory.twoGaussianErrorProb_gaussianBayesThreshold_lt_half`,
  `ProbabilityTheory.twoGaussianErrorProb_gaussianBayesThreshold_lt`,
  `ProbabilityTheory.twoGaussianErrorProb_gaussianBayesThreshold_le`,
  `ProbabilityTheory.isBigO_twoGaussianErrorProb_sub_opt`: closed-form Bayes optimal threshold,
  equal-density critical-point identity, global strict optimality, quadratic excess-error bound,
  and homoscedastic scale-threshold coincidence.
- `ProbabilityTheory.gaussianBayesThreshold_neg_one_one`,
  `ProbabilityTheory.twoGaussianErrorProb_neg_one_one_zero`,
  `ProbabilityTheory.twoGaussianErrorProb_neg_one_one_lt`,
  `ProbabilityTheory.gaussianBayesThreshold_zero_one_three_two`,
  `ProbabilityTheory.gaussianBayesThreshold_zero_one_three_two_ne_scaleThreshold`,
  `ProbabilityTheory.twoGaussianErrorProb_zero_one_three_two_lt_scaleThreshold`,
  `ProbabilityTheory.gaussianBayesThreshold_zero_one_zero_two`,
  `ProbabilityTheory.twoGaussianErrorProb_zero_one_zero_two_lt_zero`,
  `ProbabilityTheory.not_twoGaussianErrorProb_gaussianBayesThreshold_lt_of_homoscedastic_gt`:
  concrete homoscedastic, heteroscedastic, equal-mean, and reversed-mean sharpness witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### Two-sided inversion, symmetry, and measure bridges -/

/-- Upper-tail inversion: `gaussianQ (stdNormalUpperQuantile y) = y` for `y ∈ Set.Ioo 0 1`. -/
@[grind =]
theorem gaussianQ_stdNormalUpperQuantile {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    gaussianQ (stdNormalUpperQuantile y) = y := by
  rw [gaussianQ_eq_one_sub_cdf, cdf_gaussianReal_stdNormalUpperQuantile hy.1 hy.2]
  ring

/-- Left-inversion of `gaussianQ` by `stdNormalUpperQuantile`:
`stdNormalUpperQuantile (gaussianQ x) = x` for every `x : ℝ`. -/
@[grind =]
theorem stdNormalUpperQuantile_gaussianQ (x : ℝ) :
    stdNormalUpperQuantile (gaussianQ x) = x := by
  rw [stdNormalUpperQuantile_apply, gaussianQ_eq_one_sub_cdf, sub_sub_cancel,
    stdNormalQuantile_cdf_gaussianReal]

/-- On `Set.Ioo 0 1`, `stdNormalUpperQuantile y = x` if and only if `gaussianQ x = y`. -/
theorem stdNormalUpperQuantile_eq_iff {y : ℝ} (hy : y ∈ Set.Ioo 0 1) {x : ℝ} :
    stdNormalUpperQuantile y = x ↔ gaussianQ x = y :=
  ⟨fun h ↦ h ▸ gaussianQ_stdNormalUpperQuantile hy,
   fun h ↦ h ▸ stdNormalUpperQuantile_gaussianQ x⟩

/-- `ProbabilityTheory.stdNormalUpperQuantile` is strictly decreasing on `Set.Ioo 0 1`. -/
theorem strictAntiOn_stdNormalUpperQuantile :
    StrictAntiOn stdNormalUpperQuantile (Set.Ioo 0 1) := fun _ hy₁ _ hy₂ hlt ↦ by
  rw [stdNormalUpperQuantile_apply, stdNormalUpperQuantile_apply]
  exact strictMonoOn_stdNormalQuantile
    ⟨sub_pos.mpr hy₂.2, sub_lt_self 1 hy₂.1⟩
    ⟨sub_pos.mpr hy₁.2, sub_lt_self 1 hy₁.1⟩
    (sub_lt_sub_left hlt 1)

/-- Upper-quantile inequality equivalence: `stdNormalUpperQuantile y ≤ x ↔ gaussianQ x ≤ y`. -/
theorem stdNormalUpperQuantile_le_iff {y : ℝ} (hy : y ∈ Set.Ioo 0 1) {x : ℝ} :
    stdNormalUpperQuantile y ≤ x ↔ gaussianQ x ≤ y :=
  strictAnti_gaussianQ.le_iff_ge.symm.trans (by rw [gaussianQ_stdNormalUpperQuantile hy])

/-- Upper-quantile inequality equivalence: `x ≤ stdNormalUpperQuantile y ↔ y ≤ gaussianQ x`. -/
theorem le_stdNormalUpperQuantile_iff {y : ℝ} (hy : y ∈ Set.Ioo 0 1) {x : ℝ} :
    x ≤ stdNormalUpperQuantile y ↔ y ≤ gaussianQ x :=
  strictAnti_gaussianQ.le_iff_ge.symm.trans (by rw [gaussianQ_stdNormalUpperQuantile hy])

/-- Strict upper-quantile inequality equivalence: `stdNormalUpperQuantile y < x ↔ gaussianQ x < y`.
-/
theorem stdNormalUpperQuantile_lt_iff {y : ℝ} (hy : y ∈ Set.Ioo 0 1) {x : ℝ} :
    stdNormalUpperQuantile y < x ↔ gaussianQ x < y :=
  strictAnti_gaussianQ.lt_iff_gt.symm.trans (by rw [gaussianQ_stdNormalUpperQuantile hy])

/-- Strict upper-quantile inequality equivalence: `x < stdNormalUpperQuantile y ↔ y < gaussianQ x`.
-/
theorem lt_stdNormalUpperQuantile_iff {y : ℝ} (hy : y ∈ Set.Ioo 0 1) {x : ℝ} :
    x < stdNormalUpperQuantile y ↔ y < gaussianQ x :=
  strictAnti_gaussianQ.lt_iff_gt.symm.trans (by rw [gaussianQ_stdNormalUpperQuantile hy])

/-- Reflection anti-symmetry for `ProbabilityTheory.stdNormalUpperQuantile` on `Set.Ioo 0 1`. -/
theorem stdNormalUpperQuantile_one_sub {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    stdNormalUpperQuantile (1 - y) = -stdNormalUpperQuantile y := by
  rw [stdNormalUpperQuantile_apply, stdNormalUpperQuantile_apply, sub_sub_cancel,
    stdNormalQuantile_one_sub hy.1 hy.2, neg_neg]

/-- At the median level `1 / 2`, `ProbabilityTheory.stdNormalUpperQuantile` vanishes. -/
@[grind =]
theorem stdNormalUpperQuantile_inv_two : stdNormalUpperQuantile (1 / 2) = 0 := by
  rw [stdNormalUpperQuantile_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    stdNormalQuantile_one_half]

/-- Closed-form inverse-error-function formula for `ProbabilityTheory.stdNormalUpperQuantile` on
`Set.Ioo 0 1`: `stdNormalUpperQuantile y = Real.sqrt 2 * Real.erfInv (1 - 2 * y)`. -/
theorem stdNormalUpperQuantile_eq_erfInv {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    stdNormalUpperQuantile y = Real.sqrt 2 * Real.erfInv (1 - 2 * y) := by
  rw [stdNormalUpperQuantile_apply,
    stdNormalQuantile_eq_erfInv ⟨sub_pos.mpr hy.2, sub_lt_self 1 hy.1⟩,
    show 2 * (1 - y) - 1 = 1 - 2 * y by ring]

private lemma nnreal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ (sq_pos_of_pos hσ).ne' (congr_arg NNReal.toReal h)

/-- Lower half-line Gaussian probability in terms of `ProbabilityTheory.gaussianQ`. -/
theorem gaussianReal_Iic_eq_gaussianQ (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iic t) = gaussianQ ((μ - t) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (gaussianReal μ v).real (Set.Iic t) = gaussianQ ((μ - t) / σ)
  rw [← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ (nnreal_sq_ne_zero hσ) t,
    show √(v : ℝ) = σ from by rw [show (v : ℝ) = σ ^ 2 by rfl, Real.sqrt_sq hσ.le],
    gaussianQ_eq_cdf_neg, show (t - μ) / σ = -((μ - t) / σ) by ring]

/-- Upper half-line Gaussian probability in terms of `ProbabilityTheory.gaussianQ`. -/
theorem gaussianReal_Ioi_eq_one_sub_gaussianQ (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioi t) = 1 - gaussianQ ((μ - t) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (gaussianReal μ v).real (Set.Ioi t) = 1 - gaussianQ ((μ - t) / σ)
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ (nnreal_sq_ne_zero hσ) t,
    show √(v : ℝ) = σ from by rw [show (v : ℝ) = σ ^ 2 by rfl, Real.sqrt_sq hσ.le],
    gaussianQ_eq_one_sub_cdf, sub_sub_cancel]

/-! ### Quantile derivative, Taylor remainder, and sensitivity minimization -/

/-- Strict differentiability of `ProbabilityTheory.stdNormalUpperQuantile` on `Set.Ioo 0 1`, with
derivative `-Real.sqrt (2 * Real.pi) * Real.exp (stdNormalUpperQuantile y ^ 2 / 2)`. -/
theorem hasStrictDerivAt_stdNormalUpperQuantile {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    HasStrictDerivAt stdNormalUpperQuantile
      (-Real.sqrt (2 * Real.pi) * Real.exp (stdNormalUpperQuantile y ^ 2 / 2)) y := by
  have heq : stdNormalUpperQuantile =ᶠ[𝓝 y] fun z ↦ Real.sqrt 2 * Real.erfInv (1 - 2 * z) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
      stdNormalUpperQuantile_eq_erfInv hz
  have hw : 1 - 2 * y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have haff : HasStrictDerivAt (fun z : ℝ ↦ 1 - 2 * z) (-2) y := by
    simpa using ((hasStrictDerivAt_id y).const_mul (2 : ℝ)).const_sub (1 : ℝ)
  have hcomp : HasStrictDerivAt (fun z : ℝ ↦ Real.sqrt 2 * Real.erfInv (1 - 2 * z))
      (Real.sqrt 2 * (Real.sqrt Real.pi / 2 * Real.exp (Real.erfInv (1 - 2 * y) ^ 2) * (-2)))
      y :=
    ((Real.hasStrictDerivAt_erfInv hw).comp y haff).const_mul (Real.sqrt 2)
  refine (hcomp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hsq : Real.erfInv (1 - 2 * y) ^ 2 = stdNormalUpperQuantile y ^ 2 / 2 := by
    rw [stdNormalUpperQuantile_eq_erfInv hy, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hsq, Real.sqrt_mul zero_le_two]
  ring

/-- Differentiability of `ProbabilityTheory.stdNormalUpperQuantile` on `Set.Ioo 0 1`, with
derivative `-Real.sqrt (2 * Real.pi) * Real.exp (stdNormalUpperQuantile y ^ 2 / 2)`. -/
theorem hasDerivAt_stdNormalUpperQuantile {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    HasDerivAt stdNormalUpperQuantile
      (-Real.sqrt (2 * Real.pi) * Real.exp (stdNormalUpperQuantile y ^ 2 / 2)) y :=
  (hasStrictDerivAt_stdNormalUpperQuantile hy).hasDerivAt

private lemma exists_hasDerivAt_eq_mul_of_ball {f f' : ℝ → ℝ} {x₀ δ : ℝ}
    (hδ : ∀ z ∈ Metric.ball x₀ δ, HasDerivAt f (f' z) z) {h : ℝ} (hh_ne : h ≠ 0)
    (hh_lt : |h| < δ) :
    ∃ ξ, |ξ - x₀| ≤ |h| ∧ f (x₀ + h) - f x₀ = f' ξ * h := by
  have hball : ∀ z, |z - x₀| ≤ |h| → z ∈ Metric.ball x₀ δ := fun z hz ↦
    Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hz.trans_lt hh_lt)
  rcases lt_or_gt_of_ne hh_ne with hh_neg | hh_pos
  · have hsub : ∀ z ∈ Set.Icc (x₀ + h) x₀, z ∈ Metric.ball x₀ δ := fun z hz ↦
      hball z (by rw [abs_of_nonpos (by linarith [hz.2]), abs_of_neg hh_neg]; linarith [hz.1])
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x₀ + h < x₀)
      (fun z hz ↦ (hδ z (hsub z hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hδ z (hsub z (Ioo_subset_Icc_self hz)))
    exact ⟨ξ, by rw [abs_of_neg (by linarith [hξ_mem.2]), abs_of_neg hh_neg]; linarith [hξ_mem.1],
      by rw [eq_div_iff (by linarith : x₀ - (x₀ + h) ≠ 0)] at hξ_eq; linarith⟩
  · have hsub : ∀ z ∈ Set.Icc x₀ (x₀ + h), z ∈ Metric.ball x₀ δ := fun z hz ↦
      hball z (by rw [abs_of_nonneg (by linarith [hz.1]), abs_of_pos hh_pos]; linarith [hz.2])
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x₀ < x₀ + h)
      (fun z hz ↦ (hδ z (hsub z hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hδ z (hsub z (Ioo_subset_Icc_self hz)))
    exact ⟨ξ, by rw [abs_of_pos (by linarith [hξ_mem.1]), abs_of_pos hh_pos]; linarith [hξ_mem.2],
      by rw [eq_div_iff (by linarith : (x₀ + h) - x₀ ≠ 0)] at hξ_eq; linarith⟩

private lemma isBigO_taylor_order_two {f f' : ℝ → ℝ} {x₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀)
    (hf : ∀ z ∈ s, HasDerivAt f (f' z) z) (hf' : DifferentiableAt ℝ f' x₀) :
    (fun h ↦ f (x₀ + h) - (f x₀ + f' x₀ * h)) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 2) := by
  obtain ⟨C, hC⟩ := hf'.hasFDerivAt.isBigO_sub.bound
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hs hC) with ⟨δ, hδ_pos, hδ_sub⟩
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq]
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simp
  · obtain ⟨ξ, hξ_abs, hξ_eq⟩ := exists_hasDerivAt_eq_mul_of_ball
      (fun z hz ↦ hf z (hδ_sub hz).1) hh_ne hh
    have hbound := (hδ_sub (Metric.mem_ball.mpr
      (by rw [Real.dist_eq]; exact hξ_abs.trans_lt hh))).2
    simp only [Real.norm_eq_abs] at hbound
    have hdiff : f (x₀ + h) - (f x₀ + f' x₀ * h) = (f' ξ - f' x₀) * h := by linarith
    calc |f (x₀ + h) - (f x₀ + f' x₀ * h)|
        = |f' ξ - f' x₀| * |h| := by rw [hdiff, abs_mul]
      _ ≤ (C * |ξ - x₀|) * |h| := mul_le_mul_of_nonneg_right hbound (abs_nonneg h)
      _ ≤ (max C 0 * |h|) * |h| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_left C 0) hξ_abs (abs_nonneg _) (le_max_right C 0))
            (abs_nonneg h)
      _ = max C 0 * h ^ 2 := by rw [show (max C 0 * |h|) * |h| = max C 0 * |h| ^ 2 by ring, sq_abs]

/-- Second-order Taylor remainder estimate for `ProbabilityTheory.stdNormalUpperQuantile` at
`y ∈ Set.Ioo 0 1`: the linear approximation error is `O(h^2)` as `h → 0`. -/
theorem isBigO_stdNormalUpperQuantile_taylor {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    (fun h ↦ stdNormalUpperQuantile (y + h) -
      (stdNormalUpperQuantile y -
        Real.sqrt (2 * Real.pi) * Real.exp (stdNormalUpperQuantile y ^ 2 / 2) * h)) =O[𝓝 (0 : ℝ)]
      (fun h ↦ h ^ 2) := by
  let f' : ℝ → ℝ := fun z ↦
    -Real.sqrt (2 * Real.pi) * Real.exp (stdNormalUpperQuantile z ^ 2 / 2)
  have hf : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt stdNormalUpperQuantile (f' z) z :=
    fun z hz ↦ hasDerivAt_stdNormalUpperQuantile hz
  have hf' : DifferentiableAt ℝ f' y :=
    ((((hasDerivAt_stdNormalUpperQuantile hy).differentiableAt.pow 2).div_const 2).exp).const_mul
      (-Real.sqrt (2 * Real.pi))
  have hbig := isBigO_taylor_order_two (Ioo_mem_nhds hy.1 hy.2) hf hf'
  refine hbig.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [f']
  ring

/-- Minimum quantile sensitivity bound: for every `y ∈ Set.Ioo 0 1`, the magnitude of the
derivative of `stdNormalUpperQuantile` at `y` is at least `√(2 * π)`. -/
theorem sqrt_two_pi_le_abs_deriv_stdNormalUpperQuantile {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    Real.sqrt (2 * Real.pi) ≤
      |-Real.sqrt (2 * Real.pi) * Real.exp (stdNormalUpperQuantile y ^ 2 / 2)| := by
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [stdNormalUpperQuantile_eq_erfInv hy, abs_mul, abs_neg, abs_of_pos hpos,
    abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_right hpos.le (Real.one_le_exp (by positivity))

/-- Uniqueness of minimum quantile sensitivity: for `y ∈ Set.Ioo 0 1`, the derivative magnitude
equals `√(2 * π)` if and only if `y = 1 / 2`. -/
theorem abs_deriv_stdNormalUpperQuantile_eq_iff {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    |-Real.sqrt (2 * Real.pi) * Real.exp (stdNormalUpperQuantile y ^ 2 / 2)| =
      Real.sqrt (2 * Real.pi) ↔ y = 1 / 2 := by
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_mul, abs_neg, abs_of_pos hpos, abs_of_pos (Real.exp_pos _),
    mul_eq_left₀ hpos.ne', Real.exp_eq_one_iff, div_eq_zero_iff, sq_eq_zero_iff,
    or_iff_left two_ne_zero, stdNormalUpperQuantile_eq_iff hy, gaussianQ_zero, eq_comm]

/-! ### Equiprobable two-Gaussian Bayes error probability and optimal threshold -/

/-- Equiprobable two-Gaussian Bayes threshold error probability for classifying between
`𝒩(μ₁, σ₁²)` and `𝒩(μ₂, σ₂²)` at threshold `t`:
`(1 / 2) * (Q((μ₂ - t) / σ₂) + 1 - Q((μ₁ - t) / σ₁))`. -/
noncomputable def twoGaussianErrorProb (μ₁ σ₁ μ₂ σ₂ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (gaussianQ ((μ₂ - t) / σ₂) + 1 - gaussianQ ((μ₁ - t) / σ₁))

/-- Definitional unfolding of `ProbabilityTheory.twoGaussianErrorProb`. -/
theorem twoGaussianErrorProb_def (μ₁ σ₁ μ₂ σ₂ t : ℝ) :
    twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ t =
      (1 / 2 : ℝ) * (gaussianQ ((μ₂ - t) / σ₂) + 1 - gaussianQ ((μ₁ - t) / σ₁)) := by
  rfl

/-- Measure-theoretic representation of `ProbabilityTheory.twoGaussianErrorProb`: for `σ₁ > 0`
and `σ₂ > 0`, `twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ t` equals
`(1 / 2) * ((gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩).real (Set.Ioi t) +
  (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).real (Set.Iic t))`. -/
theorem twoGaussianErrorProb_eq_measureReal (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (t : ℝ) :
    twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ t =
      (1 / 2 : ℝ) * ((gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩).real (Set.Ioi t) +
        (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).real (Set.Iic t)) := by
  rw [twoGaussianErrorProb_def, gaussianReal_Ioi_eq_one_sub_gaussianQ μ₁ hσ₁ t,
    gaussianReal_Iic_eq_gaussianQ μ₂ hσ₂ t]
  ring

private lemma gaussianPDFReal_std_sub_div_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    gaussianPDFReal 0 1 ((μ - t) / σ) / σ =
      gaussianPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) t := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change gaussianPDFReal 0 1 ((μ - t) / σ) / σ = gaussianPDFReal μ v t
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μ v t,
    show √(v : ℝ) = σ from by rw [show (v : ℝ) = σ ^ 2 by rfl, Real.sqrt_sq hσ.le],
    ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 ((μ - t) / σ),
    show -((μ - t) / σ) = (t - μ) / σ by ring]

private lemma hasStrictDerivAt_gaussianQ_sub_div (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasStrictDerivAt (fun u ↦ gaussianQ ((μ - u) / σ))
      (gaussianPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) t) t := by
  have haff : HasStrictDerivAt (fun u : ℝ ↦ (μ - u) / σ) (-1 / σ) t := by
    simpa [neg_div] using ((hasStrictDerivAt_id t).const_sub μ).div_const σ
  refine ((hasStrictDerivAt_gaussianQ ((μ - t) / σ)).comp t haff).congr_deriv ?_
  rw [← gaussianPDFReal_std_sub_div_eq μ hσ t]
  ring

/-- Strict differentiability of `ProbabilityTheory.twoGaussianErrorProb` with respect to the
threshold `t` for `σ₁ > 0` and `σ₂ > 0`. -/
theorem hasStrictDerivAt_twoGaussianErrorProb (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (t : ℝ) :
    HasStrictDerivAt (twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂)
      ((1 / 2 : ℝ) * (gaussianPDFReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ t -
        gaussianPDFReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ t)) t := by
  rw [funext (twoGaussianErrorProb_def μ₁ σ₁ μ₂ σ₂)]
  exact (((hasStrictDerivAt_gaussianQ_sub_div μ₂ hσ₂ t).add_const 1).sub
    (hasStrictDerivAt_gaussianQ_sub_div μ₁ hσ₁ t)).const_mul (1 / 2 : ℝ)

/-- Differentiability of `ProbabilityTheory.twoGaussianErrorProb` with respect to the threshold `t`
for `σ₁ > 0` and `σ₂ > 0`. -/
theorem hasDerivAt_twoGaussianErrorProb (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (t : ℝ) :
    HasDerivAt (twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂)
      ((1 / 2 : ℝ) * (gaussianPDFReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ t -
        gaussianPDFReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ t)) t :=
  (hasStrictDerivAt_twoGaussianErrorProb μ₁ hσ₁ μ₂ hσ₂ t).hasDerivAt

/-- Continuity of `ProbabilityTheory.twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂` on `ℝ` for `σ₁ > 0` and
`σ₂ > 0`. -/
@[fun_prop]
theorem continuous_twoGaussianErrorProb (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    Continuous (twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_twoGaussianErrorProb μ₁ hσ₁ μ₂ hσ₂ t).continuousAt

/-- Asymptotic limit of `ProbabilityTheory.twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ t` as `t → +∞`
for `σ₁ > 0` and `σ₂ > 0`: the error probability converges to `1 / 2`. -/
theorem tendsto_twoGaussianErrorProb_atTop (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    Tendsto (twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂) atTop (𝓝 (1 / 2 : ℝ)) := by
  have harg : ∀ μ {σ : ℝ}, 0 < σ → Tendsto (fun t : ℝ ↦ (μ - t) / σ) atTop atBot := fun μ σ hσ ↦
    (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot).congr
      (fun t ↦ (sub_eq_add_neg μ t).symm) |>.atBot_div_const hσ
  have hlim : Tendsto (twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂) atTop
      (𝓝 ((1 / 2 : ℝ) * (1 + 1 - 1))) :=
    tendsto_const_nhds.mul
      (((tendsto_gaussianQ_atBot.comp (harg μ₂ hσ₂)).add tendsto_const_nhds).sub
        (tendsto_gaussianQ_atBot.comp (harg μ₁ hσ₁)))
  simpa using hlim

/-- Asymptotic limit of `ProbabilityTheory.twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ t` as `t → -∞`
for `σ₁ > 0` and `σ₂ > 0`: the error probability converges to `1 / 2`. -/
theorem tendsto_twoGaussianErrorProb_atBot (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    Tendsto (twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂) atBot (𝓝 (1 / 2 : ℝ)) := by
  have harg : ∀ μ {σ : ℝ}, 0 < σ → Tendsto (fun t : ℝ ↦ (μ - t) / σ) atBot atTop := fun μ σ hσ ↦
    (tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop).congr
      (fun t ↦ (sub_eq_add_neg μ t).symm) |>.atTop_div_const hσ
  have hlim : Tendsto (twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂) atBot
      (𝓝 ((1 / 2 : ℝ) * (0 + 1 - 0))) :=
    tendsto_const_nhds.mul
      (((tendsto_gaussianQ_atTop.comp (harg μ₂ hσ₂)).add tendsto_const_nhds).sub
        (tendsto_gaussianQ_atTop.comp (harg μ₁ hσ₁)))
  simpa using hlim

private lemma log_gaussianPDFReal_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Real.log (gaussianPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) t) =
      -Real.log (Real.sqrt (2 * Real.pi)) - Real.log σ - ((t - μ) / σ) ^ 2 / 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change Real.log (gaussianPDFReal μ v t) = _
  simp only [gaussianPDFReal_def]
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) = Real.sqrt (2 * Real.pi) * σ := by
    rw [show (v : ℝ) = σ ^ 2 by rfl, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hexp : -(t - μ) ^ 2 / (2 * (v : ℝ)) = -((t - μ) / σ) ^ 2 / 2 := by
    rw [show (v : ℝ) = σ ^ 2 by rfl, div_pow]
    ring
  rw [hsqrt, hexp, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_mul (by positivity) hσ.ne', Real.log_exp]
  ring

/-- Quadratic log-likelihood ratio characterization for equal Gaussian densities: for `σ₁ > 0` and
`σ₂ > 0`, `gaussianPDFReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ t =
gaussianPDFReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ t` if and only if
`2 * Real.log (σ₂ / σ₁) = ((t - μ₁) / σ₁) ^ 2 - ((t - μ₂) / σ₂) ^ 2`. -/
theorem gaussianPDFReal_eq_iff_quadratic (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (t : ℝ) :
    gaussianPDFReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ t =
      gaussianPDFReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ t ↔
      2 * Real.log (σ₂ / σ₁) = ((t - μ₁) / σ₁) ^ 2 - ((t - μ₂) / σ₂) ^ 2 := by
  rw [← Real.log_injOn_pos.eq_iff
    (gaussianPDFReal_pos μ₁ _ t (nnreal_sq_ne_zero hσ₁))
    (gaussianPDFReal_pos μ₂ _ t (nnreal_sq_ne_zero hσ₂)),
    log_gaussianPDFReal_eq μ₁ hσ₁ t, log_gaussianPDFReal_eq μ₂ hσ₂ t, Real.log_div hσ₂.ne' hσ₁.ne']
  constructor <;> intro h <;> linarith

/-- Quadratic log-likelihood ratio characterization for strict Gaussian density dominance. -/
theorem gaussianPDFReal_lt_iff_quadratic (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (t : ℝ) :
    gaussianPDFReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ t <
      gaussianPDFReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ t ↔
      2 * Real.log (σ₂ / σ₁) < ((t - μ₁) / σ₁) ^ 2 - ((t - μ₂) / σ₂) ^ 2 := by
  rw [← Real.log_lt_log_iff
    (gaussianPDFReal_pos μ₁ _ t (nnreal_sq_ne_zero hσ₁))
    (gaussianPDFReal_pos μ₂ _ t (nnreal_sq_ne_zero hσ₂)),
    log_gaussianPDFReal_eq μ₁ hσ₁ t, log_gaussianPDFReal_eq μ₂ hσ₂ t, Real.log_div hσ₂.ne' hσ₁.ne']
  constructor <;> intro h <;> linarith

/-- Closed-form equiprobable Bayes optimal threshold separating `𝒩(μ₁, σ₁²)` and `𝒩(μ₂, σ₂²)`.
When `σ₁ = σ₂`, this reduces to the midpoint `(μ₁ + μ₂) / 2`; when `σ₁ ≠ σ₂`, it selects the
global-minimum root of the equal-density quadratic equation. -/
noncomputable def gaussianBayesThreshold (μ₁ σ₁ μ₂ σ₂ : ℝ) : ℝ :=
  if σ₁ = σ₂ then (μ₁ + μ₂) / 2
  else ((μ₂ * σ₁ ^ 2 - μ₁ * σ₂ ^ 2) -
    σ₁ * σ₂ * Real.sqrt ((μ₂ - μ₁) ^ 2 + 2 * (σ₂ ^ 2 - σ₁ ^ 2) * Real.log (σ₂ / σ₁))) /
    (σ₁ ^ 2 - σ₂ ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.gaussianBayesThreshold`. -/
theorem gaussianBayesThreshold_def (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂ =
      if σ₁ = σ₂ then (μ₁ + μ₂) / 2
      else ((μ₂ * σ₁ ^ 2 - μ₁ * σ₂ ^ 2) -
        σ₁ * σ₂ * Real.sqrt ((μ₂ - μ₁) ^ 2 + 2 * (σ₂ ^ 2 - σ₁ ^ 2) * Real.log (σ₂ / σ₁))) /
        (σ₁ ^ 2 - σ₂ ^ 2) := by
  rfl

/-- Homoscedastic coincidence: for any common nonzero scale `σ`,
`gaussianBayesThreshold μ₁ σ μ₂ σ` coincides with `gaussianScaleThreshold μ₁ σ μ₂ σ`. -/
theorem gaussianBayesThreshold_same_scale (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    gaussianBayesThreshold μ₁ σ μ₂ σ = gaussianScaleThreshold μ₁ σ μ₂ σ := by
  rw [gaussianBayesThreshold_def, ite_eq_left rfl, gaussianScaleThreshold_same_scale μ₁ μ₂ hσ]

private lemma two_mul_log_div_nonneg {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    0 ≤ 2 * (σ₂ ^ 2 - σ₁ ^ 2) * Real.log (σ₂ / σ₁) := by
  rw [mul_assoc]
  rcases le_total σ₁ σ₂ with hle | hle
  · exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith) hle))
      (Real.log_nonneg ((one_le_div hσ₁).mpr hle)))
  · exact mul_nonneg (by norm_num) (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (sq_le_sq' (by linarith) hle))
      (Real.log_nonpos (div_pos hσ₂ hσ₁).le ((div_le_one hσ₁).mpr hle)))

private lemma two_mul_log_div_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hne : σ₁ ≠ σ₂) :
    0 < 2 * (σ₂ ^ 2 - σ₁ ^ 2) * Real.log (σ₂ / σ₁) := by
  rw [mul_assoc]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact mul_pos (by norm_num) (mul_pos (sub_pos.mpr (sq_lt_sq' (by linarith) hlt))
      (Real.log_pos ((one_lt_div hσ₁).mpr hlt)))
  · exact mul_pos (by norm_num) (mul_pos_of_neg_of_neg (sub_neg.mpr (sq_lt_sq' (by linarith) hgt))
      (Real.log_neg (div_pos hσ₂ hσ₁) ((div_lt_one hσ₁).mpr hgt)))

/-- Quadratic equation satisfaction: for all `σ₁ > 0` and `σ₂ > 0`, `gaussianBayesThreshold
μ₁ σ₁ μ₂ σ₂` solves `2 * Real.log (σ₂ / σ₁) = ((t - μ₁) / σ₁) ^ 2 - ((t - μ₂) / σ₂) ^ 2`. -/
theorem gaussianBayesThreshold_eq_quadratic (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    2 * Real.log (σ₂ / σ₁) =
      ((gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂ - μ₁) / σ₁) ^ 2 -
        ((gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂ - μ₂) / σ₂) ^ 2 := by
  rw [gaussianBayesThreshold_def]
  split_ifs with hσ
  · subst hσ; rw [div_self hσ₁.ne', Real.log_one, mul_zero]; ring
  · set D : ℝ := (μ₂ - μ₁) ^ 2 + 2 * (σ₂ ^ 2 - σ₁ ^ 2) * Real.log (σ₂ / σ₁)
    set s : ℝ := Real.sqrt D
    set d : ℝ := σ₁ ^ 2 - σ₂ ^ 2
    have hsqD : s ^ 2 = D :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (two_mul_log_div_nonneg hσ₁ hσ₂))
    have hd : d ≠ 0 := sub_ne_zero.mpr fun hsq ↦ hσ ((sq_eq_sq₀ hσ₁.le hσ₂.le).mp hsq)
    have h1 : (((μ₂ * σ₁ ^ 2 - μ₁ * σ₂ ^ 2 - σ₁ * σ₂ * s) / d - μ₁) / σ₁) =
        ((μ₂ - μ₁) * σ₁ - σ₂ * s) / d := by
      rw [div_eq_div_iff hσ₁.ne' hd, sub_mul, div_mul_cancel₀ _ hd]; dsimp only [d]; ring
    have h2 : (((μ₂ * σ₁ ^ 2 - μ₁ * σ₂ ^ 2 - σ₁ * σ₂ * s) / d - μ₂) / σ₂) =
        ((μ₂ - μ₁) * σ₂ - σ₁ * s) / d := by
      rw [div_eq_div_iff hσ₂.ne' hd, sub_mul, div_mul_cancel₀ _ hd]; dsimp only [d]; ring
    rw [h1, h2, div_pow, div_pow, ← sub_div, eq_div_iff (pow_ne_zero 2 hd),
      show ((μ₂ - μ₁) * σ₁ - σ₂ * s) ^ 2 - ((μ₂ - μ₁) * σ₂ - σ₁ * s) ^ 2 =
        d * ((μ₂ - μ₁) ^ 2 - s ^ 2) from by dsimp only [d]; ring, hsqD]
    dsimp only [D, d]; ring

/-- Equal-density property: for all `σ₁ > 0` and `σ₂ > 0`, the two Gaussian densities coincide
at `gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂`. -/
theorem gaussianPDFReal_gaussianBayesThreshold_eq (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    gaussianPDFReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) =
      gaussianPDFReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) :=
  (gaussianPDFReal_eq_iff_quadratic μ₁ hσ₁ μ₂ hσ₂ _).mpr
    (gaussianBayesThreshold_eq_quadratic μ₁ hσ₁ μ₂ hσ₂)

/-- First-order optimality condition: for all `σ₁ > 0` and `σ₂ > 0`, `gaussianBayesThreshold
μ₁ σ₁ μ₂ σ₂` is a critical point of `twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂`. -/
theorem hasDerivAt_twoGaussianErrorProb_gaussianBayesThreshold (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    HasDerivAt (twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂) 0 (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) :=
  (hasDerivAt_twoGaussianErrorProb μ₁ hσ₁ μ₂ hσ₂ _).congr_deriv
    (by rw [gaussianPDFReal_gaussianBayesThreshold_eq μ₁ hσ₁ μ₂ hσ₂, sub_self, mul_zero])

private lemma quadratic_diff_eq_mul_roots (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hne : σ₁ ≠ σ₂) (t : ℝ) :
    ((t - μ₁) / σ₁) ^ 2 - ((t - μ₂) / σ₂) ^ 2 - 2 * Real.log (σ₂ / σ₁) =
      (σ₂ ^ 2 - σ₁ ^ 2) / (σ₁ ^ 2 * σ₂ ^ 2) *
        (t - gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) *
        (t - ((μ₂ * σ₁ ^ 2 - μ₁ * σ₂ ^ 2) + σ₁ * σ₂ *
          Real.sqrt ((μ₂ - μ₁) ^ 2 + 2 * (σ₂ ^ 2 - σ₁ ^ 2) * Real.log (σ₂ / σ₁))) /
          (σ₁ ^ 2 - σ₂ ^ 2)) := by
  set t₁ := gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂
  set D : ℝ := (μ₂ - μ₁) ^ 2 + 2 * (σ₂ ^ 2 - σ₁ ^ 2) * Real.log (σ₂ / σ₁)
  set r : ℝ := σ₁ * σ₂ * Real.sqrt D
  set d : ℝ := σ₁ ^ 2 - σ₂ ^ 2
  set b : ℝ := μ₂ * σ₁ ^ 2 - μ₁ * σ₂ ^ 2
  have hs1 : σ₁ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₁.ne'
  have hs2 : σ₂ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₂.ne'
  have hd : d ≠ 0 := sub_ne_zero.mpr fun hsq ↦ hne ((sq_eq_sq₀ hσ₁.le hσ₂.le).mp hsq)
  have ht₁d : t₁ * d = b - r := by
    dsimp only [t₁, b, r, D, d]
    rw [gaussianBayesThreshold_def, ite_eq_right hne, div_mul_cancel₀ _ hd]
  rw [gaussianBayesThreshold_eq_quadratic μ₁ hσ₁ μ₂ hσ₂]
  change ((t - μ₁) / σ₁) ^ 2 - ((t - μ₂) / σ₂) ^ 2 -
      (((t₁ - μ₁) / σ₁) ^ 2 - ((t₁ - μ₂) / σ₂) ^ 2) =
    (σ₂ ^ 2 - σ₁ ^ 2) / (σ₁ ^ 2 * σ₂ ^ 2) * (t - t₁) * (t - (b + r) / d)
  rw [← mul_left_inj' (mul_ne_zero (mul_ne_zero hs1 hs2) (pow_ne_zero 2 hd))]
  have hclear : ∀ x y : ℝ, ((x / σ₁) ^ 2 - (y / σ₂) ^ 2) * (σ₁ ^ 2 * σ₂ ^ 2 * d ^ 2) =
      (x * d) ^ 2 * σ₂ ^ 2 - (y * d) ^ 2 * σ₁ ^ 2 := fun x y ↦ by
    rw [div_pow, div_pow, sub_mul,
      show x ^ 2 / σ₁ ^ 2 * (σ₁ ^ 2 * σ₂ ^ 2 * d ^ 2) =
        (x ^ 2 / σ₁ ^ 2 * σ₁ ^ 2) * σ₂ ^ 2 * d ^ 2 by ring, div_mul_cancel₀ _ hs1,
      show y ^ 2 / σ₂ ^ 2 * (σ₁ ^ 2 * σ₂ ^ 2 * d ^ 2) =
        (y ^ 2 / σ₂ ^ 2 * σ₂ ^ 2) * σ₁ ^ 2 * d ^ 2 by ring, div_mul_cancel₀ _ hs2]
    ring
  have hL : (((t - μ₁) / σ₁) ^ 2 - ((t - μ₂) / σ₂) ^ 2 -
      (((t₁ - μ₁) / σ₁) ^ 2 - ((t₁ - μ₂) / σ₂) ^ 2)) * (σ₁ ^ 2 * σ₂ ^ 2 * d ^ 2) =
      ((t * d - μ₁ * d) ^ 2 - ((b - r) - μ₁ * d) ^ 2) * σ₂ ^ 2 -
        ((t * d - μ₂ * d) ^ 2 - ((b - r) - μ₂ * d) ^ 2) * σ₁ ^ 2 := by
    rw [sub_mul, hclear (t - μ₁) (t - μ₂), hclear (t₁ - μ₁) (t₁ - μ₂),
      show (t₁ - μ₁) * d = (b - r) - μ₁ * d by linear_combination ht₁d,
      show (t₁ - μ₂) * d = (b - r) - μ₂ * d by linear_combination ht₁d]
    ring
  have hR : ((σ₂ ^ 2 - σ₁ ^ 2) / (σ₁ ^ 2 * σ₂ ^ 2) * (t - t₁) * (t - (b + r) / d)) *
      (σ₁ ^ 2 * σ₂ ^ 2 * d ^ 2) =
      (σ₂ ^ 2 - σ₁ ^ 2) * (t * d - (b - r)) * (t * d - (b + r)) := by
    rw [show (σ₂ ^ 2 - σ₁ ^ 2) / (σ₁ ^ 2 * σ₂ ^ 2) * (t - t₁) * (t - (b + r) / d) *
      (σ₁ ^ 2 * σ₂ ^ 2 * d ^ 2) = ((σ₂ ^ 2 - σ₁ ^ 2) / (σ₁ ^ 2 * σ₂ ^ 2) * (σ₁ ^ 2 * σ₂ ^ 2)) *
        (t * d - t₁ * d) * (t * d - (b + r) / d * d) by ring,
      div_mul_cancel₀ _ (mul_ne_zero hs1 hs2), ht₁d, div_mul_cancel₀ _ hd]
  rw [hL, hR]
  dsimp only [b, d]
  ring

private lemma strictAntiOn_Iic_lt_tendsto {g : ℝ → ℝ} {b L : ℝ}
    (hanti : StrictAntiOn g (Set.Iic b)) (hlim : Tendsto g atBot (𝓝 L)) : g b < L :=
  (hanti (sub_one_lt b).le (le_rfl : b ≤ b) (sub_one_lt b)).trans_le
    (ge_of_tendsto hlim (eventually_atBot.mpr ⟨b - 1, fun _ hx ↦
      hanti.antitoneOn (hx.trans (sub_one_lt b).le) (sub_one_lt b).le hx⟩))

private lemma strictMonoOn_Ici_lt_tendsto {g : ℝ → ℝ} {b L : ℝ}
    (hmono : StrictMonoOn g (Set.Ici b)) (hlim : Tendsto g atTop (𝓝 L)) : g b < L :=
  (hmono (le_rfl : b ≤ b) (lt_add_one b).le (lt_add_one b)).trans_le
    (ge_of_tendsto hlim (eventually_atTop.mpr ⟨b + 1, fun _ hx ↦
      hmono.monotoneOn (lt_add_one b).le ((lt_add_one b).le.trans hx) hx⟩))

private lemma strictAntiOn_Ici_tendsto_lt {g : ℝ → ℝ} {b L : ℝ}
    (hanti : StrictAntiOn g (Set.Ici b)) (hlim : Tendsto g atTop (𝓝 L))
    {x : ℝ} (hx : b ≤ x) : L < g x :=
  (le_of_tendsto hlim (eventually_atTop.mpr ⟨x + 1, fun _ hy ↦
    hanti.antitoneOn (hx.trans (lt_add_one x).le)
      (hx.trans ((lt_add_one x).le.trans hy)) hy⟩)).trans_lt
    (hanti hx (hx.trans (lt_add_one x).le) (lt_add_one x))

private lemma strictMonoOn_Iic_tendsto_lt {g : ℝ → ℝ} {b L : ℝ}
    (hmono : StrictMonoOn g (Set.Iic b)) (hlim : Tendsto g atBot (𝓝 L))
    {x : ℝ} (hx : x ≤ b) : L < g x :=
  (le_of_tendsto hlim (eventually_atBot.mpr ⟨x - 1, fun _ hy ↦
    hmono.monotoneOn (hy.trans ((sub_one_lt x).le.trans hx))
      ((sub_one_lt x).le.trans hx) hy⟩)).trans_lt
    (hmono ((sub_one_lt x).le.trans hx) hx (sub_one_lt x))

private lemma twoGaussianErrorProb_lt_of_homoscedastic (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hμ : μ₁ < μ₂) :
    (∀ t ≠ gaussianBayesThreshold μ₁ σ μ₂ σ,
      twoGaussianErrorProb μ₁ σ μ₂ σ (gaussianBayesThreshold μ₁ σ μ₂ σ) <
        twoGaussianErrorProb μ₁ σ μ₂ σ t) ∧
      twoGaussianErrorProb μ₁ σ μ₂ σ (gaussianBayesThreshold μ₁ σ μ₂ σ) < 1 / 2 := by
  set E := twoGaussianErrorProb μ₁ σ μ₂ σ
  set t₁ := gaussianBayesThreshold μ₁ σ μ₂ σ
  have ht₁_eq : t₁ = (μ₁ + μ₂) / 2 := by
    dsimp only [t₁]; rw [gaussianBayesThreshold_def, ite_eq_left rfl]
  have hcont : Continuous E := continuous_twoGaussianErrorProb μ₁ hσ μ₂ hσ
  have hsign : ∀ t : ℝ, (t < t₁ → deriv E t < 0) ∧ (t₁ < t → 0 < deriv E t) := by
    intro t
    rw [(hasDerivAt_twoGaussianErrorProb μ₁ hσ μ₂ hσ t).deriv]
    have hquad : ((t - μ₁) / σ) ^ 2 - ((t - μ₂) / σ) ^ 2 = 2 * (μ₂ - μ₁) * (t - t₁) / σ ^ 2 := by
      rw [ht₁_eq]; ring
    have hlog : 2 * Real.log (σ / σ) = 0 := by rw [div_self hσ.ne', Real.log_one, mul_zero]
    constructor <;> intro ht
    · have hneg : 2 * (μ₂ - μ₁) * (t - t₁) / σ ^ 2 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr ht))
          (sq_pos_of_pos hσ)
      exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr
        ((gaussianPDFReal_lt_iff_quadratic μ₂ hσ μ₁ hσ t).mpr (by rw [hlog]; linarith)))
    · have hpos : 0 < 2 * (μ₂ - μ₁) * (t - t₁) / σ ^ 2 :=
        div_pos (mul_pos (by linarith) (sub_pos.mpr ht)) (sq_pos_of_pos hσ)
      exact mul_pos (by norm_num) (sub_pos.mpr
        ((gaussianPDFReal_lt_iff_quadratic μ₁ hσ μ₂ hσ t).mpr (by rw [hlog]; linarith)))
  have hanti : StrictAntiOn E (Set.Iic t₁) :=
    strictAntiOn_of_deriv_neg (convex_Iic t₁) hcont.continuousOn fun t ht ↦ by
      rw [interior_Iic] at ht; exact (hsign t).1 ht
  have hmono : StrictMonoOn E (Set.Ici t₁) :=
    strictMonoOn_of_deriv_pos (convex_Ici t₁) hcont.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; exact (hsign t).2 ht
  refine ⟨fun t ht ↦ ?_, strictMonoOn_Ici_lt_tendsto hmono
    (tendsto_twoGaussianErrorProb_atTop μ₁ hσ μ₂ hσ)⟩
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact hanti hlt.le (le_rfl : t₁ ≤ t₁) hlt
  · exact hmono (le_rfl : t₁ ≤ t₁) hgt.le hgt

private lemma twoGaussianErrorProb_lt_of_heteroscedastic (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hne : σ₁ ≠ σ₂) :
    (∀ t ≠ gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂,
      twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) <
        twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ t) ∧
      twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) < 1 / 2 := by
  set E := twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂
  set t₁ := gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂
  set D : ℝ := (μ₂ - μ₁) ^ 2 + 2 * (σ₂ ^ 2 - σ₁ ^ 2) * Real.log (σ₂ / σ₁)
  set t₂ : ℝ := ((μ₂ * σ₁ ^ 2 - μ₁ * σ₂ ^ 2) + σ₁ * σ₂ * Real.sqrt D) / (σ₁ ^ 2 - σ₂ ^ 2)
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (two_mul_log_div_pos hσ₁ hσ₂ hne)
  have hrad_pos : 0 < σ₁ * σ₂ * Real.sqrt D :=
    mul_pos (mul_pos hσ₁ hσ₂) (Real.sqrt_pos.mpr hD_pos)
  have hcont : Continuous E := continuous_twoGaussianErrorProb μ₁ hσ₁ μ₂ hσ₂
  have hderiv_pos : ∀ t : ℝ, 0 < (σ₂ ^ 2 - σ₁ ^ 2) * (t - t₁) * (t - t₂) → 0 < deriv E t := by
    intro t hprod
    rw [(hasDerivAt_twoGaussianErrorProb μ₁ hσ₁ μ₂ hσ₂ t).deriv]
    have hq : 2 * Real.log (σ₂ / σ₁) < ((t - μ₁) / σ₁) ^ 2 - ((t - μ₂) / σ₂) ^ 2 := by
      have hid := quadratic_diff_eq_mul_roots μ₁ hσ₁ μ₂ hσ₂ hne t
      have hdiv : 0 < (σ₂ ^ 2 - σ₁ ^ 2) / (σ₁ ^ 2 * σ₂ ^ 2) * (t - t₁) * (t - t₂) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; exact div_pos hprod (by positivity)
      linarith
    exact mul_pos (by norm_num)
      (sub_pos.mpr ((gaussianPDFReal_lt_iff_quadratic μ₁ hσ₁ μ₂ hσ₂ t).mpr hq))
  have hderiv_neg : ∀ t : ℝ, (σ₂ ^ 2 - σ₁ ^ 2) * (t - t₁) * (t - t₂) < 0 → deriv E t < 0 := by
    intro t hprod
    rw [(hasDerivAt_twoGaussianErrorProb μ₁ hσ₁ μ₂ hσ₂ t).deriv]
    have hq : 2 * Real.log (σ₁ / σ₂) < ((t - μ₂) / σ₂) ^ 2 - ((t - μ₁) / σ₁) ^ 2 := by
      have hid := quadratic_diff_eq_mul_roots μ₁ hσ₁ μ₂ hσ₂ hne t
      have hdiv : (σ₂ ^ 2 - σ₁ ^ 2) / (σ₁ ^ 2 * σ₂ ^ 2) * (t - t₁) * (t - t₂) < 0 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        exact div_neg_of_neg_of_pos hprod (by positivity)
      have hlog : Real.log (σ₁ / σ₂) = -Real.log (σ₂ / σ₁) := by rw [← inv_div σ₂ σ₁, Real.log_inv]
      linarith
    exact mul_neg_of_pos_of_neg (by norm_num)
      (sub_neg.mpr ((gaussianPDFReal_lt_iff_quadratic μ₂ hσ₂ μ₁ hσ₁ t).mpr hq))
  rcases lt_or_gt_of_ne hne with hlt_σ | hgt_σ
  · have hσ_diff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hlt_σ)
    have ht₂_lt : t₂ < t₁ := by
      dsimp only [t₁, t₂]
      rw [gaussianBayesThreshold_def, ite_eq_right hne,
        show σ₁ ^ 2 - σ₂ ^ 2 = -(σ₂ ^ 2 - σ₁ ^ 2) by ring, div_neg, div_neg, neg_lt_neg_iff,
        div_lt_div_iff_of_pos_right hσ_diff]
      linarith
    have hmono_left : StrictMonoOn E (Set.Iic t₂) :=
      strictMonoOn_of_deriv_pos (convex_Iic t₂) hcont.continuousOn fun t ht ↦ by
        rw [interior_Iic, Set.mem_Iio] at ht
        exact hderiv_pos t (mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg hσ_diff (sub_neg.mpr (ht.trans ht₂_lt))) (sub_neg.mpr ht))
    have hanti_mid : StrictAntiOn E (Set.Icc t₂ t₁) :=
      strictAntiOn_of_deriv_neg (convex_Icc t₂ t₁) hcont.continuousOn fun t ht ↦ by
        rw [interior_Icc, Set.mem_Ioo] at ht
        exact hderiv_neg t (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg hσ_diff (sub_neg.mpr ht.2)) (sub_pos.mpr ht.1))
    have hmono_right : StrictMonoOn E (Set.Ici t₁) :=
      strictMonoOn_of_deriv_pos (convex_Ici t₁) hcont.continuousOn fun t ht ↦ by
        rw [interior_Ici, Set.mem_Ioi] at ht
        exact hderiv_pos t (mul_pos (mul_pos hσ_diff (sub_pos.mpr ht))
          (sub_pos.mpr (ht₂_lt.trans ht)))
    have hhalf : E t₁ < 1 / 2 :=
      strictMonoOn_Ici_lt_tendsto hmono_right (tendsto_twoGaussianErrorProb_atTop μ₁ hσ₁ μ₂ hσ₂)
    refine ⟨fun t ht ↦ ?_, hhalf⟩
    rcases le_or_gt t t₂ with hle | hgt
    · exact hhalf.trans (strictMonoOn_Iic_tendsto_lt hmono_left
        (tendsto_twoGaussianErrorProb_atBot μ₁ hσ₁ μ₂ hσ₂) hle)
    · rcases lt_or_gt_of_ne ht with hlt | hgt'
      · exact hanti_mid ⟨hgt.le, hlt.le⟩ ⟨ht₂_lt.le, le_rfl⟩ hlt
      · exact hmono_right (le_rfl : t₁ ≤ t₁) hgt'.le hgt'
  · have hσ_diff : σ₂ ^ 2 - σ₁ ^ 2 < 0 := sub_neg.mpr (sq_lt_sq' (by linarith) hgt_σ)
    have ht₁_lt : t₁ < t₂ := by
      dsimp only [t₁, t₂]
      rw [gaussianBayesThreshold_def, ite_eq_right hne, div_lt_div_iff_of_pos_right (by linarith)]
      linarith
    have hanti_left : StrictAntiOn E (Set.Iic t₁) :=
      strictAntiOn_of_deriv_neg (convex_Iic t₁) hcont.continuousOn fun t ht ↦ by
        rw [interior_Iic, Set.mem_Iio] at ht
        exact hderiv_neg t (mul_neg_of_pos_of_neg
          (mul_pos_of_neg_of_neg hσ_diff (sub_neg.mpr ht)) (sub_neg.mpr (ht.trans ht₁_lt)))
    have hmono_mid : StrictMonoOn E (Set.Icc t₁ t₂) :=
      strictMonoOn_of_deriv_pos (convex_Icc t₁ t₂) hcont.continuousOn fun t ht ↦ by
        rw [interior_Icc, Set.mem_Ioo] at ht
        exact hderiv_pos t (mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos hσ_diff (sub_pos.mpr ht.1)) (sub_neg.mpr ht.2))
    have hanti_right : StrictAntiOn E (Set.Ici t₂) :=
      strictAntiOn_of_deriv_neg (convex_Ici t₂) hcont.continuousOn fun t ht ↦ by
        rw [interior_Ici, Set.mem_Ioi] at ht
        exact hderiv_neg t (mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos hσ_diff (sub_pos.mpr (ht₁_lt.trans ht))) (sub_pos.mpr ht))
    have hhalf : E t₁ < 1 / 2 :=
      strictAntiOn_Iic_lt_tendsto hanti_left (tendsto_twoGaussianErrorProb_atBot μ₁ hσ₁ μ₂ hσ₂)
    refine ⟨fun t ht ↦ ?_, hhalf⟩
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · exact hanti_left hlt.le (le_rfl : t₁ ≤ t₁) hlt
    · rcases le_or_gt t t₂ with hle | hgt'
      · exact hmono_mid ⟨le_rfl, ht₁_lt.le⟩ ⟨hgt.le, hle⟩ hgt
      · exact hhalf.trans (strictAntiOn_Ici_tendsto_lt hanti_right
          (tendsto_twoGaussianErrorProb_atTop μ₁ hσ₁ μ₂ hσ₂) hgt'.le)

/-- Strict sub-half Bayes error at the optimal threshold: for `σ₁ > 0` and `σ₂ > 0`, whenever
`σ₁ ≠ σ₂` or `μ₁ < μ₂`, `twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) <
1 / 2`. -/
theorem twoGaussianErrorProb_gaussianBayesThreshold_lt_half (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (h : σ₁ ≠ σ₂ ∨ μ₁ < μ₂) :
    twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) < 1 / 2 := by
  by_cases hne : σ₁ = σ₂
  · subst hne
    exact (twoGaussianErrorProb_lt_of_homoscedastic μ₁ μ₂ hσ₁ (h.resolve_left (not_not.mpr rfl))).2
  · exact (twoGaussianErrorProb_lt_of_heteroscedastic μ₁ hσ₁ μ₂ hσ₂ hne).2

/-- Global strict optimality of `ProbabilityTheory.gaussianBayesThreshold`: for `σ₁ > 0` and
`σ₂ > 0` with `σ₁ ≠ σ₂` or `μ₁ < μ₂`, every threshold `t ≠ gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂`
incurs strictly larger Bayes error probability. -/
theorem twoGaussianErrorProb_gaussianBayesThreshold_lt (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (h : σ₁ ≠ σ₂ ∨ μ₁ < μ₂)
    {t : ℝ} (ht : t ≠ gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) :
    twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) <
      twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ t := by
  by_cases hne : σ₁ = σ₂
  · subst hne
    exact (twoGaussianErrorProb_lt_of_homoscedastic μ₁ μ₂ hσ₁
      (h.resolve_left (not_not.mpr rfl))).1 t ht
  · exact (twoGaussianErrorProb_lt_of_heteroscedastic μ₁ hσ₁ μ₂ hσ₂ hne).1 t ht

/-- Global optimality of `ProbabilityTheory.gaussianBayesThreshold`: for `σ₁ > 0` and `σ₂ > 0`
with `σ₁ ≠ σ₂` or `μ₁ ≤ μ₂`, `gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂` minimizes
`twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ t` over all `t ∈ ℝ`. -/
theorem twoGaussianErrorProb_gaussianBayesThreshold_le (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (h : σ₁ ≠ σ₂ ∨ μ₁ ≤ μ₂) (t : ℝ) :
    twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) ≤
      twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ t := by
  rcases eq_or_ne t (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂) with rfl | ht
  · exact le_rfl
  · by_cases hne : σ₁ = σ₂
    · subst hne
      rcases lt_or_eq_of_le (h.resolve_left (not_not.mpr rfl)) with hlt | rfl
      · exact (twoGaussianErrorProb_lt_of_homoscedastic μ₁ μ₂ hσ₁ hlt).1 t ht |>.le
      · simp [twoGaussianErrorProb_def]
    · exact (twoGaussianErrorProb_lt_of_heteroscedastic μ₁ hσ₁ μ₂ hσ₂ hne).1 t ht |>.le

/-- Second-order excess Bayes error bound around `ProbabilityTheory.gaussianBayesThreshold`:
for `σ₁ > 0` and `σ₂ > 0`, perturbing the optimal threshold by `e` incurs `O(e ^ 2)` excess
error as `e → 0`. -/
theorem isBigO_twoGaussianErrorProb_sub_opt (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    (fun e ↦ twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂ + e) -
      twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂ (gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂)) =O[𝓝 (0 : ℝ)]
      (fun e ↦ e ^ 2) := by
  set t₀ : ℝ := gaussianBayesThreshold μ₁ σ₁ μ₂ σ₂
  let g' : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) *
    (gaussianPDFReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ u - gaussianPDFReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ u)
  have hg : ∀ z ∈ (Set.univ : Set ℝ), HasDerivAt (twoGaussianErrorProb μ₁ σ₁ μ₂ σ₂) (g' z) z :=
    fun z _ ↦ hasDerivAt_twoGaussianErrorProb μ₁ hσ₁ μ₂ hσ₂ z
  have hg' : DifferentiableAt ℝ g' t₀ :=
    ((TauCeti.Probability.hasDerivAt_gaussianPDFReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
      t₀).differentiableAt.sub
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
        t₀).differentiableAt).const_mul (1 / 2 : ℝ)
  have ht₀_zero : g' t₀ = 0 := by
    dsimp only [g', t₀]
    rw [gaussianPDFReal_gaussianBayesThreshold_eq μ₁ hσ₁ μ₂ hσ₂, sub_self, mul_zero]
  have hbig := isBigO_taylor_order_two Filter.univ_mem hg hg'
  refine hbig.congr' (Eventually.of_forall fun e ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [ht₀_zero, zero_mul, add_zero]

/-! ### Concrete homoscedastic, heteroscedastic, and sharpness witnesses -/

/-- Concrete symmetric homoscedastic witness: for `𝒩(-1, 1²)` and `𝒩(1, 1²)`, the Bayes optimal
threshold equals `0`. -/
theorem gaussianBayesThreshold_neg_one_one :
    gaussianBayesThreshold (-1) 1 1 1 = 0 := by
  rw [gaussianBayesThreshold_def, ite_eq_left rfl]
  norm_num

/-- Concrete symmetric homoscedastic optimal Bayes error: for `𝒩(-1, 1²)` and `𝒩(1, 1²)`, the
error probability at threshold `0` equals `gaussianQ 1`. -/
theorem twoGaussianErrorProb_neg_one_one_zero :
    twoGaussianErrorProb (-1) 1 1 1 0 = gaussianQ 1 := by
  rw [twoGaussianErrorProb_def]
  simp only [sub_zero, div_one, gaussianQ_neg]
  ring

/-- Concrete symmetric homoscedastic strict optimality witness: for `𝒩(-1, 1²)` and `𝒩(1, 1²)`,
every threshold `t ≠ 0` incurs strictly larger Bayes error than `0`. -/
theorem twoGaussianErrorProb_neg_one_one_lt {t : ℝ} (ht : t ≠ 0) :
    twoGaussianErrorProb (-1) 1 1 1 0 < twoGaussianErrorProb (-1) 1 1 1 t := by
  rw [← gaussianBayesThreshold_neg_one_one]
  exact twoGaussianErrorProb_gaussianBayesThreshold_lt (-1) one_pos 1 one_pos
    (Or.inr (by norm_num)) (by rwa [gaussianBayesThreshold_neg_one_one])

/-- Concrete heteroscedastic witness: for `𝒩(0, 1²)` and `𝒩(3, 2²)`, the Bayes optimal threshold
equals `(2 * Real.sqrt (9 + 6 * Real.log 2) - 3) / 3`. -/
theorem gaussianBayesThreshold_zero_one_three_two :
    gaussianBayesThreshold 0 1 3 2 = (2 * Real.sqrt (9 + 6 * Real.log 2) - 3) / 3 := by
  rw [gaussianBayesThreshold_def, ite_eq_right (by norm_num)]; ring_nf

/-- Concrete separation between the heteroscedastic Bayes optimal threshold and the minimax
scale-weighted threshold: for `𝒩(0, 1²)` and `𝒩(3, 2²)`, `gaussianBayesThreshold 0 1 3 2 ≠
gaussianScaleThreshold 0 1 3 2`. -/
theorem gaussianBayesThreshold_zero_one_three_two_ne_scaleThreshold :
    gaussianBayesThreshold 0 1 3 2 ≠ gaussianScaleThreshold 0 1 3 2 := by
  rw [gaussianBayesThreshold_zero_one_three_two, gaussianScaleThreshold_zero_one_three_two]
  intro h
  have hsqrt : Real.sqrt (9 + 6 * Real.log 2) = 3 := by linarith
  have hsq := congr_arg (· ^ 2) hsqrt
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hlog : Real.log 2 = 0 := by linarith
  exact (Real.log_pos one_lt_two).ne' hlog

/-- Concrete heteroscedastic strict optimality witness: for `𝒩(0, 1²)` and `𝒩(3, 2²)`, the
Bayes optimal threshold achieves strictly smaller error probability than the minimax equal-tail
threshold `1 = gaussianScaleThreshold 0 1 3 2`. -/
theorem twoGaussianErrorProb_zero_one_three_two_lt_scaleThreshold :
    twoGaussianErrorProb 0 1 3 2 (gaussianBayesThreshold 0 1 3 2) <
      twoGaussianErrorProb 0 1 3 2 (gaussianScaleThreshold 0 1 3 2) :=
  twoGaussianErrorProb_gaussianBayesThreshold_lt 0 one_pos 3 two_pos
    (Or.inl (by norm_num)) gaussianBayesThreshold_zero_one_three_two_ne_scaleThreshold.symm

/-- Concrete equal-mean heteroscedastic witness: for `𝒩(0, 1²)` and `𝒩(0, 2²)`, the Bayes
optimal threshold equals `(2 / 3) * Real.sqrt (6 * Real.log 2) > 0`. -/
theorem gaussianBayesThreshold_zero_one_zero_two :
    gaussianBayesThreshold 0 1 0 2 = (2 / 3) * Real.sqrt (6 * Real.log 2) := by
  rw [gaussianBayesThreshold_def, ite_eq_right (by norm_num)]; ring_nf

/-- Concrete equal-mean heteroscedastic strict optimality witness: for `𝒩(0, 1²)` and
`𝒩(0, 2²)`, the Bayes optimal threshold strictly outperforms threshold `0`. -/
theorem twoGaussianErrorProb_zero_one_zero_two_lt_zero :
    twoGaussianErrorProb 0 1 0 2 (gaussianBayesThreshold 0 1 0 2) <
      twoGaussianErrorProb 0 1 0 2 0 := by
  refine twoGaussianErrorProb_gaussianBayesThreshold_lt 0 one_pos 0 two_pos
    (Or.inl (by norm_num)) fun h ↦ ?_
  rw [gaussianBayesThreshold_zero_one_zero_two] at h
  have hpos : 0 < (2 / 3 : ℝ) * Real.sqrt (6 * Real.log 2) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos one_lt_two)))
  exact hpos.ne h

/-- Hypothesis-sharpness counterexample: when `σ₁ = σ₂` and `μ₁ > μ₂` (specifically `𝒩(1, 1²)`
versus `𝒩(-1, 1²)`), `gaussianBayesThreshold 1 1 (-1) 1 = 0` is not a minimizer of
`twoGaussianErrorProb`. -/
theorem not_twoGaussianErrorProb_gaussianBayesThreshold_lt_of_homoscedastic_gt :
    ¬ (∀ t ≠ gaussianBayesThreshold 1 1 (-1) 1,
      twoGaussianErrorProb 1 1 (-1) 1 (gaussianBayesThreshold 1 1 (-1) 1) <
        twoGaussianErrorProb 1 1 (-1) 1 t) := by
  intro h
  have hzero : gaussianBayesThreshold 1 1 (-1) 1 = 0 := by
    rw [gaussianBayesThreshold_def, ite_eq_left rfl]; norm_num
  have hlt := h 2 (by rw [hzero]; norm_num)
  rw [hzero, twoGaussianErrorProb_def, twoGaussianErrorProb_def] at hlt
  simp only [sub_zero, div_one] at hlt
  rw [show (-1 - 2 : ℝ) = -3 by norm_num, show (1 - 2 : ℝ) = -1 by norm_num,
    gaussianQ_neg 1, gaussianQ_neg 3] at hlt
  have hq1 : gaussianQ 1 < 1 / 3 := by
    have h1 := gaussianQ_lt_half_mul_exp_neg_sq_div_two zero_lt_one
    have h2 : Real.exp (-1 / 2 : ℝ) < 2 / 3 := by
      have h3 : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    linarith
  linarith [gaussianQ_pos 3]

end ProbabilityTheory

end
