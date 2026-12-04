/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier

import PaperLib.Probability.Distributions.GammaExponentialMoments

/-!
# Moments and Complex Laplace Transform of the Gamma Density Kernel

This module establishes the foundational moment identities and analytic complex Laplace transform
for the real gamma probability density function `ProbabilityTheory.gammaPDFReal α μ` with shape
`α > 0` and rate `μ > 0`, proved under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.gammaPDFReal_integrableOn`: Lebesgue integrability of
  `gammaPDFReal α μ` on `(0, ∞)`.
* `PaperLib.ProbabilityTheory.gammaPDFReal_integral_eq_one`: unit normalization
  `∫ s in Ioi 0, gammaPDFReal α μ s = 1`.
* `PaperLib.ProbabilityTheory.gammaPDFReal_mean_eq_div`: first moment
  `∫ s in Ioi 0, s * gammaPDFReal α μ s = α / μ`.
* `PaperLib.ProbabilityTheory.gammaPDFReal_secondMoment_eq`: second raw moment
  `∫ s in Ioi 0, s ^ 2 * gammaPDFReal α μ s = α * (α + 1) / μ ^ 2`.
* `PaperLib.ProbabilityTheory.gammaPDFReal_variance_eq`: variance
  `∫ s in Ioi 0, (s - α / μ) ^ 2 * gammaPDFReal α μ s = α / μ ^ 2`.
* `PaperLib.ProbabilityTheory.gammaPDFReal_exp_integrableOn`,
  `PaperLib.ProbabilityTheory.gammaPDFReal_exp_integral`: exponential moment
  `∫ s in Ioi 0, exp (ρ * s) * gammaPDFReal α μ s = (μ / (μ - ρ)) ^ α` for `ρ < μ`.
* `PaperLib.LaplaceTransform.laplaceTransform_gammaPDFReal`: analytic continuation of the
  unilateral complex Laplace transform
  `laplaceTransform (gammaPDFReal α μ) s = (μ / (μ + s)) ^ α` on `{s : ℂ | -μ < s.re}`.
* `PaperLib.LaplaceTransform.laplaceTransform_gammaPDFReal_nat`: Erlang specialization (`α = n + 1`)
  `laplaceTransform (gammaPDFReal ((n + 1 : ℕ) : ℝ) μ) s = (μ / (μ + s)) ^ (n + 1)`.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
  Springer, Berlin–Heidelberg, 1974. DOI: `10.1007/978-3-642-65690-3`.
* F. Oberhettinger and L. Badii, *Tables of Laplace Transforms*,
  Springer, Berlin–Heidelberg, 1973. DOI: `10.1007/978-3-642-65645-3`.
* J. L. Schiff, *The Laplace Transform*,
  Springer, New York, 1999. DOI: `10.1007/978-0-387-22757-3`.
* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, 3rd ed.,
  Chapman and Hall/CRC, 2014. DOI: `10.1201/b17670`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open LaplaceTransform
open scoped Topology

namespace PaperLib

private lemma integrableOn_Ioi_mul_gammaPDFReal {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {f : ℝ → ℝ} (hf : Integrable f (gammaMeasure α μ)) :
    IntegrableOn (fun s ↦ f s * gammaPDFReal α μ s) (Ioi 0) := by
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hα hμ] at hf
  refine hf.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg (mem_Ioi.mp hs).le, mul_comm]

private lemma integral_Ioi_mul_gammaPDFReal {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (f : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), f s * gammaPDFReal α μ s = ∫ s : ℝ, f s ∂gammaMeasure α μ := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα hμ f]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  simp only [smul_eq_mul]
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg (mem_Ioi.mp hs).le, mul_comm]

namespace ProbabilityTheory

/-! ### Moments and Exponential Integrability of `gammaPDFReal` -/

/-- `gammaPDFReal α μ` is Lebesgue integrable on `(0, ∞)` whenever `0 < α` and `0 < μ`. -/
theorem gammaPDFReal_integrableOn {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    IntegrableOn (gammaPDFReal α μ) (Ioi 0) := by
  have hint : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gammaMeasure α μ) := by
    simpa only [pow_zero] using TauCeti.Probability.integrable_pow_gammaMeasure hα hμ 0
  exact (integrableOn_Ioi_mul_gammaPDFReal hα hμ hint).congr_fun
    (fun s _ ↦ one_mul _) measurableSet_Ioi

/-- Unit integral of `gammaPDFReal α μ` on `(0, ∞)`:
`∫ s in Ioi 0, gammaPDFReal α μ s = 1`. -/
theorem gammaPDFReal_integral_eq_one {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∫ s in Ioi (0 : ℝ), gammaPDFReal α μ s = 1 := by
  have _ : IsProbabilityMeasure (gammaMeasure α μ) :=
    isProbabilityMeasure_gammaMeasure hα hμ
  have h := integral_Ioi_mul_gammaPDFReal hα hμ (fun _ : ℝ ↦ (1 : ℝ))
  simp only [one_mul, integral_const, smul_eq_mul, Measure.real, measure_univ,
    ENNReal.toReal_one, mul_one] at h
  exact h

/-- First moment of `gammaPDFReal α μ` on `(0, ∞)`:
`∫ s in Ioi 0, s * gammaPDFReal α μ s = α / μ`. -/
theorem gammaPDFReal_mean_eq_div {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∫ s in Ioi (0 : ℝ), s * gammaPDFReal α μ s = α / μ :=
  (integral_Ioi_mul_gammaPDFReal hα hμ (fun s : ℝ ↦ s)).trans
    (TauCeti.Probability.integral_id_gammaMeasure hα hμ)

/-- Second raw moment of `gammaPDFReal α μ` on `(0, ∞)`:
`∫ s in Ioi 0, s ^ 2 * gammaPDFReal α μ s = α * (α + 1) / μ ^ 2`. -/
theorem gammaPDFReal_secondMoment_eq {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∫ s in Ioi (0 : ℝ), s ^ 2 * gammaPDFReal α μ s = α * (α + 1) / μ ^ 2 :=
  (integral_Ioi_mul_gammaPDFReal hα hμ (fun s : ℝ ↦ s ^ 2)).trans
    (TauCeti.Probability.integral_sq_gammaMeasure hα hμ)

private lemma integrableOn_pow_mul_gammaPDFReal {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * gammaPDFReal α μ s) (Ioi 0) :=
  integrableOn_Ioi_mul_gammaPDFReal hα hμ (TauCeti.Probability.integrable_pow_gammaMeasure hα hμ k)

/-- Variance of `gammaPDFReal α μ` on `(0, ∞)`:
`∫ s in Ioi 0, (s - α / μ) ^ 2 * gammaPDFReal α μ s = α / μ ^ 2`. -/
theorem gammaPDFReal_variance_eq {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∫ s in Ioi (0 : ℝ), (s - α / μ) ^ 2 * gammaPDFReal α μ s = α / μ ^ 2 := by
  have h2 : IntegrableOn (fun s : ℝ ↦ s ^ 2 * gammaPDFReal α μ s) (Ioi 0) :=
    integrableOn_pow_mul_gammaPDFReal hα hμ 2
  have h1_base : IntegrableOn (fun s : ℝ ↦ s * gammaPDFReal α μ s) (Ioi 0) := by
    simpa only [pow_one] using integrableOn_pow_mul_gammaPDFReal hα hμ 1
  have h1 : IntegrableOn (fun s : ℝ ↦ (2 * (α / μ)) * (s * gammaPDFReal α μ s)) (Ioi 0) :=
    h1_base.const_mul (2 * (α / μ))
  have h0 : IntegrableOn (fun s : ℝ ↦ (α / μ) ^ 2 * gammaPDFReal α μ s) (Ioi 0) :=
    (gammaPDFReal_integrableOn hα hμ).const_mul ((α / μ) ^ 2)
  have hcongr : EqOn (fun s : ℝ ↦ (s - α / μ) ^ 2 * gammaPDFReal α μ s)
      (fun s : ℝ ↦ (s ^ 2 * gammaPDFReal α μ s -
        (2 * (α / μ)) * (s * gammaPDFReal α μ s)) +
        (α / μ) ^ 2 * gammaPDFReal α μ s) (Ioi 0) := fun s _ ↦ by ring1
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hadd : (∫ s in Ioi (0 : ℝ),
      (s ^ 2 * gammaPDFReal α μ s - (2 * (α / μ)) * (s * gammaPDFReal α μ s)) +
      (α / μ) ^ 2 * gammaPDFReal α μ s) =
      (∫ s in Ioi (0 : ℝ),
        (s ^ 2 * gammaPDFReal α μ s - (2 * (α / μ)) * (s * gammaPDFReal α μ s))) +
      ∫ s in Ioi (0 : ℝ), (α / μ) ^ 2 * gammaPDFReal α μ s :=
    integral_add (h2.sub h1) h0
  have hsub : (∫ s in Ioi (0 : ℝ),
      (s ^ 2 * gammaPDFReal α μ s - (2 * (α / μ)) * (s * gammaPDFReal α μ s))) =
      (∫ s in Ioi (0 : ℝ), s ^ 2 * gammaPDFReal α μ s) -
      ∫ s in Ioi (0 : ℝ), (2 * (α / μ)) * (s * gammaPDFReal α μ s) :=
    integral_sub h2 h1
  rw [hadd, hsub, integral_const_mul, integral_const_mul,
    gammaPDFReal_secondMoment_eq hα hμ, gammaPDFReal_mean_eq_div hα hμ,
    gammaPDFReal_integral_eq_one hα hμ]
  have hμ0 : μ ≠ 0 := hμ.ne'
  field_simp
  ring1

/-- Exponentially weighted integrability of `gammaPDFReal α μ` on `(0, ∞)` for `ρ < μ`. -/
theorem gammaPDFReal_exp_integrableOn {α μ ρ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hρ : ρ < μ) :
    IntegrableOn (fun s ↦ Real.exp (ρ * s) * gammaPDFReal α μ s) (Ioi 0) := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 0 * Real.exp (-((-ρ) * x))) (gammaMeasure α μ) :=
    integrable_pow_mul_exp_neg_mul_gammaMeasure hα hμ (by linarith) 0
  refine (integrableOn_Ioi_mul_gammaPDFReal hα hμ hint).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  simp only [pow_zero, one_mul, neg_mul, neg_neg]

/-- Exponential moment of `gammaPDFReal α μ` on `(0, ∞)`:
`∫ s in Ioi 0, exp (ρ * s) * gammaPDFReal α μ s = (μ / (μ - ρ)) ^ α` for `ρ < μ`. -/
theorem gammaPDFReal_exp_integral {α μ ρ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hρ : ρ < μ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (ρ * s) * gammaPDFReal α μ s = (μ / (μ - ρ)) ^ α := by
  have h := integral_Ioi_mul_gammaPDFReal hα hμ (fun x : ℝ ↦ x ^ 0 * Real.exp (-((-ρ) * x)))
  rw [integral_pow_mul_exp_neg_mul_gammaMeasure hα hμ (by linarith) 0] at h
  simp only [pow_zero, one_mul, neg_mul, neg_neg] at h
  rw [h, Nat.cast_zero, add_zero, div_self (Real.Gamma_pos_of_pos hα).ne', one_mul,
    ← sub_eq_add_neg, Real.div_rpow hμ.le (sub_pos.mpr hρ).le]

end ProbabilityTheory

namespace LaplaceTransform

/-! ### Complex Laplace Transform of `gammaPDFReal` -/

private lemma continuousOn_gammaPDFReal_Ioi (α μ : ℝ) :
    ContinuousOn (gammaPDFReal α μ) (Ioi 0) := by
  refine ContinuousOn.congr
    (f := fun s ↦ μ ^ α / Real.Gamma α * s ^ (α - 1) * Real.exp (-(μ * s)))
    ?_ (fun s hs ↦ TauCeti.Probability.gammaPDFReal_of_nonneg (mem_Ioi.mp hs).le)
  exact (continuousOn_const.mul
    (continuousOn_id.rpow_const (fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne'))).mul
    (continuous_id.const_mul μ).neg.rexp.continuousOn

private lemma aestronglyMeasurable_exp_mul_gammaPDFReal (α μ : ℝ) (z : ℂ) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)) * (gammaPDFReal α μ s : ℂ))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul ?_
  exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_gammaPDFReal_Ioi α μ)

private lemma laplaceTransform_gammaPDFReal_of_real {α μ x : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hx : -μ < x) :
    laplaceTransform (gammaPDFReal α μ) x = ((μ : ℂ) / ((μ : ℂ) + (x : ℂ))) ^ (α : ℂ) := by
  have hr : 0 < μ + x := by linarith
  have hcongr : EqOn
      (fun s : ℝ ↦ Complex.exp (-(x : ℂ) * s) * (gammaPDFReal α μ s : ℂ))
      (fun s : ℝ ↦ ((μ ^ α / Real.Gamma α : ℝ) : ℂ) *
        ((s ^ (α - 1) * Real.exp (-((μ + x) * s)) : ℝ) : ℂ)) (Ioi 0) := by
    intro s hs
    dsimp only
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (mem_Ioi.mp hs).le,
      show -(x : ℂ) * (s : ℂ) = ((-(x * s) : ℝ) : ℂ) by push_cast; ring1,
      ← Complex.ofReal_exp]
    have hreal : Real.exp (-(x * s)) *
        (μ ^ α / Real.Gamma α * s ^ (α - 1) * Real.exp (-(μ * s))) =
        (μ ^ α / Real.Gamma α) * (s ^ (α - 1) * Real.exp (-((μ + x) * s))) := by
      calc
        Real.exp (-(x * s)) * (μ ^ α / Real.Gamma α * s ^ (α - 1) * Real.exp (-(μ * s)))
            = (μ ^ α / Real.Gamma α) *
                (s ^ (α - 1) * (Real.exp (-(x * s)) * Real.exp (-(μ * s)))) := by ring1
        _ = (μ ^ α / Real.Gamma α) * (s ^ (α - 1) * Real.exp (-((μ + x) * s))) := by
              rw [← Real.exp_add, show -(x * s) + -(μ * s) = -((μ + x) * s) by ring1]
    exact_mod_cast hreal
  have hint_c : ∫ s in Ioi (0 : ℝ), ((s ^ (α - 1) * Real.exp (-((μ + x) * s)) : ℝ) : ℂ) =
      (((1 / (μ + x)) ^ α * Real.Gamma α : ℝ) : ℂ) :=
    (integral_ofReal (f := fun s : ℝ ↦ s ^ (α - 1) * Real.exp (-((μ + x) * s)))).trans
      (congr_arg Complex.ofReal (Real.integral_rpow_mul_exp_neg_mul_Ioi hα hr))
  rw [laplaceTransform_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_const_mul, hint_c]
  have hratio_pos : 0 < μ / (μ + x) := div_pos hμ hr
  have hreal_eq : (μ ^ α / Real.Gamma α) * ((1 / (μ + x)) ^ α * Real.Gamma α) =
      (μ / (μ + x)) ^ α := by
    have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    calc
      (μ ^ α / Real.Gamma α) * ((1 / (μ + x)) ^ α * Real.Gamma α)
          = (Real.Gamma α / Real.Gamma α) * (μ ^ α * (1 / (μ + x)) ^ α) := by ring1
      _ = μ ^ α * (1 / (μ + x)) ^ α := by rw [div_self hΓ, one_mul]
      _ = (μ / (μ + x)) ^ α := by
          rw [one_div, Real.inv_rpow hr.le, ← div_eq_mul_inv, Real.div_rpow hμ.le hr.le]
  have hcast : (((μ ^ α / Real.Gamma α) * ((1 / (μ + x)) ^ α * Real.Gamma α) : ℝ) : ℂ) =
      (((μ / (μ + x)) ^ α : ℝ) : ℂ) := congr_arg Complex.ofReal hreal_eq
  rw [Complex.ofReal_mul] at hcast
  rw [hcast, Complex.ofReal_cpow hratio_pos.le, Complex.ofReal_div, Complex.ofReal_add]

private lemma hasDerivAt_laplaceTransform_gammaPDFReal {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) {lam : ℂ} (hlam : -μ < lam.re) :
    HasDerivAt (laplaceTransform (gammaPDFReal α μ))
      (∫ s in Ioi (0 : ℝ),
        (-(s : ℂ) * Complex.exp (-lam * s)) * (gammaPDFReal α μ s : ℂ)) lam := by
  let δ : ℝ := (μ + lam.re) / 2
  have hδ_pos : 0 < δ := by simp only [δ]; linarith
  let bound : ℝ → ℝ :=
    fun s ↦ gammaPDFReal α μ s * (s * Real.exp (-(lam.re - δ) * s))
  -- Step 1: establish integrable domination for the derivative on `Metric.ball lam δ`.
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hint : Integrable (fun s : ℝ ↦ s ^ 1 * Real.exp (-((lam.re - δ) * s)))
        (gammaMeasure α μ) :=
      integrable_pow_mul_exp_neg_mul_gammaMeasure hα hμ (by simp only [δ]; linarith) 1
    refine (integrableOn_Ioi_mul_gammaPDFReal hα hμ hint).congr_fun (fun s _ ↦ ?_)
      measurableSet_Ioi
    simp only [bound, pow_one, neg_mul]
    ring1
  -- Step 2: verify integrability at `lam` using the exponential moment bound.
  have hlam_int : IntegrableOn
      (fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ)) * (gammaPDFReal α μ s : ℂ)) (Ioi 0) := by
    refine (ProbabilityTheory.gammaPDFReal_exp_integrableOn hα hμ
      (by linarith : -lam.re < μ)).mono'
      (aestronglyMeasurable_exp_mul_gammaPDFReal α μ lam) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s _
    simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (gammaPDFReal_nonneg hα hμ s)]
    have hexp_re : (-lam * (s : ℂ)).re = -lam.re * s := by simp
    rw [hexp_re]
  -- Step 3: apply differentiation under the integral sign on `Metric.ball lam δ`.
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (s : ℝ) ↦ Complex.exp (-z * (s : ℂ)) * (gammaPDFReal α μ s : ℂ))
    (F' := fun (z : ℂ) (s : ℝ) ↦
      (-(s : ℂ) * Complex.exp (-z * (s : ℂ))) * (gammaPDFReal α μ s : ℂ))
    (Metric.ball_mem_nhds lam hδ_pos)
    (Filter.Eventually.of_forall (aestronglyMeasurable_exp_mul_gammaPDFReal α μ))
    hlam_int ?_ ?_ hbound_int ?_).2
  · have hfun : (fun z ↦ ∫ s in Ioi (0 : ℝ),
        Complex.exp (-z * s) * (gammaPDFReal α μ s : ℂ)) =
        laplaceTransform (gammaPDFReal α μ) := by
      ext z
      exact (laplaceTransform_def (gammaPDFReal α μ) z).symm
    rwa [hfun] at hderiv
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((Complex.continuous_ofReal.neg).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn.mul ?_
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_gammaPDFReal_Ioi α μ)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s hs
    intro z hz
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have hre_bound : lam.re - δ ≤ z.re := by
      have hdist : ‖z - lam‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have habs : |z.re - lam.re| ≤ ‖z - lam‖ := Complex.abs_re_le_norm (z - lam)
      linarith [(abs_le.mp (habs.trans hdist.le)).1]
    simp only [bound, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (gammaPDFReal_nonneg hα hμ s), Complex.norm_exp]
    have hexp_re : (-z * (s : ℂ)).re = -z.re * s := by simp
    rw [hexp_re, abs_of_pos hs_pos]
    have hexp_le : Real.exp (-z.re * s) ≤ Real.exp (-(lam.re - δ) * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmul : s * Real.exp (-z.re * s) ≤ s * Real.exp (-(lam.re - δ) * s) :=
      mul_le_mul_of_nonneg_left hexp_le hs_pos.le
    calc
      s * Real.exp (-z.re * s) * gammaPDFReal α μ s
          = gammaPDFReal α μ s * (s * Real.exp (-z.re * s)) := by ring1
      _ ≤ gammaPDFReal α μ s * (s * Real.exp (-(lam.re - δ) * s)) :=
            mul_le_mul_of_nonneg_left hmul (gammaPDFReal_nonneg hα hμ s)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s _
    intro z _
    have hd1 : HasDerivAt (fun w : ℂ ↦ -w * (s : ℂ)) (-(s : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (s : ℂ))
    convert (hd1.cexp).mul_const (gammaPDFReal α μ s : ℂ) using 1
    ring1

/-- Analytic continuation of the unilateral complex Laplace transform of `gammaPDFReal α μ`:
for all `α > 0`, `μ > 0`, and `s ∈ ℂ` with `Re(s) > -μ`,
`laplaceTransform (gammaPDFReal α μ) s = (μ / (μ + s)) ^ α`. -/
theorem laplaceTransform_gammaPDFReal {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (s : ℂ) (hs : -μ < s.re) :
    laplaceTransform (gammaPDFReal α μ) s = ((μ : ℂ) / ((μ : ℂ) + s)) ^ (α : ℂ) := by
  let U : Set ℂ := {z : ℂ | -μ < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (-μ)).isPreconnected
  -- Step 1: analyticity of the Laplace transform on `U = {z | -μ < z.re}`.
  have hF₁_diff : DifferentiableOn ℂ (laplaceTransform (gammaPDFReal α μ)) U :=
    fun z hz ↦
      (hasDerivAt_laplaceTransform_gammaPDFReal hα hμ hz).differentiableAt.differentiableWithinAt
  have hF₁_ana : AnalyticOnNhd ℂ (laplaceTransform (gammaPDFReal α μ)) U :=
    hF₁_diff.analyticOnNhd hU_open
  -- Step 2: analyticity of the principal-branch formula on `U`.
  let F₂ : ℂ → ℂ := fun z ↦ ((μ : ℂ) / ((μ : ℂ) + z)) ^ (α : ℂ)
  have hF₂_diff : DifferentiableOn ℂ F₂ U := by
    intro z hz
    have hre_den : 0 < ((μ : ℂ) + z).re := by
      simp only [U, Set.mem_ofPred_eq] at hz
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    have hden_ne : (μ : ℂ) + z ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hre_den
      exact lt_irrefl 0 hre_den
    have hq_re : 0 < ((μ : ℂ) / ((μ : ℂ) + z)).re := by
      rw [Complex.div_re, ← add_div]
      have hnorm : 0 < Complex.normSq ((μ : ℂ) + z) := Complex.normSq_pos.mpr hden_ne
      have hnum : 0 < (μ : ℂ).re * ((μ : ℂ) + z).re + (μ : ℂ).im * ((μ : ℂ) + z).im := by
        simp only [Complex.ofReal_re, Complex.add_re, Complex.ofReal_im, Complex.add_im,
          zero_add, zero_mul, add_zero]
        exact mul_pos hμ hre_den
      exact div_pos hnum hnorm
    have hq_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (μ : ℂ) / ((μ : ℂ) + w)) z :=
      (differentiableAt_const _).div ((differentiableAt_const _).add differentiableAt_id) hden_ne
    exact (hq_diff.cpow_const (Or.inl hq_re)).differentiableWithinAt
  have hF₂_ana : AnalyticOnNhd ℂ F₂ U := hF₂_diff.analyticOnNhd hU_open
  -- Step 3: conclude by the identity theorem along `1 / (n + 1) → 0` in `U`.
  have h0_mem : (0 : ℂ) ∈ U := by simp [U, hμ]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), laplaceTransform (gammaPDFReal α μ) z = F₂ z := by
    have htend : Tendsto (fun n : ℕ ↦ (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hne : ∀ᶠ n : ℕ in atTop, (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) ≠ 0 := by
      filter_upwards with n
      simp only [ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
      positivity
    rw [frequently_iff_seq_forall]
    refine ⟨fun n ↦ (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ), ?_, ?_⟩
    · rw [tendsto_nhdsWithin_iff]
      exact ⟨htend, hne⟩
    · intro n
      have hpos : -μ < (1 / ((n : ℝ) + 1)) := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact laplaceTransform_gammaPDFReal_of_real hα hμ hpos
  exact hF₁_ana.eqOn_of_preconnected_of_frequently_eq hF₂_ana hU_conn h0_mem hfreq hs

/-- Erlang specialization (`α = n + 1`, `n : ℕ`) of the complex Laplace transform of
`gammaPDFReal`:
`laplaceTransform (gammaPDFReal ((n + 1 : ℕ) : ℝ) μ) s = (μ / (μ + s)) ^ (n + 1)`
for `μ > 0` and `Re(s) > -μ`. -/
theorem laplaceTransform_gammaPDFReal_nat (n : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (s : ℂ) (hs : -μ < s.re) :
    laplaceTransform (gammaPDFReal ((n + 1 : ℕ) : ℝ) μ) s =
      ((μ : ℂ) / ((μ : ℂ) + s)) ^ (n + 1) := by
  have hα : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [laplaceTransform_gammaPDFReal hα hμ s hs, Complex.ofReal_natCast,
    Complex.cpow_natCast]

end LaplaceTransform

end PaperLib
