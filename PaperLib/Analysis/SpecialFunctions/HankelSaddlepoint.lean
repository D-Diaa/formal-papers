module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues

/-!
# Hankel's Contour Integral and Temme's Saddlepoint Representation for `1 / Γ(a + 1)`

This module develops Hankel's contour integral on the logarithmic Riemann surface and Temme's
saddlepoint integral representation for the reciprocal Gamma function:

1. **Hankel's contour integral on the logarithmic Riemann surface (`namespace Complex`)**:
   Defines the entire integrand `Complex.hankelLogIntegrand s z = exp (exp z - s * z)` and
   Hankel's logarithmic-surface contour integral `Complex.hankelRecipGamma s`, proves entireness
   via dominated differentiation under the integral sign, evaluates the contour for real
   `s ∈ (-1, 0)` by rectangle contour shifting and Euler's reflection formula, and extends
   `Complex.hankelRecipGamma s = (Complex.Gamma (s + 1))⁻¹` to all `s : ℂ` by analytic
   continuation.
2. **Temme's saddlepoint integral for `1 / Γ(a + 1)` (`namespace Real`)**:
   Defines Temme's nonnegative phase `Real.temmePhi θ = 1 - θ / tan θ + log (θ / sin θ)`
   (extended by `0` at `0`), proves continuity on `[0, π)` and monotonicity of
   `θ ↦ Real.temmePhi θ - θ ^ 2 / 2` on `[0, π)` (yielding `θ ^ 2 / 2 ≤ Real.temmePhi θ`),
   deforms Hankel's contour onto the steepest-descent path `σ_a(θ) = log (a * θ / sin θ) + i * θ`
   to prove `(exp 1 / a) ^ a / π * ∫ θ in 0..π, exp (-a * temmePhi θ) = (Gamma (a + 1))⁻¹`
   for `a > 0`, and deduces the half-Gaussian expectation representation.

## Main declarations

* `Complex.hankelLogIntegrand`, `Complex.hankelLogIntegrand_def`,
  `Complex.differentiable_hankelLogIntegrand_right`,
  `Complex.continuous_hankelLogIntegrand_right`,
  `Complex.differentiable_hankelLogIntegrand_left`: entire Hankel integrand on the logarithmic
  Riemann surface.
* `Complex.hankelRecipGamma`, `Complex.hankelRecipGamma_def`,
  `Complex.differentiable_hankelRecipGamma`, `Complex.hankelRecipGamma_eq_inv_Gamma`,
  `Complex.hankelRecipGamma_ofReal`: Hankel's contour integral for `(Complex.Gamma (s + 1))⁻¹`.
* `Real.temmePhi`, `Real.temmePhi_def`, `Real.temmePhi_zero`, `Real.temmePhi_of_ne_zero`,
  `Real.temmePhi_neg`, `Real.continuousOn_temmePhi_Ico`, `Real.temmePhi_sub_half_sq_monotoneOn`,
  `Real.temmePhi_sub_half_sq_nonneg`, `Real.temmePhi_nonneg`: Temme's phase function and
  quadratic lower bound on `[0, π)`.
* `Real.intervalIntegrable_exp_neg_temmePhi`, `Real.integral_exp_neg_temmePhi`,
  `Real.integral_halfGaussian_temmePhi`: Temme's saddlepoint integral and half-Gaussian
  expectation representation for `(Real.Gamma (a + 1))⁻¹`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Nat Topology

/-! ### 1. Hankel's Contour Integral on the Logarithmic Riemann Surface -/

namespace Complex

/-- Integrand `exp (exp z - s * z)` of Hankel's contour integral on the logarithmic Riemann
surface. -/
noncomputable def hankelLogIntegrand (s z : ℂ) : ℂ :=
  Complex.exp (Complex.exp z - s * z)

/-- Definitional unfolding of `Complex.hankelLogIntegrand`. -/
theorem hankelLogIntegrand_def (s z : ℂ) :
    hankelLogIntegrand s z = Complex.exp (Complex.exp z - s * z) := rfl

/-- For fixed `s : ℂ`, `z ↦ hankelLogIntegrand s z` is entire. -/
@[fun_prop]
theorem differentiable_hankelLogIntegrand_right (s : ℂ) :
    Differentiable ℂ (hankelLogIntegrand s) := by
  unfold hankelLogIntegrand
  fun_prop

/-- For fixed `s : ℂ`, `z ↦ hankelLogIntegrand s z` is continuous. -/
@[fun_prop]
theorem continuous_hankelLogIntegrand_right (s : ℂ) :
    Continuous (hankelLogIntegrand s) :=
  (differentiable_hankelLogIntegrand_right s).continuous

/-- For fixed `z : ℂ`, `s ↦ hankelLogIntegrand s z` is entire. -/
@[fun_prop]
theorem differentiable_hankelLogIntegrand_left (z : ℂ) :
    Differentiable ℂ (fun s ↦ hankelLogIntegrand s z) := by
  unfold hankelLogIntegrand
  fun_prop

/-- Hankel's contour integral representation of `(Complex.Gamma (s + 1))⁻¹` on the logarithmic
Riemann surface, integrating `exp (exp z - s * z)` along the two horizontal rays `ℝ ± π i`
joined by the vertical segment `[-π i, π i]`. -/
noncomputable def hankelRecipGamma (s : ℂ) : ℂ :=
  (2 * ↑Real.pi * Complex.I)⁻¹ *
    (-(∫ x in Set.Ioi (0 : ℝ), hankelLogIntegrand s (x - Real.pi * Complex.I)) +
      Complex.I * (∫ y in (-Real.pi)..Real.pi, hankelLogIntegrand s (y * Complex.I)) +
      ∫ x in Set.Ioi (0 : ℝ), hankelLogIntegrand s (x + Real.pi * Complex.I))

/-- Definitional unfolding of `Complex.hankelRecipGamma`. -/
theorem hankelRecipGamma_def (s : ℂ) :
    hankelRecipGamma s = (2 * ↑Real.pi * Complex.I)⁻¹ *
      (-(∫ x in Set.Ioi (0 : ℝ), hankelLogIntegrand s (x - Real.pi * Complex.I)) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, hankelLogIntegrand s (y * Complex.I)) +
        ∫ x in Set.Ioi (0 : ℝ), hankelLogIntegrand s (x + Real.pi * Complex.I)) := rfl

private lemma integrableOn_exp_neg_exp_add_mul_Ioi (B C : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-Real.exp x + B * x + C)) (Set.Ioi 0) := by
  set A : ℝ := max B 0 + 1
  have hA : 0 < A := by positivity
  have hdom : IntegrableOn
      (fun x : ℝ ↦ Real.exp (A * Real.log (2 * A) - A - 1 / 2 + C) * Real.exp (-(1 / 2) * x))
      (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  have h1 : x - Real.log (2 * A) + 1 ≤ Real.exp (x - Real.log (2 * A)) :=
    Real.add_one_le_exp _
  rw [Real.exp_sub, Real.exp_log (by positivity)] at h1
  have h2 : A * (x - Real.log (2 * A) + 1) ≤ A * (Real.exp x / (2 * A)) :=
    mul_le_mul_of_nonneg_left h1 hA.le
  have h2' : A * x - A * Real.log (2 * A) + A ≤ Real.exp x / 2 := by
    have : A * (Real.exp x / (2 * A)) = Real.exp x / 2 := by field_simp
    linarith
  have h3 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hBA : B ≤ A := le_trans (le_max_left B 0) (by simp [A])
  have hBx : B * x ≤ A * x := mul_le_mul_of_nonneg_right hBA hx0.le
  linarith

private lemma norm_hankelLogIntegrand_horiz (s : ℂ) (x y₀ : ℝ) :
    ‖hankelLogIntegrand s (x + y₀ * Complex.I)‖ =
      Real.exp (Real.exp x * Real.cos y₀ - s.re * x + s.im * y₀) := by
  rw [hankelLogIntegrand_def, Complex.norm_exp]
  congr 1
  simp [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re]
  ring

private lemma hasDerivAt_hankelLogIntegrand_left (s z : ℂ) :
    HasDerivAt (fun w ↦ hankelLogIntegrand w z) (-z * hankelLogIntegrand s z) s := by
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp z - w * z) (-z) s := by
    simpa using ((hasDerivAt_id s).mul_const z).const_sub (Complex.exp z)
  simpa [hankelLogIntegrand, mul_comm] using h1.cexp

private lemma differentiable_integral_hankelLogIntegrand_horiz {y₀ : ℝ}
    (hy : Real.cos y₀ = -1) :
    Differentiable ℂ (fun s ↦ ∫ x in Set.Ioi (0 : ℝ),
      hankelLogIntegrand s (x + y₀ * Complex.I)) := by
  intro s₀
  set M : ℝ := ‖s₀‖ + 1
  set bound : ℝ → ℝ := fun x ↦
    (1 + |y₀|) * Real.exp (-Real.exp x + (M + 1) * x + M * |y₀|)
  have h_int : ∀ s, Integrable (fun x : ℝ ↦ hankelLogIntegrand s ((x : ℂ) + y₀ * Complex.I))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro s
    refine (integrableOn_exp_neg_exp_add_mul_Ioi (-s.re) (s.im * y₀)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
      with x _
    rw [norm_hankelLogIntegrand_horiz, hy]
    ring_nf
    exact le_rfl
  have h_bound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_exp_neg_exp_add_mul_Ioi (M + 1) (M * |y₀|)).const_mul (1 + |y₀|)
  have h_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun x : ℝ ↦ hankelLogIntegrand s ((x : ℂ) + y₀ * Complex.I))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Eventually.of_forall fun s ↦ (by fun_prop : Continuous
      (fun x : ℝ ↦ hankelLogIntegrand s ((x : ℂ) + y₀ * Complex.I))).aestronglyMeasurable
  have h_meas' : AEStronglyMeasurable
      (fun x : ℝ ↦ -((x : ℂ) + y₀ * Complex.I) * hankelLogIntegrand s₀ ((x : ℂ) + y₀ * Complex.I))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (by fun_prop : Continuous (fun x : ℝ ↦
      -((x : ℂ) + y₀ * Complex.I) *
        hankelLogIntegrand s₀ ((x : ℂ) + y₀ * Complex.I))).aestronglyMeasurable
  have h_bound : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ s ∈ Metric.ball s₀ 1,
      ‖-((x : ℂ) + y₀ * Complex.I) * hankelLogIntegrand s ((x : ℂ) + y₀ * Complex.I)‖ ≤
        bound x := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
      with x hx s hs
    have hx0 : (0 : ℝ) < x := hx
    have hsM : ‖s‖ ≤ M := by
      have hdist : dist s s₀ < 1 := Metric.mem_ball.mp hs
      rw [Complex.dist_eq] at hdist
      have h1 : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
        simpa using norm_add_le (s - s₀) s₀
      linarith
    have hre : -s.re ≤ M := (neg_le_abs s.re).trans ((Complex.abs_re_le_norm s).trans hsM)
    have him : s.im * y₀ ≤ M * |y₀| := by
      calc s.im * y₀ ≤ |s.im * y₀| := le_abs_self _
        _ = |s.im| * |y₀| := abs_mul _ _
        _ ≤ ‖s‖ * |y₀| := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm s) (abs_nonneg _)
        _ ≤ M * |y₀| := mul_le_mul_of_nonneg_right hsM (abs_nonneg _)
    have hz_norm : ‖-((x : ℂ) + y₀ * Complex.I)‖ ≤ (1 + |y₀|) * Real.exp x := by
      have h1 : ‖-((x : ℂ) + y₀ * Complex.I)‖ ≤ x + |y₀| := by
        calc ‖-((x : ℂ) + y₀ * Complex.I)‖ = ‖(x : ℂ) + (y₀ : ℂ) * Complex.I‖ := norm_neg _
          _ ≤ ‖(x : ℂ)‖ + ‖(y₀ : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = x + |y₀| := by
            rw [Complex.norm_real, Real.norm_of_nonneg hx0.le, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
      have hx_exp : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have hone_exp : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0.le
      nlinarith [abs_nonneg y₀]
    rw [norm_mul, norm_hankelLogIntegrand_horiz, hy]
    calc ‖-((x : ℂ) + y₀ * Complex.I)‖ * Real.exp (Real.exp x * -1 - s.re * x + s.im * y₀)
        ≤ ((1 + |y₀|) * Real.exp x) * Real.exp (-Real.exp x + M * x + M * |y₀|) := by
          refine mul_le_mul hz_norm ?_ (Real.exp_pos _).le (by positivity)
          rw [Real.exp_le_exp]
          nlinarith
      _ = bound x := by
          dsimp [bound]
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
  have h_diff : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun w ↦ hankelLogIntegrand w ((x : ℂ) + y₀ * Complex.I))
        (-((x : ℂ) + y₀ * Complex.I) * hankelLogIntegrand s ((x : ℂ) + y₀ * Complex.I)) s :=
    Eventually.of_forall fun x s _ ↦ hasDerivAt_hankelLogIntegrand_left s _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s (x : ℝ) ↦
      -((x : ℂ) + y₀ * Complex.I) * hankelLogIntegrand s ((x : ℂ) + y₀ * Complex.I))
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    h_meas (h_int s₀) h_meas' h_bound h_bound_int h_diff).2.differentiableAt

/-- `Complex.hankelLogIntegrand s (x + π * I)` is integrable on `(0, ∞)` for every `s : ℂ`. -/
theorem integrableOn_hankelLogIntegrand_add_pi_I (s : ℂ) :
    IntegrableOn (fun x : ℝ ↦ hankelLogIntegrand s (x + Real.pi * Complex.I)) (Set.Ioi 0) := by
  refine (integrableOn_exp_neg_exp_add_mul_Ioi (-s.re) (s.im * Real.pi)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
    with x _
  rw [norm_hankelLogIntegrand_horiz, Real.cos_pi]
  ring_nf
  exact le_rfl

/-- `Complex.hankelLogIntegrand s (x - π * I)` is integrable on `(0, ∞)` for every `s : ℂ`. -/
theorem integrableOn_hankelLogIntegrand_sub_pi_I (s : ℂ) :
    IntegrableOn (fun x : ℝ ↦ hankelLogIntegrand s (x - Real.pi * Complex.I)) (Set.Ioi 0) := by
  refine (integrableOn_exp_neg_exp_add_mul_Ioi (-s.re) (s.im * (-Real.pi))).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
    with x _
  have h0 : hankelLogIntegrand s ((x : ℂ) - Real.pi * Complex.I) =
      hankelLogIntegrand s ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [h0, norm_hankelLogIntegrand_horiz, Real.cos_neg, Real.cos_pi]
  ring_nf
  exact le_rfl

private lemma differentiable_integral_hankelLogIntegrand_vert :
    Differentiable ℂ (fun s ↦ ∫ y in (-Real.pi)..Real.pi,
      hankelLogIntegrand s (y * Complex.I)) := by
  intro s₀
  set M : ℝ := ‖s₀‖ + 1
  set bound : ℝ → ℝ := fun _ ↦ Real.pi * Real.exp (1 + M * Real.pi)
  have h_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun y : ℝ ↦ hankelLogIntegrand s (y * Complex.I))
      (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    Eventually.of_forall fun s ↦ (by fun_prop : Continuous
      (fun y : ℝ ↦ hankelLogIntegrand s (y * Complex.I))).aestronglyMeasurable
  have h_int : IntervalIntegrable (fun y : ℝ ↦ hankelLogIntegrand s₀ (y * Complex.I))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous
      (fun y : ℝ ↦ hankelLogIntegrand s₀ (y * Complex.I))).intervalIntegrable _ _
  have h_meas' : AEStronglyMeasurable
      (fun y : ℝ ↦ -(y * Complex.I) * hankelLogIntegrand s₀ (y * Complex.I))
      (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    (by fun_prop : Continuous (fun y : ℝ ↦
      -(y * Complex.I) * hankelLogIntegrand s₀ (y * Complex.I))).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, y ∈ Ι (-Real.pi) Real.pi → ∀ s ∈ Metric.ball s₀ 1,
      ‖-(y * Complex.I) * hankelLogIntegrand s (y * Complex.I)‖ ≤ bound y := by
    filter_upwards with y hy s hs
    have hy_abs : |y| ≤ Real.pi := by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy
      exact abs_le.mpr ⟨hy.1.le, hy.2⟩
    have hsM : ‖s‖ ≤ M := by
      have hdist : dist s s₀ < 1 := Metric.mem_ball.mp hs
      rw [Complex.dist_eq] at hdist
      have h1 : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
        simpa using norm_add_le (s - s₀) s₀
      linarith
    have hnorm_y : ‖-(y * Complex.I)‖ ≤ Real.pi := by
      simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hy_abs
    have hnorm_f : ‖hankelLogIntegrand s (y * Complex.I)‖ ≤ Real.exp (1 + M * Real.pi) := by
      have h0 : hankelLogIntegrand s (y * Complex.I) =
          hankelLogIntegrand s ((0 : ℝ) + y * Complex.I) := by simp
      rw [h0, norm_hankelLogIntegrand_horiz, Real.exp_zero, one_mul, mul_zero, sub_zero,
        Real.exp_le_exp]
      have h1 : Real.cos y ≤ 1 := Real.cos_le_one y
      have h2 : s.im * y ≤ M * Real.pi := by
        calc s.im * y ≤ |s.im * y| := le_abs_self _
          _ = |s.im| * |y| := abs_mul _ _
          _ ≤ ‖s‖ * Real.pi := mul_le_mul (Complex.abs_im_le_norm s) hy_abs (abs_nonneg _)
            (norm_nonneg _)
          _ ≤ M * Real.pi := mul_le_mul_of_nonneg_right hsM Real.pi_pos.le
      linarith
    rw [norm_mul]
    exact mul_le_mul hnorm_y hnorm_f (norm_nonneg _) Real.pi_pos.le
  have h_diff : ∀ᵐ y ∂volume, y ∈ Ι (-Real.pi) Real.pi → ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun w ↦ hankelLogIntegrand w (y * Complex.I))
        (-(y * Complex.I) * hankelLogIntegrand s (y * Complex.I)) s :=
    Eventually.of_forall fun y _ s _ ↦ hasDerivAt_hankelLogIntegrand_left s _
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s (y : ℝ) ↦ -(y * Complex.I) * hankelLogIntegrand s (y * Complex.I))
    (Metric.ball_mem_nhds s₀ zero_lt_one) h_meas h_int h_meas' h_bound
    intervalIntegrable_const h_diff).2.differentiableAt

/-- Hankel's contour integral `Complex.hankelRecipGamma` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_hankelRecipGamma : Differentiable ℂ hankelRecipGamma := by
  have hadd : Differentiable ℂ (fun s ↦ ∫ x in Set.Ioi (0 : ℝ),
      hankelLogIntegrand s (x + Real.pi * Complex.I)) :=
    differentiable_integral_hankelLogIntegrand_horiz Real.cos_pi
  have hsub : Differentiable ℂ (fun s ↦ ∫ x in Set.Ioi (0 : ℝ),
      hankelLogIntegrand s (x - Real.pi * Complex.I)) := by
    have heq : (fun s ↦ ∫ x in Set.Ioi (0 : ℝ), hankelLogIntegrand s (x - Real.pi * Complex.I)) =
        (fun s ↦ ∫ x in Set.Ioi (0 : ℝ),
          hankelLogIntegrand s (x + ((-Real.pi : ℝ) : ℂ) * Complex.I)) := by
      ext s; congr 1 with x; congr 1; push_cast; ring
    rw [heq]
    exact differentiable_integral_hankelLogIntegrand_horiz (by rw [Real.cos_neg, Real.cos_pi])
  have hvert := differentiable_integral_hankelLogIntegrand_vert
  change Differentiable ℂ (fun s ↦ (2 * ↑Real.pi * Complex.I)⁻¹ *
    (-(∫ x in Set.Ioi (0 : ℝ), hankelLogIntegrand s (x - Real.pi * Complex.I)) +
      Complex.I * (∫ y in (-Real.pi)..Real.pi, hankelLogIntegrand s (y * Complex.I)) +
      ∫ x in Set.Ioi (0 : ℝ), hankelLogIntegrand s (x + Real.pi * Complex.I)))
  exact ((hsub.neg.add (hvert.const_mul Complex.I)).add hadd).const_mul _

private lemma integrable_hankelLogIntegrand_horiz_of_re_neg {s : ℂ} (hs : s.re < 0) (y₀ : ℝ)
    (hy : Real.cos y₀ = -1) :
    Integrable (fun x : ℝ ↦ hankelLogIntegrand s (x + y₀ * Complex.I)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_exp_mul_Iic (neg_pos.mpr hs) 0).const_mul
      (Real.exp (s.im * y₀))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    rw [norm_hankelLogIntegrand_horiz, hy, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [Real.exp_pos x]
  · refine (integrableOn_exp_neg_exp_add_mul_Ioi (-s.re) (s.im * y₀)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
      with x _
    rw [norm_hankelLogIntegrand_horiz, hy]
    ring_nf
    exact le_rfl

private lemma integral_horiz_segment {G F : ℂ → ℂ} (hG : ∀ z, HasDerivAt G (F z) z)
    (hF : Continuous F) (a b y : ℝ) :
    ∫ x in a..b, F (x + y * Complex.I) = G (b + y * Complex.I) - G (a + y * Complex.I) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ G (t + y * Complex.I)) (F (x + y * Complex.I)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + y * Complex.I) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y * Complex.I)
    simpa only [Function.comp_def, one_smul] using (hG (x + y * Complex.I)).scomp x h1
  have hcont : Continuous fun x : ℝ ↦ F (x + y * Complex.I) :=
    hF.comp (Complex.continuous_ofReal.add_const (y * Complex.I))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hcont.intervalIntegrable a b)

private lemma integral_vert_segment {G F : ℂ → ℂ} (hG : ∀ z, HasDerivAt G (F z) z)
    (hF : Continuous F) (x a b : ℝ) :
    Complex.I * ∫ y in a..b, F (x + y * Complex.I) =
      G (x + b * Complex.I) - G (x + a * Complex.I) := by
  have hd : ∀ y : ℝ,
      HasDerivAt (fun t : ℝ ↦ G (x + t * Complex.I)) (Complex.I * F (x + y * Complex.I)) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + t * Complex.I) Complex.I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using (hG (x + y * Complex.I)).scomp y h1
  have hcont : Continuous fun y : ℝ ↦ Complex.I * F (x + y * Complex.I) :=
    (hF.comp (continuous_const.add
      (Complex.continuous_ofReal.mul_const Complex.I))).const_mul Complex.I
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
    (hcont.intervalIntegrable a b)

private lemma hankel_rect_identity {F : ℂ → ℂ} (hF : Differentiable ℂ F) (R : ℝ) :
    Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) =
      -(∫ x in (-R)..0, F (x - Real.pi * Complex.I)) +
        (∫ x in (-R)..0, F (x + Real.pi * Complex.I)) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, F (-R + y * Complex.I)) := by
  obtain ⟨G, hG⟩ := hF.isExactOn_univ
  have hG' : ∀ z : ℂ, HasDerivAt G (F z) z := fun z ↦ hG z (Set.mem_univ z)
  have hb : ∫ x in (-R)..0, F (x - Real.pi * Complex.I) =
      G (-Real.pi * Complex.I) - G (-R - Real.pi * Complex.I) := by
    have h := integral_horiz_segment hG' hF.continuous (-R) 0 (-Real.pi)
    simpa [sub_eq_add_neg] using h
  have ht : ∫ x in (-R)..0, F (x + Real.pi * Complex.I) =
      G (Real.pi * Complex.I) - G (-R + Real.pi * Complex.I) := by
    simpa using integral_horiz_segment hG' hF.continuous (-R) 0 Real.pi
  have hr : Complex.I * ∫ y in (-Real.pi)..Real.pi, F (y * Complex.I) =
      G (Real.pi * Complex.I) - G (-Real.pi * Complex.I) := by
    simpa using integral_vert_segment hG' hF.continuous 0 (-Real.pi) Real.pi
  have hl : Complex.I * ∫ y in (-Real.pi)..Real.pi, F (-R + y * Complex.I) =
      G (-R + Real.pi * Complex.I) - G (-R - Real.pi * Complex.I) := by
    simpa [sub_eq_add_neg] using integral_vert_segment hG' hF.continuous (-R) (-Real.pi) Real.pi
  rw [hb, ht, hr, hl]
  ring

private lemma integral_Ioi_add_intervalIntegral {g : ℝ → ℂ} (hg : Integrable g) {R : ℝ}
    (hR : 0 ≤ R) :
    (∫ x in (-R)..0, g x) + (∫ x in Set.Ioi 0, g x) = ∫ x in Set.Ioi (-R), g x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsplit : Set.Ioi (-R) = Set.Ioc (-R) 0 ∪ Set.Ioi 0 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  rw [hsplit, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
    hg.integrableOn hg.integrableOn]

private lemma tendsto_integral_Ioi_neg_atTop {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ ↦ ∫ x in Set.Ioi (-R), g x) atTop (𝓝 (∫ x : ℝ, g x)) := by
  have h1 : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, g (-x)) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), g (-x))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hg.comp_neg.integrableOn tendsto_id
  have h2 : ∫ x in Set.Ioi (0 : ℝ), g (-x) = ∫ x in Set.Iic (0 : ℝ), g x := by
    have h := integral_comp_neg_Ioi (0 : ℝ) g
    simp only [neg_zero] at h
    exact h
  have h3 : (∫ x in Set.Iic (0 : ℝ), g x) + (∫ x in Set.Ioi (0 : ℝ), g x) = ∫ x : ℝ, g x := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg.integrableOn hg.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
  refine ((h1.add_const (∫ x in Set.Ioi (0 : ℝ), g x)).congr' ?_).trans ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hneg : ∫ x in (0 : ℝ)..R, g (-x) = ∫ x in (-R)..0, g x := by
      simp [intervalIntegral.integral_comp_neg]
    rw [hneg, integral_Ioi_add_intervalIntegral hg hR]
  · rw [h2, h3]

/-- Evaluation of `Complex.hankelRecipGamma` for real `s ∈ (-1, 0)` via contour shifting and
Euler's reflection formula. -/
theorem hankelRecipGamma_eq_inv_Gamma_of_mem_Ioo {s : ℝ} (hs0 : -1 < s) (hs1 : s < 0) :
    hankelRecipGamma s = (Complex.Gamma ((s : ℂ) + 1))⁻¹ := by
  set F : ℂ → ℂ := hankelLogIntegrand s
  have hF : Differentiable ℂ F := differentiable_hankelLogIntegrand_right s
  have hs_re : (s : ℂ).re < 0 := by simpa using hs1
  have hg_sub : Integrable (fun x : ℝ ↦ F (x - Real.pi * Complex.I)) := by
    have heq : (fun x : ℝ ↦ F (x - Real.pi * Complex.I)) =
        (fun x : ℝ ↦ hankelLogIntegrand s (x + ((-Real.pi : ℝ) : ℂ) * Complex.I)) := by
      ext x; dsimp [F]; congr 1; push_cast; ring
    rw [heq]
    exact integrable_hankelLogIntegrand_horiz_of_re_neg hs_re (-Real.pi)
      (by rw [Real.cos_neg, Real.cos_pi])
  have hg_add : Integrable (fun x : ℝ ↦ F (x + Real.pi * Complex.I)) :=
    integrable_hankelLogIntegrand_horiz_of_re_neg hs_re Real.pi Real.cos_pi
  have hlim_sub : Tendsto (fun R : ℝ ↦
      (∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
        ∫ x in (-R)..0, F (x - Real.pi * Complex.I))
      atTop (𝓝 (∫ x : ℝ, F (x - Real.pi * Complex.I))) := by
    refine (tendsto_integral_Ioi_neg_atTop hg_sub).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [add_comm, integral_Ioi_add_intervalIntegral hg_sub hR]
  have hlim_add : Tendsto (fun R : ℝ ↦
      (∫ x in (-R)..0, F (x + Real.pi * Complex.I)) +
        ∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I))
      atTop (𝓝 (∫ x : ℝ, F (x + Real.pi * Complex.I))) := by
    refine (tendsto_integral_Ioi_neg_atTop hg_add).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [integral_Ioi_add_intervalIntegral hg_add hR]
  have hlim_vert : Tendsto
      (fun R : ℝ ↦ Complex.I * ∫ y in (-Real.pi)..Real.pi, F (-R + y * Complex.I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_lim : Tendsto (fun R : ℝ ↦ (2 * Real.pi) * Real.exp (1 + s * R)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun R : ℝ ↦ Real.exp (1 + s * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.add_atBot
          ((tendsto_id.const_mul_atTop_of_neg hs1)))
      simpa using hexp.const_mul (2 * Real.pi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle : ∀ y ∈ Ι (-Real.pi) Real.pi, ‖F (-R + y * Complex.I)‖ ≤ Real.exp (1 + s * R) := by
      intro y _
      have h0 : F (-R + y * Complex.I) =
          hankelLogIntegrand s (((-R : ℝ) : ℂ) + y * Complex.I) := by
        dsimp [F]; push_cast; rfl
      rw [h0, norm_hankelLogIntegrand_horiz]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Real.exp_le_exp]
      have hexp_le : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hcos_le : Real.cos y ≤ 1 := Real.cos_le_one y
      have hmul : Real.exp (-R) * Real.cos y ≤ 1 := by
        rcases le_or_gt 0 (Real.cos y) with hc | hc
        · nlinarith [Real.exp_pos (-R)]
        · nlinarith [Real.exp_pos (-R)]
      linarith
    calc ‖∫ y in (-Real.pi)..Real.pi, F (-R + y * Complex.I)‖
        ≤ Real.exp (1 + s * R) * |Real.pi - (-Real.pi)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = (2 * Real.pi) * Real.exp (1 + s * R) := by
          rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity), mul_comm]
  have hsum_eq : (-(∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
      Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
      ∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I)) =
      -(∫ x : ℝ, F (x - Real.pi * Complex.I)) + ∫ x : ℝ, F (x + Real.pi * Complex.I) := by
    have hconst : Tendsto (fun _ : ℝ ↦
        -(∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
          Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
          ∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I))
        atTop (𝓝 (-(∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
          Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
          ∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I))) := tendsto_const_nhds
    have hvar : Tendsto (fun R : ℝ ↦
        -((∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
            ∫ x in (-R)..0, F (x - Real.pi * Complex.I)) +
          ((∫ x in (-R)..0, F (x + Real.pi * Complex.I)) +
            ∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I)) +
          Complex.I * (∫ y in (-Real.pi)..Real.pi, F (-R + y * Complex.I)))
        atTop (𝓝 (-(∫ x : ℝ, F (x - Real.pi * Complex.I)) +
          ∫ x : ℝ, F (x + Real.pi * Complex.I))) := by
      simpa using (hlim_sub.neg.add hlim_add).add hlim_vert
    have heq_fn : (fun R : ℝ ↦
        -(∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
          Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
          ∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I)) =
        (fun R : ℝ ↦
          -((∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
              ∫ x in (-R)..0, F (x - Real.pi * Complex.I)) +
            ((∫ x in (-R)..0, F (x + Real.pi * Complex.I)) +
              ∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I)) +
            Complex.I * (∫ y in (-Real.pi)..Real.pi, F (-R + y * Complex.I))) := by
      ext R
      rw [hankel_rect_identity hF R]
      ring
    rw [heq_fn] at hconst
    exact tendsto_nhds_unique hconst hvar
  have hreal_int : ∫ x : ℝ, Real.exp (-Real.exp x - s * x) = Real.Gamma (-s) := by
    rw [Real.Gamma_eq_integral (by linarith : 0 < -s)]
    have hsub := MeasureTheory.integral_comp_exp (fun y : ℝ ↦ Real.exp (-y) * y ^ (-s - 1))
    simp only [smul_eq_mul] at hsub
    rw [← hsub]
    congr 1 with x
    rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hF_sub_eq : ∀ x : ℝ, F (x - Real.pi * Complex.I) =
      Complex.exp (s * Real.pi * Complex.I) * ((Real.exp (-Real.exp x - s * x) : ℝ) : ℂ) := by
    intro x
    dsimp [F, hankelLogIntegrand]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hexp : Complex.exp ((x : ℂ) - Real.pi * Complex.I) = -Real.exp x := by
      rw [Complex.exp_sub, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, div_neg, div_one]
    rw [hexp]
    push_cast
    ring
  have hF_add_eq : ∀ x : ℝ, F (x + Real.pi * Complex.I) =
      Complex.exp (-s * Real.pi * Complex.I) * ((Real.exp (-Real.exp x - s * x) : ℝ) : ℂ) := by
    intro x
    dsimp [F, hankelLogIntegrand]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hexp : Complex.exp ((x : ℂ) + Real.pi * Complex.I) = -Real.exp x := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, mul_neg_one]
    rw [hexp]
    push_cast
    ring
  rw [hankelRecipGamma_def]
  change (2 * ↑Real.pi * Complex.I)⁻¹ *
    (-(∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
      Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
      ∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I)) = (Complex.Gamma ((s : ℂ) + 1))⁻¹
  rw [hsum_eq]
  have hint_real : Integrable (fun x : ℝ ↦ Real.exp (-Real.exp x - s * x)) := by
    refine hg_add.norm.congr (Eventually.of_forall fun x ↦ ?_)
    have h0 : F (x + Real.pi * Complex.I) =
        hankelLogIntegrand s ((x : ℂ) + Real.pi * Complex.I) := rfl
    dsimp only
    rw [h0, norm_hankelLogIntegrand_horiz, Real.cos_pi]
    simp [sub_eq_add_neg, add_comm]
  have hofR : ∫ x : ℝ, ((Real.exp (-Real.exp x - s * x) : ℝ) : ℂ) = (Real.Gamma (-s) : ℂ) := by
    have h := (Complex.ofRealCLM.integral_comp_comm hint_real).symm
    simp only [Complex.ofRealCLM_apply] at h
    rw [← hreal_int, h]
  simp_rw [hF_sub_eq, hF_add_eq, integral_const_mul, hofR]
  have hsin : Complex.exp (-s * Real.pi * Complex.I) - Complex.exp (s * Real.pi * Complex.I) =
      -2 * Complex.I * Complex.sin (s * Real.pi) := by
    rw [Complex.sin]
    have h1 : -s * Real.pi * Complex.I = -((s * Real.pi : ℂ) * Complex.I) := by ring
    have h2 : s * Real.pi * Complex.I = (s * Real.pi : ℂ) * Complex.I := by ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have hrefl : Real.Gamma (s + 1) * Real.Gamma (-s) = -Real.pi / Real.sin (Real.pi * s) := by
    have h := Real.Gamma_mul_Gamma_one_sub (s + 1)
    have h1 : 1 - (s + 1) = -s := by ring
    have h2 : Real.sin (Real.pi * (s + 1)) = -Real.sin (Real.pi * s) := by
      rw [mul_add, mul_one, Real.sin_add_pi]
    rw [h1, h2, div_neg] at h
    simpa [neg_div] using h
  have hsin_ne : Real.sin (Real.pi * s) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hk' : (k : ℝ) = s := by
      have : (k : ℝ) * Real.pi = s * Real.pi := by linarith
      exact mul_right_cancel₀ Real.pi_ne_zero this
    have hk_lt : k < (0 : ℤ) := by exact_mod_cast (hk' ▸ hs1)
    have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (hk' ▸ hs0)
    omega
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal, ← Complex.ofReal_inv]
  have hid : -(Complex.exp (s * Real.pi * Complex.I) * (Real.Gamma (-s) : ℂ)) +
      Complex.exp (-s * Real.pi * Complex.I) * (Real.Gamma (-s) : ℂ) =
      (Complex.exp (-s * Real.pi * Complex.I) - Complex.exp (s * Real.pi * Complex.I)) *
        (Real.Gamma (-s) : ℂ) := by ring
  rw [hid, hsin]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsinC : Complex.sin (s * Real.pi) = (Real.sin (Real.pi * s) : ℂ) := by
    rw [mul_comm, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  rw [hsinC]
  have hG_eq : (Real.Gamma (s + 1))⁻¹ = -Real.sin (Real.pi * s) / Real.pi * Real.Gamma (-s) := by
    have hmul : Real.Gamma (s + 1) * (-Real.sin (Real.pi * s) / Real.pi * Real.Gamma (-s)) = 1 := by
      calc Real.Gamma (s + 1) * (-Real.sin (Real.pi * s) / Real.pi * Real.Gamma (-s))
          = (Real.Gamma (s + 1) * Real.Gamma (-s)) * (-Real.sin (Real.pi * s) / Real.pi) := by ring
        _ = (-Real.pi / Real.sin (Real.pi * s)) * (-Real.sin (Real.pi * s) / Real.pi) := by
          rw [hrefl]
        _ = 1 := by field_simp [Real.pi_ne_zero, hsin_ne]
    exact inv_eq_of_mul_eq_one_right hmul
  rw [hG_eq]
  push_cast
  field_simp [hpi_ne, Complex.I_ne_zero]

/-- **Hankel's contour integral for the reciprocal Gamma function**: for every `s : ℂ`,
`Complex.hankelRecipGamma s = (Complex.Gamma (s + 1))⁻¹`. -/
theorem hankelRecipGamma_eq_inv_Gamma (s : ℂ) :
    hankelRecipGamma s = (Complex.Gamma (s + 1))⁻¹ := by
  have hf : AnalyticOnNhd ℂ hankelRecipGamma Set.univ :=
    differentiable_hankelRecipGamma.differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) Set.univ :=
    (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const 1)).differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (-1 / 2 : ℂ),
      hankelRecipGamma z = (Complex.Gamma (z + 1))⁻¹ := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨ε, hε, hsub⟩ := hU
    set δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
    set r : ℝ := -1 / 2 + δ
    have hr_mem : (r : ℂ) ∈ U := by
      refine hsub ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq]
        have hdiff : (r : ℂ) - (-1 / 2 : ℂ) = (δ : ℂ) := by push_cast [r]; ring
        rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        linarith
      · intro heq
        have hre := congrArg Complex.re heq
        simp [r] at hre
        linarith
    have hr_gt : -1 < r := by dsimp [r]; linarith
    have hr_lt : r < 0 := by dsimp [r]; linarith
    exact ⟨r, hr_mem, hankelRecipGamma_eq_inv_Gamma_of_mem_Ioo hr_gt hr_lt⟩
  exact congrFun (AnalyticOnNhd.eq_of_frequently_eq hf hg hfreq) s

/-- Real-axis specialization of Hankel's contour integral for `(Real.Gamma (a + 1))⁻¹`. -/
theorem hankelRecipGamma_ofReal (a : ℝ) :
    hankelRecipGamma a = ((Real.Gamma (a + 1))⁻¹ : ℝ) := by
  rw [hankelRecipGamma_eq_inv_Gamma, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, ← Complex.ofReal_inv]

end Complex

/-! ### 2. Temme's Saddlepoint Integral for `1 / Γ(a + 1)` -/

namespace Real

private noncomputable def sincPos (θ : ℝ) : ℝ :=
  if θ = 0 then 1 else θ / Real.sin θ

private lemma sincPos_zero : sincPos 0 = 1 := by simp [sincPos]

private lemma sincPos_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) : sincPos θ = θ / Real.sin θ :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hθ h)

private lemma sincPos_neg (θ : ℝ) : sincPos (-θ) = sincPos θ := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [sincPos_of_ne_zero (neg_ne_zero.mpr hθ), sincPos_of_ne_zero hθ, Real.sin_neg,
      neg_div_neg_eq]

private lemma sin_pos_of_mem_Ioo_neg_pi_pi {θ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi)
    (hθ0 : θ ≠ 0) : Real.sin θ ≠ 0 := by
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith)
    intro h0
    rw [Real.sin_neg, h0, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  · exact False.elim (hθ0 rfl)
  · exact (Real.sin_pos_of_pos_of_lt_pi hgt hθ2).ne'

private lemma one_le_sincPos {θ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) :
    1 ≤ sincPos θ := by
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [← sincPos_neg, sincPos_of_ne_zero (neg_ne_zero.mpr hlt.ne)]
    have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith)
    exact (one_lt_div hpos).mpr (Real.sin_lt (neg_pos.mpr hlt)) |>.le
  · rw [sincPos_zero]
  · rw [sincPos_of_ne_zero hgt.ne']
    have hpos := Real.sin_pos_of_pos_of_lt_pi hgt hθ2
    exact (one_lt_div hpos).mpr (Real.sin_lt hgt) |>.le

private lemma sincPos_pos {θ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) :
    0 < sincPos θ :=
  lt_of_lt_of_le zero_lt_one (one_le_sincPos hθ1 hθ2)

private lemma hasDerivAt_sincPos_zero : HasDerivAt sincPos 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨min 1 (3 * ε), by positivity, ?_⟩
  intro θ hθ0 hdist
  have hθ_ne : θ ≠ 0 := hθ0
  rw [Real.dist_eq, sub_zero] at hdist ⊢
  have h1 : |θ| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : |θ| < 3 * ε := lt_of_lt_of_le hdist (min_le_right _ _)
  have hpos_case : ∀ t : ℝ, 0 < t → t < 1 → |(sincPos t - 1) / t| ≤ t / 3 := by
    intro t ht0 ht1
    rw [sincPos_of_ne_zero ht0.ne']
    have hsin_lt : Real.sin t < t := Real.sin_lt ht0
    have hsin_gt : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht0
    have hsin_half : t / 2 ≤ Real.sin t := by nlinarith [sq_nonneg t]
    have hsin_pos : 0 < Real.sin t := by linarith
    have hnum_nn : 0 ≤ t - Real.sin t := by linarith
    have hden_pos : 0 < t * Real.sin t := mul_pos ht0 hsin_pos
    have hrew : (t / Real.sin t - 1) / t = (t - Real.sin t) / (t * Real.sin t) := by
      field_simp [ht0.ne', hsin_pos.ne']
    rw [hrew, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
    calc (t - Real.sin t) / (t * Real.sin t)
        ≤ (t ^ 3 / 6) / (t * (t / 2)) := by gcongr; linarith
      _ = t / 3 := by field_simp [ht0.ne']; ring
  rw [zero_add, sincPos_zero, smul_eq_mul, ← div_eq_inv_mul]
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · have hrew : (sincPos θ - 1) / θ = -((sincPos (-θ) - 1) / (-θ)) := by
      rw [sincPos_neg]; ring
    rw [hrew, abs_neg]
    have hle := hpos_case (-θ) (neg_pos.mpr hlt) (by rwa [abs_of_neg hlt] at h1)
    rw [abs_of_neg hlt] at h2
    linarith
  · exact False.elim (hθ_ne rfl)
  · have hle := hpos_case θ hgt (by rwa [abs_of_pos hgt] at h1)
    rw [abs_of_pos hgt] at h2
    linarith

private lemma hasDerivAt_sincPos {θ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) :
    HasDerivAt sincPos
      (if θ = 0 then 0 else (Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 2) θ := by
  by_cases hθ : θ = 0
  · subst hθ; simpa using hasDerivAt_sincPos_zero
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hθ h)]
    have hsin : Real.sin θ ≠ 0 := sin_pos_of_mem_Ioo_neg_pi_pi hθ1 hθ2 hθ
    have hd : HasDerivAt (fun t : ℝ ↦ t / Real.sin t)
        ((1 * Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 2) θ :=
      (hasDerivAt_id θ).div (Real.hasDerivAt_sin θ) hsin
    rw [one_mul] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [compl_singleton_mem_nhds hθ] with t ht
    exact sincPos_of_ne_zero ht

private lemma continuousOn_sincPos_Ioo : ContinuousOn sincPos (Set.Ioo (-Real.pi) Real.pi) :=
  fun _ hθ ↦ (hasDerivAt_sincPos hθ.1 hθ.2).continuousAt.continuousWithinAt

/-- Temme's nonnegative saddlepoint phase
`φ(θ) = 1 - θ / tan θ + log (θ / sin θ)` for `θ ≠ 0`, extended by `φ(0) = 0`. -/
noncomputable def temmePhi (θ : ℝ) : ℝ :=
  if θ = 0 then 0 else 1 - θ / Real.tan θ + Real.log (θ / Real.sin θ)

/-- Definitional unfolding of `Real.temmePhi`. -/
theorem temmePhi_def (θ : ℝ) :
    temmePhi θ = if θ = 0 then 0 else 1 - θ / Real.tan θ + Real.log (θ / Real.sin θ) := rfl

/-- Value of `Real.temmePhi` at `0`. -/
@[simp]
theorem temmePhi_zero : temmePhi 0 = 0 := by simp [temmePhi]

/-- Formula for `Real.temmePhi` away from `0`. -/
theorem temmePhi_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    temmePhi θ = 1 - θ / Real.tan θ + Real.log (θ / Real.sin θ) :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hθ h)

/-- Evenness of `Real.temmePhi`. -/
@[simp]
theorem temmePhi_neg (θ : ℝ) : temmePhi (-θ) = temmePhi θ := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [temmePhi_of_ne_zero (neg_ne_zero.mpr hθ), temmePhi_of_ne_zero hθ, Real.tan_neg,
      Real.sin_neg, neg_div_neg_eq, neg_div_neg_eq]

private lemma temmePhi_eq_sincPos (θ : ℝ) :
    temmePhi θ = 1 - sincPos θ * Real.cos θ + Real.log (sincPos θ) := by
  by_cases hθ : θ = 0
  · subst hθ; simp [sincPos_zero]
  · rw [temmePhi_of_ne_zero hθ, sincPos_of_ne_zero hθ, Real.tan_eq_sin_div_cos,
      div_div_eq_mul_div, div_mul_eq_mul_div]

/-- Continuity of `Real.temmePhi` on `[0, π)`. -/
theorem continuousOn_temmePhi_Ico : ContinuousOn temmePhi (Set.Ico 0 Real.pi) := by
  have heq : temmePhi = fun θ ↦ 1 - sincPos θ * Real.cos θ + Real.log (sincPos θ) :=
    funext temmePhi_eq_sincPos
  rw [heq]
  have hsub : Set.Ico (0 : ℝ) Real.pi ⊆ Set.Ioo (-Real.pi) Real.pi :=
    fun θ hθ ↦ ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsinc := continuousOn_sincPos_Ioo.mono hsub
  refine (continuousOn_const.sub (hsinc.mul Real.continuous_cos.continuousOn)).add
    (hsinc.log fun θ hθ ↦ (sincPos_pos (hsub hθ).1 (hsub hθ).2).ne')

private lemma hasDerivAt_temmePhi_sub_half_sq {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    HasDerivAt (fun t : ℝ ↦ temmePhi t - t ^ 2 / 2)
      ((θ * Real.cos θ - Real.sin θ) ^ 2 / (θ * Real.sin θ ^ 2)) θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - t * Real.cos t / Real.sin t +
      Real.log (t / Real.sin t) - t ^ 2 / 2)
      ((θ * Real.cos θ - Real.sin θ) ^ 2 / (θ * Real.sin θ ^ 2)) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.cos t)
        (1 * Real.cos θ + θ * (-Real.sin θ)) θ :=
      (hasDerivAt_id θ).mul (Real.hasDerivAt_cos θ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.cos t / Real.sin t)
        (((1 * Real.cos θ + θ * (-Real.sin θ)) * Real.sin θ -
          (θ * Real.cos θ) * Real.cos θ) / Real.sin θ ^ 2) θ :=
      h1.div (Real.hasDerivAt_sin θ) hsin.ne'
    have h3 : HasDerivAt (fun t : ℝ ↦ t / Real.sin t)
        ((1 * Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 2) θ :=
      (hasDerivAt_id θ).div (Real.hasDerivAt_sin θ) hsin.ne'
    have hq_ne : θ / Real.sin θ ≠ 0 := (div_pos hθ0 hsin).ne'
    have h4 : HasDerivAt (fun t : ℝ ↦ Real.log (t / Real.sin t))
        (((1 * Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 2) / (θ / Real.sin θ)) θ :=
      h3.log hq_ne
    have h5 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * θ ^ 1) / 2) θ :=
      (hasDerivAt_pow 2 θ).div_const 2
    have hcomb := ((hasDerivAt_const θ (1 : ℝ)).sub h2).add h4 |>.sub h5
    convert hcomb using 1
    have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
    field_simp [hθ0.ne', hsin.ne']
    nlinarith [hcs]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [compl_singleton_mem_nhds hθ0.ne'] with t ht
  rw [temmePhi_of_ne_zero ht, Real.tan_eq_sin_div_cos, div_div_eq_mul_div]

/-- Monotonicity of `θ ↦ Real.temmePhi θ - θ ^ 2 / 2` on `[0, π)`. -/
theorem temmePhi_sub_half_sq_monotoneOn :
    MonotoneOn (fun θ ↦ temmePhi θ - θ ^ 2 / 2) (Set.Ico 0 Real.pi) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 Real.pi)
    (continuousOn_temmePhi_Ico.sub (by fun_prop)) ?_ ?_
  · rw [interior_Ico]
    intro θ hθ
    exact (hasDerivAt_temmePhi_sub_half_sq hθ.1 hθ.2).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro θ hθ
    rw [(hasDerivAt_temmePhi_sub_half_sq hθ.1 hθ.2).deriv]
    exact div_nonneg (sq_nonneg _) (mul_nonneg hθ.1.le (sq_nonneg _))

/-- Quadratic lower bound `θ ^ 2 / 2 ≤ Real.temmePhi θ` for `0 ≤ θ < π`. -/
theorem temmePhi_sub_half_sq_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ < Real.pi) :
    θ ^ 2 / 2 ≤ temmePhi θ := by
  have hmono := temmePhi_sub_half_sq_monotoneOn
    ⟨le_rfl, Real.pi_pos⟩ ⟨hθ0, hθπ⟩ hθ0
  simp only [temmePhi_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at hmono
  linarith

/-- Nonnegativity `0 ≤ Real.temmePhi θ` for `0 ≤ θ < π`. -/
theorem temmePhi_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ < Real.pi) :
    0 ≤ temmePhi θ :=
  le_trans (by positivity) (temmePhi_sub_half_sq_nonneg hθ0 hθπ)

private lemma rpow_exp_one_div_eq {a : ℝ} (ha : 0 < a) :
    (Real.exp 1 / a) ^ a = Real.exp (a - a * Real.log a) := by
  have hpos : 0 < (Real.exp 1 / a) ^ a := by positivity
  rw [← Real.exp_log hpos, Real.log_rpow (by positivity),
    Real.log_div (Real.exp_pos 1).ne' ha.ne', Real.log_exp]
  ring_nf

private lemma hankelLogIntegrand_saddle_eq {a θ : ℝ} (ha : 0 < a) (hθ1 : -Real.pi < θ)
    (hθ2 : θ < Real.pi) :
    Complex.hankelLogIntegrand a ((Real.log (a * sincPos θ) : ℂ) + θ * Complex.I) =
      (((Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ) : ℝ) : ℂ) := by
  rw [Complex.hankelLogIntegrand_def, Complex.ofReal_mul]
  conv_rhs => rw [rpow_exp_one_div_eq ha, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hsinc_pos : 0 < sincPos θ := sincPos_pos hθ1 hθ2
  have has_pos : 0 < a * sincPos θ := mul_pos ha hsinc_pos
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log has_pos, Complex.exp_ofReal_mul_I]
  by_cases hθ : θ = 0
  · subst hθ; simp [sincPos_zero]
  · have hsin : Real.sin θ ≠ 0 := sin_pos_of_mem_Ioo_neg_pi_pi hθ1 hθ2 hθ
    have hq_pos : 0 < θ / Real.sin θ := by rwa [← sincPos_of_ne_zero hθ]
    rw [sincPos_of_ne_zero hθ, temmePhi_of_ne_zero hθ, Real.log_mul ha.ne' hq_pos.ne']
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul,
        add_zero]
      rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
      field_simp [hsin]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_mul]
      field_simp [hsin]
      ring

private noncomputable def saddleXDeriv (θ : ℝ) : ℝ :=
  (if θ = 0 then 0 else (Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 2) / sincPos θ

private lemma saddleXDeriv_zero : saddleXDeriv 0 = 0 := by
  simp [saddleXDeriv, sincPos_zero]

private lemma saddleXDeriv_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    saddleXDeriv θ = (Real.sin θ - θ * Real.cos θ) / (θ * Real.sin θ) := by
  dsimp [saddleXDeriv]
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hθ h), sincPos_of_ne_zero hθ]
  by_cases hsin : Real.sin θ = 0
  · simp [hsin]
  · field_simp [hθ, hsin]

private lemma saddleXDeriv_neg (θ : ℝ) : saddleXDeriv (-θ) = -saddleXDeriv θ := by
  by_cases hθ : θ = 0
  · subst hθ; simp [saddleXDeriv_zero]
  · rw [saddleXDeriv_of_ne_zero (neg_ne_zero.mpr hθ), saddleXDeriv_of_ne_zero hθ,
      Real.sin_neg, Real.cos_neg]
    ring

private lemma continuousAt_saddleXDeriv_zero : ContinuousAt saddleXDeriv 0 := by
  rw [ContinuousAt, saddleXDeriv_zero, Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min 1 (3 * ε / 4), by positivity, fun {θ} hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist ⊢
  by_cases hθ : θ = 0
  · subst hθ; simpa [saddleXDeriv_zero] using hε
  · have h1 : |θ| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
    have h2 : |θ| < 3 * ε / 4 := lt_of_lt_of_le hdist (min_le_right _ _)
    have hpos_case : ∀ t : ℝ, 0 < t → t < 1 → |saddleXDeriv t| ≤ 4 / 3 * t := by
      intro t ht0 ht1
      rw [saddleXDeriv_of_ne_zero ht0.ne']
      have hsin_lt : Real.sin t < t := Real.sin_lt ht0
      have hsin_gt : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht0
      have hsin_half : t / 2 ≤ Real.sin t := by nlinarith [sq_nonneg t]
      have hsin_pos : 0 < Real.sin t := by linarith
      have hcos_bound : |1 - Real.cos t| ≤ t ^ 2 / 2 := by
        have hhalf : Real.sin (t / 2) ^ 2 = 1 / 2 - Real.cos t / 2 := by
          have h := Real.sin_sq_eq_half_sub (t / 2)
          rwa [mul_div_cancel₀ _ two_ne_zero] at h
        have h1cos : 0 ≤ 1 - Real.cos t := by linarith [sq_nonneg (Real.sin (t / 2))]
        have hsin2 : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
        have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
          rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
          exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (t / 2))]) hsin2
        rw [abs_of_nonneg h1cos]
        linarith
      have hnum : |Real.sin t - t * Real.cos t| ≤ 2 / 3 * t ^ 3 := by
        have hsplit : Real.sin t - t * Real.cos t = (Real.sin t - t) + t * (1 - Real.cos t) := by
          ring
        rw [hsplit]
        calc |(Real.sin t - t) + t * (1 - Real.cos t)|
            ≤ |Real.sin t - t| + |t * (1 - Real.cos t)| := abs_add_le _ _
          _ = (t - Real.sin t) + t * |1 - Real.cos t| := by
              rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_mul, abs_of_pos ht0]
          _ ≤ t ^ 3 / 6 + t * (t ^ 2 / 2) := by gcongr; linarith
          _ = 2 / 3 * t ^ 3 := by ring
      rw [abs_div, abs_of_pos (mul_pos ht0 hsin_pos)]
      calc |Real.sin t - t * Real.cos t| / (t * Real.sin t)
          ≤ (2 / 3 * t ^ 3) / (t * (t / 2)) := by gcongr
        _ = 4 / 3 * t := by field_simp [ht0.ne']; ring
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · have hle := hpos_case (-θ) (neg_pos.mpr hlt) (by rwa [abs_of_neg hlt] at h1)
      rw [← neg_neg θ, saddleXDeriv_neg, abs_neg]
      rw [abs_of_neg hlt] at h2
      linarith
    · exact False.elim (hθ rfl)
    · have hle := hpos_case θ hgt (by rwa [abs_of_pos hgt] at h1)
      rw [abs_of_pos hgt] at h2
      linarith

private lemma continuousOn_saddleXDeriv_Ioo :
    ContinuousOn saddleXDeriv (Set.Ioo (-Real.pi) Real.pi) := by
  intro θ hθ
  by_cases hθ0 : θ = 0
  · subst hθ0; exact continuousAt_saddleXDeriv_zero.continuousWithinAt
  · have hsin : Real.sin θ ≠ 0 := sin_pos_of_mem_Ioo_neg_pi_pi hθ.1 hθ.2 hθ0
    have hcont : ContinuousAt (fun t : ℝ ↦ (Real.sin t - t * Real.cos t) / (t * Real.sin t)) θ :=
      by fun_prop (disch := exact mul_ne_zero hθ0 hsin)
    refine (hcont.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [compl_singleton_mem_nhds hθ0] with t ht
    exact saddleXDeriv_of_ne_zero ht

private lemma hasDerivAt_log_mul_sincPos {a θ : ℝ} (ha : 0 < a) (hθ1 : -Real.pi < θ)
    (hθ2 : θ < Real.pi) :
    HasDerivAt (fun t : ℝ ↦ Real.log (a * sincPos t)) (saddleXDeriv θ) θ := by
  have hd := ((hasDerivAt_sincPos hθ1 hθ2).const_mul a).log
    (mul_pos ha (sincPos_pos hθ1 hθ2)).ne'
  convert hd using 1
  dsimp [saddleXDeriv]
  field_simp [ha.ne']

private lemma integral_saddle_segment {G F : ℂ → ℂ} (hG : ∀ z, HasDerivAt G (F z) z)
    (hF : Continuous F) {a M : ℝ} (ha : 0 < a) (hM0 : 0 < M) (hMπ : M < Real.pi) :
    ∫ θ in (-M)..M,
      F ((Real.log (a * sincPos θ) : ℂ) + θ * Complex.I) *
        ((saddleXDeriv θ : ℂ) + Complex.I) =
      G ((Real.log (a * sincPos M) : ℂ) + M * Complex.I) -
        G ((Real.log (a * sincPos (-M)) : ℂ) + (-M) * Complex.I) := by
  set σ : ℝ → ℂ := fun θ ↦ (Real.log (a * sincPos θ) : ℂ) + θ * Complex.I
  have hsub : Set.uIcc (-M) M ⊆ Set.Ioo (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hd : ∀ θ ∈ Set.uIcc (-M) M,
      HasDerivAt (fun t : ℝ ↦ G (σ t)) (F (σ θ) * ((saddleXDeriv θ : ℂ) + Complex.I)) θ := by
    intro θ hθ
    have hθ_mem := hsub hθ
    have hx : HasDerivAt (fun t : ℝ ↦ Real.log (a * sincPos t)) (saddleXDeriv θ) θ :=
      hasDerivAt_log_mul_sincPos ha hθ_mem.1 hθ_mem.2
    have hx' : HasDerivAt (fun t : ℝ ↦ (Real.log (a * sincPos t) : ℂ)) (saddleXDeriv θ : ℂ) θ := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := Real.log (a * sincPos θ))).scomp θ hx
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    have hσ : HasDerivAt σ ((saddleXDeriv θ : ℂ) + Complex.I) θ := hx'.add h2
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using (hG (σ θ)).scomp θ hσ
  have hσ_cont : ContinuousOn σ (Set.uIcc (-M) M) := by
    have hsinc : ContinuousOn sincPos (Set.uIcc (-M) M) := continuousOn_sincPos_Ioo.mono hsub
    have hlog : ContinuousOn (fun θ ↦ Real.log (a * sincPos θ)) (Set.uIcc (-M) M) :=
      (continuousOn_const.mul hsinc).log fun θ hθ ↦
        (mul_pos ha (sincPos_pos (hsub hθ).1 (hsub hθ).2)).ne'
    exact (Complex.continuous_ofReal.comp_continuousOn hlog).add
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
  have hcont : ContinuousOn
      (fun θ ↦ F (σ θ) * ((saddleXDeriv θ : ℂ) + Complex.I)) (Set.uIcc (-M) M) :=
    (hF.comp_continuousOn hσ_cont).mul
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_saddleXDeriv_Ioo.mono hsub)).add continuousOn_const)
  simpa [σ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

private lemma continuousOn_temmePhi_Ioo : ContinuousOn temmePhi (Set.Ioo (-Real.pi) Real.pi) := by
  intro θ hθ
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · have hpos : -θ ∈ Set.Ioo 0 Real.pi := ⟨neg_pos.mpr hlt, neg_lt.mpr hθ.1⟩
    have hcont : ContinuousAt temmePhi (-θ) :=
      (continuousOn_temmePhi_Ico.mono Set.Ioo_subset_Ico_self).continuousAt
        (isOpen_Ioo.mem_nhds hpos)
    have hcomp : ContinuousAt (fun t : ℝ ↦ temmePhi (-t)) θ :=
      hcont.comp continuous_neg.continuousAt
    simp_rw [temmePhi_neg] at hcomp
    exact hcomp.continuousWithinAt
  · have hR : ContinuousWithinAt temmePhi (Set.Ici (0 : ℝ)) (0 : ℝ) :=
      (continuousOn_temmePhi_Ico 0 ⟨le_rfl, Real.pi_pos⟩).mono_of_mem_nhdsWithin
        (Ico_mem_nhdsGE Real.pi_pos)
    have hR0 : ContinuousWithinAt temmePhi (Set.Ici (0 : ℝ)) (-(0 : ℝ)) := by
      simpa using hR
    have hL : ContinuousWithinAt temmePhi (Set.Iic (0 : ℝ)) (0 : ℝ) := by
      have hc : ContinuousWithinAt (fun t : ℝ ↦ temmePhi (-t)) (Set.Iic (0 : ℝ)) (0 : ℝ) :=
        hR0.comp continuous_neg.continuousWithinAt fun x hx ↦ neg_nonneg.mpr hx
      simpa [temmePhi_neg] using hc
    have huniv : ContinuousWithinAt temmePhi Set.univ (0 : ℝ) := by
      rw [← Set.Ici_union_Iic]
      exact hR.union hL
    rw [continuousWithinAt_univ] at huniv
    exact huniv.continuousWithinAt
  · exact ((continuousOn_temmePhi_Ico.mono Set.Ioo_subset_Ico_self).continuousAt
      (isOpen_Ioo.mem_nhds ⟨hgt, hθ.2⟩)).continuousWithinAt

private noncomputable def temmeClip (a θ : ℝ) : ℝ :=
  if θ ∈ Set.Ico 0 Real.pi then Real.exp (-a * temmePhi θ) else 0

private lemma measurable_temmePhi : Measurable temmePhi := by
  unfold temmePhi
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  simp_rw [Real.tan_eq_sin_div_cos]
  exact (measurable_const.sub (measurable_id.div (Real.measurable_sin.div Real.measurable_cos))).add
    (Real.measurable_log.comp (measurable_id.div Real.measurable_sin))

private lemma intervalIntegrable_temmeClip {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    IntervalIntegrable (temmeClip a) volume x y := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · exact (Measurable.ite measurableSet_Ico
      (measurable_temmePhi.const_mul (-a)).exp measurable_const).aestronglyMeasurable
  · filter_upwards with θ
    dsimp [temmeClip]
    split_ifs with hθ
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (temmePhi_nonneg hθ.1 hθ.2)
    · simp

private lemma integral_temmeClip_eq {a M : ℝ} (hM0 : 0 ≤ M) (hMπ : M ≤ Real.pi) :
    ∫ θ in (0 : ℝ)..M, temmeClip a θ = ∫ θ in (0 : ℝ)..M, Real.exp (-a * temmePhi θ) := by
  rw [intervalIntegral.integral_of_le hM0, intervalIntegral.integral_of_le hM0,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hθ.1.le, lt_of_lt_of_le hθ.2 hMπ⟩)

/-- Integrability of `θ ↦ exp (-a * Real.temmePhi θ)` on `[0, π]` for `0 ≤ a`. -/
theorem intervalIntegrable_exp_neg_temmePhi {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (fun θ ↦ Real.exp (-a * temmePhi θ)) volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
    (measurable_temmePhi.const_mul (-a)).exp.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (temmePhi_nonneg hθ.1.le hθ.2)

/-- **Temme's saddlepoint integral for `1 / Γ(a + 1)`**: for every `a > 0`,
`(exp 1 / a) ^ a / π * ∫ θ in 0..π, exp (-a * Real.temmePhi θ) = (Real.Gamma (a + 1))⁻¹`. -/
theorem integral_exp_neg_temmePhi {a : ℝ} (ha : 0 < a) :
    (Real.exp 1 / a) ^ a / Real.pi * (∫ θ in (0 : ℝ)..Real.pi, Real.exp (-a * temmePhi θ)) =
      (Real.Gamma (a + 1))⁻¹ := by
  set F : ℂ → ℂ := Complex.hankelLogIntegrand a
  have hF : Differentiable ℂ F := Complex.differentiable_hankelLogIntegrand_right a
  obtain ⟨G, hG⟩ := hF.isExactOn_univ
  have hG' : ∀ z : ℂ, HasDerivAt G (F z) z := fun z ↦ hG z (Set.mem_univ z)
  set X : ℝ → ℝ := fun M ↦ Real.log (a * sincPos M)
  have h_rect : ∀ M : ℝ, 0 < M → M < Real.pi →
      2 * Complex.I *
          (((Real.exp 1 / a) ^ a * ∫ θ in (0 : ℝ)..M, Real.exp (-a * temmePhi θ) : ℝ) : ℂ) =
        -(∫ x in (0 : ℝ)..(X M), F (x - Real.pi * Complex.I)) +
          Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
          (∫ x in (0 : ℝ)..(X M), F (x + Real.pi * Complex.I)) -
          Complex.I * (∫ y in M..Real.pi, F ((X M : ℂ) + y * Complex.I)) -
          Complex.I * (∫ y in (-Real.pi)..(-M), F ((X M : ℂ) + y * Complex.I)) := by
    intro M hM0 hMπ
    have hsub : Set.uIcc (-M) M ⊆ Set.Ioo (-Real.pi) Real.pi := by
      rw [Set.uIcc_of_le (by linarith)]
      exact fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h_saddle := integral_saddle_segment hG' hF.continuous ha hM0 hMπ
    have h_split : ∫ θ in (-M)..M,
        F ((Real.log (a * sincPos θ) : ℂ) + θ * Complex.I) * ((saddleXDeriv θ : ℂ) + Complex.I) =
        2 * Complex.I * (((Real.exp 1 / a) ^ a *
          ∫ θ in (0 : ℝ)..M, Real.exp (-a * temmePhi θ) : ℝ) : ℂ) := by
      set oddFn : ℝ → ℂ := fun θ ↦
        (((Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ) * saddleXDeriv θ : ℝ) : ℂ)
      set evenFn : ℝ → ℂ := fun θ ↦
        (((Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ) : ℝ) : ℂ)
      have heq_int : ∫ θ in (-M)..M,
          F ((Real.log (a * sincPos θ) : ℂ) + θ * Complex.I) *
            ((saddleXDeriv θ : ℂ) + Complex.I) =
          ∫ θ in (-M)..M, oddFn θ + Complex.I * evenFn θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        have hθ_mem := hsub hθ
        rw [show F ((Real.log (a * sincPos θ) : ℂ) + θ * Complex.I) =
            Complex.hankelLogIntegrand a ((Real.log (a * sincPos θ) : ℂ) + θ * Complex.I) from rfl,
          hankelLogIntegrand_saddle_eq ha hθ_mem.1 hθ_mem.2]
        dsimp [oddFn, evenFn]
        push_cast
        ring
      have hφ_cont : ContinuousOn temmePhi (Set.uIcc (-M) M) :=
        continuousOn_temmePhi_Ioo.mono hsub
      have heven_real_cont :
          ContinuousOn (fun θ ↦ (Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ))
            (Set.uIcc (-M) M) :=
        continuousOn_const.mul (continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_cont))
      have hodd_int : IntervalIntegrable oddFn volume (-M) M :=
        (Complex.continuous_ofReal.comp_continuousOn
          (heven_real_cont.mul (continuousOn_saddleXDeriv_Ioo.mono hsub))).intervalIntegrable
      have heven_int : IntervalIntegrable (fun θ ↦ Complex.I * evenFn θ) volume (-M) M :=
        ((Complex.continuous_ofReal.comp_continuousOn heven_real_cont).const_mul
          Complex.I).intervalIntegrable
      have hodd_zero : ∫ θ in (-M)..M, oddFn θ = 0 := by
        have h := intervalIntegral.integral_comp_neg oddFn (a := -M) (b := M)
        simp only [oddFn, neg_neg, temmePhi_neg, saddleXDeriv_neg, mul_neg, Complex.ofReal_neg,
          intervalIntegral.integral_neg] at h
        have h2 : (2 : ℂ) * ∫ θ in (-M)..M, oddFn θ = 0 := by
          rw [two_mul]
          nth_rw 1 [← h]
          ring
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (-M) M := by
        rw [Set.uIcc_of_le (by linarith)]
        exact ⟨by linarith, by linarith⟩
      have heven_real_int1 :
          IntervalIntegrable (fun θ ↦ (Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ))
            volume (-M) 0 :=
        heven_real_cont.intervalIntegrable.mono_set (Set.uIcc_subset_uIcc_left h0_mem)
      have heven_real_int2 :
          IntervalIntegrable (fun θ ↦ (Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ))
            volume 0 M :=
        heven_real_cont.intervalIntegrable.mono_set (Set.uIcc_subset_uIcc_right h0_mem)
      have heven_real_eq :
          ∫ θ in (-M)..M, (Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ) =
            2 * ((Real.exp 1 / a) ^ a * ∫ θ in (0 : ℝ)..M, Real.exp (-a * temmePhi θ)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals heven_real_int1 heven_real_int2]
        have hneg : ∫ θ in (-M)..0, (Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ) =
            ∫ θ in (0 : ℝ)..M, (Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ) := by
          have h := intervalIntegral.integral_comp_neg
            (fun θ ↦ Real.exp (-a * temmePhi θ)) (a := 0) (b := M)
          simp only [temmePhi_neg, neg_zero] at h
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h]
        rw [hneg, intervalIntegral.integral_const_mul]
        ring
      rw [heq_int, intervalIntegral.integral_add hodd_int heven_int, hodd_zero, zero_add,
        intervalIntegral.integral_const_mul]
      have hofR : ∫ θ in (-M)..M, evenFn θ =
          ((∫ θ in (-M)..M, (Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ) : ℝ) : ℂ) := by
        simpa [evenFn] using intervalIntegral.integral_ofReal
          (f := fun θ ↦ (Real.exp 1 / a) ^ a * Real.exp (-a * temmePhi θ)) (a := -M) (b := M)
      rw [hofR, heven_real_eq]
      push_cast
      ring
    have hb_top : ∫ x in (0 : ℝ)..(X M), F (x + Real.pi * Complex.I) =
        G ((X M : ℂ) + Real.pi * Complex.I) - G (Real.pi * Complex.I) := by
      simpa using Complex.integral_horiz_segment hG' hF.continuous 0 (X M) Real.pi
    have hb_bot : ∫ x in (0 : ℝ)..(X M), F (x - Real.pi * Complex.I) =
        G ((X M : ℂ) - Real.pi * Complex.I) - G (-Real.pi * Complex.I) := by
      have h := Complex.integral_horiz_segment hG' hF.continuous 0 (X M) (-Real.pi)
      simpa [sub_eq_add_neg] using h
    have hv_mid : Complex.I * ∫ y in (-Real.pi)..Real.pi, F (y * Complex.I) =
        G (Real.pi * Complex.I) - G (-Real.pi * Complex.I) := by
      simpa using Complex.integral_vert_segment hG' hF.continuous 0 (-Real.pi) Real.pi
    have hv_top : Complex.I * ∫ y in M..Real.pi, F ((X M : ℂ) + y * Complex.I) =
        G ((X M : ℂ) + Real.pi * Complex.I) - G ((X M : ℂ) + M * Complex.I) :=
      Complex.integral_vert_segment hG' hF.continuous (X M) M Real.pi
    have hv_bot : Complex.I * ∫ y in (-Real.pi)..(-M), F ((X M : ℂ) + y * Complex.I) =
        G ((X M : ℂ) + (-M) * Complex.I) - G ((X M : ℂ) - Real.pi * Complex.I) := by
      have h := Complex.integral_vert_segment hG' hF.continuous (X M) (-Real.pi) (-M)
      simpa [sub_eq_add_neg] using h
    have hX_neg : Real.log (a * sincPos (-M)) = X M := by simp [X, sincPos_neg]
    rw [← h_split, h_saddle, hX_neg, hb_bot, hv_mid, hb_top, hv_top, hv_bot]
    ring
  have hsin_gt : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sin ?_ ?_
    · have h := Real.continuous_sin.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[<] Real.pi ≤ 𝓝 Real.pi)
      simpa [Real.sin_pi] using h
    · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with M hM
      exact Real.sin_pos_of_pos_of_lt_pi hM.1 hM.2
  have hdiv_top : Tendsto (fun M : ℝ ↦ a * (M / Real.sin M)) (𝓝[<] Real.pi) atTop := by
    have h1 : Tendsto (fun M : ℝ ↦ M * (Real.sin M)⁻¹) (𝓝[<] Real.pi) atTop :=
      Tendsto.pos_mul_atTop Real.pi_pos continuousWithinAt_id
        (tendsto_inv_nhdsGT_zero.comp hsin_gt)
    simpa [div_eq_mul_inv] using h1.const_mul_atTop ha
  have hX_top : Tendsto X (𝓝[<] Real.pi) atTop := by
    refine (Real.tendsto_log_atTop.comp hdiv_top).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with M hM
    simp [X, sincPos_of_ne_zero hM.1.ne']
  have hlim_sub : Tendsto (fun M : ℝ ↦ ∫ x in (0 : ℝ)..(X M), F (x - Real.pi * Complex.I))
      (𝓝[<] Real.pi) (𝓝 (∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (Complex.integrableOn_hankelLogIntegrand_sub_pi_I a)
      hX_top
  have hlim_add : Tendsto (fun M : ℝ ↦ ∫ x in (0 : ℝ)..(X M), F (x + Real.pi * Complex.I))
      (𝓝[<] Real.pi) (𝓝 (∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (Complex.integrableOn_hankelLogIntegrand_add_pi_I a)
      hX_top
  have hexp_lim : Tendsto (fun M : ℝ ↦ Real.exp (-a * X M) * Real.pi) (𝓝[<] Real.pi) (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ ↦ Real.exp (-a * X M)) (𝓝[<] Real.pi) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hX_top.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr ha))
    simpa using h1.mul_const Real.pi
  have h_vert_top : Tendsto
      (fun M : ℝ ↦ Complex.I * ∫ y in M..Real.pi, F ((X M : ℂ) + y * Complex.I))
      (𝓝[<] Real.pi) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self Real.pi_pos)] with M hM
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle : ∀ y ∈ Ι M Real.pi, ‖F ((X M : ℂ) + y * Complex.I)‖ ≤ Real.exp (-a * X M) := by
      intro y hy
      rw [Set.uIoc_of_le hM.2.le] at hy
      have h0 : F ((X M : ℂ) + y * Complex.I) =
          Complex.hankelLogIntegrand a ((X M : ℂ) + y * Complex.I) := rfl
      rw [h0, Complex.norm_hankelLogIntegrand_horiz]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Real.exp_le_exp]
      have hcos : Real.cos y ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hM.1, hy.1])
          (by linarith [Real.pi_pos, hy.2])
      have hmul : Real.exp (X M) * Real.cos y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos
      linarith
    calc ‖∫ y in M..Real.pi, F ((X M : ℂ) + y * Complex.I)‖
        ≤ Real.exp (-a * X M) * |Real.pi - M| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ ≤ Real.exp (-a * X M) * Real.pi := by
          rw [abs_of_pos (sub_pos.mpr hM.2)]
          gcongr
          linarith [hM.1, Real.pi_pos]
  have h_vert_bot : Tendsto
      (fun M : ℝ ↦ Complex.I * ∫ y in (-Real.pi)..(-M), F ((X M : ℂ) + y * Complex.I))
      (𝓝[<] Real.pi) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self Real.pi_pos)] with M hM
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle : ∀ y ∈ Ι (-Real.pi) (-M),
        ‖F ((X M : ℂ) + y * Complex.I)‖ ≤ Real.exp (-a * X M) := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith [hM.2])] at hy
      have h0 : F ((X M : ℂ) + y * Complex.I) =
          Complex.hankelLogIntegrand a ((X M : ℂ) + y * Complex.I) := rfl
      rw [h0, Complex.norm_hankelLogIntegrand_horiz]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Real.exp_le_exp]
      have hcos : Real.cos y ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hM.1, hy.2])
          (by linarith [Real.pi_pos, hy.1])
      have hmul : Real.exp (X M) * Real.cos y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos
      linarith
    calc ‖∫ y in (-Real.pi)..(-M), F ((X M : ℂ) + y * Complex.I)‖
        ≤ Real.exp (-a * X M) * |-M - (-Real.pi)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ ≤ Real.exp (-a * X M) * Real.pi := by
          have hsub_pos : 0 < -M - (-Real.pi) := by linarith [hM.2]
          rw [abs_of_pos hsub_pos]
          gcongr
          linarith [hM.1, Real.pi_pos]
  have h_lhs_lim : Tendsto
      (fun M : ℝ ↦ 2 * Complex.I *
        (((Real.exp 1 / a) ^ a * ∫ θ in (0 : ℝ)..M, Real.exp (-a * temmePhi θ) : ℝ) : ℂ))
      (𝓝[<] Real.pi)
      (𝓝 (2 * Complex.I *
        (((Real.exp 1 / a) ^ a *
          ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-a * temmePhi θ) : ℝ) : ℂ))) := by
    have hcont_clip : Continuous fun M : ℝ ↦ ∫ θ in (0 : ℝ)..M, temmeClip a θ :=
      intervalIntegral.continuous_primitive (intervalIntegrable_temmeClip ha.le) 0
    have htend_int : Tendsto (fun M : ℝ ↦ ∫ θ in (0 : ℝ)..M, Real.exp (-a * temmePhi θ))
        (𝓝[<] Real.pi) (𝓝 (∫ θ in (0 : ℝ)..Real.pi, Real.exp (-a * temmePhi θ))) := by
      have h0 : Tendsto (fun M : ℝ ↦ ∫ θ in (0 : ℝ)..M, temmeClip a θ)
          (𝓝[<] Real.pi) (𝓝 (∫ θ in (0 : ℝ)..Real.pi, temmeClip a θ)) :=
        hcont_clip.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [integral_temmeClip_eq Real.pi_pos.le le_rfl] at h0
      refine h0.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with M hM
      exact integral_temmeClip_eq hM.1.le hM.2.le
    have hscale : Tendsto (fun M : ℝ ↦
        (((Real.exp 1 / a) ^ a * ∫ θ in (0 : ℝ)..M, Real.exp (-a * temmePhi θ) : ℝ) : ℂ))
        (𝓝[<] Real.pi)
        (𝓝 (((Real.exp 1 / a) ^ a *
          ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-a * temmePhi θ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (htend_int.const_mul _)
    exact hscale.const_mul (2 * Complex.I)
  have h_rhs_lim : Tendsto (fun M : ℝ ↦
      -(∫ x in (0 : ℝ)..(X M), F (x - Real.pi * Complex.I)) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
        (∫ x in (0 : ℝ)..(X M), F (x + Real.pi * Complex.I)) -
        Complex.I * (∫ y in M..Real.pi, F ((X M : ℂ) + y * Complex.I)) -
        Complex.I * (∫ y in (-Real.pi)..(-M), F ((X M : ℂ) + y * Complex.I)))
      (𝓝[<] Real.pi)
      (𝓝 (-(∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
        (∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I)))) := by
    have hlim := (((hlim_sub.neg.add
      (tendsto_const_nhds (x := Complex.I * ∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)))).add
      hlim_add).sub h_vert_top).sub h_vert_bot
    simpa using hlim
  have h_lhs_eq : Tendsto (fun M : ℝ ↦
      -(∫ x in (0 : ℝ)..(X M), F (x - Real.pi * Complex.I)) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
        (∫ x in (0 : ℝ)..(X M), F (x + Real.pi * Complex.I)) -
        Complex.I * (∫ y in M..Real.pi, F ((X M : ℂ) + y * Complex.I)) -
        Complex.I * (∫ y in (-Real.pi)..(-M), F ((X M : ℂ) + y * Complex.I)))
      (𝓝[<] Real.pi)
      (𝓝 (2 * Complex.I *
        (((Real.exp 1 / a) ^ a *
          ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-a * temmePhi θ) : ℝ) : ℂ))) := by
    refine h_lhs_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with M hM
    exact h_rect M hM.1 hM.2
  have h_eq : 2 * Complex.I *
      (((Real.exp 1 / a) ^ a * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-a * temmePhi θ) : ℝ) : ℂ) =
      -(∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
        (∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I)) := by
    let _ : NeBot (𝓝[<] Real.pi) := nhdsLT_neBot Real.pi
    exact tendsto_nhds_unique h_lhs_eq h_rhs_lim
  have h_hankel : -(∫ x in Set.Ioi (0 : ℝ), F (x - Real.pi * Complex.I)) +
      Complex.I * (∫ y in (-Real.pi)..Real.pi, F (y * Complex.I)) +
      (∫ x in Set.Ioi (0 : ℝ), F (x + Real.pi * Complex.I)) =
      2 * Real.pi * Complex.I * ((Real.Gamma (a + 1))⁻¹ : ℝ) := by
    have hh := Complex.hankelRecipGamma_ofReal a
    rw [Complex.hankelRecipGamma_def] at hh
    have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact (inv_mul_eq_iff_eq_mul₀ hpi_ne).mp hh
  rw [h_hankel] at h_eq
  have h_complex :
      (((Real.exp 1 / a) ^ a / Real.pi *
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-a * temmePhi θ) : ℝ) : ℂ) =
      ((Real.Gamma (a + 1))⁻¹ : ℝ) := by
    push_cast
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2I_ne : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
    have h1 :
        (((Real.exp 1 / a) ^ a *
          ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-a * temmePhi θ) : ℝ) : ℂ) =
        (Real.pi : ℂ) * ((Real.Gamma (a + 1))⁻¹ : ℝ) := by
      apply mul_left_cancel₀ h2I_ne
      calc 2 * Complex.I *
            (((Real.exp 1 / a) ^ a * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-a * temmePhi θ) : ℝ) : ℂ)
          = 2 * Real.pi * Complex.I * ((Real.Gamma (a + 1))⁻¹ : ℝ) := h_eq
        _ = 2 * Complex.I * ((Real.pi : ℂ) * ((Real.Gamma (a + 1))⁻¹ : ℝ)) := by ring
    push_cast at h1
    rw [div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ hpi_ne]
  exact Complex.ofReal_injective h_complex

/-- **Temme's half-Gaussian expectation representation for `1 / Γ(a + 1)`**: for `a > 0`,
integrating the half-Gaussian density `sqrt (2 * a / π) * exp (-a * θ ^ 2 / 2)` against
`(exp 1 / a) ^ a / sqrt (2 * π * a) * exp (-a * (temmePhi θ - θ ^ 2 / 2))` over `(0, π)`
yields `(Real.Gamma (a + 1))⁻¹`. -/
theorem integral_halfGaussian_temmePhi {a : ℝ} (ha : 0 < a) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
      Real.sqrt (2 * a / Real.pi) * Real.exp (-a * θ ^ 2 / 2) *
        ((Real.exp 1 / a) ^ a / Real.sqrt (2 * Real.pi * a) *
          Real.exp (-a * (temmePhi θ - θ ^ 2 / 2))) =
      (Real.Gamma (a + 1))⁻¹ := by
  have heq : (fun θ : ℝ ↦
      Real.sqrt (2 * a / Real.pi) * Real.exp (-a * θ ^ 2 / 2) *
        ((Real.exp 1 / a) ^ a / Real.sqrt (2 * Real.pi * a) *
          Real.exp (-a * (temmePhi θ - θ ^ 2 / 2)))) =
      (fun θ : ℝ ↦ (Real.exp 1 / a) ^ a / Real.pi * Real.exp (-a * temmePhi θ)) := by
    ext θ
    have hsqrt : Real.sqrt (2 * a / Real.pi) / Real.sqrt (2 * Real.pi * a) = Real.pi⁻¹ := by
      rw [← Real.sqrt_div (by positivity)]
      have hdiv : (2 * a / Real.pi) / (2 * Real.pi * a) = Real.pi⁻¹ ^ 2 := by
        field_simp [ha.ne', Real.pi_ne_zero]
      rw [hdiv, Real.sqrt_sq (by positivity)]
    have hexp : Real.exp (-a * θ ^ 2 / 2) * Real.exp (-a * (temmePhi θ - θ ^ 2 / 2)) =
        Real.exp (-a * temmePhi θ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.sqrt (2 * a / Real.pi) * Real.exp (-a * θ ^ 2 / 2) *
          ((Real.exp 1 / a) ^ a / Real.sqrt (2 * Real.pi * a) *
            Real.exp (-a * (temmePhi θ - θ ^ 2 / 2)))
        = (Real.exp 1 / a) ^ a * (Real.sqrt (2 * a / Real.pi) / Real.sqrt (2 * Real.pi * a)) *
            (Real.exp (-a * θ ^ 2 / 2) * Real.exp (-a * (temmePhi θ - θ ^ 2 / 2))) := by ring
      _ = (Real.exp 1 / a) ^ a / Real.pi * Real.exp (-a * temmePhi θ) := by
          rw [hsqrt, hexp, ← div_eq_mul_inv]
  rw [heq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul]
  exact integral_exp_neg_temmePhi ha

end Real
