module

public import PaperLib.Analysis.SpecialFunctions.ComplexErfi
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Complex Sectorial Watson's Lemma and Sectorial Asymptotics of `Complex.erfi`

This module develops the half-line complex Laplace integral `Asymptotics.complexLaplaceTransform`,
proves its abscissa-of-convergence monotonicity, automatic local integrability on bounded right
intervals, and exponential tail bounds under standard Lean axioms, evaluates the complex Euler
Gamma Laplace integral on the open right half-plane `{ζ : ℂ | 0 < ζ.re}` via analytic
continuation, establishes the complex sectorial generalized Watson's lemma for complex
branch-point exponents uniformly in closed subsectors `|arg ζ| ≤ π / 2 - δ` (`0 < δ ≤ π / 2`),
and deduces the all-orders large-`|z|` asymptotic expansion of `Complex.erfi` in
`0 < z.re ∧ |arg z| ≤ π / 4 - δ` (`0 < δ ≤ π / 4`) together with a Stokes-line sharpness witness
along `t ↦ t * (1 + 2 * I)` beyond `|arg z| = π / 4`.

## References

* A. Erdélyi, *General asymptotic expansions of Laplace integrals*, Arch. Rational Mech. Anal. 7
  (1961), 1–20.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974 (reprinted AK Peters /
  CRC Press, 1997), Ch. 4, §3.
* R. Wong, *Asymptotic Approximations of Integrals*, Academic Press, 1989 (reprinted SIAM, 2001),
  Ch. I, §5.

## Main declarations

* `Asymptotics.complexLaplaceTransform`, `Asymptotics.complexLaplaceTransform_def`,
  `Asymptotics.complexLaplaceTransform_apply`, `Asymptotics.complexLaplaceTransform_zero_left`,
  `Asymptotics.complexLaplaceTransform_zero`, `Asymptotics.complexLaplaceTransform_const_mul`:
  definition and basic algebraic API of the half-line complex Laplace integral.
* `Asymptotics.integrableOn_mul_cexp_neg_of_re_le`,
  `Asymptotics.integrableOn_Ioc_of_integrableOn_mul_cexp_neg`,
  `Asymptotics.norm_setIntegral_Ioi_mul_cexp_neg_le`: abscissa monotonicity, automatic local
  integrability on `(0, η]`, and exponential tail bounds on `(η, ∞)`.
* `Asymptotics.integrableOn_Ioi_cpow_mul_exp_neg`, `Asymptotics.integral_Ioi_cpow_mul_exp_neg`,
  `Asymptotics.complexLaplaceTransform_cpow_sub_one`: integrability and exact evaluation
  `∫_{0}^{∞} x^{β - 1} e^{-ζ x} dx = Γ(β) ζ^{-β}` for `0 < β.re` and `0 < ζ.re`.
* `Asymptotics.filter_neBot_watson_sector`, `Asymptotics.complex_watson_lemma`: non-triviality of
  the sectorial cobounded filter and complex sectorial generalized Watson's lemma.
* `Complex.erfi_eq_complexLaplaceTransform_sq`, `Complex.filter_neBot_erfi_sector`,
  `Complex.isLittleO_erfi_sector_asymp`, `Complex.isEquivalent_erfi_sector`: exact Laplace
  representation and sectorial asymptotic expansion of `Complex.erfi` for `|arg z| ≤ π / 4 - δ`.
* `Complex.tendsto_erfi_mul_one_add_two_I`, `Complex.not_isLittleO_erfi_ray_one_add_two_I`:
  Stokes-phenomenon limit `I` and failure of the positive-real asymptotic expansion along the ray
  `t ↦ t * (1 + 2 * I)` in `π / 4 < |arg z| < π / 2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics BigOperators Nat Topology

namespace Asymptotics

/-! ### 1. Half-line complex Laplace integral and abscissa monotonicity -/

/-- The half-line complex Laplace integral
`∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-ζ * (x : ℂ))`. -/
@[expose] def complexLaplaceTransform (f : ℝ → ℂ) (ζ : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-ζ * (x : ℂ))

/-- Function-level defining formula for `Asymptotics.complexLaplaceTransform`. -/
theorem complexLaplaceTransform_def (f : ℝ → ℂ) :
    complexLaplaceTransform f =
      fun ζ : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-ζ * (x : ℂ)) := rfl

/-- Pointwise evaluation formula for `Asymptotics.complexLaplaceTransform`. -/
theorem complexLaplaceTransform_apply (f : ℝ → ℂ) (ζ : ℂ) :
    complexLaplaceTransform f ζ =
      ∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-ζ * (x : ℂ)) := rfl

/-- `Asymptotics.complexLaplaceTransform` of the zero function vanishes identically. -/
@[simp, grind =]
theorem complexLaplaceTransform_zero_left (ζ : ℂ) : complexLaplaceTransform 0 ζ = 0 := by
  simp [complexLaplaceTransform]

/-- At `ζ = 0`, `Asymptotics.complexLaplaceTransform` reduces to `∫ x in Set.Ioi (0 : ℝ), f x`. -/
@[simp, grind =]
theorem complexLaplaceTransform_zero (f : ℝ → ℂ) :
    complexLaplaceTransform f 0 = ∫ x in Set.Ioi (0 : ℝ), f x := by
  simp [complexLaplaceTransform]

/-- Scalar-multiplication linearity of `Asymptotics.complexLaplaceTransform`. -/
@[simp]
theorem complexLaplaceTransform_const_mul (c : ℂ) (f : ℝ → ℂ) (ζ : ℂ) :
    complexLaplaceTransform (fun x ↦ c * f x) ζ = c * complexLaplaceTransform f ζ := by
  simp only [complexLaplaceTransform, mul_assoc, integral_const_mul]

private lemma norm_cexp_neg_mul_ofReal (ζ : ℂ) (x : ℝ) :
    ‖Complex.exp (-ζ * (x : ℂ))‖ = Real.exp (-ζ.re * x) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

private lemma cexp_shift_mul_eq (f : ℝ → ℂ) (ζ₀ ζ : ℂ) (x : ℝ) :
    f x * Complex.exp (-ζ * (x : ℂ)) =
      Complex.exp (-(ζ - ζ₀) * (x : ℂ)) * (f x * Complex.exp (-ζ₀ * (x : ℂ))) := by
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring

/-- Abscissa monotonicity for complex Laplace integrals: if `x ↦ f x * exp (-ζ₀ * x)` is Bochner
integrable on `(0, ∞)` and `ζ₀.re ≤ ζ.re`, then `x ↦ f x * exp (-ζ * x)` is Bochner integrable on
`(0, ∞)`. -/
theorem integrableOn_mul_cexp_neg_of_re_le {f : ℝ → ℂ} {ζ₀ ζ : ℂ}
    (hint : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-ζ₀ * (x : ℂ))) (Set.Ioi 0))
    (hζ : ζ₀.re ≤ ζ.re) :
    IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-ζ * (x : ℂ))) (Set.Ioi 0) := by
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (-(ζ - ζ₀) * (x : ℂ)) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ f x * Complex.exp (-ζ * (x : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    simp_rw [cexp_shift_mul_eq f ζ₀ ζ]
    exact hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable
  refine hint.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [cexp_shift_mul_eq f ζ₀ ζ x, norm_mul, norm_cexp_neg_mul_ofReal]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr
      (by rw [Complex.sub_re]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le))

/-- Automatic local integrability on bounded right intervals `(0, η]`: if
`x ↦ f x * exp (-ζ₀ * x)` is Bochner integrable on `(0, ∞)`, then `f` itself is Bochner integrable
on `(0, η]` for every `η : ℝ`. -/
theorem integrableOn_Ioc_of_integrableOn_mul_cexp_neg {f : ℝ → ℂ} {ζ₀ : ℂ}
    (hint : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-ζ₀ * (x : ℂ))) (Set.Ioi 0))
    (η : ℝ) : IntegrableOn f (Set.Ioc 0 η) := by
  rcases le_or_gt η 0 with hη | hη
  · rw [Set.Ioc_eq_empty_of_le hη]; exact integrableOn_empty
  have hint_sub : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-ζ₀ * (x : ℂ))) (Set.Ioc 0 η) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (ζ₀ * (x : ℂ)) := by fun_prop
  have hident : ∀ x : ℝ, f x = Complex.exp (ζ₀ * (x : ℂ)) * (f x * Complex.exp (-ζ₀ * (x : ℂ))) :=
    fun x ↦ by
      rw [mul_left_comm, ← Complex.exp_add, show ζ₀ * (x : ℂ) + -ζ₀ * (x : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one]
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 η)) := by
    rw [funext hident]; exact hcont.aestronglyMeasurable.mul hint_sub.aestronglyMeasurable
  refine (hint_sub.norm.const_mul (Real.exp (|ζ₀.re| * η))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  conv_lhs => rw [hident x, norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (norm_nonneg (f x * Complex.exp (-ζ₀ * (x : ℂ))))
  have hre : (ζ₀ * (x : ℂ)).re = ζ₀.re * x := by simp [Complex.mul_re]
  rw [hre]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) hx.1.le).trans
    (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _))

/-- Exponential tail bound on `(η, ∞)` (`0 ≤ η`) when `ζ₀.re ≤ ζ.re`: factoring out
`exp (-(ζ - ζ₀) * x)` bounds the tail integral by `exp (-(ζ.re - ζ₀.re) * η)` times the global
weighted `L¹` norm at `ζ₀`. -/
theorem norm_setIntegral_Ioi_mul_cexp_neg_le {f : ℝ → ℂ} {ζ₀ ζ : ℂ} {η : ℝ}
    (hint : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-ζ₀ * (x : ℂ))) (Set.Ioi 0))
    (hη : 0 ≤ η) (hζ : ζ₀.re ≤ ζ.re) :
    ‖∫ x in Set.Ioi η, f x * Complex.exp (-ζ * (x : ℂ))‖ ≤
      Real.exp (-(ζ.re - ζ₀.re) * η) *
        ∫ x in Set.Ioi (0 : ℝ), ‖f x * Complex.exp (-ζ₀ * (x : ℂ))‖ := by
  have hsub : Set.Ioi η ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hη
  have hint_tail : Integrable
      (fun x : ℝ ↦ Real.exp (-(ζ.re - ζ₀.re) * η) * ‖f x * Complex.exp (-ζ₀ * (x : ℂ))‖)
      (volume.restrict (Set.Ioi η)) :=
    (hint.mono_set hsub).norm.const_mul _
  calc
    ‖∫ x in Set.Ioi η, f x * Complex.exp (-ζ * (x : ℂ))‖
        ≤ ∫ x in Set.Ioi η,
            Real.exp (-(ζ.re - ζ₀.re) * η) * ‖f x * Complex.exp (-ζ₀ * (x : ℂ))‖ := by
          refine norm_integral_le_of_norm_le hint_tail ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [cexp_shift_mul_eq f ζ₀ ζ x, norm_mul, norm_cexp_neg_mul_ofReal, Complex.sub_re]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hx])) (norm_nonneg _)
    _ = Real.exp (-(ζ.re - ζ₀.re) * η) *
          ∫ x in Set.Ioi η, ‖f x * Complex.exp (-ζ₀ * (x : ℂ))‖ := integral_const_mul _ _
    _ ≤ Real.exp (-(ζ.re - ζ₀.re) * η) *
          ∫ x in Set.Ioi (0 : ℝ), ‖f x * Complex.exp (-ζ₀ * (x : ℂ))‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hint.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hsub.eventuallySubset) (Real.exp_nonneg _)

/-! ### 2. Exact complex Euler Gamma Laplace integral on the open right half-plane -/

private lemma continuousOn_Ioi_ofReal_cpow (w : ℂ) :
    ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ w) (Set.Ioi 0) := by
  have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono fun x (hx : 0 < x) ↦ hx.ne'
  have hexp : Continuous fun z : ℂ ↦ Complex.exp (z * w) := by fun_prop
  refine ContinuousOn.congr
    (hexp.comp_continuousOn (Complex.continuous_ofReal.comp_continuousOn hlog)) ?_
  intro x (hx : 0 < x)
  dsimp only [Function.comp_def]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]

/-- Bochner integrability of the complex Euler Gamma Laplace integrand `x^{β - 1} exp (-ζ * x)` on
`(0, ∞)` whenever `0 < β.re` and `0 < ζ.re`. -/
theorem integrableOn_Ioi_cpow_mul_exp_neg {β ζ : ℂ} (hβ : 0 < β.re) (hζ : 0 < ζ.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (β - 1) * Complex.exp (-ζ * (x : ℂ))) (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ (x : ℂ) ^ (β - 1) * Complex.exp (-ζ * (x : ℂ))) (Set.Ioi 0) :=
    (continuousOn_Ioi_ofReal_cpow (β - 1)).mul (by fun_prop)
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hβ hζ).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re,
    norm_cexp_neg_mul_ofReal, neg_mul]

private lemma integral_Ioi_cpow_mul_exp_neg_ofReal {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (β - 1) * Complex.exp (-(r : ℂ) * (x : ℂ))) =
      Complex.Gamma β * (r : ℂ) ^ (-β) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (β - 1) * Complex.exp (-(u : ℂ))
  have hg_int : ∫ u in Set.Ioi (0 : ℝ), g u = Complex.Gamma β := by
    rw [Complex.Gamma_eq_integral hβ, Complex.GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      simp [g, Complex.ofReal_exp, mul_comm]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi g 0 hr
  rw [mul_zero, hg_int, Complex.real_smul, Complex.ofReal_inv] at hcomp
  have hrew : (∫ x in Set.Ioi (0 : ℝ), g (r * x)) =
      (r : ℂ) ^ (β - 1) *
        ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (β - 1) * Complex.exp (-(r : ℂ) * (x : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    dsimp only [g]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le hx.le]
    ring_nf
  rw [hrew] at hcomp
  calc
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (β - 1) * Complex.exp (-(r : ℂ) * (x : ℂ)))
        = (r : ℂ) ^ (1 - β) * ((r : ℂ) ^ (β - 1) *
            ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (β - 1) * Complex.exp (-(r : ℂ) * (x : ℂ))) := by
          rw [← mul_assoc, ← Complex.cpow_add _ _ hr0, show (1 - β) + (β - 1) = 0 by ring,
            Complex.cpow_zero, one_mul]
    _ = (r : ℂ) ^ (1 - β) * ((r : ℂ)⁻¹ * Complex.Gamma β) := by rw [hcomp]
    _ = Complex.Gamma β * ((r : ℂ) ^ (1 - β) * (r : ℂ) ^ (-1 : ℂ)) := by
          rw [Complex.cpow_neg_one]; ring
    _ = Complex.Gamma β * (r : ℂ) ^ (-β) := by
          rw [← Complex.cpow_add _ _ hr0, show (1 - β) + (-1 : ℂ) = -β by ring]

private lemma differentiableOn_integral_Ioi_cpow_mul_exp_neg {β : ℂ} (hβ : 0 < β.re) :
    DifferentiableOn ℂ
      (fun ζ : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (β - 1) * Complex.exp (-ζ * (x : ℂ)))
      {ζ : ℂ | 0 < ζ.re} := by
  intro ζ₀ (hζ₀_pos : 0 < ζ₀.re)
  let r₀ : ℝ := ζ₀.re / 2
  have hr₀ : 0 < r₀ := half_pos hζ₀_pos
  have hball_re : ∀ ζ ∈ Metric.ball ζ₀ r₀, r₀ ≤ ζ.re := fun ζ hζ ↦ by
    have hdist : |ζ.re - ζ₀.re| < r₀ := (Complex.abs_re_le_norm (ζ - ζ₀)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hζ)
    dsimp only [r₀] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
  let F : ℂ → ℝ → ℂ := fun ζ x ↦ (x : ℂ) ^ (β - 1) * Complex.exp (-ζ * (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun ζ x ↦ -(x : ℂ) * ((x : ℂ) ^ (β - 1) * Complex.exp (-ζ * (x : ℂ)))
  let bound : ℝ → ℝ := fun x ↦ x ^ ((β.re + 1) - 1) * Real.exp (-(r₀ * x))
  have hF_meas : ∀ᶠ ζ in 𝓝 ζ₀, AEStronglyMeasurable (F ζ) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds ζ₀ hr₀] with ζ hζ
    exact (integrableOn_Ioi_cpow_mul_exp_neg hβ
      (hr₀.trans_le (hball_re ζ hζ))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' ζ₀) (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ -(x : ℂ)).aestronglyMeasurable.mul
      (integrableOn_Ioi_cpow_mul_exp_neg hβ hζ₀_pos).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
      ∀ ζ ∈ Metric.ball ζ₀ r₀, ‖F' ζ x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx ζ hζ
    dsimp only [F', bound]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re,
      norm_cexp_neg_mul_ofReal, ← mul_assoc]
    have hxpow : x * x ^ (β.re - 1) = x ^ ((β.re + 1) - 1) := by
      calc x * x ^ (β.re - 1) = x ^ (1 : ℝ) * x ^ (β.re - 1) := by rw [Real.rpow_one]
        _ = x ^ ((β.re + 1) - 1) := by rw [← Real.rpow_add hx]; ring_nf
    rw [hxpow]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by have := hball_re ζ hζ; nlinarith [hx.le]))
      (Real.rpow_nonneg hx.le _)
  have h_diff : ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
      ∀ ζ ∈ Metric.ball ζ₀ r₀, HasDerivAt (F · x) (F' ζ x) ζ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ ζ _
    have hlin : HasDerivAt (fun w : ℂ ↦ -w * (x : ℂ)) (-(x : ℂ)) ζ := by
      simpa using (hasDerivAt_id ζ).neg.mul_const (x : ℂ)
    exact ((hlin.cexp).const_mul ((x : ℂ) ^ (β - 1))).congr_deriv (by dsimp only [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ₀ hr₀) hF_meas
    (integrableOn_Ioi_cpow_mul_exp_neg hβ hζ₀_pos) hF'_meas h_bound
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hr₀)
    h_diff).2.differentiableAt.differentiableWithinAt

/-- Exact complex Euler Gamma Laplace integral on the open right half-plane: for `0 < β.re` and
`0 < ζ.re`, `∫_{0}^{∞} x^{β - 1} exp (-ζ * x) dx = Γ(β) * ζ^{-β}`. -/
theorem integral_Ioi_cpow_mul_exp_neg {β ζ : ℂ} (hβ : 0 < β.re) (hζ : 0 < ζ.re) :
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (β - 1) * Complex.exp (-ζ * (x : ℂ))) =
      Complex.Gamma β * ζ ^ (-β) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_
    change 0 < (a • z₁ + b • z₂).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hz₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hz₁) (mul_nonneg hb (le_of_lt hz₂))
  have hLHS : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (β - 1) * Complex.exp (-w * (x : ℂ))) U :=
    (differentiableOn_integral_Ioi_cpow_mul_exp_neg hβ).analyticOnNhd hU_open
  have hRHS : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.Gamma β * w ^ (-β)) U :=
    (DifferentiableOn.analyticOnNhd (fun w hw ↦
      ((differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).const_mul
        (Complex.Gamma β)).differentiableWithinAt) hU_open)
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (β - 1) * Complex.exp (-w * (x : ℂ))) =
        Complex.Gamma β * w ^ (-β) := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htend_nhds : Tendsto seq atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp hreal
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend_nhds, Filter.Eventually.of_forall fun n ↦ by
        simp only [seq, Set.mem_compl_iff, Set.mem_singleton_iff, ← Complex.ofReal_one,
          Complex.ofReal_inj]
        exact ne_of_gt (lt_add_of_pos_right 1 (by positivity))⟩
    exact htend.frequently (Filter.Frequently.of_forall fun n ↦
      integral_Ioi_cpow_mul_exp_neg_ofReal hβ (by positivity))
  exact hLHS.eqOn_of_preconnected_of_frequently_eq hRHS hU_conn (by simp [U]) hfreq hζ

/-- `Asymptotics.complexLaplaceTransform` evaluation on pure complex power kernels `x^{β - 1}` for
`0 < β.re` and `0 < ζ.re`. -/
theorem complexLaplaceTransform_cpow_sub_one {β ζ : ℂ} (hβ : 0 < β.re) (hζ : 0 < ζ.re) :
    complexLaplaceTransform (fun x : ℝ ↦ (x : ℂ) ^ (β - 1)) ζ =
      Complex.Gamma β * ζ ^ (-β) :=
  integral_Ioi_cpow_mul_exp_neg hβ hζ

/-! ### 3. Complex sectorial generalized Watson's lemma -/

/-- Non-vacuity (`Filter.NeBot`) of the closed sectorial cobounded filter
`{ζ : ℂ | |ζ.arg| ≤ π / 2 - δ} ⊓ Bornology.cobounded ℂ` for every `δ ≤ π / 2`. -/
theorem filter_neBot_watson_sector {δ : ℝ} (hδ_le : δ ≤ Real.pi / 2) :
    (Filter.principal {ζ : ℂ | |ζ.arg| ≤ Real.pi / 2 - δ} ⊓ Bornology.cobounded ℂ).NeBot := by
  have htend_cob : Tendsto (fun t : ℝ ↦ (t : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [Complex.norm_real, Real.norm_of_nonneg ht]
  have htend_prin : Tendsto (fun t : ℝ ↦ (t : ℂ)) atTop
      (Filter.principal {ζ : ℂ | |ζ.arg| ≤ Real.pi / 2 - δ}) := by
    rw [tendsto_principal]
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Complex.arg_ofReal_of_nonneg ht.le, abs_zero]
    linarith
  exact Filter.neBot_of_le (tendsto_inf.mpr ⟨htend_prin, htend_cob⟩)

private lemma re_ge_norm_mul_sin_of_abs_arg_le {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi / 2)
    {ζ : ℂ} (harg : |ζ.arg| ≤ Real.pi / 2 - δ) :
    ‖ζ‖ * Real.sin δ ≤ ζ.re := by
  rw [← Complex.norm_mul_cos_arg ζ, ← Real.cos_abs ζ.arg, ← Real.cos_pi_div_two_sub δ]
  exact mul_le_mul_of_nonneg_left (Real.antitoneOn_cos
    ⟨abs_nonneg _, harg.trans (by linarith [Real.pi_pos])⟩
    ⟨by linarith, by linarith [Real.pi_pos]⟩ harg) (norm_nonneg ζ)

private lemma norm_cpow_neg_lower_bound {w ζ : ℂ} (hζ0 : ζ ≠ 0) (harg : |ζ.arg| ≤ Real.pi / 2) :
    Real.exp (-(Real.pi / 2) * |w.im|) * ‖ζ‖ ^ (-w.re) ≤ ‖ζ ^ (-w)‖ := by
  rw [Complex.norm_cpow_of_ne_zero hζ0 (-w), Complex.neg_re, Complex.neg_im, mul_neg,
    Real.exp_neg, div_inv_eq_mul, mul_comm (‖ζ‖ ^ (-w.re))]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg ζ) _)
  have hprod : |ζ.arg * w.im| ≤ Real.pi / 2 * |w.im| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right harg (abs_nonneg _)
  linarith [(abs_le.mp hprod).1]

private lemma re_pos_of_le_N {N : ℕ} {β : ℕ → ℂ} (hβ0 : 0 < (β 0).re)
    (hβ_mono : ∀ n < N, (β n).re < (β (n + 1)).re) : ∀ k ≤ N, 0 < (β k).re := by
  intro k hk
  induction k with
  | zero => exact hβ0
  | succ m ih => exact (ih (Nat.le_of_succ_le hk)).trans (hβ_mono m (Nat.lt_of_succ_le hk))

/-- **Complex sectorial generalized Watson's lemma**: if `x ↦ f x * exp (-ζ₀ * x)` is Bochner
integrable on `(0, ∞)`, `0 < (β 0).re`, `(β n).re` is strictly increasing for `n < N`, and
`f x - ∑_{n=0}^{N} a_n x^{β_n - 1} = o(x^{β_N - 1})` as `x → 0⁺`, then uniformly in the closed
subsector `|arg ζ| ≤ π / 2 - δ` (`0 < δ ≤ π / 2`) as `‖ζ‖ → ∞`,
`complexLaplaceTransform f ζ - ∑_{n=0}^{N} a_n Γ(β_n) ζ^{-β_n} = o(ζ^{-β_N})`. -/
theorem complex_watson_lemma {f : ℝ → ℂ} {ζ₀ : ℂ} {N : ℕ} {a β : ℕ → ℂ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi / 2)
    (hint : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-ζ₀ * (x : ℂ))) (Set.Ioi 0))
    (hβ0 : 0 < (β 0).re) (hβ_mono : ∀ n < N, (β n).re < (β (n + 1)).re)
    (hf : (fun x : ℝ ↦ f x - ∑ n ∈ Finset.range (N + 1), a n * (x : ℂ) ^ (β n - 1))
      =o[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ (x : ℂ) ^ (β N - 1))) :
    (fun ζ : ℂ ↦
      complexLaplaceTransform f ζ -
        ∑ n ∈ Finset.range (N + 1), a n * Complex.Gamma (β n) * ζ ^ (-β n))
      =o[Filter.principal {ζ : ℂ | |ζ.arg| ≤ Real.pi / 2 - δ} ⊓ Bornology.cobounded ℂ]
      (fun ζ : ℂ ↦ ζ ^ (-β N)) := by
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  have hβ_pos : ∀ k ≤ N, 0 < (β k).re := re_pos_of_le_N hβ0 hβ_mono
  have hβN : 0 < (β N).re := hβ_pos N le_rfl
  have hΓN : 0 < Real.Gamma (β N).re := Real.Gamma_pos_of_pos hβN
  let c₀ : ℝ := Real.exp (-(Real.pi / 2) * |(β N).im|)
  have hc₀ : 0 < c₀ := Real.exp_pos _
  let K : ℝ := (Real.sin δ) ^ (-(β N).re) / c₀
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos hsin _) hc₀
  let R_rem : ℝ → ℂ := fun x ↦ f x - ∑ n ∈ Finset.range (N + 1), a n * (x : ℂ) ^ (β n - 1)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let ε' : ℝ := (c / 2) / (Real.Gamma (β N).re * K)
  have hε' : 0 < ε' := div_pos (half_pos hc) (mul_pos hΓN hK)
  obtain ⟨r_nhd, hr_nhd, hball_rem⟩ := Metric.mem_nhdsWithin_iff.mp (hf.bound hε')
  let η : ℝ := r_nhd / 2
  have hη : 0 < η := half_pos hr_nhd
  have hR_bound : ∀ x ∈ Set.Ioc 0 η, ‖R_rem x‖ ≤ ε' * x ^ ((β N).re - 1) := fun x hx ↦ by
    have hmem : x ∈ Metric.ball (0 : ℝ) r_nhd ∩ Set.Ioi 0 :=
      ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
        dsimp [η] at hx; linarith [hx.2], hx.1⟩
    simpa [R_rem, Complex.norm_cpow_eq_rpow_re_of_pos hx.1] using hball_rem hmem
  let M_tail : ℝ :=
    (∫ x in Set.Ioi (0 : ℝ), ‖f x * Complex.exp (-ζ₀ * (x : ℂ))‖) +
      ∑ n ∈ Finset.range (N + 1),
        ∫ x in Set.Ioi (0 : ℝ),
          ‖(a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-(1 : ℂ) * (x : ℂ))‖
  let κ : ℝ := Real.sin δ / 2 * η
  have hκ : 0 < κ := mul_pos (half_pos hsin) hη
  have htend_exp : Tendsto (fun r : ℝ ↦ (M_tail + 1) * (r ^ (β N).re * Real.exp (-κ * r)))
      atTop (𝓝 0) := by
    simpa using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β N).re κ hκ).const_mul (M_tail + 1)
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
    (htend_exp.eventually (gt_mem_nhds (mul_pos (half_pos hc) hc₀)))
  let R_min : ℝ := max (max (2 * (|ζ₀.re| + 1) / Real.sin δ) (4 / Real.sin δ)) (max R₂ 1)
  have hprin : {ζ : ℂ | |ζ.arg| ≤ Real.pi / 2 - δ} ∈
      Filter.principal {ζ : ℂ | |ζ.arg| ≤ Real.pi / 2 - δ} := Filter.mem_principal_self _
  have hcob : {ζ : ℂ | R_min ≤ ‖ζ‖} ∈ Bornology.cobounded ℂ := eventually_cobounded_le_norm R_min
  filter_upwards [Filter.inter_mem_inf hprin hcob] with ζ ⟨harg, hnorm⟩
  have hnorm1 : 1 ≤ ‖ζ‖ := (le_max_right R₂ 1).trans ((le_max_right _ _).trans hnorm)
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hnorm1)
  have hre_sin : ‖ζ‖ * Real.sin δ ≤ ζ.re := re_ge_norm_mul_sin_of_abs_arg_le hδ_pos hδ_le harg
  have hζ_pos : 0 < ζ.re := (mul_pos (zero_lt_one.trans_le hnorm1) hsin).trans_le hre_sin
  have hre_half_ζ₀ : Real.sin δ / 2 * ‖ζ‖ ≤ ζ.re - ζ₀.re := by
    have hmul : 2 * (|ζ₀.re| + 1) ≤ ‖ζ‖ * Real.sin δ :=
      (div_le_iff₀ hsin).mp ((le_max_left _ _).trans ((le_max_left _ _).trans hnorm))
    linarith [le_abs_self ζ₀.re]
  have hre_half_one : Real.sin δ / 2 * ‖ζ‖ ≤ ζ.re - (1 : ℂ).re := by
    have hmul : 4 ≤ ‖ζ‖ * Real.sin δ :=
      (div_le_iff₀ hsin).mp ((le_max_right _ _).trans ((le_max_left _ _).trans hnorm))
    simp only [Complex.one_re]; linarith
  have hζ₀_le : ζ₀.re ≤ ζ.re := by linarith [mul_nonneg (half_pos hsin).le (norm_nonneg ζ)]
  have hone_le : (1 : ℂ).re ≤ ζ.re := by linarith [mul_nonneg (half_pos hsin).le (norm_nonneg ζ)]
  have hint_f := integrableOn_mul_cexp_neg_of_re_le hint hζ₀_le
  have hint_term : ∀ n ∈ Finset.range (N + 1),
      IntegrableOn (fun x : ℝ ↦ (a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-ζ * (x : ℂ)))
        (Set.Ioi 0) := fun n hn ↦ by
    simp only [mul_assoc]
    exact (integrableOn_Ioi_cpow_mul_exp_neg
      (hβ_pos n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))) hζ_pos).const_mul (a n)
  have hIoi_split : Set.Ioi (0 : ℝ) = Set.Ioc 0 η ∪ Set.Ioi η :=
    (Set.Ioc_union_Ioi_eq_Ioi hη.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) η) (Set.Ioi η) := Set.Ioc_disjoint_Ioi le_rfl
  have hf_split : complexLaplaceTransform f ζ =
      (∫ x in Set.Ioc 0 η, f x * Complex.exp (-ζ * (x : ℂ))) +
        ∫ x in Set.Ioi η, f x * Complex.exp (-ζ * (x : ℂ)) := by
    rw [complexLaplaceTransform_apply, hIoi_split, setIntegral_union hdisj measurableSet_Ioi
      (hint_f.mono_set Set.Ioc_subset_Ioi_self) (hint_f.mono_set (Set.Ioi_subset_Ioi hη.le))]
  have hterm_split : ∀ n ∈ Finset.range (N + 1),
      a n * Complex.Gamma (β n) * ζ ^ (-β n) =
        (∫ x in Set.Ioc 0 η, (a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-ζ * (x : ℂ))) +
          ∫ x in Set.Ioi η, (a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-ζ * (x : ℂ)) :=
    fun n hn ↦ by
      have hβn := hβ_pos n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      rw [mul_assoc (a n), ← integral_Ioi_cpow_mul_exp_neg hβn hζ_pos, ← integral_const_mul]
      simp_rw [← mul_assoc]
      rw [hIoi_split, setIntegral_union hdisj measurableSet_Ioi
        ((hint_term n hn).mono_set Set.Ioc_subset_Ioi_self)
        ((hint_term n hn).mono_set (Set.Ioi_subset_Ioi hη.le))]
  have hdecomp : complexLaplaceTransform f ζ -
      ∑ n ∈ Finset.range (N + 1), a n * Complex.Gamma (β n) * ζ ^ (-β n) =
      (∫ x in Set.Ioc 0 η, R_rem x * Complex.exp (-ζ * (x : ℂ))) +
        ((∫ x in Set.Ioi η, f x * Complex.exp (-ζ * (x : ℂ))) -
          ∑ n ∈ Finset.range (N + 1),
            ∫ x in Set.Ioi η, (a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-ζ * (x : ℂ))) := by
    rw [hf_split, Finset.sum_congr rfl hterm_split, Finset.sum_add_distrib]
    have hhead : (∫ x in Set.Ioc 0 η, f x * Complex.exp (-ζ * (x : ℂ))) -
        ∑ n ∈ Finset.range (N + 1),
          ∫ x in Set.Ioc 0 η, (a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-ζ * (x : ℂ)) =
        ∫ x in Set.Ioc 0 η, R_rem x * Complex.exp (-ζ * (x : ℂ)) := by
      rw [← integral_finsetSum _ (fun n hn ↦ (hint_term n hn).mono_set Set.Ioc_subset_Ioi_self),
        ← integral_sub (hint_f.mono_set Set.Ioc_subset_Ioi_self)
          (integrable_finsetSum _ fun n hn ↦ (hint_term n hn).mono_set Set.Ioc_subset_Ioi_self)]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
        simp [R_rem, sub_mul, Finset.sum_mul]
    rw [← hhead]; ring
  have hcpow_low : c₀ * ‖ζ‖ ^ (-(β N).re) ≤ ‖ζ ^ (-β N)‖ :=
    norm_cpow_neg_lower_bound hζ0 (harg.trans (by linarith))
  have hhead_est : ‖∫ x in Set.Ioc 0 η, R_rem x * Complex.exp (-ζ * (x : ℂ))‖ ≤
      (c / 2) * ‖ζ ^ (-β N)‖ := by
    have hdom_Ioi : IntegrableOn
        (fun x : ℝ ↦ ε' * (x ^ ((β N).re - 1) * Real.exp (-(ζ.re * x)))) (Set.Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hβN hζ_pos).const_mul ε'
    calc
      ‖∫ x in Set.Ioc 0 η, R_rem x * Complex.exp (-ζ * (x : ℂ))‖
          ≤ ∫ x in Set.Ioc 0 η, ε' * (x ^ ((β N).re - 1) * Real.exp (-(ζ.re * x))) := by
            refine norm_integral_le_of_norm_le (hdom_Ioi.mono_set Set.Ioc_subset_Ioi_self) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            rw [norm_mul, norm_cexp_neg_mul_ofReal, neg_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hR_bound x hx) (Real.exp_nonneg _)
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), ε' * (x ^ ((β N).re - 1) * Real.exp (-(ζ.re * x))) := by
            refine setIntegral_mono_set hdom_Ioi ?_ Set.Ioc_subset_Ioi_self.eventuallySubset
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact mul_nonneg hε'.le (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))
      _ = ε' * (Real.Gamma (β N).re * (ζ.re) ^ (-(β N).re)) := by
            rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hβN hζ_pos, one_div,
              Real.inv_rpow hζ_pos.le, ← Real.rpow_neg hζ_pos.le, mul_comm ((ζ.re) ^ _)]
      _ ≤ ε' * (Real.Gamma (β N).re * (K * ‖ζ ^ (-β N)‖)) := by
            gcongr
            calc
              (ζ.re) ^ (-(β N).re)
                  ≤ (‖ζ‖ * Real.sin δ) ^ (-(β N).re) :=
                    Real.rpow_le_rpow_of_nonpos (mul_pos (zero_lt_one.trans_le hnorm1) hsin)
                      hre_sin (by linarith)
              _ = K * (c₀ * ‖ζ‖ ^ (-(β N).re)) := by
                    rw [Real.mul_rpow (norm_nonneg ζ) hsin.le]
                    dsimp only [K]; field_simp [hc₀.ne']
              _ ≤ K * ‖ζ ^ (-β N)‖ := mul_le_mul_of_nonneg_left hcpow_low hK.le
      _ = (c / 2) * ‖ζ ^ (-β N)‖ := by dsimp only [ε']; field_simp [hΓN.ne', hK.ne']
  have htail_est : ‖(∫ x in Set.Ioi η, f x * Complex.exp (-ζ * (x : ℂ))) -
      ∑ n ∈ Finset.range (N + 1),
        ∫ x in Set.Ioi η, (a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-ζ * (x : ℂ))‖ ≤
      (c / 2) * ‖ζ ^ (-β N)‖ := by
    have hf_tail : ‖∫ x in Set.Ioi η, f x * Complex.exp (-ζ * (x : ℂ))‖ ≤
        Real.exp (-κ * ‖ζ‖) * ∫ x in Set.Ioi (0 : ℝ), ‖f x * Complex.exp (-ζ₀ * (x : ℂ))‖ :=
      (norm_setIntegral_Ioi_mul_cexp_neg_le hint hη.le hζ₀_le).trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by dsimp only [κ]; nlinarith [hη.le]))
          (integral_nonneg fun _ ↦ norm_nonneg _))
    have hsum_tail : ∀ n ∈ Finset.range (N + 1),
        ‖∫ x in Set.Ioi η, (a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-ζ * (x : ℂ))‖ ≤
          Real.exp (-κ * ‖ζ‖) *
            ∫ x in Set.Ioi (0 : ℝ),
              ‖(a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-(1 : ℂ) * (x : ℂ))‖ :=
      fun n hn ↦ by
        have hint1 : IntegrableOn
            (fun x : ℝ ↦ (a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-(1 : ℂ) * (x : ℂ)))
            (Set.Ioi 0) := by
          simp only [mul_assoc]
          exact (integrableOn_Ioi_cpow_mul_exp_neg
            (hβ_pos n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))) (by simp)).const_mul (a n)
        exact (norm_setIntegral_Ioi_mul_cexp_neg_le hint1 hη.le hone_le).trans
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by dsimp only [κ]; nlinarith [hη.le]))
            (integral_nonneg fun _ ↦ norm_nonneg _))
    have hcomb : ‖(∫ x in Set.Ioi η, f x * Complex.exp (-ζ * (x : ℂ))) -
        ∑ n ∈ Finset.range (N + 1),
          ∫ x in Set.Ioi η, (a n * (x : ℂ) ^ (β n - 1)) * Complex.exp (-ζ * (x : ℂ))‖ ≤
        M_tail * Real.exp (-κ * ‖ζ‖) := by
      refine ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))).trans ?_
      refine (add_le_add hf_tail (Finset.sum_le_sum hsum_tail)).trans_eq ?_
      rw [← Finset.mul_sum]; dsimp only [M_tail]; ring
    have hexp_small := hR₂ ‖ζ‖ ((le_max_left R₂ 1).trans ((le_max_right _ _).trans hnorm))
    have hnorm_pos_pow : 0 < ‖ζ‖ ^ (β N).re :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le hnorm1) _
    have hprod_le : M_tail * Real.exp (-κ * ‖ζ‖) ≤ (c / 2) * (c₀ * ‖ζ‖ ^ (-(β N).re)) := by
      rw [Real.rpow_neg (norm_nonneg ζ), ← mul_assoc, ← div_eq_mul_inv,
        le_div_iff₀ hnorm_pos_pow]
      have hM_nn : 0 ≤ M_tail := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      have hexp_nn : 0 ≤ ‖ζ‖ ^ (β N).re * Real.exp (-κ * ‖ζ‖) := by positivity
      nlinarith
    exact hcomb.trans (hprod_le.trans (mul_le_mul_of_nonneg_left hcpow_low (half_pos hc).le))
  rw [hdecomp]
  exact (norm_add_le _ _).trans ((add_le_add hhead_est htail_est).trans_eq (by ring))

end Asymptotics

/-! ### 4. Sectorial asymptotic expansion and Stokes-line sharpness for `Complex.erfi` -/

namespace Complex

/-- Exact half-line complex Laplace integral representation of `Complex.erfi`: for every `z : ℂ`,
`erfi z = (z * exp (z ^ 2) / √π) * complexLaplaceTransform (1_{(0, 1)} (1 - s)^{-1/2}) (z ^ 2)`.
-/
theorem erfi_eq_complexLaplaceTransform_sq (z : ℂ) :
    erfi z =
      (z * Complex.exp (z ^ 2) / Real.sqrt Real.pi) *
        Asymptotics.complexLaplaceTransform
          (Set.indicator (Set.Ioo (0 : ℝ) 1)
            (fun s : ℝ ↦ (((1 - s) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) (z ^ 2) := by
  rw [erfi_eq_integral_segment z, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let ψ : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s)
  have himg : ψ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, ψ]
    refine ⟨?_, fun ⟨ht0, ht1⟩ ↦ ⟨1 - t ^ 2, ⟨by nlinarith, by nlinarith⟩,
      by rw [sub_sub_cancel, Real.sqrt_sq ht0.le]⟩⟩
    rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact ⟨Real.sqrt_pos.mpr (by linarith),
      by simpa using Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - s < 1)⟩
  have hinj : Set.InjOn ψ (Set.Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    have hsq := congrArg (· ^ 2) heq
    dsimp only [ψ] at hsq
    rw [Real.sq_sqrt (by linarith [hs₁.2]), Real.sq_sqrt (by linarith [hs₂.2])] at hsq
    linarith
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (-(1 / (2 * Real.sqrt (1 - s)))) (Set.Ioo 0 1) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    exact ((hsub.sqrt (by linarith [hs.2])).congr_deriv (by ring)).hasDerivWithinAt
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    hinj (fun t : ℝ ↦ z * Complex.exp (((t : ℂ) * z) ^ 2))
  rw [himg] at hjac
  rw [hjac, Asymptotics.complexLaplaceTransform_apply]
  have hind : ∀ s : ℝ,
      Set.indicator (Set.Ioo (0 : ℝ) 1)
          (fun u : ℝ ↦ (((1 - u) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) s *
        Complex.exp (-z ^ 2 * (s : ℂ)) =
      Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun u : ℝ ↦ (((1 - u) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-z ^ 2 * (u : ℂ))) s := fun s ↦ by
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hs]
  simp_rw [hind]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 :=
    Set.inter_eq_self_of_subset_right fun _ hx ↦ hx.1
  rw [MeasureTheory.setIntegral_indicator (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)), hinter]
  have hcongr : (∫ s in Set.Ioo (0 : ℝ) 1,
      |-(1 / (2 * Real.sqrt (1 - s)))| • (z * Complex.exp (((ψ s : ℂ) * z) ^ 2))) =
      ((1 / 2 : ℂ) * z * Complex.exp (z ^ 2)) *
        ∫ s in Set.Ioo (0 : ℝ) 1,
          (((1 - s) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-z ^ 2 * (s : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hsqrt_pos : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1s
    have habs : |-(1 / (2 * Real.sqrt (1 - s)))| = (1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ) := by
      rw [abs_neg, abs_of_pos (by positivity), Real.sqrt_eq_rpow,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1s.le]; ring
    have hexp_sq : (((ψ s : ℂ) * z) ^ 2) = z ^ 2 + (-z ^ 2 * (s : ℂ)) := by
      dsimp only [ψ]
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt h1s.le, Complex.ofReal_sub,
        Complex.ofReal_one]; ring
    rw [habs, Complex.real_smul, Complex.ofReal_mul, hexp_sq, Complex.exp_add]
    push_cast; ring
  rw [hcongr]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  field_simp [hpi]

private lemma choose_half_add_sub_one (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n = (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep : ((m : ℝ) + 1) * Ring.choose ((1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) =
        ((m : ℝ) + 1 / 2) * Ring.choose ((1 / 2 : ℝ) + (m : ℝ) - 1) m := by
      have hp1 := Ring.descPochhammer_eq_factorial_smul_choose
        ((1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) - 1) (m + 1)
      have hp0 := Ring.descPochhammer_eq_factorial_smul_choose ((1 / 2 : ℝ) + (m : ℝ) - 1) m
      rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul] at hp1
      rw [nsmul_eq_mul] at hp0
      have hpoch : (descPochhammer ℤ (m + 1)).smeval ((1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) - 1) =
          ((m : ℝ) + 1 / 2) * (descPochhammer ℤ m).smeval ((1 / 2 : ℝ) + (m : ℝ) - 1) := by
        rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer,
          Polynomial.descPochhammer_smeval_eq_ascPochhammer,
          show (1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) + 1 = 1 / 2 by ring,
          show (1 / 2 : ℝ) + (m : ℝ) - 1 - (m : ℝ) + 1 = 1 / 2 by ring,
          Polynomial.ascPochhammer_smeval_eq_eval, Polynomial.ascPochhammer_smeval_eq_eval,
          ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_natCast]
        ring
      rw [hp1, hp0] at hpoch
      push_cast at hpoch ⊢
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (by linarith)
    have hrec_nat : ((m : ℝ) + 1) * ((Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) =
        ((m : ℝ) + 1 / 2) * ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) := by
      have hcb : ((m + 1 : ℕ) : ℝ) * (Nat.centralBinom (m + 1) : ℝ) =
          (2 * (2 * m + 1) * Nat.centralBinom m : ℕ) :=
        mod_cast Nat.succ_mul_centralBinom_succ m
      push_cast at hcb
      rw [mul_div_assoc', hcb, pow_succ]; ring
    rw [ih] at hstep
    exact mul_left_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0) (hstep.trans hrec_nat.symm)

private lemma centralBinom_mul_factorial_div_four_pow (k : ℕ) :
    ((Nat.centralBinom k : ℂ) / (4 : ℂ) ^ k) * (k ! : ℂ) =
      ((2 * k - 1)‼ : ℂ) / (2 : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hcb : ((m + 1 : ℕ) : ℂ) * (Nat.centralBinom (m + 1) : ℂ) =
        2 * (2 * (m : ℂ) + 1) * (Nat.centralBinom m : ℂ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hdf : (2 * (m + 1) - 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := by
      rw [show 2 * (m + 1) - 1 = (2 * m) + 1 by omega, Nat.doubleFactorial_add_one]
    rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, div_mul_eq_mul_div,
      mul_comm (Nat.centralBinom (m + 1) : ℂ), hcb, hdf, Nat.cast_mul, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h4 : (4 : ℂ) ^ (m + 1) = 4 * (4 : ℂ) ^ m := pow_succ' _ _
    have h2 : (2 : ℂ) ^ (m + 1) = 2 * (2 : ℂ) ^ m := pow_succ' _ _
    rw [h4, h2]
    have h_ih : (Nat.centralBinom m : ℂ) * (m ! : ℂ) / (4 : ℂ) ^ m =
        ((2 * m - 1)‼ : ℂ) / (2 : ℂ) ^ m := by simpa [div_mul_eq_mul_div] using ih
    calc
      2 * (2 * (m : ℂ) + 1) * (Nat.centralBinom m : ℂ) / (4 * (4 : ℂ) ^ m) * (m ! : ℂ)
          = ((2 * (m : ℂ) + 1) / 2) * ((Nat.centralBinom m : ℂ) * (m ! : ℂ) / (4 : ℂ) ^ m) := by
            field_simp; ring
      _ = ((2 * (m : ℂ) + 1) / 2) * (((2 * m - 1)‼ : ℂ) / (2 : ℂ) ^ m) := by rw [h_ih]
      _ = (2 * (m : ℂ) + 1) * ((2 * m - 1)‼ : ℂ) / (2 * (2 : ℂ) ^ m) := by field_simp

private lemma isLittleO_one_sub_rpow_neg_half (N : ℕ) :
    (fun s : ℝ ↦
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun u : ℝ ↦ (((1 - u) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) s -
        ∑ n ∈ Finset.range (N + 1),
          ((Nat.centralBinom n : ℂ) / (4 : ℂ) ^ n) * (s : ℂ) ^ (((n : ℂ) + 1) - 1))
      =o[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ (s : ℂ) ^ (((N : ℂ) + 1) - 1)) := by
  have hfps : HasFPowerSeriesAt (fun x : ℝ ↦ 1 / (1 - x) ^ (1 / 2 : ℝ))
      (.ofScalars ℝ fun n ↦ Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n) 0 :=
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasFPowerSeriesAt
  have hbigO := hfps.isBigO_sub_partialSum_pow (N + 1)
  have hlit_real : (fun x : ℝ ↦ ‖x‖ ^ (N + 1)) =o[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ N) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, ← Real.norm_eq_abs] at hx
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _), pow_succ', norm_pow]
    exact mul_le_mul_of_nonneg_right hx.le (pow_nonneg (norm_nonneg x) N)
  have hrem_nhds : (fun x : ℝ ↦
      1 / (1 - x) ^ (1 / 2 : ℝ) -
        ∑ n ∈ Finset.range (N + 1), ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n) * x ^ n)
      =o[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ N) := by
    refine (hbigO.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
      Filter.EventuallyEq.rfl).trans_isLittleO hlit_real
    simp only [zero_add, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars,
      smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.ofFn_const, List.prod_replicate, smul_eq_mul, sub_right_inj]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [choose_half_add_sub_one]
  have hrem_gt := hrem_nhds.mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [Asymptotics.isLittleO_iff] at hrem_gt ⊢
  intro c hc
  filter_upwards [hrem_gt hc, Ioo_mem_nhdsGT zero_lt_one] with s hs hIoo
  have h1s : 0 < 1 - s := by linarith [hIoo.2]
  have hrpow : (1 - s) ^ (-1 / 2 : ℝ) = 1 / (1 - s) ^ (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1s.le, inv_eq_one_div]
  have hlhs : Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun u : ℝ ↦ (((1 - u) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) s -
      ∑ n ∈ Finset.range (N + 1),
        ((Nat.centralBinom n : ℂ) / (4 : ℂ) ^ n) * (s : ℂ) ^ (((n : ℂ) + 1) - 1) =
      (((1 / (1 - s) ^ (1 / 2 : ℝ) -
        ∑ n ∈ Finset.range (N + 1),
          ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n) * s ^ n) : ℝ) : ℂ) := by
    rw [Set.indicator_of_mem hIoo, hrpow]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by rw [add_sub_cancel_right, Complex.cpow_natCast]
  rw [hlhs, Complex.norm_real, add_sub_cancel_right, Complex.cpow_natCast, ← Complex.ofReal_pow,
    Complex.norm_real]
  exact hs

/-- Non-vacuity (`Filter.NeBot`) of the sectorial cobounded filter
`{z : ℂ | 0 < z.re ∧ |z.arg| ≤ π / 4 - δ} ⊓ Bornology.cobounded ℂ` for every `δ ≤ π / 4`. -/
theorem filter_neBot_erfi_sector {δ : ℝ} (hδ_le : δ ≤ Real.pi / 4) :
    (Filter.principal {z : ℂ | 0 < z.re ∧ |z.arg| ≤ Real.pi / 4 - δ} ⊓
      Bornology.cobounded ℂ).NeBot := by
  have htend_cob : Tendsto (fun t : ℝ ↦ (t : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [Complex.norm_real, Real.norm_of_nonneg ht]
  have htend_prin : Tendsto (fun t : ℝ ↦ (t : ℂ)) atTop
      (Filter.principal {z : ℂ | 0 < z.re ∧ |z.arg| ≤ Real.pi / 4 - δ}) := by
    rw [tendsto_principal]
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Complex.ofReal_re, Complex.arg_ofReal_of_nonneg ht.le, abs_zero]
    exact ⟨ht, by linarith⟩
  exact Filter.neBot_of_le (tendsto_inf.mpr ⟨htend_prin, htend_cob⟩)

/-- **Sectorial asymptotic expansion of `Complex.erfi`**: for every `0 < δ ≤ π / 4` and `N : ℕ`,
uniformly in the closed subsector `0 < z.re ∧ |z.arg| ≤ π / 4 - δ` as `‖z‖ → ∞`,
`erfi z - (exp (z ^ 2) / (√π * z)) * ∑_{k=0}^{N} (2k - 1)‼ / (2 z ^ 2)^k` is
`o(exp (z ^ 2) / z^{2N + 1})`. -/
theorem isLittleO_erfi_sector_asymp {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi / 4)
    (N : ℕ) :
    (fun z : ℂ ↦
      Complex.erfi z -
        (Complex.exp (z ^ 2) / (Real.sqrt Real.pi * z)) *
          ∑ k ∈ Finset.range (N + 1), ((2 * k - 1)‼ : ℂ) / (2 * z ^ 2) ^ k)
      =o[Filter.principal {z : ℂ | 0 < z.re ∧ |z.arg| ≤ Real.pi / 4 - δ} ⊓
          Bornology.cobounded ℂ]
      (fun z : ℂ ↦ Complex.exp (z ^ 2) / z ^ (2 * N + 1)) := by
  let g : ℝ → ℂ :=
    Set.indicator (Set.Ioo (0 : ℝ) 1) (fun s : ℝ ↦ (((1 - s) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
  have hg_int : IntegrableOn (fun s : ℝ ↦ g s * Complex.exp (-(0 : ℂ) * (s : ℂ)))
      (Set.Ioi 0) := by
    simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one, g]
    refine ((integrable_indicator_iff (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).mpr
      ?_).integrableOn
    have hreal : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-1 / 2 : ℝ)) volume 0 1 := by
      simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
        (by norm_num : (-1 / 2 : ℝ) > -1)).comp_sub_left 1
    exact Complex.ofRealCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hreal)
  have hwatson := Asymptotics.complex_watson_lemma (f := g) (ζ₀ := 0) (N := N)
    (a := fun n ↦ (Nat.centralBinom n : ℂ) / (4 : ℂ) ^ n) (β := fun n ↦ (n : ℂ) + 1)
    (δ := 2 * δ) (by linarith) (by linarith) hg_int (by simp)
    (fun n _ ↦ by push_cast; simp) (isLittleO_one_sub_rpow_neg_half N)
  let l_z : Filter ℂ :=
    Filter.principal {z : ℂ | 0 < z.re ∧ |z.arg| ≤ Real.pi / 4 - δ} ⊓ Bornology.cobounded ℂ
  have htend_sq : Tendsto (fun z : ℂ ↦ z ^ 2) l_z
      (Filter.principal {ζ : ℂ | |ζ.arg| ≤ Real.pi / 2 - 2 * δ} ⊓ Bornology.cobounded ℂ) := by
    refine tendsto_inf.mpr ⟨tendsto_inf_left ?_, tendsto_inf_right ?_⟩
    · rw [tendsto_principal_principal]
      rintro z ⟨_, hz_arg⟩
      have h2arg_Ioc : 2 * z.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
        have hlt : |z.arg| < Real.pi / 4 := hz_arg.trans_lt (by linarith)
        rw [abs_lt] at hlt
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have harg_sq : (z ^ 2).arg = 2 * z.arg := by
        have hang : ((z ^ 2).arg : Real.Angle) = ((2 * z.arg : ℝ) : Real.Angle) := by
          simpa [two_smul, two_mul] using Complex.arg_pow_coe_angle z 2
        have htr := congrArg Real.Angle.toReal hang
        rwa [Complex.arg_coe_angle_toReal_eq_arg,
          (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc).mpr h2arg_Ioc] at htr
      simp only [Set.mem_ofPred_eq, harg_sq, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
      linarith
    · rw [← tendsto_norm_atTop_iff_cobounded]
      simp_rw [norm_pow]
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop
  have hmul := (Asymptotics.isBigO_refl
    (fun z : ℂ ↦ z * Complex.exp (z ^ 2) / Real.sqrt Real.pi) l_z).mul_isLittleO
    (hwatson.comp_tendsto htend_sq)
  have hmem_z : {z : ℂ | 0 < z.re ∧ |z.arg| ≤ Real.pi / 4 - δ} ∈ l_z :=
    Filter.mem_inf_of_left (Filter.mem_principal_self _)
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hlhs_eq : (fun z : ℂ ↦
      (z * Complex.exp (z ^ 2) / Real.sqrt Real.pi) *
        (Asymptotics.complexLaplaceTransform g (z ^ 2) -
          ∑ k ∈ Finset.range (N + 1),
            ((Nat.centralBinom k : ℂ) / (4 : ℂ) ^ k) * Complex.Gamma ((k : ℂ) + 1) *
              (z ^ 2) ^ (-((k : ℂ) + 1)))) =ᶠ[l_z]
      (fun z : ℂ ↦
        Complex.erfi z -
          (Complex.exp (z ^ 2) / (Real.sqrt Real.pi * z)) *
            ∑ k ∈ Finset.range (N + 1), ((2 * k - 1)‼ : ℂ) / (2 * z ^ 2) ^ k) := by
    filter_upwards [hmem_z] with z ⟨hz_re, _⟩
    have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz_re
    rw [mul_sub, ← erfi_eq_complexLaplaceTransform_sq z]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.Gamma_nat_eq_factorial, centralBinom_mul_factorial_div_four_pow k,
      show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.cpow_neg, Complex.cpow_natCast, pow_succ, mul_pow]
    field_simp [hpi, hz0]; ring
  have hrhs_bigO : (fun z : ℂ ↦
      (z * Complex.exp (z ^ 2) / Real.sqrt Real.pi) * (z ^ 2) ^ (-((N : ℂ) + 1))) =O[l_z]
      (fun z : ℂ ↦ Complex.exp (z ^ 2) / z ^ (2 * N + 1)) := by
    have hev : (fun z : ℂ ↦
        (z * Complex.exp (z ^ 2) / Real.sqrt Real.pi) * (z ^ 2) ^ (-((N : ℂ) + 1))) =ᶠ[l_z]
        (fun z : ℂ ↦ (1 / Real.sqrt Real.pi : ℂ) * (Complex.exp (z ^ 2) / z ^ (2 * N + 1))) := by
      filter_upwards [hmem_z] with z ⟨hz_re, _⟩
      have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz_re
      rw [show ((N : ℂ) + 1) = ((N + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.cpow_neg, Complex.cpow_natCast, ← pow_mul,
        show 2 * (N + 1) = (2 * N + 1) + 1 by ring, pow_succ]
      field_simp [hpi, hz0]; ring
    exact Asymptotics.IsBigO.congr'
      (Asymptotics.isBigO_const_mul_self (1 / Real.sqrt Real.pi : ℂ) _ l_z) hev.symm
      Filter.EventuallyEq.rfl
  exact (hmul.congr' hlhs_eq Filter.EventuallyEq.rfl).trans_isBigO hrhs_bigO

/-- Leading-order sectorial asymptotic equivalence for `Complex.erfi`: for every `0 < δ ≤ π / 4`,
`erfi z ~ exp (z ^ 2) / (√π * z)` along
`{z : ℂ | 0 < z.re ∧ |z.arg| ≤ π / 4 - δ} ⊓ Bornology.cobounded ℂ`. -/
theorem isEquivalent_erfi_sector {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi / 4) :
    Complex.erfi
      ~[Filter.principal {z : ℂ | 0 < z.re ∧ |z.arg| ≤ Real.pi / 4 - δ} ⊓
          Bornology.cobounded ℂ]
      (fun z : ℂ ↦ Complex.exp (z ^ 2) / (Real.sqrt Real.pi * z)) := by
  have h0 := isLittleO_erfi_sector_asymp hδ_pos hδ_le 0
  have hdf0 : (0‼ : ℂ) = 1 := by norm_cast
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_tsub, hdf0, pow_zero,
    div_one, mul_one, zero_add, pow_one] at h0
  rw [Asymptotics.IsEquivalent]
  change (fun z : ℂ ↦ Complex.erfi z - Complex.exp (z ^ 2) / (Real.sqrt Real.pi * z)) =o[_] _
  refine h0.trans_isBigO ?_
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have heq : (fun z : ℂ ↦ Complex.exp (z ^ 2) / z) =
      fun z : ℂ ↦ (Real.sqrt Real.pi : ℂ) * (Complex.exp (z ^ 2) / (Real.sqrt Real.pi * z)) := by
    ext z; field_simp [hpi]
  rw [heq]
  exact Asymptotics.isBigO_const_mul_self _ _ _

/-- Stokes-phenomenon limit along the ray `t ↦ t * (1 + 2 * I)` (`π / 4 < arg z < π / 2`): as
`t → +∞`, `Complex.erfi (t * (1 + 2 * I)) → I`. -/
theorem tendsto_erfi_mul_one_add_two_I :
    Tendsto (fun t : ℝ ↦ Complex.erfi ((t : ℂ) * (1 + 2 * I))) atTop (𝓝 I) := by
  have himag : Tendsto (fun t : ℝ ↦ Complex.erfi (I * ((2 * t : ℝ) : ℂ))) atTop (𝓝 I) := by
    have herf : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf (2 * t)) atTop (𝓝 1) :=
      TauCeti.Real.tendsto_erf_atTop.comp (Tendsto.const_mul_atTop zero_lt_two tendsto_id)
    have hcerf : Tendsto (fun t : ℝ ↦ I * (TauCeti.Real.erf (2 * t) : ℂ)) atTop (𝓝 (I * 1)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp herf).const_mul I
    rw [mul_one] at hcerf
    exact hcerf.congr fun t ↦ by rw [Complex.erfi_I_mul, Complex.erf_ofReal]
  have hdiff : Tendsto (fun t : ℝ ↦
      Complex.erfi ((t : ℂ) * (1 + 2 * I)) - Complex.erfi (I * ((2 * t : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    have hdecay : Tendsto (fun t : ℝ ↦ (2 / Real.sqrt Real.pi) * (t * Real.exp (-(3 * t ^ 2))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-(3 * t ^ 2))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 3 (by norm_num))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _)), Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      simpa using h1.const_mul (2 / Real.sqrt Real.pi)
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    let γ : ℝ → ℂ := fun s ↦ (s : ℂ) + I * ((2 * t : ℝ) : ℂ)
    have hpath := Complex.erfi_sub_erfi_eq_integral_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (γ := γ) (γ' := fun _ ↦ 1) ht (by fun_prop)
      (fun s _ ↦ by
        simpa [γ] using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const (I * ((2 * t : ℝ) : ℂ)))
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 : ℂ) * Complex.exp (γ s ^ 2)).intervalIntegrable
        0 t)
    have hγb : γ t = (t : ℂ) * (1 + 2 * I) := by dsimp only [γ]; push_cast; ring
    have hγa : γ 0 = I * ((2 * t : ℝ) : ℂ) := by simp [γ]
    rw [hγb, hγa] at hpath
    rw [hpath, norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hseg : ‖∫ s in (0 : ℝ)..t, (1 : ℂ) * Complex.exp (γ s ^ 2)‖ ≤
        Real.exp (-(3 * t ^ 2)) * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht] at hs
      rw [one_mul, Complex.norm_exp]
      have hre : (γ s ^ 2).re = s ^ 2 - 4 * t ^ 2 := by
        dsimp only [γ]
        have hexp : ((s : ℂ) + I * ((2 * t : ℝ) : ℂ)) ^ 2 =
            ((s ^ 2 - 4 * t ^ 2 : ℝ) : ℂ) + ((4 * s * t : ℝ) : ℂ) * I := by
          push_cast
          rw [show ((s : ℂ) + I * (2 * (t : ℂ))) ^ 2 =
            (s : ℂ) ^ 2 + 4 * (s : ℂ) * (t : ℂ) * I + 4 * (t : ℂ) ^ 2 * I ^ 2 by ring, I_sq]
          ring
        rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [hre]
      exact Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
    rw [sub_zero, abs_of_nonneg ht, mul_comm (Real.exp _) t] at hseg
    exact mul_le_mul_of_nonneg_left hseg (by positivity)
  simpa using hdiff.add himag

/-- **Stokes-line sharpness witness** in `π / 4 < |arg z| < π / 2`: along the ray
`z(t) = t * (1 + 2 * I)` (`t > 0`), one has `0 < z(t).re` and `π / 4 < |z(t).arg| < π / 2`, yet
for every order `N : ℕ` the sectorial asymptotic expansion of `Complex.erfi` fails as `t → +∞`. -/
theorem not_isLittleO_erfi_ray_one_add_two_I (N : ℕ) :
    (∀ t : ℝ, 0 < t →
      0 < ((t : ℂ) * (1 + 2 * I)).re ∧
        Real.pi / 4 < |((t : ℂ) * (1 + 2 * I)).arg| ∧
        |((t : ℂ) * (1 + 2 * I)).arg| < Real.pi / 2) ∧
      ¬ ((fun t : ℝ ↦
          Complex.erfi ((t : ℂ) * (1 + 2 * I)) -
            (Complex.exp (((t : ℂ) * (1 + 2 * I)) ^ 2) /
                (Real.sqrt Real.pi * ((t : ℂ) * (1 + 2 * I)))) *
              ∑ k ∈ Finset.range (N + 1),
                ((2 * k - 1)‼ : ℂ) / (2 * ((t : ℂ) * (1 + 2 * I)) ^ 2) ^ k)
        =o[atTop]
        (fun t : ℝ ↦
          Complex.exp (((t : ℂ) * (1 + 2 * I)) ^ 2) /
            ((t : ℂ) * (1 + 2 * I)) ^ (2 * N + 1))) := by
  refine ⟨fun t ht ↦ ?_, fun h_o ↦ ?_⟩
  · have hre : ((t : ℂ) * (1 + 2 * I)).re = t := by simp [Complex.mul_re]
    have harg_t : ((t : ℂ) * (1 + 2 * I)).arg = (1 + 2 * I).arg := Complex.arg_real_mul _ ht
    have h12_re : (0 : ℝ) ≤ (1 + 2 * I).re := by simp
    have harg_eq : (1 + 2 * I).arg = Real.arctan 2 := by
      rw [Complex.arg_of_re_nonneg h12_re]
      have hnorm : ‖(1 : ℂ) + 2 * I‖ = Real.sqrt 5 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
      have harcsin : Real.arcsin (2 / Real.sqrt 5) = Real.arctan 2 := by
        rw [Real.arctan_eq_arcsin]; norm_num
      simpa [hnorm] using harcsin
    have hgt : Real.pi / 4 < Real.arctan 2 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)
    have hlt : Real.arctan 2 < Real.pi / 2 := Real.arctan_lt_pi_div_two 2
    rw [hre, harg_t, harg_eq, abs_of_pos ((by positivity : (0 : ℝ) < Real.pi / 4).trans hgt)]
    exact ⟨ht, hgt, hlt⟩
  · have hexp_decay : ∀ m : ℕ, Tendsto (fun t : ℝ ↦
        Complex.exp (((t : ℂ) * (1 + 2 * I)) ^ 2) / ((t : ℂ) * (1 + 2 * I)) ^ m)
        atTop (𝓝 0) := fun m ↦ by
      have hnorm_zero : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t) * t ^ (-(m : ℝ)))
          atTop (𝓝 0) := by
        simpa [mul_comm] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-(m : ℝ)) 3
          (by norm_num)
      refine squeeze_zero_norm' ?_ hnorm_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have h12_ge : (1 : ℝ) ≤ ‖(1 : ℂ) + 2 * I‖ := by
        simpa using Complex.abs_re_le_norm (1 + 2 * I)
      have hsq_re : (((t : ℂ) * (1 + 2 * I)) ^ 2).re = -3 * t ^ 2 := by
        have hsq : ((1 : ℂ) + 2 * I) ^ 2 = (-3 : ℝ) + (4 : ℝ) * I := by
          push_cast
          rw [show ((1 : ℂ) + 2 * I) ^ 2 = 1 + 4 * I + 4 * I ^ 2 by ring, I_sq]; ring
        rw [mul_pow, ← Complex.ofReal_pow, hsq, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [norm_div, Complex.norm_exp, hsq_re, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans ht), mul_pow]
      have hpow_ge : t ^ m ≤ t ^ m * ‖(1 : ℂ) + 2 * I‖ ^ m :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ h12_ge)
      calc
        Real.exp (-3 * t ^ 2) / (t ^ m * ‖(1 : ℂ) + 2 * I‖ ^ m)
            ≤ Real.exp (-3 * t ^ 2) / t ^ m :=
              div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hpow_ge
        _ ≤ Real.exp (-3 * t) / t ^ m :=
              div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
        _ = Real.exp (-3 * t) * t ^ (-(m : ℝ)) := by
              rw [div_eq_mul_inv, Real.rpow_neg (zero_le_one.trans ht), Real.rpow_natCast]
    have hrem_zero := h_o.tendsto_zero_of_tendsto (hexp_decay (2 * N + 1))
    have hsum_zero : Tendsto (fun t : ℝ ↦
        (Complex.exp (((t : ℂ) * (1 + 2 * I)) ^ 2) /
            (Real.sqrt Real.pi * ((t : ℂ) * (1 + 2 * I)))) *
          ∑ k ∈ Finset.range (N + 1),
            ((2 * k - 1)‼ : ℂ) / (2 * ((t : ℂ) * (1 + 2 * I)) ^ 2) ^ k)
        atTop (𝓝 0) := by
      have hterm : ∀ k ∈ Finset.range (N + 1), Tendsto (fun t : ℝ ↦
          (((2 * k - 1)‼ : ℂ) / ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ k)) *
            (Complex.exp (((t : ℂ) * (1 + 2 * I)) ^ 2) /
              ((t : ℂ) * (1 + 2 * I)) ^ (2 * k + 1))) atTop (𝓝 0) := fun k _ ↦ by
        simpa using (hexp_decay (2 * k + 1)).const_mul
          (((2 * k - 1)‼ : ℂ) / ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ k))
      have hfin := tendsto_finsetSum (Finset.range (N + 1)) hterm
      simp only [Finset.sum_const_zero] at hfin
      refine hfin.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      set w : ℂ := (t : ℂ) * (1 + 2 * I)
      have hw : w ≠ 0 := by
        intro hw0
        have hre0 : w.re = 0 := by rw [hw0, Complex.zero_re]
        have hret : w.re = t := by simp [w, Complex.mul_re]
        linarith
      have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow 2 (w ^ 2), ← pow_mul, pow_succ]
      field_simp [hpi, hw]; ring
    have herfi_zero : Tendsto (fun t : ℝ ↦ Complex.erfi ((t : ℂ) * (1 + 2 * I))) atTop (𝓝 0) := by
      simpa using hrem_zero.add hsum_zero
    exact Complex.I_ne_zero (tendsto_nhds_unique tendsto_erfi_mul_one_add_two_I herfi_zero)

end Complex

end
