/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.RenormalizedIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.JordanIntegral

/-!
# Oscillatory Gamma Integrals via Contour Integration and Jordan's Bound

This module evaluates the improper oscillatory Gamma integrals
$$\int_0^\infty r^{\mu - 1} e^{-i s r}\,dr = |s|^{-\mu} \Gamma(\mu)\,
e^{-i\,\mathrm{sign}(s)\,\mu\pi/2}$$
for $0 < \mu < 1$ and nonzero real frequency $s \ne 0$, together with the rescaled form
$$\int_0^\infty e^{-i s \theta^{1/\mu}}\,d\theta = |s|^{-\mu} \Gamma(1 + \mu)\,
e^{-i\,\mathrm{sign}(s)\,\mu\pi/2},$$
and establishes sharpness at the endpoint $\mu = 1$.

The proof applies Cauchy's theorem (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) to
the entire log-polar integrand $w \mapsto \exp(\mu w - i e^w)$ on the rectangle
$[\log \varepsilon, \log \tau] \times [-\pi/2, 0]$, estimates the right vertical edge by Jordan's
integral bound (`TauCeti.integral_exp_neg_mul_sin_lt`), lets $\varepsilon \to 0^+$ to obtain a
quantitative $O(\tau^{\mu - 1})$ finite-cutoff error bound against the real Gamma integral, and
passes to $\tau \to \infty$, handling $s < 0$ by complex conjugation.

## Main declarations

* `PaperLib.MeasureTheory.norm_integral_rpow_sub_one_mul_cexp_neg_I_sub_le`,
  `PaperLib.MeasureTheory.norm_integral_rpow_sub_one_mul_cexp_I_sub_le`,
  `PaperLib.MeasureTheory.norm_integral_rpow_sub_one_mul_cexp_neg_I_mul_sub_le`: quantitative
  $O(\tau^{\mu - 1})$ finite-cutoff bounds against the truncated real Gamma integral.
* `PaperLib.MeasureTheory.tendsto_integral_rpow_sub_one_mul_cexp_neg_I`,
  `PaperLib.MeasureTheory.tendsto_integral_rpow_sub_one_mul_cexp_I`,
  `PaperLib.MeasureTheory.tendsto_integral_rpow_sub_one_mul_cexp_neg_I_mul`: improper convergence
  for $0 < \mu < 1$ and $s \ne 0$.
* `PaperLib.MeasureTheory.renormIntegrableOn_halfLine_rpow_sub_one_mul_cexp_neg_I_mul`,
  `PaperLib.MeasureTheory.renormIntegral_halfLine_rpow_sub_one_mul_cexp_neg_I_mul`,
  `PaperLib.MeasureTheory.renormIntegrableUniformlyOn_rpow_sub_one_mul_cexp_neg_I_mul`,
  `PaperLib.MeasureTheory.continuousOn_renormIntegral_rpow_sub_one_mul_cexp_neg_I_mul`: half-line
  renormalized integral, uniform convergence away from $s = 0$, and continuity on
  $\mathbb{R} \setminus \{0\}$.
* `PaperLib.MeasureTheory.integral_cexp_neg_I_mul_rpow_inv_eq`,
  `PaperLib.MeasureTheory.tendsto_integral_cexp_neg_I_mul_rpow_inv_pow`,
  `PaperLib.MeasureTheory.tendsto_integral_cexp_neg_I_mul_rpow_inv_pow_unit`,
  `PaperLib.MeasureTheory.tendsto_integral_cexp_neg_I_mul_rpow_inv`,
  `PaperLib.MeasureTheory.renormIntegrableOn_halfLine_cexp_neg_I_mul_rpow_inv`,
  `PaperLib.MeasureTheory.renormIntegral_halfLine_cexp_neg_I_mul_rpow_inv`: rescaled
  $\theta^{1/\mu}$ evaluators for $s \ne 0$ and $s \in \{-1, 1\}$.
* `PaperLib.MeasureTheory.not_exists_tendsto_integral_cexp_neg_I`,
  `PaperLib.MeasureTheory.not_renormIntegrableOn_halfLine_cexp_neg_I`: sharpness non-convergence
  counterexample at $\mu = 1$.

## References

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  doi:10.1017/cbo9781107325937.
* D. S. Mitrinović and J. D. Kečkić, *The Cauchy Method of Residues*, Springer Netherlands, 1984,
  doi:10.1007/978-94-015-6872-2.
* D. Huybrechs and S. Vandewalle, *On the Evaluation of Highly Oscillatory Integrals by Analytic
  Continuation*, SIAM Journal on Numerical Analysis, 2006, doi:10.1137/050636814.
* J. Boersma, *Computation of Fresnel integrals*, Mathematics of Computation, 1960,
  doi:10.1090/s0025-5718-1960-0121973-3.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Integrability and Quantitative Finite-Cutoff Contour Bounds -/

private lemma intervalIntegrable_rpow_sub_one_mul_cexp_neg_I_mul_zero_le
    {μ : ℝ} (hμ : 0 < μ) (s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IntervalIntegrable
      (fun r : ℝ ↦ ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) volume 0 τ := by
  have hrpow : IntervalIntegrable (fun r : ℝ ↦ r ^ (μ - 1)) volume 0 τ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < μ - 1)
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r))
      (volume.restrict (uIoc 0 τ)) := by
    refine ContinuousOn.aestronglyMeasurable (fun r hr ↦ ?_) measurableSet_uIoc
    rw [uIoc_of_le hτ] at hr
    have hpow : ContinuousAt (fun x : ℝ ↦ ((x ^ (μ - 1) : ℝ) : ℂ)) r :=
      Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const r (μ - 1) (Or.inl hr.1.ne'))
    exact (hpow.mul (by fun_prop)).continuousWithinAt
  rw [intervalIntegrable_iff] at hrpow ⊢
  refine hrpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le hτ] at hr
  have hexp : ‖Complex.exp (-Complex.I * (s : ℂ) * (r : ℂ))‖ = 1 := by
    rw [show (-Complex.I * (s : ℂ) * (r : ℂ)) = ((-(s * r) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, Complex.norm_real, hexp, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]

private lemma intervalIntegrable_rpow_sub_one_mul_exp_neg_zero_le
    {μ : ℝ} (hμ : 0 < μ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun r : ℝ ↦ ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ)) volume 0 τ := by
  have hrpow : IntervalIntegrable (fun r : ℝ ↦ r ^ (μ - 1)) volume 0 τ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < μ - 1)
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ))
      (volume.restrict (uIoc 0 τ)) := by
    refine ContinuousOn.aestronglyMeasurable (fun r hr ↦ ?_) measurableSet_uIoc
    rw [uIoc_of_le hτ] at hr
    have hpow : ContinuousAt (fun x : ℝ ↦ x ^ (μ - 1)) r :=
      Real.continuousAt_rpow_const r (μ - 1) (Or.inl hr.1.ne')
    exact (Complex.continuous_ofReal.continuousAt.comp (hpow.mul (by fun_prop))).continuousWithinAt
  rw [intervalIntegrable_iff] at hrpow ⊢
  refine hrpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le hτ] at hr
  rw [Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hr.1.le _)
    (Real.exp_le_one_iff.mpr (by linarith [hr.1]))

private lemma integral_exp_neg_mul_sin_zero_pi_div_two_lt {τ : ℝ} (hτ : 0 < τ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-τ * Real.sin θ) < Real.pi / (2 * τ) := by
  have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (-τ * Real.sin θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-τ * Real.sin θ) := by
    simpa [Real.sin_pi_sub, sub_half] using intervalIntegral.integral_comp_sub_left
      (fun θ ↦ Real.exp (-τ * Real.sin θ)) (a := Real.pi / 2) (b := Real.pi) Real.pi
  have hsum : 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-τ * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-τ * Real.sin θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := Real.pi / 2)
      (c := Real.pi) (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), hrefl, two_mul]
  have hjordan := TauCeti.integral_exp_neg_mul_sin_lt τ hτ
  linarith [show Real.pi / (2 * τ) = (Real.pi / τ) / 2 by ring]

private lemma norm_integral_rpow_sub_one_mul_cexp_neg_I_Icc_sub_le
    {μ ε τ : ℝ} (hε : 0 < ε) (hετ : ε ≤ τ) :
    ‖(∫ r in ε..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * r)) -
      Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) *
        ∫ r in ε..τ, ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ)‖ ≤
      (Real.pi / 2) * ε ^ μ + (Real.pi / 2) * τ ^ (μ - 1) := by
  have hτ : 0 < τ := lt_of_lt_of_le hε hετ
  let F : ℂ → ℂ := fun w ↦ Complex.exp (μ * w - Complex.I * Complex.exp w)
  have hF_diff : Differentiable ℂ F :=
    ((differentiable_id.const_mul (μ : ℂ)).sub
      (Complex.differentiable_exp.const_mul Complex.I)).cexp
  let z : ℂ := (Real.log ε : ℂ) + (-Real.pi / 2 : ℝ) * Complex.I
  let w : ℂ := (Real.log τ : ℂ)
  have hz_re : z.re = Real.log ε := by simp [z]
  have hz_im : z.im = -Real.pi / 2 := by simp [z]
  have hw_re : w.re = Real.log τ := by simp [w]
  have hw_im : w.im = 0 := by simp [w]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w
    hF_diff.differentiableOn
  rw [hz_re, hz_im, hw_re, hw_im] at hrect
  have htop : (∫ x : ℝ in (Real.log ε)..(Real.log τ), F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
      ∫ r in ε..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * r) := by
    have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := Real.exp) (f' := Real.exp)
      (g := fun r : ℝ ↦ ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * r))
      (a := Real.log ε) (b := Real.log τ)
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
      (fun x _ ↦ (Real.exp_pos x).le)
    rw [Real.exp_log hε, Real.exp_log hτ] at hcov
    rw [← hcov]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hrpow : Real.exp x * (Real.exp x) ^ (μ - 1) = Real.exp (μ * x) := by
      rw [mul_comm, ← Real.rpow_add_one hexp_pos.ne', sub_add_cancel,
        Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm x μ]
    simp only [F, Function.comp_apply, Complex.ofReal_zero, zero_mul, add_zero, Complex.real_smul]
    rw [show (μ : ℂ) * (x : ℂ) - Complex.I * Complex.exp (x : ℂ) =
        ((μ * x : ℝ) : ℂ) + (-Complex.I * (Real.exp x : ℂ)) by
      rw [← Complex.ofReal_exp, Complex.ofReal_mul]; ring,
      Complex.exp_add, ← Complex.ofReal_exp, ← hrpow]
    push_cast
    ring
  have hbot : (∫ x : ℝ in (Real.log ε)..(Real.log τ),
        F ((x : ℂ) + ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) *
        ∫ r in ε..τ, ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ) := by
    have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := Real.exp) (f' := Real.exp)
      (g := fun r : ℝ ↦ ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ))
      (a := Real.log ε) (b := Real.log τ)
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
      (fun x _ ↦ (Real.exp_pos x).le)
    rw [Real.exp_log hε, Real.exp_log hτ] at hcov
    rw [← hcov, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hrpow : Real.exp x * (Real.exp x) ^ (μ - 1) = Real.exp (μ * x) := by
      rw [mul_comm, ← Real.rpow_add_one hexp_pos.ne', sub_add_cancel,
        Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm x μ]
    have hcexp_pi2 : Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [Complex.exp_ofReal_mul_I, show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
      simp
    have hexp_arg : Complex.I * Complex.exp ((x : ℂ) + ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        ((Real.exp x : ℝ) : ℂ) := by
      rw [Complex.exp_add, hcexp_pi2, ← Complex.ofReal_exp]
      calc Complex.I * ((Real.exp x : ℂ) * -Complex.I)
          = -(Complex.I * Complex.I) * (Real.exp x : ℂ) := by ring
        _ = -(-1) * (Real.exp x : ℂ) := by simp
        _ = (Real.exp x : ℂ) := by ring
    simp only [F, Function.comp_apply, Complex.real_smul]
    rw [mul_add, sub_eq_add_neg, hexp_arg,
      show (μ : ℂ) * (x : ℂ) + (μ : ℂ) * (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) +
          (-(Real.exp x : ℂ)) =
        (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) +
          (((μ * x - Real.exp x : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_sub, Real.exp_neg, ← hrpow]
    push_cast
    ring
  have hdiff_eq : (∫ r in ε..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * r)) -
      Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) *
        ∫ r in ε..τ, ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ) =
      Complex.I • (∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ), F ((Real.log τ : ℂ) + y * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ), F ((Real.log ε : ℂ) + y * Complex.I)) := by
    rw [← htop, ← hbot]
    linear_combination -hrect
  have hF_norm (R : ℝ) (hR : 0 < R) (y : ℝ) :
      ‖F ((Real.log R : ℂ) + y * Complex.I)‖ = R ^ μ * Real.exp (R * Real.sin y) := by
    have hre_exp : (-Complex.I * Complex.exp ((Real.log R : ℂ) + y * Complex.I)).re =
        R * Real.sin y := by
      have h1 : Complex.exp ((Real.log R : ℂ) + y * Complex.I) =
          (R : ℂ) * Complex.exp (y * Complex.I) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR]
      rw [h1, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im]
      ring
    rw [show ‖F ((Real.log R : ℂ) + y * Complex.I)‖ =
        Real.exp (((μ : ℂ) * ((Real.log R : ℂ) + y * Complex.I) -
          Complex.I * Complex.exp ((Real.log R : ℂ) + y * Complex.I)).re) from Complex.norm_exp _]
    have hre_lin : ((μ : ℂ) * ((Real.log R : ℂ) + y * Complex.I)).re = μ * Real.log R := by
      simp [Complex.mul_re]
    rw [Complex.sub_re, hre_lin, sub_eq_add_neg,
      show -((Complex.I * Complex.exp ((Real.log R : ℂ) + y * Complex.I)).re) =
        (-Complex.I * Complex.exp ((Real.log R : ℂ) + y * Complex.I)).re by simp,
      hre_exp, Real.exp_add, Real.rpow_def_of_pos hR, mul_comm (Real.log R) μ]
  have hleft_norm :
      ‖∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ), F ((Real.log ε : ℂ) + y * Complex.I)‖ ≤
        (Real.pi / 2) * ε ^ μ := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ F ((Real.log ε : ℂ) + y * Complex.I))
      (a := -Real.pi / 2) (b := 0) (C := ε ^ μ) fun y hy ↦ by
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at hy
        rw [hF_norm ε hε y]
        have hsin : Real.sin y ≤ 0 := by
          have hsin_neg : Real.sin (-y) ≥ 0 :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.2])
              (by linarith [hy.1, Real.pi_pos])
          simpa [Real.sin_neg] using hsin_neg
        have hexp : Real.exp (ε * Real.sin y) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε.le hsin)
        exact mul_le_of_le_one_right (Real.rpow_nonneg hε.le _) hexp
    have habs : |(0 : ℝ) - -Real.pi / 2| = Real.pi / 2 := by
      rw [sub_eq_add_neg, zero_add, neg_div, neg_neg, abs_of_pos (by positivity)]
    linarith [show ε ^ μ * |0 - -Real.pi / 2| = (Real.pi / 2) * ε ^ μ by rw [habs]; ring]
  have hright_norm :
      ‖∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ), F ((Real.log τ : ℂ) + y * Complex.I)‖ ≤
        (Real.pi / 2) * τ ^ (μ - 1) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun y : ℝ ↦ F ((Real.log τ : ℂ) + y * Complex.I)) (a := -Real.pi / 2) (b := 0)
      (by linarith [Real.pi_pos])
    have h2 : (∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ), ‖F ((Real.log τ : ℂ) + y * Complex.I)‖) =
        τ ^ μ * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-τ * Real.sin θ) := by
      simp_rw [hF_norm τ hτ]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hcomp := intervalIntegral.integral_comp_neg
        (fun y : ℝ ↦ Real.exp (τ * Real.sin y)) (a := 0) (b := Real.pi / 2)
      simp only [neg_zero] at hcomp
      rw [neg_div, ← hcomp]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [Real.sin_neg, mul_neg, neg_mul]
    have hj := integral_exp_neg_mul_sin_zero_pi_div_two_lt hτ
    have hmul : τ ^ μ * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-τ * Real.sin θ) ≤
        τ ^ μ * (Real.pi / (2 * τ)) :=
      mul_le_mul_of_nonneg_left hj.le (Real.rpow_nonneg hτ.le _)
    have hrpow : τ ^ μ * (Real.pi / (2 * τ)) = (Real.pi / 2) * τ ^ (μ - 1) := by
      rw [Real.rpow_sub_one hτ.ne']
      ring
    linarith
  rw [hdiff_eq]
  calc ‖Complex.I • (∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ), F ((Real.log τ : ℂ) + y * Complex.I)) -
          Complex.I • (∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ), F ((Real.log ε : ℂ) + y * Complex.I))‖
      ≤ ‖Complex.I • (∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ),
            F ((Real.log τ : ℂ) + y * Complex.I))‖ +
          ‖Complex.I • (∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ),
            F ((Real.log ε : ℂ) + y * Complex.I))‖ := norm_sub_le _ _
    _ = ‖∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ), F ((Real.log τ : ℂ) + y * Complex.I)‖ +
          ‖∫ y : ℝ in (-Real.pi / 2)..(0 : ℝ), F ((Real.log ε : ℂ) + y * Complex.I)‖ := by
        simp [Complex.norm_I]
    _ ≤ (Real.pi / 2) * τ ^ (μ - 1) + (Real.pi / 2) * ε ^ μ := add_le_add hright_norm hleft_norm
    _ = (Real.pi / 2) * ε ^ μ + (Real.pi / 2) * τ ^ (μ - 1) := add_comm _ _

/-- **Quantitative finite-cutoff contour bound** for the oscillatory Gamma integral with
negative imaginary phase `exp (-i r)`: for `0 < μ` and `0 < τ`,
`‖∫_0^τ r^{μ - 1} e^{-i r} dr - e^{-i μ π / 2} ∫_0^τ r^{μ - 1} e^{-r} dr‖ ≤ (π / 2) τ^{μ - 1}`. -/
theorem norm_integral_rpow_sub_one_mul_cexp_neg_I_sub_le
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) :
    ‖(∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * r)) -
      Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) *
        ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ)‖ ≤
      (Real.pi / 2) * τ ^ (μ - 1) := by
  let g₁ : ℝ → ℂ := fun r ↦ ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * r)
  let g₂ : ℝ → ℂ := fun r ↦ ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ)
  have hg₁_int : IntervalIntegrable g₁ volume 0 τ := by
    simpa [g₁] using intervalIntegrable_rpow_sub_one_mul_cexp_neg_I_mul_zero_le hμ 1 hτ.le
  have hg₂_int : IntervalIntegrable g₂ volume 0 τ :=
    intervalIntegrable_rpow_sub_one_mul_exp_neg_zero_le hμ hτ.le
  have h_tendsto_g₁ : Tendsto (fun ε : ℝ ↦ ∫ r in ε..τ, g₁ r) (𝓝[>] 0)
      (𝓝 (∫ r in (0 : ℝ)..τ, g₁ r)) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval_left
      (by rwa [uIcc_of_le hτ.le, ← intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le] :
        IntegrableOn g₁ (uIcc 0 τ) volume)
    exact (hcont 0 left_mem_uIcc).tendsto.mono_left (nhdsWithin_le_iff.mpr <| by
      filter_upwards [Ioo_mem_nhdsGT hτ] with ε hε
      rw [uIcc_of_le hτ.le]
      exact ⟨hε.1.le, hε.2.le⟩)
  have h_tendsto_g₂ : Tendsto (fun ε : ℝ ↦ ∫ r in ε..τ, g₂ r) (𝓝[>] 0)
      (𝓝 (∫ r in (0 : ℝ)..τ, g₂ r)) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval_left
      (by rwa [uIcc_of_le hτ.le, ← intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le] :
        IntegrableOn g₂ (uIcc 0 τ) volume)
    exact (hcont 0 left_mem_uIcc).tendsto.mono_left (nhdsWithin_le_iff.mpr <| by
      filter_upwards [Ioo_mem_nhdsGT hτ] with ε hε
      rw [uIcc_of_le hτ.le]
      exact ⟨hε.1.le, hε.2.le⟩)
  have h_lhs : Tendsto
      (fun ε : ℝ ↦ ‖(∫ r in ε..τ, g₁ r) -
        Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) * ∫ r in ε..τ, g₂ r‖)
      (𝓝[>] 0)
      (𝓝 ‖(∫ r in (0 : ℝ)..τ, g₁ r) -
        Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) * ∫ r in (0 : ℝ)..τ, g₂ r‖) :=
    (h_tendsto_g₁.sub (tendsto_const_nhds.mul h_tendsto_g₂)).norm
  have h_rhs : Tendsto (fun ε : ℝ ↦ (Real.pi / 2) * ε ^ μ + (Real.pi / 2) * τ ^ (μ - 1))
      (𝓝[>] 0) (𝓝 ((Real.pi / 2) * τ ^ (μ - 1))) := by
    have hrpow0 : Tendsto (fun ε : ℝ ↦ ε ^ μ) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 μ (Or.inr hμ.le)).tendsto
      rw [Real.zero_rpow hμ.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, zero_add] using ((tendsto_const_nhds.mul hrpow0).add tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto h_lhs h_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hτ] with ε hε
  exact norm_integral_rpow_sub_one_mul_cexp_neg_I_Icc_sub_le hε.1 hε.2.le

/-- **Quantitative finite-cutoff contour bound** for the oscillatory Gamma integral with
positive imaginary phase `exp (i r)`, obtained by complex conjugation. -/
theorem norm_integral_rpow_sub_one_mul_cexp_I_sub_le
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) :
    ‖(∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * r)) -
      Complex.exp (Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) *
        ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ)‖ ≤
      (Real.pi / 2) * τ ^ (μ - 1) := by
  have h := norm_integral_rpow_sub_one_mul_cexp_neg_I_sub_le hμ hτ
  rw [← Complex.norm_conj, map_sub, map_mul] at h
  have hc₁ : starRingEnd ℂ
      (∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * r)) =
      ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * r) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hc₂ : starRingEnd ℂ (Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj]
    simp [map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  have hc₃ : starRingEnd ℂ (∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ)) =
      ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun r _ ↦ Complex.conj_ofReal _
  rwa [hc₁, hc₂, hc₃] at h

private lemma integral_rpow_sub_one_mul_cexp_neg_I_mul_eq_scale
    {μ s τ : ℝ} (hs : s ≠ 0) (hτ : 0 ≤ τ) :
    (∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) =
      ((|s| ^ (-μ) : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..(|s| * τ),
          ((u ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.sign s : ℂ) * u) := by
  have hs_abs : 0 < |s| := abs_pos.mpr hs
  have hcov := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ ((u ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.sign s : ℂ) * u))
    (c := |s|) hs_abs.ne' (a := 0) (b := τ)
  rw [mul_zero] at hcov
  have h_eq : ∫ r in (0 : ℝ)..τ,
      (((|s| * r) ^ (μ - 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.sign s : ℂ) * ((|s| * r : ℝ) : ℂ)) =
      ((|s| ^ (μ - 1) : ℝ) : ℂ) *
        ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hτ] at hr
    rw [Real.mul_rpow hs_abs.le hr.1, Complex.ofReal_mul]
    have hsign : Real.sign s * |s| = s := by
      rcases lt_or_gt_of_ne hs with h | h
      · simp [Real.sign_of_neg h, abs_of_neg h]
      · simp [Real.sign_of_pos h, abs_of_pos h]
    have harg : -Complex.I * (Real.sign s : ℂ) * ((|s| * r : ℝ) : ℂ) =
        -Complex.I * (s : ℂ) * (r : ℂ) := by
      rw [Complex.ofReal_mul,
        show -Complex.I * (Real.sign s : ℂ) * (((|s| : ℝ) : ℂ) * (r : ℂ)) =
          -Complex.I * ((Real.sign s * |s| : ℝ) : ℂ) * (r : ℂ) by push_cast; ring,
        hsign]
    rw [harg]
    ring
  rw [h_eq, Complex.real_smul, Complex.ofReal_inv] at hcov
  have hscale_real : |s| ^ (-μ) = (|s| ^ (μ - 1))⁻¹ * |s|⁻¹ := by
    rw [← Real.rpow_neg hs_abs.le, ← Real.rpow_neg_one, ← Real.rpow_add hs_abs]
    congr 1
    ring
  have h_lhs : ((|s| ^ (μ - 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs_abs _).ne'
  calc ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)
      = ((|s| ^ (μ - 1) : ℝ) : ℂ)⁻¹ *
          (((|s| ^ (μ - 1) : ℝ) : ℂ) *
            ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h_lhs, one_mul]
    _ = ((|s| ^ (μ - 1) : ℝ) : ℂ)⁻¹ * (((|s| : ℝ) : ℂ)⁻¹ *
          ∫ u in (0 : ℝ)..(|s| * τ),
            ((u ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.sign s : ℂ) * u)) := by
        rw [hcov]
    _ = ((|s| ^ (-μ) : ℝ) : ℂ) *
          ∫ u in (0 : ℝ)..(|s| * τ),
            ((u ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.sign s : ℂ) * u) := by
        rw [← mul_assoc, hscale_real, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv]

/-- **Quantitative finite-cutoff bound** for the oscillatory Gamma integral at any nonzero real
frequency `s ≠ 0`: for `0 < μ` and `0 < τ`,
`‖∫_0^τ r^{μ - 1} e^{-i s r} dr - |s|^{-μ} e^{-i sign(s) μ π / 2} ∫_0^{|s|τ} u^{μ - 1} e^{-u} du‖`
is at most `(π / 2) |s|^{-1} τ^{μ - 1}`. -/
theorem norm_integral_rpow_sub_one_mul_cexp_neg_I_mul_sub_le
    {μ s τ : ℝ} (hμ : 0 < μ) (hs : s ≠ 0) (hτ : 0 < τ) :
    ‖(∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) -
      ((|s| ^ (-μ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)) *
        ∫ u in (0 : ℝ)..(|s| * τ), ((u ^ (μ - 1) * Real.exp (-u) : ℝ) : ℂ)‖ ≤
      (Real.pi / 2) * |s|⁻¹ * τ ^ (μ - 1) := by
  have hs_abs : 0 < |s| := abs_pos.mpr hs
  have hsτ : 0 < |s| * τ := mul_pos hs_abs hτ
  rw [integral_rpow_sub_one_mul_cexp_neg_I_mul_eq_scale hs hτ.le, mul_assoc ((|s| ^ (-μ) : ℝ) : ℂ),
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs_abs.le _)]
  have hunit : ‖(∫ u in (0 : ℝ)..(|s| * τ),
        ((u ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.sign s : ℂ) * u)) -
      Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)) *
        ∫ u in (0 : ℝ)..(|s| * τ), ((u ^ (μ - 1) * Real.exp (-u) : ℝ) : ℂ)‖ ≤
      (Real.pi / 2) * (|s| * τ) ^ (μ - 1) := by
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · have hsign : Real.sign s = -1 := Real.sign_of_neg hs_neg
      have h1 : ∀ u : ℝ, -Complex.I * ((Real.sign s : ℝ) : ℂ) * (u : ℂ) = Complex.I * (u : ℂ) := by
        intro u; rw [hsign]; push_cast; ring
      have h2 : -Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ) =
          Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ) := by
        rw [hsign]; push_cast; ring
      simpa only [h1, h2] using norm_integral_rpow_sub_one_mul_cexp_I_sub_le hμ hsτ
    · have hsign : Real.sign s = 1 := Real.sign_of_pos hs_pos
      have h1 : ∀ u : ℝ, -Complex.I * ((Real.sign s : ℝ) : ℂ) * (u : ℂ) = -Complex.I * (u : ℂ) := by
        intro u; rw [hsign]; push_cast; ring
      have h2 : -Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ) =
          -Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ) := by
        rw [hsign]; push_cast; ring
      simpa only [h1, h2] using norm_integral_rpow_sub_one_mul_cexp_neg_I_sub_le hμ hsτ
  calc |s| ^ (-μ) * ‖(∫ u in (0 : ℝ)..(|s| * τ),
          ((u ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.sign s : ℂ) * u)) -
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)) *
          ∫ u in (0 : ℝ)..(|s| * τ), ((u ^ (μ - 1) * Real.exp (-u) : ℝ) : ℂ)‖
      ≤ |s| ^ (-μ) * ((Real.pi / 2) * (|s| * τ) ^ (μ - 1)) :=
        mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg hs_abs.le _)
    _ = (Real.pi / 2) * |s|⁻¹ * τ ^ (μ - 1) := by
        rw [Real.mul_rpow hs_abs.le hτ.le]
        have hpow : |s| ^ (-μ) * |s| ^ (μ - 1) = |s|⁻¹ := by
          rw [← Real.rpow_add hs_abs, show -μ + (μ - 1) = -1 by ring, Real.rpow_neg_one]
        calc |s| ^ (-μ) * ((Real.pi / 2) * (|s| ^ (μ - 1) * τ ^ (μ - 1)))
            = (Real.pi / 2) * (|s| ^ (-μ) * |s| ^ (μ - 1)) * τ ^ (μ - 1) := by ring
          _ = (Real.pi / 2) * |s|⁻¹ * τ ^ (μ - 1) := by rw [hpow]

/-! ### 2. Convergence of Oscillatory Gamma Integrals -/

private lemma tendsto_integral_rpow_sub_one_mul_exp_neg_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun τ : ℝ ↦ ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ))
      atTop (𝓝 (Real.Gamma μ : ℂ)) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (μ - 1) * Real.exp (-r)) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent hμ).congr_fun (fun r _ ↦ mul_comm _ _) measurableSet_Ioi
  have hreal : Tendsto (fun τ : ℝ ↦ ∫ r in (0 : ℝ)..τ, r ^ (μ - 1) * Real.exp (-r))
      atTop (𝓝 (Real.Gamma μ)) := by
    rw [Real.Gamma_eq_integral hμ]
    have hΓ : ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (μ - 1) =
        ∫ r in Ioi (0 : ℝ), r ^ (μ - 1) * Real.exp (-r) :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ mul_comm _ _
    rw [hΓ]
    exact intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hc : Tendsto (fun τ : ℝ ↦ ((∫ r in (0 : ℝ)..τ, r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ))
      atTop (𝓝 (Real.Gamma μ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine hc.congr fun τ ↦ ?_
  rw [← intervalIntegral.integral_ofReal]

/-- **Oscillatory Gamma integral** for `s = 1` (`exp (-i r)`): for `0 < μ < 1`,
`∫_0^τ r^{μ - 1} e^{-i r} dr → Γ(μ) e^{-i μ π / 2}` as `τ → ∞`. -/
theorem tendsto_integral_rpow_sub_one_mul_cexp_neg_I {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) :
    Tendsto (fun τ : ℝ ↦ ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * r))
      atTop (𝓝 ((Real.Gamma μ : ℂ) * Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)))) := by
  have hmain : Tendsto
      (fun τ : ℝ ↦ Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) *
        ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ))
      atTop (𝓝 ((Real.Gamma μ : ℂ) * Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)))) := by
    rw [mul_comm (Real.Gamma μ : ℂ)]
    exact tendsto_const_nhds.mul (tendsto_integral_rpow_sub_one_mul_exp_neg_atTop hμ)
  have herr : Tendsto (fun τ : ℝ ↦ (Real.pi / 2) * τ ^ (μ - 1)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun τ : ℝ ↦ τ ^ (μ - 1)) atTop (𝓝 0) := by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -(μ - 1))
    simpa only [mul_zero] using tendsto_const_nhds.mul hrpow
  have hdiff : Tendsto
      (fun τ : ℝ ↦ (∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * r)) -
        Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) *
          ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) * Real.exp (-r) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact norm_integral_rpow_sub_one_mul_cexp_neg_I_sub_le hμ hτ
  simpa only [sub_add_cancel, zero_add] using hdiff.add hmain

/-- **Oscillatory Gamma integral** for `s = -1` (`exp (i r)`): for `0 < μ < 1`,
`∫_0^τ r^{μ - 1} e^{i r} dr → Γ(μ) e^{i μ π / 2}` as `τ → ∞`. -/
theorem tendsto_integral_rpow_sub_one_mul_cexp_I {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) :
    Tendsto (fun τ : ℝ ↦ ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * r))
      atTop (𝓝 ((Real.Gamma μ : ℂ) * Complex.exp (Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)))) := by
  have hconj := (Complex.continuous_conj.tendsto _).comp
    (tendsto_integral_rpow_sub_one_mul_cexp_neg_I hμ hμ1)
  have hlim : starRingEnd ℂ
      ((Real.Gamma μ : ℂ) * Complex.exp (-Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ))) =
      (Real.Gamma μ : ℂ) * Complex.exp (Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  rw [hlim] at hconj
  refine hconj.congr fun τ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- **General nonzero-frequency oscillatory Gamma integral**: for `0 < μ < 1` and `s ≠ 0`,
`∫_0^τ r^{μ - 1} e^{-i s r} dr → |s|^{-μ} Γ(μ) e^{-i sign(s) μ π / 2}` as `τ → ∞`. -/
theorem tendsto_integral_rpow_sub_one_mul_cexp_neg_I_mul
    {μ s : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ≠ 0) :
    Tendsto
      (fun τ : ℝ ↦ ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r))
      atTop
      (𝓝 (((|s| ^ (-μ) * Real.Gamma μ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)))) := by
  have hs_abs : 0 < |s| := abs_pos.mpr hs
  have hscale : Tendsto (fun τ : ℝ ↦ |s| * τ) atTop atTop :=
    tendsto_id.const_mul_atTop hs_abs
  have hunit : Tendsto
      (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u,
        ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.sign s : ℂ) * r))
      atTop (𝓝 ((Real.Gamma μ : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)))) := by
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · have hsign : Real.sign s = -1 := Real.sign_of_neg hs_neg
      have h1 : ∀ u : ℝ, -Complex.I * ((Real.sign s : ℝ) : ℂ) * (u : ℂ) = Complex.I * (u : ℂ) := by
        intro u; rw [hsign]; push_cast; ring
      have h2 : -Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ) =
          Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ) := by
        rw [hsign]; push_cast; ring
      simpa only [h1, h2] using tendsto_integral_rpow_sub_one_mul_cexp_I hμ hμ1
    · have hsign : Real.sign s = 1 := Real.sign_of_pos hs_pos
      have h1 : ∀ u : ℝ, -Complex.I * ((Real.sign s : ℝ) : ℂ) * (u : ℂ) = -Complex.I * (u : ℂ) := by
        intro u; rw [hsign]; push_cast; ring
      have h2 : -Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ) =
          -Complex.I * ((μ * Real.pi / 2 : ℝ) : ℂ) := by
        rw [hsign]; push_cast; ring
      simpa only [h1, h2] using tendsto_integral_rpow_sub_one_mul_cexp_neg_I hμ hμ1
  have hprod := tendsto_const_nhds (x := ((|s| ^ (-μ) : ℝ) : ℂ)) |>.mul (hunit.comp hscale)
  have hlim_eq : ((|s| ^ (-μ) : ℝ) : ℂ) * ((Real.Gamma μ : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ))) =
      (((|s| ^ (-μ) * Real.Gamma μ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ))) := by
    rw [Complex.ofReal_mul]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  exact (integral_rpow_sub_one_mul_cexp_neg_I_mul_eq_scale hs hτ).symm

/-- Half-line renormalized integrability of `r ↦ r^{μ - 1} e^{-i s r}` for `0 < μ < 1`, `s ≠ 0`. -/
theorem renormIntegrableOn_halfLine_rpow_sub_one_mul_cexp_neg_I_mul
    {μ s : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ≠ 0) :
    RenormIntegrableOn volume ApproximatingFamily.halfLine
      (fun r : ℝ ↦ ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) :=
  renormIntegrableOn_halfLine_iff.mpr
    ⟨fun _τ hτ ↦ intervalIntegrable_rpow_sub_one_mul_cexp_neg_I_mul_zero_le hμ s hτ.le, _,
      tendsto_integral_rpow_sub_one_mul_cexp_neg_I_mul hμ hμ1 hs⟩

/-- Half-line renormalized integral evaluation for `r ↦ r^{μ - 1} e^{-i s r}` when `0 < μ < 1`
and `s ≠ 0`. -/
theorem renormIntegral_halfLine_rpow_sub_one_mul_cexp_neg_I_mul
    {μ s : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ≠ 0) :
    renormIntegral volume ApproximatingFamily.halfLine
      (fun r : ℝ ↦ ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) =
      ((|s| ^ (-μ) * Real.Gamma μ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)) :=
  renormIntegral_halfLine_eq_of_tendsto
    (fun _τ hτ ↦ intervalIntegrable_rpow_sub_one_mul_cexp_neg_I_mul_zero_le hμ s hτ.le)
    (tendsto_integral_rpow_sub_one_mul_cexp_neg_I_mul hμ hμ1 hs)

/-! ### 3. Uniform Convergence Away from Zero and Continuity in Frequency -/

/-- On any frequency set `Y ⊆ ℝ` bounded away from zero (`∃ δ > 0, ∀ s ∈ Y, δ ≤ |s|`), the
oscillatory Gamma integrals converge uniformly along `ApproximatingFamily.halfLine` for
`0 < μ < 1`. -/
theorem renormIntegrableUniformlyOn_rpow_sub_one_mul_cexp_neg_I_mul
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) {Y : Set ℝ} (hY : ∃ δ > 0, ∀ s ∈ Y, δ ≤ |s|) :
    RenormIntegrableUniformlyOn volume ApproximatingFamily.halfLine Y
      (fun s r : ℝ ↦ ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) := by
  obtain ⟨δ, hδ, hYδ⟩ := hY
  let I : ℝ → ℂ := fun s ↦ ((|s| ^ (-μ) * Real.Gamma μ : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ))
  refine (renormIntegrableUniformlyOn_def _).mpr
    ⟨fun s _ τ hτ ↦ (ApproximatingFamily.integrableOn_halfLine_sets_iff_intervalIntegrable
      hτ.le).mpr (intervalIntegrable_rpow_sub_one_mul_cexp_neg_I_mul_zero_le hμ s hτ.le), I, ?_⟩
  let E : ℝ → ℝ := fun τ ↦ (Real.pi / 2) * δ⁻¹ * τ ^ (μ - 1) +
    δ ^ (-μ) * ‖(∫ u in (0 : ℝ)..(δ * τ), ((u ^ (μ - 1) * Real.exp (-u) : ℝ) : ℂ)) -
      (Real.Gamma μ : ℂ)‖
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have hrpow : Tendsto (fun τ : ℝ ↦ τ ^ (μ - 1)) atTop (𝓝 0) := by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -(μ - 1))
    have h1 : Tendsto (fun τ : ℝ ↦ (Real.pi / 2) * δ⁻¹ * τ ^ (μ - 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (Real.pi / 2) * δ⁻¹)).mul hrpow
    have hsub : Tendsto (fun τ : ℝ ↦
        ‖(∫ u in (0 : ℝ)..(δ * τ), ((u ^ (μ - 1) * Real.exp (-u) : ℝ) : ℂ)) -
          (Real.Gamma μ : ℂ)‖) atTop (𝓝 0) := by
      have hG := (tendsto_integral_rpow_sub_one_mul_exp_neg_atTop hμ).comp
        (tendsto_id.const_mul_atTop hδ)
      have hG' := (hG.sub_const (Real.Gamma μ : ℂ)).norm
      rw [sub_self, norm_zero] at hG'
      exact hG'
    have h2 : Tendsto (fun τ : ℝ ↦ δ ^ (-μ) *
        ‖(∫ u in (0 : ℝ)..(δ * τ), ((u ^ (μ - 1) * Real.exp (-u) : ℝ) : ℂ)) -
          (Real.Gamma μ : ℂ)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := δ ^ (-μ))).mul hsub
    simpa only [add_zero] using h1.add h2
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 hE_lim).2 ε hε] with τ hτ hEτ s hs
  have hs_abs : δ ≤ |s| := hYδ s hs
  have hs_ne : s ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ hs_abs)
  rw [ApproximatingFamily.integral_halfLine_sets_eq_intervalIntegral hτ.le]
  let J : ℝ → ℂ := fun u ↦ ∫ t in (0 : ℝ)..u, ((t ^ (μ - 1) * Real.exp (-t) : ℝ) : ℂ)
  have hJ_tail : ‖J (|s| * τ) - (Real.Gamma μ : ℂ)‖ ≤ ‖J (δ * τ) - (Real.Gamma μ : ℂ)‖ := by
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (μ - 1) * Real.exp (-t)) (Ioi 0) volume :=
      (Real.GammaIntegral_convergent hμ).congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioi
    have hJ_real (u : ℝ) (hu : 0 ≤ u) :
        J u - (Real.Gamma μ : ℂ) = -(((∫ t in Ioi u, t ^ (μ - 1) * Real.exp (-t) : ℝ) : ℂ)) := by
      have hsplit := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := u) (μ := volume)
        (f := fun t : ℝ ↦ t ^ (μ - 1) * Real.exp (-t)) hint
        (hint.mono_set (Ioi_subset_Ioi hu))
      have hΓ : ∫ t in Ioi (0 : ℝ), t ^ (μ - 1) * Real.exp (-t) = Real.Gamma μ := by
        rw [Real.Gamma_eq_integral hμ]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
      rw [hΓ] at hsplit
      have hJ_coe : J u = ((∫ t in (0 : ℝ)..u, t ^ (μ - 1) * Real.exp (-t) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
      rw [hJ_coe, ← Complex.ofReal_sub,
        show (∫ t in (0 : ℝ)..u, t ^ (μ - 1) * Real.exp (-t)) - Real.Gamma μ =
          -(∫ t in Ioi u, t ^ (μ - 1) * Real.exp (-t)) by linarith,
        Complex.ofReal_neg]
    rw [hJ_real (|s| * τ) (mul_nonneg (abs_nonneg s) hτ.le),
      hJ_real (δ * τ) (mul_nonneg hδ.le hτ.le), norm_neg, norm_neg, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h_nonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ ∫ t in Ioi u, t ^ (μ - 1) * Real.exp (-t) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hu.trans (mem_Ioi.mp ht).le) _) (Real.exp_pos _).le
    rw [abs_of_nonneg (h_nonneg (|s| * τ) (mul_nonneg (abs_nonneg s) hτ.le)),
      abs_of_nonneg (h_nonneg (δ * τ) (mul_nonneg hδ.le hτ.le))]
    refine setIntegral_mono_set (hint.mono_set (Ioi_subset_Ioi (mul_nonneg hδ.le hτ.le))) ?_
      (Filter.EventuallySubset.of_subset
        (Ioi_subset_Ioi (mul_le_mul_of_nonneg_right hs_abs hτ.le)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ((mul_nonneg hδ.le hτ.le).trans (mem_Ioi.mp ht).le) _)
      (Real.exp_pos _).le
  have h1 := norm_integral_rpow_sub_one_mul_cexp_neg_I_mul_sub_le hμ hs_ne hτ
  have h_phase : ‖Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ) =
        ((-(Real.sign s * μ * Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h_rpow_le : |s| ^ (-μ) ≤ δ ^ (-μ) :=
    Real.rpow_le_rpow_of_nonpos hδ hs_abs (by linarith)
  have h_inv_le : |s|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hs_abs
  rw [dist_eq_norm]
  calc ‖I s - ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)‖
      = ‖(∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) - I s‖ :=
        norm_sub_rev _ _
    _ = ‖((∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) -
          ((|s| ^ (-μ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)) * J (|s| * τ)) +
          ((|s| ^ (-μ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)) *
            (J (|s| * τ) - (Real.Gamma μ : ℂ))‖ := by
        congr 1
        simp only [I, J, Complex.ofReal_mul]
        ring
    _ ≤ ‖(∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) -
          ((|s| ^ (-μ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)) * J (|s| * τ)‖ +
        ‖((|s| ^ (-μ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)) *
          (J (|s| * τ) - (Real.Gamma μ : ℂ))‖ := norm_add_le _ _
    _ ≤ (Real.pi / 2) * |s|⁻¹ * τ ^ (μ - 1) +
        |s| ^ (-μ) * ‖J (|s| * τ) - (Real.Gamma μ : ℂ)‖ := by
        gcongr
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _), h_phase, mul_one]
    _ ≤ (Real.pi / 2) * δ⁻¹ * τ ^ (μ - 1) + δ ^ (-μ) * ‖J (δ * τ) - (Real.Gamma μ : ℂ)‖ := by
        gcongr
    _ = E τ := rfl
    _ < ε := hEτ

/-- Continuity of the renormalized oscillatory Gamma integral on `ℝ \ {0}` for `0 < μ < 1`,
proved via `continuousOn_renormIntegral_of_compact_subset`. -/
theorem continuousOn_renormIntegral_rpow_sub_one_mul_cexp_neg_I_mul
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) :
    ContinuousOn
      (fun s : ℝ ↦ renormIntegral volume ApproximatingFamily.halfLine
        (fun r : ℝ ↦ ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)))
      {s : ℝ | s ≠ 0} := by
  refine continuousOn_renormIntegral_of_compact_subset isOpen_ne ?_ ?_
  · intro K hK hK_ne
    refine renormIntegrableUniformlyOn_rpow_sub_one_mul_cexp_neg_I_mul hμ hμ1 ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨s₀, hs₀, hmin⟩ := hK.exists_isMinOn hKne continuous_abs.continuousOn
      exact ⟨|s₀|, abs_pos.mpr (hK_ne hs₀), fun s hs ↦ hmin hs⟩
  · intro τ hτ
    have hcont : Continuous (fun s : ℝ ↦
        ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r)) := by
      refine intervalIntegral.continuous_of_dominated_interval ?_ ?_
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < μ - 1)) ?_
      · intro s
        rw [uIoc_of_le hτ.le]
        exact (intervalIntegrable_rpow_sub_one_mul_cexp_neg_I_mul_zero_le hμ s hτ.le).1.1
      · intro s
        filter_upwards with r hr
        rw [uIoc_of_le hτ.le] at hr
        have hexp : ‖Complex.exp (-Complex.I * (s : ℂ) * (r : ℂ))‖ = 1 := by
          rw [show -Complex.I * (s : ℂ) * (r : ℂ) = ((-(s * r) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, Complex.norm_real, hexp, mul_one,
          Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
      · filter_upwards with r _
        fun_prop
    refine hcont.continuousOn.congr fun s _ ↦ ?_
    exact ApproximatingFamily.integral_halfLine_sets_eq_intervalIntegral hτ.le

/-! ### 4. Rescaled `θ ^ (1 / μ)` Oscillatory Gamma Integrals -/

/-- Rescaling identity `θ = r ^ μ`: for `0 < μ`, `0 ≤ τ`, and `s : ℝ`,
`∫_0^{τ^μ} e^{-i s θ^{1/μ}} dθ = μ ∫_0^τ r^{μ - 1} e^{-i s r} dr`. -/
theorem integral_cexp_neg_I_mul_rpow_inv_eq
    {μ s τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    (∫ θ in (0 : ℝ)..(τ ^ μ), Complex.exp (-Complex.I * s * ((θ ^ (1 / μ) : ℝ) : ℂ))) =
      (μ : ℂ) *
        ∫ r in (0 : ℝ)..τ, ((r ^ (μ - 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * r) := by
  have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (f := fun r : ℝ ↦ r ^ μ) (f' := fun r : ℝ ↦ μ * r ^ (μ - 1))
    (g := fun θ : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ) * ((θ ^ (1 / μ) : ℝ) : ℂ)))
    (a := 0) (b := τ)
    (Continuous.continuousOn (Real.continuous_rpow_const hμ.le))
    (fun r hr ↦ by
      rw [min_eq_left hτ] at hr
      exact Real.hasDerivAt_rpow_const (Or.inl hr.1.ne'))
    (fun r hr ↦ by
      rw [min_eq_left hτ] at hr
      exact mul_nonneg hμ.le (Real.rpow_nonneg hr.1.le _))
  rw [Real.zero_rpow hμ.ne'] at hcov
  rw [← hcov, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hτ] at hr
  simp only [Function.comp_apply, Complex.real_smul]
  rcases eq_or_lt_of_le hr.1 with rfl | _
  · rcases eq_or_ne (μ - 1) 0 with h0 | hne
    · have hμ_eq : μ = 1 := by linarith
      subst hμ_eq
      simp
    · simp [Real.zero_rpow hne]
  · have hr_inv : (r ^ μ) ^ (1 / μ) = r := by
      rw [← Real.rpow_mul hr.1, mul_one_div_cancel hμ.ne', Real.rpow_one]
    rw [hr_inv]
    push_cast
    ring

/-- **Rescaled oscillatory Gamma integral** along the cutoff `τ ^ μ` for `0 < μ < 1` and `s ≠ 0`:
`∫_0^{τ^μ} e^{-i s θ^{1/μ}} dθ → |s|^{-μ} Γ(1 + μ) e^{-i sign(s) μ π / 2}` as `τ → ∞`. -/
theorem tendsto_integral_cexp_neg_I_mul_rpow_inv_pow
    {μ s : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ≠ 0) :
    Tendsto
      (fun τ : ℝ ↦ ∫ θ in (0 : ℝ)..(τ ^ μ),
        Complex.exp (-Complex.I * s * ((θ ^ (1 / μ) : ℝ) : ℂ)))
      atTop
      (𝓝 (((|s| ^ (-μ) * Real.Gamma (1 + μ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)))) := by
  have hbase := tendsto_const_nhds (x := (μ : ℂ)) |>.mul
    (tendsto_integral_rpow_sub_one_mul_cexp_neg_I_mul hμ hμ1 hs)
  have hΓ : μ * Real.Gamma μ = Real.Gamma (1 + μ) := by
    rw [add_comm 1 μ, Real.Gamma_add_one hμ.ne']
  have hlim_eq : (μ : ℂ) * (((|s| ^ (-μ) * Real.Gamma μ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ))) =
      (((|s| ^ (-μ) * Real.Gamma (1 + μ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ))) := by
    rw [← hΓ]
    push_cast
    ring
  rw [hlim_eq] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  exact (integral_cexp_neg_I_mul_rpow_inv_eq hμ hτ).symm

/-- **Unit-frequency rescaled oscillatory Gamma integral** (`s ∈ {-1, 1}`): for `0 < μ < 1`,
`∫_0^{τ^μ} e^{-i s θ^{1/μ}} dθ → Γ(1 + μ) e^{-i sign(s) μ π / 2}` as `τ → ∞`. -/
theorem tendsto_integral_cexp_neg_I_mul_rpow_inv_pow_unit
    {μ s : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ∈ ({-1, 1} : Set ℝ)) :
    Tendsto
      (fun τ : ℝ ↦ ∫ θ in (0 : ℝ)..(τ ^ μ),
        Complex.exp (-Complex.I * s * ((θ ^ (1 / μ) : ℝ) : ℂ)))
      atTop
      (𝓝 ((Real.Gamma (1 + μ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)))) := by
  have hs_ne : s ≠ 0 := by
    rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  simpa only [hs_abs, Real.one_rpow, one_mul] using
    tendsto_integral_cexp_neg_I_mul_rpow_inv_pow hμ hμ1 hs_ne

/-- **Rescaled oscillatory Gamma integral** in the direct cutoff `T → ∞`: for `0 < μ < 1` and
`s ≠ 0`, `∫_0^T e^{-i s θ^{1/μ}} dθ → |s|^{-μ} Γ(1 + μ) e^{-i sign(s) μ π / 2}` as `T → ∞`. -/
theorem tendsto_integral_cexp_neg_I_mul_rpow_inv
    {μ s : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ≠ 0) :
    Tendsto
      (fun T : ℝ ↦ ∫ θ in (0 : ℝ)..T,
        Complex.exp (-Complex.I * s * ((θ ^ (1 / μ) : ℝ) : ℂ)))
      atTop
      (𝓝 (((|s| ^ (-μ) * Real.Gamma (1 + μ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)))) := by
  have h_inv_pos : 0 < 1 / μ := one_div_pos.mpr hμ
  have h_scale : Tendsto (fun T : ℝ ↦ T ^ (1 / μ)) atTop atTop :=
    tendsto_rpow_atTop h_inv_pos
  have hcomp := (tendsto_integral_cexp_neg_I_mul_rpow_inv_pow hμ hμ1 hs).comp h_scale
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_mul hT, one_div_mul_cancel hμ.ne', Real.rpow_one]

/-- Half-line renormalized integrability of the rescaled oscillatory integrand
`θ ↦ exp (-i s θ^{1/μ})` for `0 < μ < 1` and `s ≠ 0`. -/
theorem renormIntegrableOn_halfLine_cexp_neg_I_mul_rpow_inv
    {μ s : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ≠ 0) :
    RenormIntegrableOn volume ApproximatingFamily.halfLine
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * s * ((θ ^ (1 / μ) : ℝ) : ℂ))) := by
  rw [renormIntegrableOn_halfLine_iff]
  refine ⟨fun T _ ↦ Continuous.intervalIntegrable ?_ 0 T, _,
    tendsto_integral_cexp_neg_I_mul_rpow_inv hμ hμ1 hs⟩
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (Real.continuous_rpow_const (one_div_pos.mpr hμ).le)))

/-- Half-line renormalized integral evaluation of `θ ↦ exp (-i s θ^{1/μ})` for `0 < μ < 1`
and `s ≠ 0`. -/
theorem renormIntegral_halfLine_cexp_neg_I_mul_rpow_inv
    {μ s : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) (hs : s ≠ 0) :
    renormIntegral volume ApproximatingFamily.halfLine
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * s * ((θ ^ (1 / μ) : ℝ) : ℂ))) =
      ((|s| ^ (-μ) * Real.Gamma (1 + μ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign s * μ * Real.pi / 2 : ℝ) : ℂ)) :=
  renormIntegral_halfLine_eq_of_tendsto
    (fun T _ ↦ Continuous.intervalIntegrable
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (Real.continuous_rpow_const (one_div_pos.mpr hμ).le))))
      0 T)
    (tendsto_integral_cexp_neg_I_mul_rpow_inv hμ hμ1 hs)

/-! ### 5. Endpoint Sharpness at `μ = 1` -/

/-- **Endpoint sharpness (`μ = 1`)**: the oscillatory integral `∫_0^τ exp (-i r) dr` does not
converge as `τ → ∞`, showing the strictness of `μ < 1` in
`tendsto_integral_rpow_sub_one_mul_cexp_neg_I`. -/
theorem not_exists_tendsto_integral_cexp_neg_I :
    ¬ ∃ L : ℂ, Tendsto (fun τ : ℝ ↦ ∫ r in (0 : ℝ)..τ, Complex.exp (-Complex.I * r))
      atTop (𝓝 L) := by
  rintro ⟨L, hlim⟩
  have hconj := (Complex.continuous_conj.tendsto L).comp hlim
  have hlim_pos : Tendsto (fun τ : ℝ ↦ ∫ r in (0 : ℝ)..τ, Complex.exp (Complex.I * r))
      atTop (𝓝 (starRingEnd ℂ L)) := by
    refine hconj.congr fun τ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← Complex.exp_conj]
    simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hrenorm : RenormIntegrableOn volume ApproximatingFamily.halfLine
      (fun x : ℝ ↦ Complex.exp (Complex.I * x)) :=
    renormIntegrableOn_halfLine_iff.mpr
      ⟨fun τ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 τ, starRingEnd ℂ L, hlim_pos⟩
  exact not_renormIntegrableOn_halfLine_cexp_I_mul hrenorm

/-- At the endpoint `μ = 1`, `r ↦ exp (-i r)` fails `RenormIntegrableOn` along
`ApproximatingFamily.halfLine`. -/
theorem not_renormIntegrableOn_halfLine_cexp_neg_I :
    ¬ RenormIntegrableOn volume ApproximatingFamily.halfLine
      (fun r : ℝ ↦ Complex.exp (-Complex.I * r)) := by
  intro h
  exact not_exists_tendsto_integral_cexp_neg_I (renormIntegrableOn_halfLine_iff.mp h).2

end PaperLib.MeasureTheory
