/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.Defs

import PaperLib.NumberTheory.CriticalLineMoments.MellinContour
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Gaussian-Mellin Cutoff and Diagonal Contour Shift

This module constructs the Gaussian-Mellin smoothing cutoff
$$\Phi(u) = \frac{1}{2\pi} \int_{-\infty}^\infty u^{-(1 + iy)} \frac{e^{(1 + iy)^2}}{1 + iy}\,dy$$
for $u > 0$, evaluates its derivative explicitly as a log-normal density via Gaussian Fourier
inversion, establishes positivity, the sharp upper bound $\Phi(u) \le 1$, monotonicity, and rapid
decay $\Phi(u) \ll_A \min(1, u^{-A})$ for all $A \ge 0$, and shifts the diagonal sum
$D(t) = 2 \sum_{n \ge 1} n^{-1} \Phi(2\pi n^2 / t)$ across the double pole at $w = 0$ to obtain
$\log t + 2\gamma - \log(2\pi) + O(t^{-1/2})$ for $t > 0$ together with its integral over
$[t_0, T]$ ($0 < t_0 \le T$), proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.RiemannZeta.gaussianCutoff`: Gaussian-Mellin vertical-line cutoff $\Phi(u)$.
- `PaperLib.RiemannZeta.gaussianCutoff_eq_ofReal_re`,
  `PaperLib.RiemannZeta.hasDerivAt_gaussianCutoff_re`,
  `PaperLib.RiemannZeta.re_gaussianCutoff_nonneg`,
  `PaperLib.RiemannZeta.re_gaussianCutoff_le_one`,
  `PaperLib.RiemannZeta.exists_re_gaussianCutoff_le`:
  real-valuedness, log-normal derivative, bounds $0 \le \Phi(u) \le 1$, and $\min(1, u^{-A})$
  decay of $\Phi(u)$.
- `PaperLib.RiemannZeta.diagonalCutoffSum`,
  `PaperLib.RiemannZeta.exists_diagonalCutoffSum_sub_main_le`,
  `PaperLib.RiemannZeta.continuousOn_diagonalCutoffSum`,
  `PaperLib.RiemannZeta.exists_integral_diagonalCutoffSum_sub_hardyLittlewoodMain_le`:
  continuity on $(0, \infty)$, pointwise asymptotic for $t > 0$, and $[t_0, T]$ integral matching
  `hardyLittlewoodMain`.

## References

- A. E. Ingham, *Mean-Value Theorems in the Theory of the Riemann Zeta-Function*, Proc. London
  Math. Soc. (2) **27** (1928), 273–300.
- F. V. Atkinson, *The mean-value of the Riemann zeta function*, Acta Math. **81** (1949), 353–376.
- D. R. Heath-Brown, *The mean value theorem for the Riemann zeta-function*, Mathematika **25**
  (1978), 177–184.
- A. Ivić, *The Riemann Zeta-Function: Theory and Applications*, Wiley, 1985.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real RiemannZeta Set Topology

namespace PaperLib.RiemannZeta

/-! ### 1. The Gaussian-Mellin Cutoff $\Phi(u)$, Exact Derivative, and Rapid Decay -/

/-- Vertical-line Gaussian-Mellin cutoff
$\Phi(u) = (2\pi)^{-1} \int_{-\infty}^\infty u^{-(1 + iy)} e^{(1 + iy)^2} / (1 + iy)\,dy$. -/
@[expose] noncomputable def gaussianCutoff (u : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ y : ℝ, (u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
      (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (y : ℂ) * Complex.I))

/-- Definitional expansion of `PaperLib.RiemannZeta.gaussianCutoff`. -/
theorem gaussianCutoff_def (u : ℝ) :
    gaussianCutoff u =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, (u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (y : ℂ) * Complex.I)) :=
  rfl

private lemma one_le_norm_one_add_mul_I (y : ℝ) :
    (1 : ℝ) ≤ ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ := by
  have hre : ((1 : ℂ) + (y : ℂ) * Complex.I).re = 1 := by simp
  calc (1 : ℝ) = |((1 : ℂ) + (y : ℂ) * Complex.I).re| := by rw [hre]; norm_num
    _ ≤ ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _

private lemma norm_cexp_one_add_mul_I_sq (y : ℝ) :
    ‖Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2)‖ = Real.exp 1 * Real.exp (-(y ^ 2)) := by
  rw [Complex.norm_exp]
  have hre : (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2).re = 1 - y ^ 2 := by
    rw [sq]; simp [Complex.mul_re]; ring
  rw [hre, sub_eq_add_neg, Real.exp_add]

private lemma continuous_ofReal_cpow_neg_add_mul_I {u : ℝ} (hu : 0 < u) (a : ℂ) :
    Continuous (fun y : ℝ ↦ (u : ℂ) ^ (-(a + (y : ℂ) * Complex.I))) := by
  have h : (fun y : ℝ ↦ (u : ℂ) ^ (-(a + (y : ℂ) * Complex.I))) =
      fun y : ℝ ↦ Complex.exp (-(a + (y : ℂ) * Complex.I) * (Real.log u : ℂ)) := by
    ext y
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
      ← Complex.ofReal_log hu.le, mul_comm]
  rw [h]
  fun_prop

private lemma norm_gaussianCutoffIntegrand_le {u : ℝ} (hu : 0 < u) (y : ℝ) :
    ‖(u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
      (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
        ((1 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      u⁻¹ * Real.exp 1 * Real.exp (-1 * y ^ 2) := by
  rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu,
    show (-((1 : ℂ) + (y : ℂ) * Complex.I)).re = -1 by simp, Real.rpow_neg_one,
    norm_cexp_one_add_mul_I_sq]
  have hdiv : Real.exp 1 * Real.exp (-(y ^ 2)) / ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ ≤
      Real.exp 1 * Real.exp (-(y ^ 2)) :=
    div_le_self (by positivity) (one_le_norm_one_add_mul_I y)
  calc u⁻¹ * (Real.exp 1 * Real.exp (-(y ^ 2)) / ‖(1 : ℂ) + (y : ℂ) * Complex.I‖)
      ≤ u⁻¹ * (Real.exp 1 * Real.exp (-(y ^ 2))) :=
        mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hu.le)
    _ = u⁻¹ * Real.exp 1 * Real.exp (-1 * y ^ 2) := by
        rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring

private lemma norm_gaussianCutoff_le_inv {u : ℝ} (hu : 0 < u) :
    ‖gaussianCutoff u‖ ≤ (Real.exp 1 / (2 * √Real.pi)) * u⁻¹ := by
  rw [gaussianCutoff_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hdom : Integrable (fun y : ℝ ↦ u⁻¹ * Real.exp 1 * Real.exp (-1 * y ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).const_mul (u⁻¹ * Real.exp 1)
  have hpt : ∀ y : ℝ,
      ‖(u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
        (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
          ((1 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        u⁻¹ * Real.exp 1 * Real.exp (-1 * y ^ 2) :=
    norm_gaussianCutoffIntegrand_le hu
  have hcont : Continuous (fun y : ℝ ↦
      (u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
        (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
          ((1 : ℂ) + (y : ℂ) * Complex.I))) := by
    refine (continuous_ofReal_cpow_neg_add_mul_I hu 1).mul
      ((by fun_prop : Continuous _).div (by fun_prop) fun y h ↦ ?_)
    have := one_le_norm_one_add_mul_I y; rw [h, norm_zero] at this; linarith
  have hint : Integrable (fun y : ℝ ↦
      (u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
        (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
          ((1 : ℂ) + (y : ℂ) * Complex.I))) volume :=
    hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall hpt)
  have hle := (norm_integral_le_integral_norm _).trans (integral_mono hint.norm hdom hpt)
  rw [integral_const_mul, integral_gaussian (1 : ℝ)] at hle
  calc (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, (u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
            ((1 : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ (2 * Real.pi)⁻¹ * (u⁻¹ * Real.exp 1 * √(Real.pi / 1)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (Real.exp 1 / (2 * √Real.pi)) * u⁻¹ := by
        rw [div_one]
        have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
        field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
        nlinarith [hsq]

private lemma tendsto_gaussianCutoff_atTop : Tendsto gaussianCutoff atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hup : Tendsto (fun u : ℝ ↦ (Real.exp 1 / (2 * √Real.pi)) * u⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (Real.exp 1 / (2 * √Real.pi))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact norm_gaussianCutoff_le_inv hu

private lemma gaussian_fourier_unit (ω : ℝ) :
    ∫ y : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) *
        Complex.exp (-((y : ℂ) ^ 2)) =
      ((√Real.pi * Real.exp (-(ω ^ 2 / 4)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (ω : ℂ)
  have hcongr : (∫ y : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) *
      Complex.exp (-((y : ℂ) ^ 2))) =
      ∫ y : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) *
        Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [neg_one_mul]
  rw [hcongr, h, div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-((ω : ℂ) ^ 2) / (4 * (1 : ℂ))) =
      ((Real.exp (-(ω ^ 2 / 4)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp, Complex.ofReal_mul]

private lemma hasDerivAt_gaussianCutoff {u₀ : ℝ} (hu₀ : 0 < u₀) :
    HasDerivAt gaussianCutoff
      (-(((2 * √Real.pi * u₀)⁻¹ * Real.exp (-(Real.log u₀ ^ 2 / 4)) : ℝ) : ℂ)) u₀ := by
  let r : ℝ := u₀ / 2
  have hr : 0 < r := half_pos hu₀
  let F : ℝ → ℝ → ℂ := fun u y ↦
    (u : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
      (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (y : ℂ) * Complex.I))
  let F' : ℝ → ℝ → ℂ := fun u y ↦
    -((u : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * Complex.I))) *
      Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2)
  let bound : ℝ → ℝ := fun y ↦ r ^ (-2 : ℝ) * Real.exp 1 * Real.exp (-1 * y ^ 2)
  have hball_pos : ∀ u ∈ Metric.ball u₀ r, r < u := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have := (abs_lt.mp hu).1; dsimp only [r] at *; linarith
  have hF_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (F u) volume := by
    filter_upwards [Metric.ball_mem_nhds u₀ hr] with u hu
    have hu_pos : 0 < u := hr.trans (hball_pos u hu)
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [F]
    refine (continuous_ofReal_cpow_neg_add_mul_I hu_pos 1).mul
      ((by fun_prop : Continuous _).div (by fun_prop) fun y h ↦ ?_)
    have := one_le_norm_one_add_mul_I y; rw [h, norm_zero] at this; linarith
  have hF_int : Integrable (F u₀) volume := by
    have hdom : Integrable (fun y : ℝ ↦ u₀⁻¹ * Real.exp 1 * Real.exp (-1 * y ^ 2)) volume :=
      (integrable_exp_neg_mul_sq one_pos).const_mul _
    obtain ⟨s, hs_nhds, hs_meas⟩ := hF_meas.exists_mem
    exact hdom.mono' (hs_meas u₀ (mem_of_mem_nhds hs_nhds))
      (Eventually.of_forall (norm_gaussianCutoffIntegrand_le hu₀))
  have hF'_meas : AEStronglyMeasurable (F' u₀) volume := by
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [F']
    exact (continuous_ofReal_cpow_neg_add_mul_I hu₀ 2).neg.mul (by fun_prop)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq one_pos).const_mul (r ^ (-2 : ℝ) * Real.exp 1)
  have hF'_bound : ∀ᵐ y ∂volume, ∀ u ∈ Metric.ball u₀ r, ‖F' u y‖ ≤ bound y :=
    Eventually.of_forall fun y u hu ↦ by
      have hu_gt : r < u := hball_pos u hu
      have hu_pos : 0 < u := hr.trans hu_gt
      dsimp only [F', bound]
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
        show (-((2 : ℂ) + (y : ℂ) * Complex.I)).re = -2 by simp, norm_cexp_one_add_mul_I_sq]
      have hur : u ^ (-2 : ℝ) ≤ r ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hr hu_gt.le (by norm_num)
      calc u ^ (-2 : ℝ) * (Real.exp 1 * Real.exp (-(y ^ 2)))
          ≤ r ^ (-2 : ℝ) * (Real.exp 1 * Real.exp (-(y ^ 2))) :=
            mul_le_mul_of_nonneg_right hur (by positivity)
        _ = r ^ (-2 : ℝ) * Real.exp 1 * Real.exp (-1 * y ^ 2) := by
            rw [show -(y ^ 2) = -1 * y ^ 2 by ring]; ring
  have hF_deriv : ∀ᵐ y ∂volume, ∀ u ∈ Metric.ball u₀ r, HasDerivAt (fun x ↦ F x y) (F' u y) u :=
    Eventually.of_forall fun y u hu ↦ by
      have hu_pos : 0 < u := hr.trans (hball_pos u hu)
      set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
      have hw_ne : w ≠ 0 := fun h ↦ by
        have := one_le_norm_one_add_mul_I y
        rw [show (1 : ℂ) + (y : ℂ) * Complex.I = w from rfl, h, norm_zero] at this; linarith
      have hlog_d : HasDerivAt (fun x : ℝ ↦ -w * (Real.log x : ℂ)) (-w * ((u : ℂ))⁻¹) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (Real.log x : ℂ)) (((u⁻¹ : ℝ) : ℂ)) u :=
          (Real.hasDerivAt_log hu_pos.ne').ofReal_comp
        simpa [Complex.ofReal_inv] using h1.const_mul (-w)
      have hexp_d := (hlog_d.cexp).mul_const (Complex.exp (w ^ 2) / w)
      have heq_ev : (fun x : ℝ ↦ Complex.exp (-w * (Real.log x : ℂ)) * (Complex.exp (w ^ 2) / w))
          =ᶠ[𝓝 u] fun x : ℝ ↦ F x y := by
        filter_upwards [Ioi_mem_nhds hu_pos] with x hx
        dsimp only [F, w]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          ← Complex.ofReal_log hx.le, mul_comm (-((1 : ℂ) + (y : ℂ) * Complex.I))]
      refine (hexp_d.congr_of_eventuallyEq heq_ev.symm).congr_deriv ?_
      dsimp only [F']
      have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hcpow2 : (u : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * Complex.I)) =
          Complex.exp (-w * (Real.log u : ℂ)) * (u : ℂ)⁻¹ := by
        rw [Complex.cpow_def_of_ne_zero hu_c, ← Complex.ofReal_log hu_pos.le]
        have hexp_u : (u : ℂ)⁻¹ = Complex.exp (-(Real.log u : ℂ)) := by
          rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hu_pos]
        rw [hexp_u, ← Complex.exp_add]
        congr 1; dsimp only [w]; ring
      have hw_eq : (1 : ℂ) + (y : ℂ) * Complex.I = w := rfl
      rw [hcpow2, hw_eq]
      field_simp [hw_ne, hu_c]
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u₀ hr) hF_meas hF_int hF'_meas hF'_bound hbound_int hF_deriv).2
  have hd_all := hd_int.const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹
  have hfun : (fun x : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, F x y) = gaussianCutoff := by
    ext x; exact (gaussianCutoff_def x).symm
  rw [hfun] at hd_all
  refine hd_all.congr_deriv ?_
  have hF'_eval : (∫ y : ℝ, F' u₀ y) =
      -((Real.exp (1 - 2 * Real.log u₀) : ℝ) : ℂ) *
        ∫ y : ℝ, Complex.exp (Complex.I * ((2 - Real.log u₀ : ℝ) : ℂ) * (y : ℂ)) *
          Complex.exp (-((y : ℂ) ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F']
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu₀.ne'),
      ← Complex.ofReal_log hu₀.le, Complex.ofReal_exp, neg_mul, ← Complex.exp_add,
      neg_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; linear_combination ((y : ℂ) ^ 2) * Complex.I_sq
  rw [hF'_eval, gaussian_fourier_unit (2 - Real.log u₀)]
  have hreal_alg : (2 * Real.pi)⁻¹ *
      (Real.exp (1 - 2 * Real.log u₀) * (√Real.pi * Real.exp (-((2 - Real.log u₀) ^ 2 / 4)))) =
      (2 * √Real.pi * u₀)⁻¹ * Real.exp (-(Real.log u₀ ^ 2 / 4)) := by
    have hu_exp : u₀⁻¹ = Real.exp (-Real.log u₀) := by
      rw [Real.exp_neg, Real.exp_log hu₀]
    have hcomb : Real.exp (1 - 2 * Real.log u₀) * Real.exp (-((2 - Real.log u₀) ^ 2 / 4)) =
        u₀⁻¹ * Real.exp (-(Real.log u₀ ^ 2 / 4)) := by
      rw [hu_exp, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hpi_sq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    calc (2 * Real.pi)⁻¹ *
            (Real.exp (1 - 2 * Real.log u₀) *
              (√Real.pi * Real.exp (-((2 - Real.log u₀) ^ 2 / 4))))
        = (2 * Real.pi)⁻¹ * √Real.pi *
            (Real.exp (1 - 2 * Real.log u₀) * Real.exp (-((2 - Real.log u₀) ^ 2 / 4))) := by ring
      _ = (2 * Real.pi)⁻¹ * √Real.pi * (u₀⁻¹ * Real.exp (-(Real.log u₀ ^ 2 / 4))) := by rw [hcomb]
      _ = (2 * √Real.pi * u₀)⁻¹ * Real.exp (-(Real.log u₀ ^ 2 / 4)) := by
          field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne', hu₀.ne']
          nlinarith [hpi_sq]
  calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (-((Real.exp (1 - 2 * Real.log u₀) : ℝ) : ℂ) *
          ((√Real.pi * Real.exp (-((2 - Real.log u₀) ^ 2 / 4)) : ℝ) : ℂ))
      = -((((2 * Real.pi)⁻¹ *
          (Real.exp (1 - 2 * Real.log u₀) *
            (√Real.pi * Real.exp (-((2 - Real.log u₀) ^ 2 / 4)))) : ℝ) : ℂ)) := by
        push_cast; ring
    _ = -(((2 * √Real.pi * u₀)⁻¹ * Real.exp (-(Real.log u₀ ^ 2 / 4)) : ℝ) : ℂ) := by
        rw [hreal_alg]

private lemma integrableOn_gaussianCutoffDeriv {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun v : ℝ ↦ (2 * √Real.pi * v)⁻¹ * Real.exp (-(Real.log v ^ 2 / 4)))
      (Set.Ioi u) volume := by
  have hdom : IntegrableOn (fun v : ℝ ↦ (Real.exp 4 / (2 * √Real.pi)) * v ^ (-3 : ℝ))
      (Set.Ioi u) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hu).const_mul _
  have hcont : ContinuousOn
      (fun v : ℝ ↦ (2 * √Real.pi * v)⁻¹ * Real.exp (-(Real.log v ^ 2 / 4))) (Set.Ioi u) := by
    refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun v (hv : v ∈ Set.Ioi u) ↦ ?_)
      (Real.continuous_exp.comp_continuousOn ?_)
    · have hv_pos : 0 < v := hu.trans hv; positivity
    · exact (((Real.continuousOn_log.mono fun v (hv : v ∈ Set.Ioi u) ↦
        (hu.trans hv).ne').pow 2).div_const 4).neg
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv_pos : 0 < v := hu.trans hv
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-(Real.log v ^ 2 / 4)) ≤ Real.exp 4 * v ^ (-2 : ℝ) := by
    calc Real.exp (-(Real.log v ^ 2 / 4))
        ≤ Real.exp (4 + (-2 : ℝ) * Real.log v) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log v - 4)])
      _ = Real.exp 4 * Real.exp (Real.log v * (-2 : ℝ)) := by
          rw [Real.exp_add, mul_comm (-2 : ℝ) (Real.log v)]
      _ = Real.exp 4 * v ^ (-2 : ℝ) := by rw [← Real.rpow_def_of_pos hv_pos]
  calc (2 * √Real.pi * v)⁻¹ * Real.exp (-(Real.log v ^ 2 / 4))
      ≤ (2 * √Real.pi * v)⁻¹ * (Real.exp 4 * v ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.exp 4 / (2 * √Real.pi)) * (v ^ (-1 : ℝ) * v ^ (-2 : ℝ)) := by
        rw [Real.rpow_neg_one, mul_inv]; ring
    _ = (Real.exp 4 / (2 * √Real.pi)) * v ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hv_pos]; norm_num

private lemma gaussianCutoff_eq_ofReal_setIntegral {u : ℝ} (hu : 0 < u) :
    gaussianCutoff u =
      ((∫ v in Set.Ioi u, (2 * √Real.pi * v)⁻¹ * Real.exp (-(Real.log v ^ 2 / 4)) : ℝ) : ℂ) := by
  let g : ℝ → ℝ := fun v ↦ (2 * √Real.pi * v)⁻¹ * Real.exp (-(Real.log v ^ 2 / 4))
  have hg_int := integrableOn_gaussianCutoffDeriv hu
  have htend_rhs : Tendsto (fun R : ℝ ↦ ((∫ v in u..R, g v : ℝ) : ℂ)) atTop
      (𝓝 ((∫ v in Set.Ioi u, g v : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (intervalIntegral_tendsto_integral_Ioi u hg_int tendsto_id)
  have htend_lhs : Tendsto (fun R : ℝ ↦ gaussianCutoff u - gaussianCutoff R) atTop
      (𝓝 (gaussianCutoff u)) := by
    simpa using tendsto_const_nhds.sub tendsto_gaussianCutoff_atTop
  have hev : (fun R : ℝ ↦ gaussianCutoff u - gaussianCutoff R) =ᶠ[atTop]
      fun R : ℝ ↦ ((∫ v in u..R, g v : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop u] with R hR
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := gaussianCutoff) (f' := fun v ↦ -((g v : ℝ) : ℂ))
      (fun v hv ↦ by
        rw [Set.uIcc_of_le hR] at hv
        exact hasDerivAt_gaussianCutoff (hu.trans_le hv.1))
      (by
        have hcont : ContinuousOn (fun v : ℝ ↦ -((g v : ℝ) : ℂ)) (Set.uIcc u R) := by
          rw [Set.uIcc_of_le hR]
          refine ContinuousOn.neg (Complex.continuous_ofReal.comp_continuousOn ?_)
          refine ContinuousOn.mul
            (ContinuousOn.inv₀ (by fun_prop) fun v (hv : v ∈ Set.Icc u R) ↦ ?_)
            (Real.continuous_exp.comp_continuousOn
              ((((Real.continuousOn_log.mono fun v (hv : v ∈ Set.Icc u R) ↦
                (hu.trans_le hv.1).ne').pow 2).div_const 4).neg))
          have := hu.trans_le hv.1; positivity
        exact hcont.intervalIntegrable)
    rw [intervalIntegral.integral_neg] at hftc
    have hofReal : (∫ v in u..R, ((g v : ℝ) : ℂ)) = ((∫ v in u..R, g v : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
      exact integral_ofReal (𝕜 := ℂ)
    rw [hofReal] at hftc
    linear_combination hftc
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr' hev.symm)

/-- Real derivative of `(gaussianCutoff ·).re` on `(0, ∞)`. -/
theorem hasDerivAt_gaussianCutoff_re {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ (gaussianCutoff x).re)
      (-((2 * √Real.pi * u)⁻¹ * Real.exp (-(Real.log u ^ 2 / 4)))) u := by
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
    (hasDerivAt_gaussianCutoff hu)).congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re]

/-- For `u > 0`, `gaussianCutoff u` is real (`gaussianCutoff u = ((gaussianCutoff u).re : ℂ)`). -/
theorem gaussianCutoff_eq_ofReal_re {u : ℝ} (hu : 0 < u) :
    gaussianCutoff u = ((gaussianCutoff u).re : ℂ) := by
  rw [gaussianCutoff_eq_ofReal_setIntegral hu, Complex.ofReal_re]

/-- For `u > 0`, `0 ≤ (gaussianCutoff u).re`. -/
theorem re_gaussianCutoff_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ (gaussianCutoff u).re := by
  rw [gaussianCutoff_eq_ofReal_setIntegral hu, Complex.ofReal_re]
  exact setIntegral_nonneg measurableSet_Ioi fun v hv ↦ by
    have hv_pos : 0 < v := hu.trans hv
    positivity

/-- For `u > 0`, `(gaussianCutoff u).re ≤ 1`. -/
theorem re_gaussianCutoff_le_one {u : ℝ} (hu : 0 < u) :
    (gaussianCutoff u).re ≤ 1 := by
  let g : ℝ → ℝ := fun v ↦ (2 * √Real.pi * v)⁻¹ * Real.exp (-(Real.log v ^ 2 / 4))
  let H : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, Real.exp (-(s ^ 2))
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-(s ^ 2))
  have hφ_cont : Continuous φ := by fun_prop
  have hH_deriv : ∀ x : ℝ, HasDerivAt H (Real.exp (-(x ^ 2))) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (hφ_cont.intervalIntegrable 0 x)
      (hφ_cont.stronglyMeasurableAtFilter _ _)
      hφ_cont.continuousAt
  have h_le_one : ∀ R : ℝ, u ≤ R → (gaussianCutoff u).re - (gaussianCutoff R).re ≤ 1 := by
    intro R hR
    have hg_cont : ContinuousOn (fun v : ℝ ↦ -g v) (Set.uIcc u R) := by
      rw [Set.uIcc_of_le hR]
      refine ContinuousOn.neg (ContinuousOn.mul
        (ContinuousOn.inv₀ (by fun_prop) fun v (hv : v ∈ Set.Icc u R) ↦ ?_)
        (Real.continuous_exp.comp_continuousOn
          ((((Real.continuousOn_log.mono fun v (hv : v ∈ Set.Icc u R) ↦
            (hu.trans_le hv.1).ne').pow 2).div_const 4).neg)))
      have : 0 < v := hu.trans_le hv.1; positivity
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v : ℝ ↦ (gaussianCutoff v).re) (f' := fun v : ℝ ↦ -g v)
      (fun v hv ↦ by
        rw [Set.uIcc_of_le hR] at hv
        exact hasDerivAt_gaussianCutoff_re (hu.trans_le hv.1))
      hg_cont.intervalIntegrable
    have hsub_eq : (gaussianCutoff u).re - (gaussianCutoff R).re = ∫ v in u..R, g v := by
      rw [intervalIntegral.integral_neg] at hftc; linarith
    have hF_deriv : ∀ v ∈ Set.uIcc u R,
        HasDerivAt (fun x : ℝ ↦ (√Real.pi)⁻¹ * H (Real.log x / 2)) (g v) v := by
      intro v hv
      rw [Set.uIcc_of_le hR] at hv
      have hv_pos : 0 < v := hu.trans_le hv.1
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log x / 2) (v⁻¹ / 2) v :=
        (Real.hasDerivAt_log hv_pos.ne').div_const 2
      have hc := ((hH_deriv (Real.log v / 2)).comp v hlog).const_mul (√Real.pi)⁻¹
      refine hc.congr_deriv ?_
      dsimp only [g]
      have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hv0 : v ≠ 0 := hv_pos.ne'
      rw [show -((Real.log v / 2) ^ 2) = -(Real.log v ^ 2 / 4) by ring]
      field_simp [hpi, hv0]
    have hg_cont_pos : ContinuousOn g (Set.uIcc u R) :=
      hg_cont.neg.congr fun _ _ ↦ (neg_neg _).symm
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      hg_cont_pos.intervalIntegrable
    have hsub_H : (√Real.pi)⁻¹ * H (Real.log R / 2) - (√Real.pi)⁻¹ * H (Real.log u / 2) =
        (√Real.pi)⁻¹ * ∫ s in (Real.log u / 2)..(Real.log R / 2), Real.exp (-(s ^ 2)) := by
      dsimp only [H]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (μ := volume) 0 (Real.log u / 2))
        (hφ_cont.intervalIntegrable (μ := volume) (Real.log u / 2) (Real.log R / 2))
      dsimp only [φ] at hsplit
      rw [← hsplit]
      ring
    have hlog_le : Real.log u / 2 ≤ Real.log R / 2 :=
      div_le_div_of_nonneg_right (Real.log_le_log hu hR) (by norm_num)
    have hint_gauss : Integrable (fun s : ℝ ↦ Real.exp (-1 * s ^ 2)) volume :=
      integrable_exp_neg_mul_sq one_pos
    have hint_gauss' : Integrable (fun s : ℝ ↦ Real.exp (-(s ^ 2))) volume :=
      hint_gauss.congr (Eventually.of_forall fun s ↦ by dsimp only; rw [neg_one_mul])
    have hint_le_full : (∫ s in (Real.log u / 2)..(Real.log R / 2), Real.exp (-(s ^ 2))) ≤
        ∫ s : ℝ, Real.exp (-(s ^ 2)) := by
      rw [intervalIntegral.integral_of_le hlog_le]
      exact setIntegral_le_integral hint_gauss'
        (Eventually.of_forall fun s ↦ (Real.exp_pos _).le)
    have hfull : (∫ s : ℝ, Real.exp (-(s ^ 2))) = √Real.pi := by
      have h := integral_gaussian (1 : ℝ)
      rw [div_one] at h
      refine (integral_congr_ae (Eventually.of_forall fun s ↦ ?_)).trans h
      rw [neg_one_mul]
    have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [hsub_eq, hint_eq, hsub_H]
    calc (√Real.pi)⁻¹ * ∫ s in (Real.log u / 2)..(Real.log R / 2), Real.exp (-(s ^ 2))
        ≤ (√Real.pi)⁻¹ * √Real.pi :=
          mul_le_mul_of_nonneg_left (hint_le_full.trans_eq hfull) (inv_nonneg.mpr hsqrt_pos.le)
      _ = 1 := inv_mul_cancel₀ hsqrt_pos.ne'
  have htend_zero : Tendsto (fun R : ℝ ↦ (gaussianCutoff R).re) atTop (𝓝 0) :=
    (Complex.continuous_re.continuousAt.tendsto.comp tendsto_gaussianCutoff_atTop).trans
      (by simp)
  have htend_sub : Tendsto (fun R : ℝ ↦ (gaussianCutoff u).re - (gaussianCutoff R).re)
      atTop (𝓝 ((gaussianCutoff u).re - 0)) :=
    tendsto_const_nhds.sub htend_zero
  rw [sub_zero] at htend_sub
  exact le_of_tendsto htend_sub
    (by filter_upwards [eventually_ge_atTop u] with R hR; exact h_le_one R hR)

/-- Uniform rapid-decay and boundedness estimate `(gaussianCutoff u).re ≤ C_Φ * min 1 (u ^ (-A))`
for all `A ≥ 0` and `u > 0`. -/
theorem exists_re_gaussianCutoff_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ C_Φ : ℝ, 0 < C_Φ ∧ ∀ u : ℝ, 0 < u →
      (gaussianCutoff u).re ≤ C_Φ * min 1 (u ^ (-A)) := by
  let B : ℝ := max A 1
  have hB_ge1 : 1 ≤ B := le_max_right A 1
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge1
  let C_tail : ℝ := Real.exp (B ^ 2) / (2 * B * √Real.pi)
  let C_Φ : ℝ := max 1 C_tail
  refine ⟨C_Φ, by positivity, fun u hu ↦ ?_⟩
  rcases le_or_gt 1 u with hu1 | hu1
  · have hmin : min 1 (u ^ (-A)) = u ^ (-A) :=
      min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hu1 (neg_nonpos.mpr hA))
    rw [hmin]
    let g : ℝ → ℝ := fun v ↦ (2 * √Real.pi * v)⁻¹ * Real.exp (-(Real.log v ^ 2 / 4))
    have hg_re : (gaussianCutoff u).re = ∫ v in Set.Ioi u, g v := by
      rw [gaussianCutoff_eq_ofReal_setIntegral hu, Complex.ofReal_re]
    have hg_bd : ∀ v : ℝ, 0 < v →
        g v ≤ (Real.exp (B ^ 2) / (2 * √Real.pi)) * v ^ (-(B + 1)) := by
      intro v hv
      dsimp only [g]
      have hexp : Real.exp (-(Real.log v ^ 2 / 4)) ≤ Real.exp (B ^ 2) * v ^ (-B) := by
        calc Real.exp (-(Real.log v ^ 2 / 4))
            ≤ Real.exp (B ^ 2 + (-B) * Real.log v) :=
              Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log v / 2 - B)])
          _ = Real.exp (B ^ 2) * Real.exp (Real.log v * (-B)) := by
              rw [Real.exp_add, mul_comm (-B) (Real.log v)]
          _ = Real.exp (B ^ 2) * v ^ (-B) := by rw [← Real.rpow_def_of_pos hv]
      calc (2 * √Real.pi * v)⁻¹ * Real.exp (-(Real.log v ^ 2 / 4))
          ≤ (2 * √Real.pi * v)⁻¹ * (Real.exp (B ^ 2) * v ^ (-B)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (Real.exp (B ^ 2) / (2 * √Real.pi)) * (v ^ (-1 : ℝ) * v ^ (-B)) := by
            rw [Real.rpow_neg_one, mul_inv]; ring
        _ = (Real.exp (B ^ 2) / (2 * √Real.pi)) * v ^ (-(B + 1)) := by
            rw [← Real.rpow_add hv]; congr 2; ring
    have h_decay : (∫ v in Set.Ioi u, g v) ≤ C_tail * u ^ (-B) := by
      have hlt : -(B + 1) < -1 := by linarith
      have hdom := (integrableOn_Ioi_rpow_of_lt hlt hu).const_mul
        (Real.exp (B ^ 2) / (2 * √Real.pi))
      have hle := setIntegral_mono_on (integrableOn_gaussianCutoffDeriv hu) hdom measurableSet_Ioi
        fun v hv ↦ hg_bd v (hu.trans hv)
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt hu] at hle
      refine hle.trans_eq ?_
      have halg : -(B + 1) + 1 = -B := by ring
      rw [halg]
      dsimp only [C_tail]
      field_simp [hB_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    have hrpow_le : u ^ (-B) ≤ u ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [le_max_left A 1])
    calc (gaussianCutoff u).re
        = ∫ v in Set.Ioi u, g v := hg_re
      _ ≤ C_tail * u ^ (-B) := h_decay
      _ ≤ C_tail * u ^ (-A) :=
          mul_le_mul_of_nonneg_left hrpow_le (by dsimp only [C_tail]; positivity)
      _ ≤ C_Φ * u ^ (-A) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu.le _)
  · have hmin : min 1 (u ^ (-A)) = 1 :=
      min_eq_left (by
        have h := Real.rpow_le_rpow_of_exponent_ge hu hu1.le (neg_nonpos.mpr hA)
        simpa using h)
    rw [hmin, mul_one]
    exact (re_gaussianCutoff_le_one hu).trans (le_max_left _ _)

/-! ### 2. Diagonal Sum Contour Shift Across the Double Pole at $w = 0$ -/

/-- Diagonal Gaussian-Mellin sum
$D(t) = 2 \sum_{n=0}^\infty \frac{1}{n+1} \mathrm{Re}\,\Phi(2\pi(n+1)^2/t)$. -/
@[expose] noncomputable def diagonalCutoffSum (t : ℝ) : ℝ :=
  2 * ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ *
    (gaussianCutoff (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t)).re

/-- Definitional expansion of `PaperLib.RiemannZeta.diagonalCutoffSum`. -/
theorem diagonalCutoffSum_def (t : ℝ) :
    diagonalCutoffSum t =
      2 * ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ *
        (gaussianCutoff (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t)).re :=
  rfl

private noncomputable def diagMellinIntegrand (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (w * (Real.log (t / (2 * Real.pi)) : ℂ)) *
    riemannZeta (1 + 2 * w) * (Complex.exp (w ^ 2) / w)

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |y|)) volume := by
  have hL : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * |y|)) (Set.Iic (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Iic hc 0).congr_fun ?_ measurableSet_Iic
    intro y hy
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp hy)]
    ring_nf
  have hR : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * |y|)) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun ?_ measurableSet_Ioi
    intro y hy
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hy)]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hL.union hR

private lemma diagonalCutoffSum_eq_re_integral {t : ℝ} (ht : 0 < t) :
    diagonalCutoffSum t =
      (Real.pi⁻¹ * ∫ y : ℝ, diagMellinIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)).re := by
  have hsum3 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-3 : ℝ)) := by
    have h := (Real.summable_nat_rpow.mpr (by norm_num : (-3 : ℝ) < -1)).comp_injective
      Nat.succ_injective
    exact h.congr fun n ↦ by simp [Function.comp]
  let G_n : ℕ → ℝ → ℂ := fun n y ↦
    ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
      ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
      (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (y : ℂ) * Complex.I))
  have hdom_y : Integrable
      (fun y : ℝ ↦ (t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)) volume :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hG_norm : ∀ (n : ℕ) (y : ℝ),
      ‖G_n n y‖ ≤ ((n : ℝ) + 1) ^ (-3 : ℝ) *
        ((t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)) := by
    intro n y
    have hu_pos : 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t := by positivity
    dsimp only [G_n]
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpt := norm_gaussianCutoffIntegrand_le hu_pos y
    have halg : ((n : ℝ) + 1)⁻¹ *
        ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t)⁻¹ * Real.exp 1 * Real.exp (-1 * y ^ 2)) =
        ((n : ℝ) + 1) ^ (-3 : ℝ) *
          ((t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)) := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le, Real.rpow_natCast]
      field_simp [hn.ne', Real.pi_ne_zero, ht.ne']
    exact (mul_le_mul_of_nonneg_left hpt (by positivity)).trans_eq halg
  have hG_int : ∀ n : ℕ, Integrable (G_n n) volume := by
    intro n
    have hu_pos : 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t := by positivity
    refine (hdom_y.const_mul (((n : ℝ) + 1) ^ (-3 : ℝ))).mono' ?_
      (Eventually.of_forall (hG_norm n))
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [G_n]
    refine (continuous_const.mul (continuous_ofReal_cpow_neg_add_mul_I hu_pos 1)).mul
      ((by fun_prop : Continuous _).div (by fun_prop) fun y h ↦ ?_)
    have := one_le_norm_one_add_mul_I y; rw [h, norm_zero] at this; linarith
  let I_dom : ℝ := ∫ y : ℝ, (t / (2 * Real.pi)) * Real.exp 1 * Real.exp (-1 * y ^ 2)
  have hsum_int : Summable (fun n : ℕ ↦ ∫ y : ℝ, ‖G_n n y‖) := by
    refine (hsum3.mul_right I_dom).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hle := integral_mono (hG_int n).norm (hdom_y.const_mul (((n : ℝ) + 1) ^ (-3 : ℝ)))
      (hG_norm n)
    rwa [integral_const_mul] at hle
  have hlhs_c : ((diagonalCutoffSum t : ℝ) : ℂ) =
      ((Real.pi⁻¹ : ℝ) : ℂ) * ∑' n : ℕ, ∫ y : ℝ, G_n n y := by
    rw [diagonalCutoffSum_def, Complex.ofReal_mul, Complex.ofReal_tsum,
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hu_pos : 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t := by positivity
    rw [Complex.ofReal_mul, ← gaussianCutoff_eq_ofReal_re hu_pos, gaussianCutoff_def]
    dsimp only [G_n]
    have hconst : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
        (∫ y : ℝ, ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^
            (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) / ((1 : ℂ) + (y : ℂ) * Complex.I))) =
        ∫ y : ℝ, ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
          ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^ (-((1 : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) ^ 2) /
            ((1 : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have h2pi : ∀ z : ℂ,
        ((2 : ℝ) : ℂ) * (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * z)) =
        ((Real.pi⁻¹ : ℝ) : ℂ) * (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * z) := fun z ↦ by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [h2pi, hconst]
  have htsum_y : ∀ y : ℝ, (∑' n : ℕ, G_n n y) =
      diagMellinIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    dsimp only [G_n, diagMellinIntegrand]
    set w : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
    have hre3 : 1 < (1 + 2 * w).re := by simp [w]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre3, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have hu_pos : 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t := by positivity
    have hlog_u : Real.log (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t) =
        2 * Real.log ((n : ℝ) + 1) - Real.log (t / (2 * Real.pi)) := by
      rw [Real.log_div (by positivity) ht.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_div ht.ne' (by positivity)]
      push_cast; ring
    have hcpow_u : ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^ (-w) =
        Complex.exp (w * (Real.log (t / (2 * Real.pi)) : ℂ)) *
          Complex.exp (-(2 * w) * (Real.log ((n : ℝ) + 1) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
        ← Complex.ofReal_log hu_pos.le, hlog_u, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hcpow_n : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(2 * w) * (Real.log ((n : ℝ) + 1) : ℂ)) =
        1 / ((n : ℂ) + 1) ^ (1 + 2 * w) := by
      have hn_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [one_div, hn_eq, ← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le]
      have hinv_n : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) =
          Complex.exp (-(Real.log ((n : ℝ) + 1) : ℂ)) := by
        rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hn_pos, Complex.ofReal_inv]
      rw [hinv_n, ← Complex.exp_add]; congr 1; ring
    calc ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
            ((2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t : ℝ) : ℂ) ^ (-w) *
            (Complex.exp (w ^ 2) / w)
        = Complex.exp (w * (Real.log (t / (2 * Real.pi)) : ℂ)) *
            (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
              Complex.exp (-(2 * w) * (Real.log ((n : ℝ) + 1) : ℂ))) *
            (Complex.exp (w ^ 2) / w) := by rw [hcpow_u]; ring
      _ = Complex.exp (w * (Real.log (t / (2 * Real.pi)) : ℂ)) *
            (1 / ((n : ℂ) + 1) ^ (1 + 2 * w)) * (Complex.exp (w ^ 2) / w) := by rw [hcpow_n]
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hsum_int] at hlhs_c
  simp_rw [htsum_y] at hlhs_c
  have hre := congrArg Complex.re hlhs_c
  simpa using hre

private lemma integrable_diagMellinIntegrand_vertical (t : ℝ) {σ : ℝ}
    (hσ : σ ∈ ({(-(1 / 2 : ℝ)), (1 : ℝ)} : Set ℝ)) :
    Integrable (fun y : ℝ ↦ diagMellinIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)) volume := by
  obtain ⟨Cζ, Aζ, hCζ, _, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1) 3
  obtain ⟨B_g, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := Aζ) (η := 1 / 2) (by norm_num)
  have hσ_ne0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  let L_t : ℂ := (Real.log (t / (2 * Real.pi)) : ℂ)
  have hcont : Continuous
      (fun y : ℝ ↦ diagMellinIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    set w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hw0 : w ≠ 0 := fun h ↦ hσ_ne0 (by simpa [w] using congrArg Complex.re h)
    have h12w : 1 + 2 * w ≠ 1 := fun h ↦ hw0 (by linear_combination (1 / 2 : ℂ) * h)
    have hd_e1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z * L_t)) w :=
      Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.mul_const L_t)
    have hd_z : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (1 + 2 * z)) w :=
      (differentiableAt_riemannZeta h12w).comp w
        ((differentiableAt_const 1).add (differentiableAt_id.const_mul 2))
    have hd_e2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (z ^ 2) / z) w :=
      (Complex.differentiable_exp.differentiableAt.comp w
        (differentiableAt_id.pow 2)).div differentiableAt_id hw0
    have hd : DifferentiableAt ℂ (diagMellinIntegrand t) w := (hd_e1.mul hd_z).mul hd_e2
    exact hd.continuousAt.comp (f := fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * Complex.I) (by fun_prop)
  obtain ⟨M_c, hM_c⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
  let E_σ : ℝ := Real.exp (σ * Real.log (t / (2 * Real.pi)) + σ ^ 2)
  let K_σ : ℝ := max (max M_c 0 * Real.exp (1 / 2))
    (2 * E_σ * Cζ * (3 : ℝ) ^ (max Aζ 0) * B_g)
  have hdom_σ : Integrable (fun y : ℝ ↦ K_σ * Real.exp (-(1 / 2) * |y|)) volume := by
    have h1 := integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h1.congr (Eventually.of_forall fun y ↦ by dsimp only)).const_mul K_σ
  refine hdom_σ.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rcases le_or_gt (1 : ℝ) |y| with hy | hy
  · set w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hσ_bds : -(1 / 2 : ℝ) ≤ σ ∧ σ ≤ 1 := by
      rcases hσ with rfl | rfl <;> constructor <;> norm_num
    have hζ := hζ_strip (1 + 2 * w)
      (by simp [w]; linarith [hσ_bds.1]) (by simp [w]; linarith [hσ_bds.2])
      (by simp [w, abs_mul]; linarith)
    have him_2w : |(1 + 2 * w).im| = 2 * |y| := by simp [w, abs_mul]
    rw [him_2w] at hζ
    have hrpow_2y : (1 + 2 * |y|) ^ Aζ ≤ (3 : ℝ) ^ (max Aζ 0) * (1 + |y|) ^ Aζ := by
      rcases le_or_gt 0 Aζ with hA | hA
      · rw [max_eq_left hA, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y]) hA
      · have h1 : (1 + 2 * |y|) ^ Aζ ≤ (1 + |y|) ^ Aζ :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [abs_nonneg y]) hA.le
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (max Aζ 0) :=
          Real.one_le_rpow (by norm_num) (le_max_right _ _)
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |y|) Aζ]
    have hw_inv : ‖w‖⁻¹ ≤ 2 := by
      have hw_ge : (1 / 2 : ℝ) ≤ ‖w‖ := by
        calc (1 / 2 : ℝ) ≤ |y| := by linarith
          _ = |w.im| := by simp [w]
          _ ≤ ‖w‖ := Complex.abs_im_le_norm w
      rw [inv_le_comm₀ (by linarith) two_pos]; norm_num; exact hw_ge
    dsimp only [diagMellinIntegrand]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (w * (Real.log (t / (2 * Real.pi)) : ℂ)).re =
        σ * Real.log (t / (2 * Real.pi)) := by simp [w, Complex.mul_re]
    have hre2 : (w ^ 2).re = σ ^ 2 - y ^ 2 := by rw [sq]; simp [w, Complex.mul_re]; ring
    rw [hre1, hre2, sub_eq_add_neg, Real.exp_add]
    have hy_sq : Real.exp (-(y ^ 2)) ≤
        Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : |y| ≤ |y| ^ 2 := by nlinarith
      rw [sq_abs] at this; linarith
    have hcomb_exp : Real.exp (σ * Real.log (t / (2 * Real.pi))) * Real.exp (σ ^ 2) = E_σ := by
      dsimp only [E_σ]; rw [← Real.exp_add]
    have hB_y := hB_bd |y| (abs_nonneg y)
    have hpos_c : 0 ≤ 2 * E_σ * Cζ * (3 : ℝ) ^ (max Aζ 0) := by dsimp only [E_σ]; positivity
    calc Real.exp (σ * Real.log (t / (2 * Real.pi))) * ‖riemannZeta (1 + 2 * w)‖ *
          (Real.exp (σ ^ 2) * Real.exp (-(y ^ 2)) / ‖w‖)
        = Real.exp (σ * Real.log (t / (2 * Real.pi))) * Real.exp (σ ^ 2) *
            ‖riemannZeta (1 + 2 * w)‖ * ‖w‖⁻¹ * Real.exp (-(y ^ 2)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ E_σ * (Cζ * ((3 : ℝ) ^ (max Aζ 0) * (1 + |y|) ^ Aζ)) * 2 *
            (Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|)) := by
          rw [hcomb_exp]
          exact mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_left
                (hζ.trans (mul_le_mul_of_nonneg_left hrpow_2y hCζ.le)) (Real.exp_pos _).le)
              hw_inv (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
            hy_sq (Real.exp_pos _).le (by positivity)
      _ = ((2 * E_σ * Cζ * (3 : ℝ) ^ (max Aζ 0)) *
            ((1 + |y|) ^ Aζ * Real.exp (-(1 / 2) * |y|))) *
            Real.exp (-(1 / 2) * |y|) := by ring
      _ ≤ ((2 * E_σ * Cζ * (3 : ℝ) ^ (max Aζ 0)) * B_g) * Real.exp (-(1 / 2) * |y|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_y hpos_c) (Real.exp_pos _).le
      _ ≤ K_σ * Real.exp (-(1 / 2) * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := abs_lt.mp hy |> fun h ↦ ⟨h.1.le, h.2.le⟩
    have hexp1 : 1 ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2) * |y|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have hM_le : ‖diagMellinIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ max M_c 0 :=
      (hM_c y hy_Icc).trans (le_max_left _ _)
    calc ‖diagMellinIntegrand t ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ max M_c 0 * 1 := by linarith
      _ ≤ max M_c 0 * (Real.exp (1 / 2) * Real.exp (-(1 / 2) * |y|)) :=
          mul_le_mul_of_nonneg_left hexp1 (le_max_right _ _)
      _ = (max M_c 0 * Real.exp (1 / 2)) * Real.exp (-(1 / 2) * |y|) := by ring
      _ ≤ K_σ * Real.exp (-(1 / 2) * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma tendsto_diagMellinIntegrand_horizontal (t : ℝ) {ε : ℝ} (hε : |ε| = 1) :
    Tendsto (fun R : ℝ ↦
      ∫ x : ℝ in (-(1 / 2 : ℝ))..1,
        diagMellinIntegrand t ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  obtain ⟨Cζ, Aζ, hCζ, _, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1) 3
  obtain ⟨B_g, _, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := Aζ) (η := 1 / 2) (by norm_num)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let E_max : ℝ := Real.exp (|Real.log (t / (2 * Real.pi))| + 1)
  let C_h : ℝ := (3 / 2) * (E_max * Cζ * (3 : ℝ) ^ (max Aζ 0) * B_g)
  have hup : Tendsto (fun R : ℝ ↦ C_h * Real.exp (-(1 / 2) * R)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul C_h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have habs : |ε * R| = R := by rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)]
  have hbd_x : ∀ x ∈ Set.uIoc (-(1 / 2 : ℝ)) 1,
      ‖diagMellinIntegrand t ((x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I)‖ ≤
        (E_max * Cζ * (3 : ℝ) ^ (max Aζ 0) * B_g) * Real.exp (-(1 / 2) * R) := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    set w : ℂ := (x : ℂ) + ((ε * R : ℝ) : ℂ) * Complex.I
    have hζ := hζ_strip (1 + 2 * w)
      (by simp [w]; linarith [hx.1]) (by simp [w]; linarith [hx.2])
      (by simp [w, abs_mul, habs]; linarith)
    have him_2w : |(1 + 2 * w).im| = 2 * R := by simp [w, abs_mul, habs]
    rw [him_2w] at hζ
    have hrpow_2R : (1 + 2 * R) ^ Aζ ≤ (3 : ℝ) ^ (max Aζ 0) * (1 + R) ^ Aζ := by
      rcases le_or_gt 0 Aζ with hA | hA
      · rw [max_eq_left hA, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hA
      · have h1 : (1 + 2 * R) ^ Aζ ≤ (1 + R) ^ Aζ :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hA.le
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (max Aζ 0) :=
          Real.one_le_rpow (by norm_num) (le_max_right _ _)
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + R) Aζ]
    have hw_inv : ‖w‖⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by
        calc (1 : ℝ) ≤ R := hR
          _ = |w.im| := by simp [w, habs]
          _ ≤ ‖w‖ := Complex.abs_im_le_norm w)
    dsimp only [diagMellinIntegrand]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (w * (Real.log (t / (2 * Real.pi)) : ℂ)).re =
        x * Real.log (t / (2 * Real.pi)) := by simp [w, Complex.mul_re]
    have hre2 : (w ^ 2).re = x ^ 2 - R ^ 2 := by
      rw [sq]; simp [w, Complex.mul_re]
      have hε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
      nlinarith
    rw [hre1, hre2, sub_eq_add_neg, Real.exp_add]
    have hexp_x : Real.exp (x * Real.log (t / (2 * Real.pi))) * Real.exp (x ^ 2) ≤ E_max := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have h1 : x * Real.log (t / (2 * Real.pi)) ≤ |Real.log (t / (2 * Real.pi))| := by
        calc x * Real.log (t / (2 * Real.pi))
            ≤ |x * Real.log (t / (2 * Real.pi))| := le_abs_self _
          _ = |x| * |Real.log (t / (2 * Real.pi))| := abs_mul _ _
          _ ≤ 1 * |Real.log (t / (2 * Real.pi))| :=
              mul_le_mul_of_nonneg_right hx_abs (abs_nonneg _)
          _ = _ := one_mul _
      have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      linarith
    have hR_sq : Real.exp (-(R ^ 2)) ≤ Real.exp (-(1 / 2) * R) * Real.exp (-(1 / 2) * R) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hB_R := hB_bd R (by linarith)
    have hpos_c : 0 ≤ E_max * Cζ * (3 : ℝ) ^ (max Aζ 0) := by dsimp only [E_max]; positivity
    calc Real.exp (x * Real.log (t / (2 * Real.pi))) * ‖riemannZeta (1 + 2 * w)‖ *
          (Real.exp (x ^ 2) * Real.exp (-(R ^ 2)) / ‖w‖)
        = (Real.exp (x * Real.log (t / (2 * Real.pi))) * Real.exp (x ^ 2)) *
            ‖riemannZeta (1 + 2 * w)‖ * ‖w‖⁻¹ * Real.exp (-(R ^ 2)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ E_max * (Cζ * ((3 : ℝ) ^ (max Aζ 0) * (1 + R) ^ Aζ)) * 1 *
            (Real.exp (-(1 / 2) * R) * Real.exp (-(1 / 2) * R)) :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul hexp_x
                (hζ.trans (mul_le_mul_of_nonneg_left hrpow_2R hCζ.le))
                (norm_nonneg _) (by dsimp only [E_max]; positivity))
              hw_inv (inv_nonneg.mpr (norm_nonneg _)) (by dsimp only [E_max]; positivity))
            hR_sq (Real.exp_pos _).le (by dsimp only [E_max]; positivity)
      _ = ((E_max * Cζ * (3 : ℝ) ^ (max Aζ 0)) *
            ((1 + R) ^ Aζ * Real.exp (-(1 / 2) * R))) * Real.exp (-(1 / 2) * R) := by ring
      _ ≤ ((E_max * Cζ * (3 : ℝ) ^ (max Aζ 0)) * B_g) * Real.exp (-(1 / 2) * R) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_R hpos_c) (Real.exp_pos _).le
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd_x
  rw [show |(1 : ℝ) - -(1 / 2 : ℝ)| = 3 / 2 by norm_num] at hnorm_int
  exact hnorm_int.trans_eq (by dsimp only [C_h]; ring)

private lemma integral_diagMellinIntegrand_one_eq (t : ℝ) :
    (∫ y : ℝ, diagMellinIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) *
        (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
          Real.eulerMascheroniConstant : ℝ) : ℂ) +
      ∫ y : ℝ, diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I) := by
  let L_t : ℂ := (Real.log (t / (2 * Real.pi)) : ℂ)
  let F : ℂ → ℂ := fun w ↦
    (1 / 2 : ℂ) * Complex.exp (w * L_t) * zetaMulSubOne (1 + 2 * w) * Complex.exp (w ^ 2)
  have hF_diff : Differentiable ℂ F :=
    (((differentiable_const _).mul (Complex.differentiable_exp.comp
      (differentiable_id.mul_const L_t))).mul
      (differentiable_zetaMulSubOne.comp ((differentiable_const 1).add
        (differentiable_id.const_mul 2)))).mul
      (Complex.differentiable_exp.comp (differentiable_id.pow 2))
  have hderiv_F0 : deriv F 0 =
      (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
        Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    have hd_e1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * L_t)) L_t 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ w * L_t) L_t 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const L_t
      simpa using h1.cexp
    have hd_z : HasDerivAt (fun w : ℂ ↦ zetaMulSubOne (1 + 2 * w))
        (2 * (Real.eulerMascheroniConstant : ℂ)) 0 := by
      have hlin : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + 2 * w) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).const_add (1 : ℂ)
      have hc := HasDerivAt.comp (0 : ℂ) (by simpa using hasDerivAt_zetaMulSubOne_one) hlin
      exact hc.congr_deriv (by ring)
    have hd_e2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2)) 0 0 := by
      have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℂ)
      simpa using hsq.cexp
    have hd_F : HasDerivAt F
        (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
          Real.eulerMascheroniConstant : ℝ) : ℂ) 0 := by
      refine (((hd_e1.const_mul (1 / 2 : ℂ)).mul hd_z).mul hd_e2).congr_deriv ?_
      simp only [L_t, zero_mul, Complex.exp_zero, mul_zero, add_zero, zetaMulSubOne_one,
        zero_pow two_ne_zero, Pi.mul_apply]
      push_cast; ring
    exact hd_F.deriv
  have hint_1 : Integrable
      (fun y : ℝ ↦ diagMellinIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) volume :=
    (integrable_diagMellinIntegrand_vertical t (σ := 1) (Or.inr rfl)).congr
      (Eventually.of_forall fun _ ↦ by push_cast; rfl)
  have hint_nh : Integrable
      (fun y : ℝ ↦ diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I)) volume :=
    (integrable_diagMellinIntegrand_vertical t (σ := -(1 / 2)) (Or.inl rfl)).congr
      (Eventually.of_forall fun _ ↦ by push_cast; rfl)
  have htend_1 : Tendsto (fun R : ℝ ↦
      ∫ y in (-R)..R, diagMellinIntegrand t (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, diagMellinIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_1 tendsto_neg_atTop_atBot tendsto_id).congr
      fun _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by push_cast; rfl
  have htend_nh : Tendsto (fun R : ℝ ↦
      ∫ y in (-R)..R, diagMellinIntegrand t (((-(1 / 2 : ℝ)) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_nh tendsto_neg_atTop_atBot tendsto_id).congr
      fun _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by push_cast; rfl
  have htend_bot : Tendsto (fun R : ℝ ↦
      ∫ x in (-(1 / 2 : ℝ))..1, diagMellinIntegrand t ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) :=
    (tendsto_diagMellinIntegrand_horizontal t (ε := -1) (by norm_num)).congr fun _ ↦ by simp
  have htend_top : Tendsto (fun R : ℝ ↦
      ∫ x in (-(1 / 2 : ℝ))..1, diagMellinIntegrand t ((x : ℂ) + (R : ℂ) * Complex.I))
      atTop (𝓝 0) :=
    (tendsto_diagMellinIntegrand_horizontal t (ε := 1) (by norm_num)).congr fun _ ↦ by simp
  have hrect_ev : ∀ᶠ R : ℝ in atTop,
      rectInt (diagMellinIntegrand t) (-(1 / 2)) 1 (-R) R =
        2 * (Real.pi : ℂ) * Complex.I * deriv F 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hcongr : rectInt (diagMellinIntegrand t) (-(1 / 2)) 1 (-R) R =
        rectInt (fun w : ℂ ↦ F w / (w - 0) ^ 2) (-(1 / 2)) 1 (-R) R := by
      refine rectInt_congr_on_Icc_of_ne (by norm_num) (by linarith)
        (p := 0) (by simp) (by simp) (by simp; linarith) (by simp; linarith) fun w _ hw ↦ ?_
      have h12w : 1 + 2 * w ≠ 1 := fun h ↦ hw (by linear_combination (1 / 2 : ℂ) * h)
      dsimp only [diagMellinIntegrand, F]
      rw [riemannZeta_eq_zetaMulSubOne_div h12w, sub_zero, show 1 + 2 * w - 1 = 2 * w by ring]
      field_simp [hw]; ring
    rw [hcongr, rectInt_div_sub_sq_eq isOpen_univ (Set.subset_univ _)
      (by simp) (by simp) (by simp; linarith) (by simp; linarith) hF_diff.differentiableOn]
  have htend_rect : Tendsto
      (fun R : ℝ ↦ rectInt (diagMellinIntegrand t) (-(1 / 2)) 1 (-R) R) atTop
      (𝓝 (Complex.I * ((∫ y : ℝ, diagMellinIntegrand t ((1 : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y : ℝ, diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I))))) := by
    simpa [rectInt_def, mul_sub] using
      (((htend_bot.sub htend_top).add (htend_1.const_mul Complex.I)).sub
        (htend_nh.const_mul Complex.I))
  have heq_I := tendsto_nhds_unique htend_rect
    (tendsto_const_nhds.congr' (hrect_ev.mono fun _ h ↦ h.symm))
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have h := congrArg (Complex.I⁻¹ * ·) heq_I
  rw [inv_mul_cancel_left₀ hI_ne,
    show Complex.I⁻¹ * (2 * (Real.pi : ℂ) * Complex.I * deriv F 0) =
      2 * (Real.pi : ℂ) * deriv F 0 by field_simp [hI_ne], hderiv_F0] at h
  linear_combination h

/-- Asymptotic formula `diagonalCutoffSum t = log t + 2 * γ - log (2 * π) + O(t ^ (-1/2))` for
all `t > 0`. -/
theorem exists_diagonalCutoffSum_sub_main_le :
    ∃ C_diag : ℝ, 0 < C_diag ∧ ∀ t : ℝ, 0 < t →
      |diagonalCutoffSum t -
        (Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi))| ≤
      C_diag * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨Cζ, Aζ, hCζ, _, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1) 3
  obtain ⟨B_g, hB_g, hB_bd⟩ := exists_rpow_mul_exp_neg_le (A := Aζ) (η := 1 / 2) (by norm_num)
  have hcont_im : Continuous (fun y : ℝ ↦ riemannZeta ((2 * y : ℝ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have hne1 : ((2 * y : ℝ) : ℂ) * Complex.I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact (differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun v : ℝ ↦ ((2 * v : ℝ) : ℂ) * Complex.I) (by fun_prop)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont_im.continuousOn
  let K_left : ℝ := 2 * Real.exp (1 / 4) *
    max (max M₀ 0 * Real.exp (1 / 2)) (Cζ * (3 : ℝ) ^ (max Aζ 0) * B_g)
  have hdom_left : Integrable (fun y : ℝ ↦ K_left * Real.exp (-(1 / 2) * |y|)) volume := by
    have h1 := integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h1.congr (Eventually.of_forall fun y ↦ by dsimp only)).const_mul K_left
  let I_left : ℝ := ∫ y : ℝ, K_left * Real.exp (-(1 / 2) * |y|)
  have hI_nn : 0 ≤ I_left := integral_nonneg fun _ ↦ by dsimp only [K_left]; positivity
  let C_diag : ℝ := Real.pi⁻¹ * (2 * Real.pi) ^ (1 / 2 : ℝ) * I_left + 1
  refine ⟨C_diag, by positivity, fun t ht_pos ↦ ?_⟩
  rw [diagonalCutoffSum_eq_re_integral ht_pos, integral_diagMellinIntegrand_one_eq t]
  have hint_nh : Integrable
      (fun y : ℝ ↦ diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I)) volume :=
    (integrable_diagMellinIntegrand_vertical t (σ := -(1 / 2)) (Or.inl rfl)).congr
      (Eventually.of_forall fun _ ↦ by push_cast; rfl)
  have hmain_re : ((((Real.pi⁻¹ : ℝ) : ℂ) *
      (2 * (Real.pi : ℂ) *
        (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
          Real.eulerMascheroniConstant : ℝ) : ℂ)))).re =
      Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi) := by
    have hlog_div : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
      Real.log_div ht_pos.ne' (by positivity)
    have hpi_c : (((Real.pi⁻¹ : ℝ) : ℂ) *
        (2 * (Real.pi : ℂ) *
          (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
            Real.eulerMascheroniConstant : ℝ) : ℂ))) =
        (((Real.log t + 2 * Real.eulerMascheroniConstant -
          Real.log (2 * Real.pi) : ℝ)) : ℂ) := by
      rw [hlog_div]; push_cast; field_simp [Real.pi_ne_zero]; ring
    rw [hpi_c, Complex.ofReal_re]
  have hre_split : ((((Real.pi⁻¹ : ℝ) : ℂ) *
      (2 * (Real.pi : ℂ) *
          (((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) +
            Real.eulerMascheroniConstant : ℝ) : ℂ) +
        ∫ y : ℝ, diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I))).re) -
      (Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) =
      (((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ y : ℝ, diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I)).re := by
    rw [mul_add, Complex.add_re, hmain_re]; ring
  change |((((Real.pi⁻¹ : ℝ) : ℂ) * _).re) - _| ≤ _
  rw [hre_split]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpt_nh : ∀ y : ℝ,
      ‖diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I)‖ ≤
        (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * (K_left * Real.exp (-(1 / 2) * |y|)) := by
    intro y
    set w : ℂ := (-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I
    have h12w : 1 + 2 * w = ((2 * y : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]; push_cast; ring
    dsimp only [diagMellinIntegrand]
    rw [h12w, norm_mul, norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (w * (Real.log (t / (2 * Real.pi)) : ℂ)).re =
        -(1 / 2 : ℝ) * Real.log (t / (2 * Real.pi)) := by simp [w, Complex.mul_re]
    have hre2 : (w ^ 2).re = 1 / 4 - y ^ 2 := by rw [sq]; simp [w, Complex.mul_re]; ring
    rw [hre1, show Real.exp (-(1 / 2 : ℝ) * Real.log (t / (2 * Real.pi))) =
        (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) by
      rw [Real.rpow_def_of_pos (by positivity), mul_comm],
      hre2, sub_eq_add_neg, Real.exp_add]
    have hw_inv : ‖w‖⁻¹ ≤ 2 := by
      have hw_ge : (1 / 2 : ℝ) ≤ ‖w‖ := by
        calc (1 / 2 : ℝ) = |w.re| := by simp [w]
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      rw [inv_le_comm₀ (by linarith) two_pos]; norm_num; exact hw_ge
    have hfactor : ‖riemannZeta (((2 * y : ℝ) : ℂ) * Complex.I)‖ *
        (Real.exp (1 / 4) * Real.exp (-(y ^ 2)) / ‖w‖) ≤
        K_left * Real.exp (-(1 / 2) * |y|) := by
      rw [div_eq_mul_inv]
      rcases le_or_gt (1 : ℝ) |y| with hy | hy
      · have hζ := hζ_strip (((2 * y : ℝ) : ℂ) * Complex.I)
          (by simp) (by simp) (by simp [abs_mul]; linarith)
        have him : |(((2 * y : ℝ) : ℂ) * Complex.I).im| = 2 * |y| := by simp [abs_mul]
        rw [him] at hζ
        have hrpow_2y : (1 + 2 * |y|) ^ Aζ ≤ (3 : ℝ) ^ (max Aζ 0) * (1 + |y|) ^ Aζ := by
          rcases le_or_gt 0 Aζ with hA | hA
          · rw [max_eq_left hA, ← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y]) hA
          · have h1 : (1 + 2 * |y|) ^ Aζ ≤ (1 + |y|) ^ Aζ :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [abs_nonneg y]) hA.le
            have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (max Aζ 0) :=
              Real.one_le_rpow (by norm_num) (le_max_right _ _)
            nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |y|) Aζ]
        have hy_sq : Real.exp (-(y ^ 2)) ≤
            Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have : |y| ≤ |y| ^ 2 := by nlinarith
          rw [sq_abs] at this; linarith
        have hB_y := hB_bd |y| (abs_nonneg y)
        calc ‖riemannZeta (((2 * y : ℝ) : ℂ) * Complex.I)‖ *
              (Real.exp (1 / 4) * Real.exp (-(y ^ 2)) * ‖w‖⁻¹)
            ≤ (Cζ * ((3 : ℝ) ^ (max Aζ 0) * (1 + |y|) ^ Aζ)) *
                (Real.exp (1 / 4) *
                  (Real.exp (-(1 / 2) * |y|) * Real.exp (-(1 / 2) * |y|)) * 2) :=
              mul_le_mul (hζ.trans (mul_le_mul_of_nonneg_left hrpow_2y hCζ.le))
                (mul_le_mul (mul_le_mul_of_nonneg_left hy_sq (Real.exp_pos _).le) hw_inv
                  (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
                (by positivity) (by positivity)
          _ = ((2 * Real.exp (1 / 4) * (Cζ * (3 : ℝ) ^ (max Aζ 0))) *
                ((1 + |y|) ^ Aζ * Real.exp (-(1 / 2) * |y|))) *
                Real.exp (-(1 / 2) * |y|) := by ring
          _ ≤ ((2 * Real.exp (1 / 4) * (Cζ * (3 : ℝ) ^ (max Aζ 0))) * B_g) *
                Real.exp (-(1 / 2) * |y|) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hB_y (by positivity)) (Real.exp_pos _).le
          _ = (2 * Real.exp (1 / 4) * (Cζ * (3 : ℝ) ^ (max Aζ 0) * B_g)) *
                Real.exp (-(1 / 2) * |y|) := by ring
          _ ≤ K_left * Real.exp (-(1 / 2) * |y|) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (Real.exp_pos _).le
      · have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := abs_lt.mp hy |> fun h ↦ ⟨h.1.le, h.2.le⟩
        have hexp1 : Real.exp (-(y ^ 2)) ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2) * |y|) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y, abs_nonneg y])
        calc ‖riemannZeta (((2 * y : ℝ) : ℂ) * Complex.I)‖ *
              (Real.exp (1 / 4) * Real.exp (-(y ^ 2)) * ‖w‖⁻¹)
            ≤ max M₀ 0 * (Real.exp (1 / 4) *
                (Real.exp (1 / 2) * Real.exp (-(1 / 2) * |y|)) * 2) :=
              mul_le_mul ((hM₀ y hy_Icc).trans (le_max_left _ _))
                (mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le) hw_inv
                  (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
                (by positivity) (by positivity)
          _ = (2 * Real.exp (1 / 4) * (max M₀ 0 * Real.exp (1 / 2))) *
                Real.exp (-(1 / 2) * |y|) := by ring
          _ ≤ K_left * Real.exp (-(1 / 2) * |y|) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (Real.exp_pos _).le
    calc (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) *
          ‖riemannZeta (((2 * y : ℝ) : ℂ) * Complex.I)‖ *
          (Real.exp (1 / 4) * Real.exp (-(y ^ 2)) / ‖w‖)
        = (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) *
            (‖riemannZeta (((2 * y : ℝ) : ℂ) * Complex.I)‖ *
              (Real.exp (1 / 4) * Real.exp (-(y ^ 2)) / ‖w‖)) := by ring
      _ ≤ (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) *
            (K_left * Real.exp (-(1 / 2) * |y|)) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hint_le : (∫ y : ℝ,
      ‖diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I)‖) ≤
      (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * I_left := by
    have h := integral_mono hint_nh.norm
      (hdom_left.const_mul ((t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)))) hpt_nh
    rwa [integral_const_mul] at h
  have hrpow_t : (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
  calc Real.pi⁻¹ * ‖∫ y : ℝ, diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I)‖
      ≤ Real.pi⁻¹ * ∫ y : ℝ,
          ‖diagMellinIntegrand t ((-(1 / 2 : ℂ)) + (y : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ Real.pi⁻¹ * ((t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * I_left) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (Real.pi⁻¹ * (2 * Real.pi) ^ (1 / 2 : ℝ) * I_left) * t ^ (-(1 / 2 : ℝ)) := by
        rw [hrpow_t]; ring
    _ ≤ C_diag * t ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_diag]; linarith) (by positivity)

/-- Continuity of `diagonalCutoffSum` on `(0, ∞)`. -/
theorem continuousOn_diagonalCutoffSum :
    ContinuousOn diagonalCutoffSum (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C_Φ, hC_Φ, hΦ_bd⟩ := exists_re_gaussianCutoff_le (by norm_num : (0 : ℝ) ≤ 2)
  have hsum5 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-5 : ℝ)) := by
    have h := (Real.summable_nat_rpow.mpr (by norm_num : (-5 : ℝ) < -1)).comp_injective
      Nat.succ_injective
    exact h.congr fun n ↦ by simp [Function.comp]
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  have hcont_Icc : ContinuousOn diagonalCutoffSum (Set.Icc (t₀ / 2) (t₀ + 1)) := by
    have hfun : ∀ t : ℝ, diagonalCutoffSum t =
        2 * ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ *
          (gaussianCutoff (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t)).re :=
      diagonalCutoffSum_def
    have hterm_cont : ∀ n : ℕ, ContinuousOn
        (fun t : ℝ ↦ ((n : ℝ) + 1)⁻¹ *
          (gaussianCutoff (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t)).re)
        (Set.Icc (t₀ / 2) (t₀ + 1)) := by
      intro n t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hu_pos : 0 < 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t := by positivity
      have hc_re : ContinuousAt (fun u : ℝ ↦ (gaussianCutoff u).re)
          (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t) :=
        (hasDerivAt_gaussianCutoff_re hu_pos).continuousAt
      have hc_arg : ContinuousAt (fun s : ℝ ↦ 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / s) t :=
        continuousAt_const.div continuousAt_id ht_pos.ne'
      exact (continuousAt_const.mul (hc_re.comp hc_arg)).continuousWithinAt
    let M_t : ℝ := C_Φ * (t₀ + 1) ^ 2 / (4 * Real.pi ^ 2)
    have hsum_u : Summable (fun n : ℕ ↦ M_t * ((n : ℝ) + 1) ^ (-5 : ℝ)) :=
      hsum5.mul_left M_t
    have hbd : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (t₀ / 2) (t₀ + 1) →
        ‖((n : ℝ) + 1)⁻¹ * (gaussianCutoff (2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t)).re‖ ≤
          M_t * ((n : ℝ) + 1) ^ (-5 : ℝ) := by
      intro n t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      set u : ℝ := 2 * Real.pi * ((n : ℝ) + 1) ^ 2 / t
      have hu_pos : 0 < u := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (re_gaussianCutoff_nonneg hu_pos))]
      have h1 := (hΦ_bd u hu_pos).trans
        (mul_le_mul_of_nonneg_left (min_le_right 1 (u ^ (-2 : ℝ))) hC_Φ.le)
      have halg : ((n : ℝ) + 1)⁻¹ * (C_Φ * u ^ (-2 : ℝ)) =
          (C_Φ * t ^ 2 / (4 * Real.pi ^ 2)) * ((n : ℝ) + 1) ^ (-5 : ℝ) := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
          Real.rpow_natCast, show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hn.le, Real.rpow_natCast]
        dsimp only [u]
        field_simp [hn.ne', Real.pi_ne_zero, ht_pos.ne']; ring
      have ht_le : C_Φ * t ^ 2 / (4 * Real.pi ^ 2) ≤ M_t := by
        dsimp only [M_t]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht.2 2) hC_Φ.le) (by positivity)
      calc ((n : ℝ) + 1)⁻¹ * (gaussianCutoff u).re
          ≤ ((n : ℝ) + 1)⁻¹ * (C_Φ * u ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C_Φ * t ^ 2 / (4 * Real.pi ^ 2)) * ((n : ℝ) + 1) ^ (-5 : ℝ) := halg
        _ ≤ M_t * ((n : ℝ) + 1) ^ (-5 : ℝ) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
    exact (continuousOn_const.mul (continuousOn_tsum hterm_cont hsum_u hbd)).congr
      fun t _ ↦ hfun t
  have hmem : Set.Icc (t₀ / 2) (t₀ + 1) ∈ 𝓝[Set.Ioi (0 : ℝ)] t₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioo (t₀ / 2) (t₀ + 1), isOpen_Ioo, ⟨by linarith, by linarith⟩,
      fun x hx ↦ Set.Ioo_subset_Icc_self hx.1⟩
  exact (hcont_Icc t₀ ⟨by linarith, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Integral of `diagonalCutoffSum` on `[t₀, T]` matches
`hardyLittlewoodMain T - hardyLittlewoodMain t₀` up to `O(T ^ (1/2))` for `0 < t₀ ≤ T`. -/
theorem exists_integral_diagonalCutoffSum_sub_hardyLittlewoodMain_le :
    ∃ C_int : ℝ, 0 < C_int ∧ ∀ t₀ T : ℝ, 0 < t₀ → t₀ ≤ T →
      |(∫ t in t₀..T, diagonalCutoffSum t) -
        (hardyLittlewoodMain T - hardyLittlewoodMain t₀)| ≤
      C_int * T ^ (1 / 2 : ℝ) := by
  obtain ⟨C_diag, hC_diag, hdiag⟩ := exists_diagonalCutoffSum_sub_main_le
  refine ⟨2 * C_diag, by positivity, fun t₀ T ht₀ hT ↦ ?_⟩
  let m_fn : ℝ → ℝ := fun t ↦
    Real.log t + 2 * Real.eulerMascheroniConstant - Real.log (2 * Real.pi)
  have hcont_m : ContinuousOn m_fn (Set.uIcc t₀ T) := by
    rw [Set.uIcc_of_le hT]
    exact ((Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t)).add
      continuousOn_const).sub continuousOn_const
  have hm_int_eq : (∫ t in t₀..T, m_fn t) =
      hardyLittlewoodMain T - hardyLittlewoodMain t₀ := by
    have hd : ∀ t ∈ Set.uIcc t₀ T, HasDerivAt hardyLittlewoodMain (m_fn t) t := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')
      have hd2 : HasDerivAt
          (fun s : ℝ ↦ (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) * s)
          (2 * Real.eulerMascheroniConstant - 1 - Real.log (2 * Real.pi)) t := by
        simpa using (hasDerivAt_id t).const_mul _
      have hall := (hd1.add hd2).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (hardyLittlewoodMain_def s).symm)
      refine hall.congr_deriv ?_
      dsimp only [m_fn]; field_simp [ht_pos.ne']; ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_m.intervalIntegrable
  have hint_D : IntervalIntegrable diagonalCutoffSum volume t₀ T := by
    refine (continuousOn_diagonalCutoffSum.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact fun t ht ↦ ht₀.trans_le ht.1
  have hint_m : IntervalIntegrable m_fn volume t₀ T := hcont_m.intervalIntegrable
  rw [← hm_int_eq, ← intervalIntegral.integral_sub hint_D hint_m]
  have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ C_diag * t ^ (-(1 / 2 : ℝ))) volume t₀ T :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul C_diag
  have hle := intervalIntegral.norm_integral_le_of_norm_le hT
    (Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hdiag t (ht₀.trans ht.1)) hint_rpow
  rw [Real.norm_eq_abs] at hle
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
    show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num] at hle
  have ht₀_nn : 0 ≤ t₀ ^ (1 / 2 : ℝ) := by positivity
  calc |∫ t in t₀..T, (diagonalCutoffSum t - m_fn t)|
      ≤ C_diag * ((T ^ (1 / 2 : ℝ) - t₀ ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) := hle
    _ ≤ 2 * C_diag * T ^ (1 / 2 : ℝ) := by nlinarith

end PaperLib.RiemannZeta
