module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unilateral Laplace Transforms of Negative-Axis Mittag-Leffler Kernels and Caputo Derivatives

Develops the unilateral real and complex Laplace transforms of negative-argument Mittag-Leffler
functions throughout the open right half-plane and the Laplace transform calculus of left-sided
Riemann–Liouville fractional integrals and Caputo fractional derivatives:

1. **All-frequency negative-axis Mittag-Leffler Laplace transforms**: extending the power-series
   identities valid on $|w| < s^\alpha$ to all $0 < \alpha < 2$, $\beta > 0$, $w \ge 0$, and
   $\mathrm{Re}(s) > 0$ (in particular all $s > 0$) via uniform sectorial negative-axis decay
   (`Real.exists_abs_mittagLeffler_neg_le_div_one_add`), parametric holomorphy on
   $\{\mathrm{Re}(z) > 0\}$, and analytic continuation:
   $$\mathcal{L}\{t \mapsto t^{\beta - 1} E_{\alpha, \beta}(-w t^\alpha)\}(s)
     = \frac{s^{\alpha - \beta}}{s^\alpha + w}, \qquad
   \mathcal{L}\{t \mapsto E_\alpha(-w t^\alpha)\}(s)
     = \frac{s^{\alpha - 1}}{s^\alpha + w}.$$
2. **Laplace transform of the Riemann–Liouville fractional integral**: for $\mu > 0$, $s > 0$, and
   $t \mapsto \mathrm{e}^{-st} f(t)$ integrable on $(0, \infty)$, Fubini's theorem establishes
   integrability of $t \mapsto \mathrm{e}^{-st} (I_{0^+}^\mu f)(t)$ and the convolution identity
   $$\mathcal{L}_{\mathbb{R}}\{I_{0^+}^\mu f\}(s) = s^{-\mu}\,\mathcal{L}_{\mathbb{R}}\{f\}(s).$$
3. **Laplace transforms of derivatives and Caputo fractional derivatives**: lifting improper Laplace
   integration by parts (`LaplaceTransform.complexLaplace_deriv_eq`) to the real transform
   $\mathcal{L}_{\mathbb{R}}\{f'\}(s) = s\,\mathcal{L}_{\mathbb{R}}\{f\}(s) - f(0)$ and by
   induction to arbitrary integer order $n$, then combining with the Riemann–Liouville convolution
   identity to obtain
   $$\mathcal{L}_{\mathbb{R}}\{{}^C D_{0^+}^\nu f\}(s)
     = s^\nu\,\mathcal{L}_{\mathbb{R}}\{f\}(s) - s^{\nu - 1} f(0),$$
   $$\mathcal{L}_{\mathbb{R}}\{{}^C D_{0^+}^{n, \nu} f\}(s)
     = s^\nu\,\mathcal{L}_{\mathbb{R}}\{f\}(s) - \sum_{k=0}^{n-1} s^{\nu - k - 1} f^{(k)}(0),$$
   requiring continuity on $[0, \infty)$ only for lower derivatives $f^{(k)}$ ($k < n$) and
   Laplace integrability (not continuity at $0$) for the top derivative $f^{(n)}$, thereby
   covering singular-slope solutions such as $t \mapsto E_\beta(-w t^\beta)$ ($0 < \beta < 1$) and
   $t \mapsto t^{1/2}$.

## Main declarations

- `Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_neg`,
  `Real.integrableOn_exp_neg_mul_mittagLefflerOne_neg`: half-line exponential integrability of
  $t^{\beta - 1} E_{\alpha, \beta}(-w t^\alpha)$ and $E_\alpha(-w t^\alpha)$ for all $s > 0$.
- `LaplaceTransform.laplaceTransform_rpow_mul_mittagLeffler_neg`,
  `LaplaceTransform.laplaceTransform_mittagLefflerOne_neg`,
  `LaplaceTransform.realLaplaceTransform_rpow_mul_mittagLeffler_neg`,
  `LaplaceTransform.realLaplaceTransform_mittagLefflerOne_neg`: complex and real Laplace transforms
  of negative-argument Mittag-Leffler kernels on $\mathrm{Re}(s) > 0$ and $s > 0$.
- `LaplaceTransform.integrableOn_exp_neg_mul_riemannLiouvilleIntegral`,
  `LaplaceTransform.realLaplaceTransform_riemannLiouvilleIntegral`: half-line integrability and
  Laplace transform of `MeasureTheory.riemannLiouvilleIntegral μ 0 f`.
- `LaplaceTransform.realLaplaceTransform_deriv`,
  `LaplaceTransform.realLaplaceTransform_iteratedDeriv`: real Laplace transform formulas for first
  and iterated derivatives on $(0, \infty)$.
- `LaplaceTransform.integrableOn_exp_neg_mul_caputoDeriv`,
  `LaplaceTransform.realLaplaceTransform_caputoDeriv`,
  `LaplaceTransform.integrableOn_exp_neg_mul_caputoDerivOrder`,
  `LaplaceTransform.realLaplaceTransform_caputoDerivOrder`,
  `LaplaceTransform.realLaplaceTransform_caputoDeriv_mittagLefflerOne_neg`: Laplace integrability
  and transform rules for first- and higher-order Caputo derivatives, plus the Mittag-Leffler
  fractional relaxation equation.
- `LaplaceTransform.realLaplaceTransform_mittagLefflerOne_half_neg_witness`,
  `LaplaceTransform.realLaplaceTransform_caputoDeriv_rpow_witness`,
  `LaplaceTransform.realLaplaceTransform_caputoDerivOrder_two_witness`: concrete evaluations and
  singular-slope non-vacuity witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

private lemma integrableOn_exp_neg_mul_rpow_Ioi {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ (β - 1)) (Ioi 0) := by
  have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (s * t) ^ (β - 1)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (β - 1)) 0 hs).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hβ)).congr_fun
      (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hscale.const_mul (s ^ (-(β - 1)))) (fun t ht ↦ ?_)
    measurableSet_Ioi
  have hsc : s ^ (-(β - 1)) * s ^ (β - 1) = 1 := by
    rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
  rw [Real.mul_rpow hs.le (mem_Ioi.mp ht).le]
  linear_combination (Real.exp (-s * t) * t ^ (β - 1)) * hsc

private lemma integral_exp_neg_mul_rpow_Ioi {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (β - 1)) = Real.Gamma β * s ^ (-β) := by
  have heq : (fun t : ℝ ↦ Real.exp (-s * t) * t ^ (β - 1)) =
      fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-(s * t)) := by
    ext t; ring_nf
  rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hs, one_div, Real.inv_rpow hs.le,
    Real.rpow_neg hs.le, mul_comm]

namespace Real

/-! ### Exponential Integrability of Negative-Axis Mittag-Leffler Kernels -/

/-- Half-line exponential integrability of $t \mapsto t^{\beta - 1} E_{\alpha, \beta}(-w t^\alpha)$
for all $0 < \alpha < 2$, $\beta > 0$, $w \ge 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_neg {α β w s : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β) (hw : 0 ≤ w) (hs : 0 < s) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (β - 1) * mittagLeffler α β (-w * t ^ α)))
      (Ioi 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hα hα2 β
  have hdom : IntegrableOn (fun t : ℝ ↦ C * (Real.exp (-s * t) * t ^ (β - 1))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_Ioi hβ hs).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (β - 1) * mittagLeffler α β (-w * t ^ α)))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Continuous.continuousOn (by fun_prop)).mul
      ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_)
    exact (contDiff_mittagLeffler hα β).continuous.comp_continuousOn
      (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hwt : 0 ≤ w * t ^ α := mul_nonneg hw (rpow_nonneg ht.le α)
  have hml : |mittagLeffler α β (-w * t ^ α)| ≤ C := by
    rw [neg_mul]
    exact (hbd (w * t ^ α) hwt).trans (div_le_self hC.le (by linarith))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (rpow_pos_of_pos ht _)]
  calc Real.exp (-s * t) * (t ^ (β - 1) * |mittagLeffler α β (-w * t ^ α)|)
      ≤ Real.exp (-s * t) * (t ^ (β - 1) * C) := by gcongr
    _ = C * (Real.exp (-s * t) * t ^ (β - 1)) := by ring

/-- Half-line exponential integrability of $t \mapsto E_\alpha(-w t^\alpha)$ for all
$0 < \alpha < 2$, $w \ge 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_mittagLefflerOne_neg {α w s : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hw : 0 ≤ w) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * mittagLefflerOne α (-w * t ^ α)) (Ioi 0) := by
  simpa only [sub_self, Real.rpow_zero, one_mul, mittagLefflerOne_def] using
    integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_neg hα hα2 zero_lt_one hw hs

end Real

namespace LaplaceTransform

/-! ### All-Frequency Laplace Transforms of Negative-Axis Mittag-Leffler Kernels -/

private lemma cpow_add_ofReal_ne_zero {α w : ℝ} (hα : 0 < α) (hα2 : α < 2) (hw : 0 ≤ w)
    {z : ℂ} (hz : 0 < z.re) :
    z ^ (α : ℂ) + (w : ℂ) ≠ 0 := by
  intro h0
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hcp : z ^ (α : ℂ) = Complex.exp (Complex.log z * (α : ℂ)) :=
    Complex.cpow_def_of_ne_zero hz_ne (α : ℂ)
  set u : ℂ := Complex.log z * (α : ℂ)
  have him : u.im = Complex.arg z * α := by
    simp [u, Complex.mul_im, Complex.log_im]
  have harg : |Complex.arg z| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hu_lt : |u.im| < π := by
    rw [him, abs_mul, abs_of_pos hα]
    calc |Complex.arg z| * α < (π / 2) * α := mul_lt_mul_of_pos_right harg hα
      _ < (π / 2) * 2 := mul_lt_mul_of_pos_left hα2 (by positivity)
      _ = π := by ring
  have hexp_eq : Complex.exp u = -(w : ℂ) := eq_neg_of_add_eq_zero_left (hcp ▸ h0)
  have hexp_re : Real.exp u.re * Real.cos u.im = -w := by
    have hre := congr_arg Complex.re hexp_eq
    simpa [Complex.exp_re] using hre
  have hexp_im : Real.exp u.re * Real.sin u.im = 0 := by
    have him' := congr_arg Complex.im hexp_eq
    simpa [Complex.exp_im] using him'
  have hsin : Real.sin u.im = 0 :=
    (mul_eq_zero.mp hexp_im).resolve_left (Real.exp_pos u.re).ne'
  have hu0 : u.im = 0 := by
    rcases lt_trichotomy u.im 0 with hlt | h_eq | hgt
    · exfalso
      have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [(abs_lt.mp hu_lt).1])
      rw [Real.sin_neg, hsin, neg_zero] at hs
      exact lt_irrefl 0 hs
    · exact h_eq
    · exfalso
      have hs := Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp hu_lt).2
      rw [hsin] at hs
      exact lt_irrefl 0 hs
  have hcos : Real.cos u.im = 1 := by rw [hu0, Real.cos_zero]
  nlinarith [Real.exp_pos u.re]

private lemma differentiableOn_laplaceTransform_rpow_mul_ml_neg {α β w : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β) (hw : 0 ≤ w) :
    DifferentiableOn ℂ
      (laplaceTransform (fun t : ℝ ↦ t ^ (β - 1) * Real.mittagLeffler α β (-w * t ^ α)))
      {z : ℂ | 0 < z.re} := by
  let f : ℝ → ℝ := fun t ↦ t ^ (β - 1) * Real.mittagLeffler α β (-w * t ^ α)
  obtain ⟨C, hC, hbd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα hα2 β
  have hf_int_real : ∀ r : ℝ, 0 < r → IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * f t) (Ioi 0) :=
    fun r hr ↦ Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_neg hα hα2 hβ hw hr
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    have h1 := (hf_int_real 1 one_pos).1
    have hfun : f = fun t : ℝ ↦ Real.exp (1 * t) * (Real.exp (-1 * t) * f t) := by
      ext t
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [hfun]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul h1
  intro z₀ (hz₀ : 0 < z₀.re)
  let δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀
  let bound : ℝ → ℝ := fun t ↦ C * (Real.exp (-δ * t) * t ^ ((β + 1) - 1))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_Ioi (by linarith) hδ).const_mul C
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) (volume.restrict (Ioi 0)) :=
    fun z ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas)
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ -((t : ℂ)) * Complex.exp (-z₀ * (t : ℂ)) * (f t : ℂ))
      (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas)
  have hF0_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-z₀ * (t : ℂ)) * (f t : ℂ)) (Ioi 0) := by
    refine (hf_int_real z₀.re hz₀).norm.mono' (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hre : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
    refine le_of_eq ?_
    rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul (Real.exp (-z₀.re * t)) (f t), abs_of_pos (Real.exp_pos _)]
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z t ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ))
    (F' := fun z t ↦ -((t : ℂ)) * Complex.exp (-z * (t : ℂ)) * (f t : ℂ))
    (bound := bound) (Metric.ball_mem_nhds z₀ hδ)
    (Eventually.of_forall hF_meas) hF0_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_ge : δ ≤ z.re := by
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
        have h2 := (abs_lt.mp (lt_of_le_of_lt h1 hz)).1
        dsimp only [δ] at h2 ⊢
        linarith
      have hexp_le : Real.exp (-z.re * t) ≤ Real.exp (-δ * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hwt : 0 ≤ w * t ^ α := mul_nonneg hw (Real.rpow_nonneg ht.le α)
      have hml : |Real.mittagLeffler α β (-w * t ^ α)| ≤ C := by
        rw [neg_mul]
        exact (hbd (w * t ^ α) hwt).trans (div_le_self hC.le (by linarith))
      have htpow : t * t ^ (β - 1) = t ^ ((β + 1) - 1) := by
        calc t * t ^ (β - 1) = t ^ (1 : ℝ) * t ^ (β - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (β - 1)) := (Real.rpow_add ht 1 (β - 1)).symm
          _ = t ^ ((β + 1) - 1) := by ring_nf
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
        Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp, Complex.norm_real,
        Real.norm_eq_abs]
      dsimp only [f, bound]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
      calc t * Real.exp (-z.re * t) * (t ^ (β - 1) * |Real.mittagLeffler α β (-w * t ^ α)|)
          = |Real.mittagLeffler α β (-w * t ^ α)| *
              (Real.exp (-z.re * t) * (t * t ^ (β - 1))) := by ring
        _ ≤ C * (Real.exp (-δ * t) * t ^ ((β + 1) - 1)) := by
            rw [htpow]
            exact mul_le_mul hml (mul_le_mul_of_nonneg_right hexp_le
              (Real.rpow_nonneg ht.le _)) (by positivity) hC.le)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ z _
      have hd1 : HasDerivAt (fun s : ℂ ↦ -s * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg.mul_const (t : ℂ))
      have hd2 := (hd1.cexp).mul_const (f t : ℂ)
      exact hd2.congr_deriv (by ring))
  have heq : (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) =
      laplaceTransform f :=
    funext fun z ↦ (laplaceTransform_def f z).symm
  rw [heq] at hdiff
  exact hdiff.2.differentiableAt.differentiableWithinAt

/-- Unilateral complex Laplace transform of the two-parameter negative-argument Mittag-Leffler
kernel throughout the open right half-plane $\mathrm{Re}(s) > 0$: for $0 < \alpha < 2$,
$\beta > 0$, $w \ge 0$, and $\mathrm{Re}(s) > 0$,
$$\mathcal{L}\{t \mapsto t^{\beta - 1} E_{\alpha, \beta}(-w t^\alpha)\}(s) =
  \frac{s^{\alpha - \beta}}{s^\alpha + w}.$$ -/
theorem laplaceTransform_rpow_mul_mittagLeffler_neg {α β w : ℝ} {s : ℂ}
    (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β) (hw : 0 ≤ w) (hs : 0 < s.re) :
    laplaceTransform (fun t : ℝ ↦ t ^ (β - 1) * Real.mittagLeffler α β (-w * t ^ α)) s =
      s ^ ((α : ℂ) - (β : ℂ)) / (s ^ (α : ℂ) + (w : ℂ)) := by
  let Ω : Set ℂ := {z : ℂ | 0 < z.re}
  let f : ℝ → ℝ := fun t ↦ t ^ (β - 1) * Real.mittagLeffler α β (-w * t ^ α)
  let F : ℂ → ℂ := laplaceTransform f
  let G : ℂ → ℂ := fun z ↦ z ^ ((α : ℂ) - (β : ℂ)) / (z ^ (α : ℂ) + (w : ℂ))
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_pre : IsPreconnected Ω := (convex_halfSpace_re_gt 0).isPreconnected
  have hF_an : AnalyticOnNhd ℂ F Ω :=
    (Complex.analyticOnNhd_iff_differentiableOn hΩ_open).mpr
      (differentiableOn_laplaceTransform_rpow_mul_ml_neg hα hα2 hβ hw)
  have hG_diff : DifferentiableOn ℂ G Ω := fun z (hz : 0 < z.re) ↦ by
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ ((α : ℂ) - (β : ℂ))) z :=
      (differentiableAt_id).cpow_const (Or.inl hz)
    have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ (α : ℂ) + (w : ℂ)) z :=
      ((differentiableAt_id).cpow_const (Or.inl hz)).add (differentiableAt_const (w : ℂ))
    exact (h1.div h2 (cpow_add_ofReal_ne_zero hα hα2 hw hz)).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G Ω :=
    (Complex.analyticOnNhd_iff_differentiableOn hΩ_open).mpr hG_diff
  let x₀ : ℝ := max 1 (w ^ α⁻¹) + 1
  have hx₀ : (x₀ : ℂ) ∈ Ω := by
    change 0 < ((x₀ : ℂ)).re
    rw [Complex.ofReal_re]
    dsimp only [x₀]
    linarith [le_max_left (1 : ℝ) (w ^ α⁻¹)]
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), F z = G z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let t : ℝ := x₀ + min (δ / 2) (1 / 2)
    have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    have ht_pos : 0 < t := by
      dsimp only [t, x₀]
      linarith [le_max_left (1 : ℝ) (w ^ α⁻¹)]
    have hwt : |-w| < t ^ α := by
      rw [abs_neg, abs_of_nonneg hw]
      rcases hw.eq_or_lt with rfl | hw_pos
      · exact Real.rpow_pos_of_pos ht_pos α
      · have hw_lt : w ^ α⁻¹ < t := by
          dsimp only [t, x₀]
          linarith [le_max_right (1 : ℝ) (w ^ α⁻¹)]
        have hw_eq : (w ^ α⁻¹) ^ α = w := by
          rw [← Real.rpow_mul hw, inv_mul_cancel₀ hα.ne', Real.rpow_one]
        calc w = (w ^ α⁻¹) ^ α := hw_eq.symm
          _ < t ^ α := Real.rpow_lt_rpow (Real.rpow_nonneg hw _) hw_lt hα
    refine ⟨(t : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show t - x₀ = min (δ / 2) (1 / 2) by dsimp only [t]; ring,
        abs_of_pos hmin_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro heq
      have ht_eq := Complex.ofReal_injective (Set.mem_singleton_iff.mp heq)
      dsimp only [t] at ht_eq
      linarith
    · have hreal := realLaplaceTransform_rpow_mul_mittagLeffler hα hβ ht_pos hwt
      rw [sub_neg_eq_add] at hreal
      dsimp only [F, G, f]
      rw [laplaceTransform_ofReal, hreal]
      have hcp1 : (t : ℂ) ^ ((α : ℂ) - (β : ℂ)) = ((t ^ (α - β) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub, (Complex.ofReal_cpow ht_pos.le (α - β)).symm]
      have hcp2 : (t : ℂ) ^ (α : ℂ) = ((t ^ α : ℝ) : ℂ) :=
        (Complex.ofReal_cpow ht_pos.le α).symm
      rw [hcp1, hcp2]
      push_cast
      rfl
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hΩ_pre hx₀ hfreq hs

/-- Unilateral complex Laplace transform of the one-parameter negative-argument Mittag-Leffler
kernel throughout $\mathrm{Re}(s) > 0$: for $0 < \alpha < 2$, $w \ge 0$, and $\mathrm{Re}(s) > 0$,
$$\mathcal{L}\{t \mapsto E_\alpha(-w t^\alpha)\}(s) = \frac{s^{\alpha - 1}}{s^\alpha + w}.$$ -/
theorem laplaceTransform_mittagLefflerOne_neg {α w : ℝ} {s : ℂ}
    (hα : 0 < α) (hα2 : α < 2) (hw : 0 ≤ w) (hs : 0 < s.re) :
    laplaceTransform (fun t : ℝ ↦ Real.mittagLefflerOne α (-w * t ^ α)) s =
      s ^ ((α : ℂ) - 1) / (s ^ (α : ℂ) + (w : ℂ)) := by
  simpa only [sub_self, Real.rpow_zero, one_mul, Real.mittagLefflerOne_def, Complex.ofReal_one]
    using laplaceTransform_rpow_mul_mittagLeffler_neg hα hα2 zero_lt_one hw hs

/-- Unilateral real Laplace transform of the two-parameter negative-argument Mittag-Leffler kernel
for all $s > 0$: for $0 < \alpha < 2$, $\beta > 0$, $w \ge 0$, and $s > 0$,
$$\mathcal{L}_{\mathbb{R}}\{t \mapsto t^{\beta - 1} E_{\alpha, \beta}(-w t^\alpha)\}(s) =
  \frac{s^{\alpha - \beta}}{s^\alpha + w}.$$ -/
theorem realLaplaceTransform_rpow_mul_mittagLeffler_neg {α β w s : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β) (hw : 0 ≤ w) (hs : 0 < s) :
    realLaplaceTransform (fun t : ℝ ↦ t ^ (β - 1) * Real.mittagLeffler α β (-w * t ^ α)) s =
      s ^ (α - β) / (s ^ α + w) := by
  apply Complex.ofReal_injective
  rw [← laplaceTransform_ofReal,
    laplaceTransform_rpow_mul_mittagLeffler_neg hα hα2 hβ hw (by simpa using hs)]
  have hcp1 : (s : ℂ) ^ ((α : ℂ) - (β : ℂ)) = ((s ^ (α - β) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, (Complex.ofReal_cpow hs.le (α - β)).symm]
  have hcp2 : (s : ℂ) ^ (α : ℂ) = ((s ^ α : ℝ) : ℂ) :=
    (Complex.ofReal_cpow hs.le α).symm
  rw [hcp1, hcp2]
  push_cast
  rfl

/-- Unilateral real Laplace transform of the one-parameter negative-argument Mittag-Leffler kernel
for all $s > 0$: for $0 < \alpha < 2$, $w \ge 0$, and $s > 0$,
$$\mathcal{L}_{\mathbb{R}}\{t \mapsto E_\alpha(-w t^\alpha)\}(s) =
  \frac{s^{\alpha - 1}}{s^\alpha + w}.$$ -/
theorem realLaplaceTransform_mittagLefflerOne_neg {α w s : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hw : 0 ≤ w) (hs : 0 < s) :
    realLaplaceTransform (fun t : ℝ ↦ Real.mittagLefflerOne α (-w * t ^ α)) s =
      s ^ (α - 1) / (s ^ α + w) := by
  simpa only [sub_self, Real.rpow_zero, one_mul, Real.mittagLefflerOne_def] using
    realLaplaceTransform_rpow_mul_mittagLeffler_neg hα hα2 zero_lt_one hw hs

/-! ### Laplace Transform of the Riemann–Liouville Fractional Integral -/

private noncomputable def rlLaplaceProdIntegrand (μ s : ℝ) (f : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
    Real.exp (-s * p.1) * (((p.1 - p.2) ^ (μ - 1) / Real.Gamma μ) * f p.2)

private lemma indicator_Ioi_comp_sub {F : Type*} [Zero F] (g : ℝ → F) (u : ℝ) :
    (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator g (x + -u)) = (Ioi u).indicator (fun x ↦ g (x - u)) := by
  ext x
  by_cases h : u < x
  · rw [indicator_of_mem (mem_Ioi.mpr (by linarith : 0 < x + -u)),
      indicator_of_mem (mem_Ioi.mpr h), sub_eq_add_neg]
  · rw [indicator_of_notMem (fun hm ↦ h (by linarith [mem_Ioi.mp hm])), indicator_of_notMem h]

private lemma integral_Ioi_indicator_comp_sub_mul (g : ℝ → ℝ) (c : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ x in Ioi (0 : ℝ), (Ioi u).indicator (fun t ↦ g (t - u) * c) x) =
      (∫ v in Ioi (0 : ℝ), g v) * c := by
  rw [integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hu.le), integral_mul_const,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← indicator_Ioi_comp_sub, integral_add_right_eq_self]

private lemma rlLaplaceProdIntegrand_slice_u (μ s : ℝ) (f : ℝ → ℝ) (u x : ℝ) :
    rlLaplaceProdIntegrand μ s f (x, u) = (Ioi u).indicator (fun t ↦
      (Real.exp (-s * (t - u)) * ((t - u) ^ (μ - 1) / Real.Gamma μ)) *
        (Real.exp (-s * u) * f u)) x := by
  dsimp only [rlLaplaceProdIntegrand]
  by_cases h : u < x
  · rw [indicator_of_mem (show (x, u) ∈ {p : ℝ × ℝ | p.2 < p.1} from h),
      indicator_of_mem (mem_Ioi.mpr h),
      show -s * x = -s * (x - u) + -s * u by ring, Real.exp_add]
    ring
  · rw [indicator_of_notMem (show (x, u) ∉ {p : ℝ × ℝ | p.2 < p.1} from h),
      indicator_of_notMem (show x ∉ Ioi u from h)]

private lemma integral_rlLaplaceProdIntegrand_x (μ s : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (∫ u in Ioi (0 : ℝ), rlLaplaceProdIntegrand μ s f (x, u)) =
      Real.exp (-s * x) * MeasureTheory.riemannLiouvilleIntegral μ 0 f x := by
  have hsub : Ioo (0 : ℝ) x ⊆ Ioi (0 : ℝ) := fun _ hu ↦ hu.1
  rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul,
    ← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  dsimp only [rlLaplaceProdIntegrand]
  by_cases h : u < x
  · rw [indicator_of_mem (show (x, u) ∈ {p : ℝ × ℝ | p.2 < p.1} from h),
      indicator_of_mem (show u ∈ Ioo 0 x from ⟨hu, h⟩), smul_eq_mul]
  · rw [indicator_of_notMem (show (x, u) ∉ {p : ℝ × ℝ | p.2 < p.1} from h),
      indicator_of_notMem (show u ∉ Ioo 0 x from fun hm ↦ h hm.2)]

private lemma integrable_rlLaplaceProdIntegrand {μ s : ℝ} {f : ℝ → ℝ}
    (hμ : 0 < μ) (hs : 0 < s)
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0)) :
    Integrable (rlLaplaceProdIntegrand μ s f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let g₁ : ℝ → ℝ := fun v ↦ Real.exp (-s * v) * (v ^ (μ - 1) / Real.Gamma μ)
  have hg₁ : Integrable g₁ ν := by
    have h0 : IntegrableOn (fun v : ℝ ↦ Real.exp (-s * v) * v ^ (μ - 1) / Real.Gamma μ) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_Ioi hμ hs).div_const (Real.Gamma μ)
    exact h0.congr_fun (fun v _ ↦ by dsimp only [g₁]; ring) measurableSet_Ioi
  have hg₁_meas : Measurable g₁ :=
    ((measurable_const.mul measurable_id).exp).mul ((measurable_id.pow_const _).div_const _)
  have hH_meas : AEStronglyMeasurable (rlLaplaceProdIntegrand μ s f) (ν.prod ν) := by
    have heq : rlLaplaceProdIntegrand μ s f = fun p : ℝ × ℝ ↦
        S.indicator (fun q : ℝ × ℝ ↦ g₁ (q.1 - q.2)) p * (Real.exp (-s * p.2) * f p.2) := by
      ext p
      by_cases hp : p ∈ S
      · dsimp only [rlLaplaceProdIntegrand, g₁]
        rw [indicator_of_mem hp, indicator_of_mem hp,
          show -s * p.1 = -s * (p.1 - p.2) + -s * p.2 by ring, Real.exp_add]
        ring
      · dsimp only [rlLaplaceProdIntegrand]
        rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul]
    rw [heq]
    have hm : AEStronglyMeasurable
        (S.indicator fun q : ℝ × ℝ ↦ g₁ (q.1 - q.2)) (ν.prod ν) :=
      ((hg₁_meas.comp (measurable_fst.sub measurable_snd)).indicator hS).aestronglyMeasurable
    exact hm.mul hf.1.comp_snd
  have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  rw [integrable_prod_iff' hH_meas]
  refine ⟨?_, (hf.norm.const_mul (∫ v, g₁ v ∂ν)).mono'
      hH_meas.norm.prod_swap.integral_prod_right' ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr hg₁).comp_add_right (-u)
    rw [indicator_Ioi_comp_sub, integrable_indicator_iff measurableSet_Ioi] at h1
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hu.le)]
      exact h1.mul_const (Real.exp (-s * u) * f u))).congr
      (Eventually.of_forall fun x ↦ (rlLaplaceProdIntegrand_slice_u μ s f u x).symm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm_slice : (∫ x, ‖rlLaplaceProdIntegrand μ s f (x, u)‖ ∂ν) =
        ∫ x, (Ioi u).indicator (fun t ↦ g₁ (t - u) * ‖Real.exp (-s * u) * f u‖) x ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [rlLaplaceProdIntegrand_slice_u, norm_indicator_eq_indicator_norm]
      by_cases hx : x ∈ Ioi u
      · have hxu : 0 < x - u := sub_pos.mpr (mem_Ioi.mp hx)
        have hg_nn : 0 ≤ g₁ (x - u) := by
          dsimp only [g₁]
          exact mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.rpow_pos_of_pos hxu _).le hG.le)
        rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul, Real.norm_of_nonneg hg_nn]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rw [hnorm_slice, integral_Ioi_indicator_comp_sub_mul g₁ ‖Real.exp (-s * u) * f u‖ hu]

/-- Half-line exponential integrability of the Riemann–Liouville fractional integral: for $\mu > 0$,
$s > 0$, and $t \mapsto \mathrm{e}^{-st} f(t)$ integrable on $(0, \infty)$, the function
$t \mapsto \mathrm{e}^{-st} (I_{0^+}^\mu f)(t)$ is also integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_riemannLiouvilleIntegral {μ s : ℝ} {f : ℝ → ℝ}
    (hμ : 0 < μ) (hs : 0 < s)
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0)) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * MeasureTheory.riemannLiouvilleIntegral μ 0 f t)
      (Ioi 0) :=
  (integrable_rlLaplaceProdIntegrand hμ hs hf).integral_prod_left.congr
    (Eventually.of_forall (integral_rlLaplaceProdIntegrand_x μ s f))

/-- **Laplace transform of the Riemann–Liouville fractional integral**: for $\mu > 0$, $s > 0$, and
$t \mapsto \mathrm{e}^{-st} f(t)$ integrable on $(0, \infty)$,
$$\mathcal{L}_{\mathbb{R}}\{I_{0^+}^\mu f\}(s) = s^{-\mu}\,\mathcal{L}_{\mathbb{R}}\{f\}(s).$$ -/
theorem realLaplaceTransform_riemannLiouvilleIntegral {μ s : ℝ} {f : ℝ → ℝ}
    (hμ : 0 < μ) (hs : 0 < s)
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0)) :
    realLaplaceTransform (MeasureTheory.riemannLiouvilleIntegral μ 0 f) s =
      s ^ (-μ) * realLaplaceTransform f s := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let H := rlLaplaceProdIntegrand μ s f
  let g₁ : ℝ → ℝ := fun v ↦ Real.exp (-s * v) * (v ^ (μ - 1) / Real.Gamma μ)
  have hH : Integrable H (ν.prod ν) := integrable_rlLaplaceProdIntegrand hμ hs hf
  have hg₁_eval : (∫ v in Ioi (0 : ℝ), g₁ v) = s ^ (-μ) := by
    rw [show g₁ = fun v ↦ (Real.exp (-s * v) * v ^ (μ - 1)) / Real.Gamma μ by
        ext v; dsimp only [g₁]; ring,
      integral_div, integral_exp_neg_mul_rpow_Ioi hμ hs,
      mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos hμ).ne']
  rw [realLaplaceTransform_def,
    show (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * MeasureTheory.riemannLiouvilleIntegral μ 0 f t) =
      ∫ t, ∫ u, H (t, u) ∂ν ∂ν from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        (integral_rlLaplaceProdIntegrand_x μ s f t).symm,
    ← integral_prod H hH, integral_prod_symm H hH,
    show (∫ u, ∫ t, H (t, u) ∂ν ∂ν) =
      ∫ u in Ioi (0 : ℝ), (∫ v in Ioi (0 : ℝ), g₁ v) * (Real.exp (-s * u) * f u) from
      setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        dsimp only [ν]
        rw [integral_congr_ae (Eventually.of_forall (rlLaplaceProdIntegrand_slice_u μ s f u)),
          integral_Ioi_indicator_comp_sub_mul g₁ (Real.exp (-s * u) * f u) hu, mul_comm],
    integral_const_mul, hg₁_eval, realLaplaceTransform_def]

/-! ### Laplace Transforms of Derivatives and Caputo Fractional Derivatives -/

/-- First-derivative real Laplace integration by parts on $(0, \infty)$: if $f : \mathbb{R} \to
\mathbb{R}$ is continuous on $[0, \infty)$ with `HasDerivAt f (f' t) t` for all $t > 0$, and both
$t \mapsto \mathrm{e}^{-st} f(t)$ and $t \mapsto \mathrm{e}^{-st} f'(t)$ are integrable on
$(0, \infty)$, then $\mathcal{L}_{\mathbb{R}}\{f'\}(s) = s\,\mathcal{L}_{\mathbb{R}}\{f\}(s) -
f(0)$. -/
theorem realLaplaceTransform_deriv {f f' : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f' t) (Ioi 0)) :
    realLaplaceTransform f' s = s * realLaplaceTransform f s - f 0 := by
  have hco : ∀ g : ℝ → ℝ, (realLaplaceTransform g s : ℂ) =
      complexLaplace (fun t ↦ (g t : ℂ)) (s : ℂ) := fun g ↦ by
    rw [realLaplaceTransform_def, complexLaplace_def, ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      push_cast
      rfl
  have hint : ∀ {g : ℝ → ℝ},
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * g t) (Ioi 0) →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (g t : ℂ)) (Ioi 0) :=
    fun {g} hg ↦ hg.ofReal.congr_fun (fun t _ ↦ by
      change Complex.ofReal (Real.exp (-s * t) * g t) = _
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      push_cast
      rfl) measurableSet_Ioi
  apply Complex.ofReal_injective
  have hc_eq : Complex.ofReal ∘ f = fun t ↦ (f t : ℂ) := rfl
  rw [hco f', complexLaplace_deriv_eq (Complex.continuous_ofReal.comp_continuousOn hcont)
    (fun t ht ↦ (hderiv t ht).ofReal_comp) (hint hf_int) (hint hf'_int), hc_eq, ← hco f]
  dsimp only
  push_cast
  rfl

/-- Higher-order real Laplace integration by parts on $(0, \infty)$: if $f^{(k)}$ is continuous on
$[0, \infty)$ and differentiable with derivative $f^{(k+1)}$ on $(0, \infty)$ for all $k < n$, and
$t \mapsto \mathrm{e}^{-st} f^{(k)}(t)$ is integrable on $(0, \infty)$ for all $k \le n$, then
$$\mathcal{L}_{\mathbb{R}}\{f^{(n)}\}(s)
  = s^n\,\mathcal{L}_{\mathbb{R}}\{f\}(s) - \sum_{k=0}^{n-1} s^{n - 1 - k} f^{(k)}(0).$$ -/
theorem realLaplaceTransform_iteratedDeriv (n : ℕ) {f : ℝ → ℝ} {s : ℝ}
    (hcont : ∀ k < n, ContinuousOn (iteratedDeriv k f) (Ici 0))
    (hderiv : ∀ k < n, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hf_int : ∀ k ≤ n,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * iteratedDeriv k f t) (Ioi 0)) :
    realLaplaceTransform (iteratedDeriv n f) s =
      s ^ n * realLaplaceTransform f s -
        ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk ↦ hcont k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hderiv k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hf_int k (Nat.le_succ_of_le hk))
    have hstep := realLaplaceTransform_deriv
      (hcont n (Nat.lt_succ_self n)) (hderiv n (Nat.lt_succ_self n))
      (hf_int n (Nat.le_succ n)) (hf_int (n + 1) le_rfl)
    rw [hstep, ih', mul_sub, ← mul_assoc, ← pow_succ', Finset.mul_sum, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsum : (∑ k ∈ Finset.range n, s * (s ^ (n - 1 - k) * iteratedDeriv k f 0)) =
        ∑ k ∈ Finset.range n, s ^ (n - k) * iteratedDeriv k f 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [← mul_assoc, ← pow_succ', show n - 1 - k + 1 = n - k by omega]
    rw [hsum]
    ring

/-- Half-line exponential integrability of the order-$1$ Caputo fractional derivative
${}^C D_{0^+}^\nu f$ for $\nu < 1$ and $s > 0$ when $t \mapsto \mathrm{e}^{-st} f'(t)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_caputoDeriv {ν s : ℝ} {f : ℝ → ℝ}
    (hν : ν < 1) (hs : 0 < s)
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * deriv f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * MeasureTheory.caputoDeriv ν 0 f t) (Ioi 0) :=
  integrableOn_exp_neg_mul_riemannLiouvilleIntegral (sub_pos.mpr hν) hs hf'_int

/-- **Laplace transform of the order-$1$ Caputo fractional derivative**: for $\nu < 1$, $s > 0$,
$f$ continuous on $[0, \infty)$ with `HasDerivAt f (deriv f t) t` on $(0, \infty)$, and both
$t \mapsto \mathrm{e}^{-st} f(t)$ and $t \mapsto \mathrm{e}^{-st} f'(t)$ integrable on
$(0, \infty)$,
$$\mathcal{L}_{\mathbb{R}}\{{}^C D_{0^+}^\nu f\}(s)
  = s^\nu\,\mathcal{L}_{\mathbb{R}}\{f\}(s) - s^{\nu - 1} f(0).$$
No continuity of $f'$ at $0$ is assumed, allowing singular initial slopes such as $t^{\nu - 1}$. -/
theorem realLaplaceTransform_caputoDeriv {ν s : ℝ} {f : ℝ → ℝ}
    (hν : ν < 1) (hs : 0 < s)
    (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f t) t)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * deriv f t) (Ioi 0)) :
    realLaplaceTransform (MeasureTheory.caputoDeriv ν 0 f) s =
      s ^ ν * realLaplaceTransform f s - s ^ (ν - 1) * f 0 := by
  have hrl := realLaplaceTransform_riemannLiouvilleIntegral (sub_pos.mpr hν) hs hf'_int
  have hd := realLaplaceTransform_deriv hcont hderiv hf_int hf'_int
  have hcap_eq : MeasureTheory.caputoDeriv ν 0 f =
      MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (deriv f) :=
    funext (MeasureTheory.caputoDeriv_def ν 0 f)
  have hpow : s ^ (ν - 1) * s = s ^ ν := by
    calc s ^ (ν - 1) * s = s ^ (ν - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = s ^ ((ν - 1) + 1) := (Real.rpow_add hs (ν - 1) 1).symm
      _ = s ^ ν := by ring_nf
  rw [hcap_eq, hrl, hd, show -(1 - ν) = ν - 1 by ring, mul_sub, ← mul_assoc, hpow]

/-- Half-line exponential integrability of the higher-order Caputo fractional derivative
${}^C D_{0^+}^{n, \nu} f$ for $\nu < n$ and $s > 0$ when $t \mapsto \mathrm{e}^{-st} f^{(n)}(t)$
is integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_caputoDerivOrder {n : ℕ} {ν s : ℝ} {f : ℝ → ℝ}
    (hν : ν < (n : ℝ)) (hs : 0 < s)
    (hfn_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * iteratedDeriv n f t) (Ioi 0)) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * MeasureTheory.caputoDerivOrder n ν 0 f t) (Ioi 0) := by
  refine (integrableOn_exp_neg_mul_riemannLiouvilleIntegral (sub_pos.mpr hν) hs hfn_int).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  rw [MeasureTheory.caputoDerivOrder_def]

/-- **Laplace transform of the higher-order Caputo fractional derivative**: for $\nu < n$, $s > 0$,
$f^{(k)}$ continuous on $[0, \infty)$ with
`HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t`
on $(0, \infty)$ for all $k < n$, and $t \mapsto \mathrm{e}^{-st} f^{(k)}(t)$ integrable on
$(0, \infty)$ for all $k \le n$,
$$\mathcal{L}_{\mathbb{R}}\{{}^C D_{0^+}^{n, \nu} f\}(s)
  = s^\nu\,\mathcal{L}_{\mathbb{R}}\{f\}(s) - \sum_{k=0}^{n-1} s^{\nu - k - 1} f^{(k)}(0).$$ -/
theorem realLaplaceTransform_caputoDerivOrder {n : ℕ} {ν s : ℝ} {f : ℝ → ℝ}
    (hν : ν < (n : ℝ)) (hs : 0 < s)
    (hcont : ∀ k < n, ContinuousOn (iteratedDeriv k f) (Ici 0))
    (hderiv : ∀ k < n, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hf_int : ∀ k ≤ n,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * iteratedDeriv k f t) (Ioi 0)) :
    realLaplaceTransform (MeasureTheory.caputoDerivOrder n ν 0 f) s =
      s ^ ν * realLaplaceTransform f s -
        ∑ k ∈ Finset.range n, s ^ (ν - (k : ℝ) - 1) * iteratedDeriv k f 0 := by
  have hrl := realLaplaceTransform_riemannLiouvilleIntegral (sub_pos.mpr hν) hs (hf_int n le_rfl)
  have hd := realLaplaceTransform_iteratedDeriv n hcont hderiv hf_int
  have hcap_eq : MeasureTheory.caputoDerivOrder n ν 0 f =
      MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - ν) 0 (iteratedDeriv n f) :=
    funext (MeasureTheory.caputoDerivOrder_def n ν 0 f)
  have hpow_n : s ^ (ν - (n : ℝ)) * s ^ n = s ^ ν := by
    rw [← Real.rpow_natCast s n, ← Real.rpow_add hs, sub_add_cancel]
  have hsum : (∑ k ∈ Finset.range n,
        s ^ (ν - (n : ℝ)) * (s ^ (n - 1 - k) * iteratedDeriv k f 0)) =
      ∑ k ∈ Finset.range n, s ^ (ν - (k : ℝ) - 1) * iteratedDeriv k f 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hk1 : k ≤ n - 1 := Nat.le_sub_one_of_lt hkn
    have hn1 : 1 ≤ n := Nat.one_le_of_lt hkn
    rw [← mul_assoc, ← Real.rpow_natCast s (n - 1 - k), ← Real.rpow_add hs,
      Nat.cast_sub hk1, Nat.cast_sub hn1, Nat.cast_one]
    ring_nf
  rw [hcap_eq, hrl, hd, show -((n : ℝ) - ν) = ν - (n : ℝ) by ring, mul_sub, ← mul_assoc,
    hpow_n, Finset.mul_sum, hsum]

/-- Laplace transform of the Caputo fractional relaxation eigenfunction
$t \mapsto E_\beta(-w t^\beta)$ ($0 < \beta < 1$, $w \ge 0$) on all $s > 0$:
$$\mathcal{L}_{\mathbb{R}}\bigl\{{}^C D_{0^+}^\beta (t \mapsto E_\beta(-w t^\beta))\bigr\}(s)
  = -w\,\frac{s^{\beta - 1}}{s^\beta + w}
  = -w\,\mathcal{L}_{\mathbb{R}}\{t \mapsto E_\beta(-w t^\beta)\}(s).$$ -/
theorem realLaplaceTransform_caputoDeriv_mittagLefflerOne_neg {β w s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 ≤ w) (hs : 0 < s) :
    realLaplaceTransform
        (MeasureTheory.caputoDeriv β 0 (fun t ↦ Real.mittagLefflerOne β (-w * t ^ β))) s =
      -w * (s ^ (β - 1) / (s ^ β + w)) := by
  let f : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne β (-w * t ^ β)
  have hcont : ContinuousOn f (Ici 0) :=
    ((Real.contDiff_mittagLefflerOne hβ0).continuous.comp
      (continuous_const.mul (Real.continuous_rpow_const hβ0.le))).continuousOn
  have hderiv_pt : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt f (-w * t ^ (β - 1) * Real.mittagLeffler β β (-w * t ^ β)) t :=
    fun t ht ↦ Real.hasDerivAt_mittagLefflerOne_mul_rpow hβ0 (-w) ht
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f t) t := fun t ht ↦ by
    rw [(hderiv_pt t ht).deriv]
    exact hderiv_pt t ht
  have hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0) :=
    Real.integrableOn_exp_neg_mul_mittagLefflerOne_neg hβ0 (by linarith) hw hs
  have hf'_base : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (β - 1) * Real.mittagLeffler β β (-w * t ^ β)))
      (Ioi 0) :=
    Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_neg hβ0 (by linarith) hβ0 hw hs
  have hf'_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * deriv f t) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hf'_base.const_mul (-w)) (fun t ht ↦ ?_)
      measurableSet_Ioi
    rw [(hderiv_pt t ht).deriv]
    ring
  have hcap := realLaplaceTransform_caputoDeriv hβ1 hs hcont hderiv hf_int hf'_int
  have hml := realLaplaceTransform_mittagLefflerOne_neg hβ0 (by linarith) hw hs
  have hf0 : f 0 = 1 := by
    simp [f, Real.zero_rpow hβ0.ne']
  rw [hcap, hml, hf0, mul_one]
  have hden : s ^ β + w ≠ 0 := by positivity [Real.rpow_pos_of_pos hs β]
  have hsβ : s ^ β = s * s ^ (β - 1) := by
    calc s ^ β = s ^ (1 + (β - 1)) := by ring_nf
      _ = s ^ (1 : ℝ) * s ^ (β - 1) := Real.rpow_add hs 1 (β - 1)
      _ = s * s ^ (β - 1) := by rw [Real.rpow_one]
  field_simp [hden]
  rw [hsβ]
  ring

/-! ### Concrete Evaluation and Singular-Slope Non-Vacuity Witnesses -/

/-- Outside-radius evaluation witness for `realLaplaceTransform_mittagLefflerOne_neg`: at
$\alpha = 1/2$, $w = 2$, and $s = 1$ (where $|w| = 2 > 1 = s^{1/2}$ lies outside the power-series
convergence disc), $\mathcal{L}_{\mathbb{R}}\{t \mapsto E_{1/2}(-2 t^{1/2})\}(1) = 1 / 3$. -/
theorem realLaplaceTransform_mittagLefflerOne_half_neg_witness :
    realLaplaceTransform (fun t : ℝ ↦ Real.mittagLefflerOne (1 / 2) (-2 * t ^ (1 / 2 : ℝ))) 1 =
      1 / 3 := by
  rw [realLaplaceTransform_mittagLefflerOne_neg (by norm_num) (by norm_num) (by norm_num) one_pos,
    Real.one_rpow, Real.one_rpow]
  norm_num

/-- Singular-slope Caputo Laplace witness: for $f(t) = t^{1/2}$, $\nu = 1/2$, and any $s > 0$,
$f'$ blows up at $0^+$ (failing continuity on $[0, \infty)$), yet all hypotheses of
`LaplaceTransform.realLaplaceTransform_caputoDeriv` hold, giving
$\mathcal{L}_{\mathbb{R}}\{{}^C D_{0^+}^{1/2} (t \mapsto t^{1/2})\}(s) = \Gamma(3/2) / s > 0$. -/
theorem realLaplaceTransform_caputoDeriv_rpow_witness {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (MeasureTheory.caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))) s =
        Real.Gamma (3 / 2) / s ∧
      0 < realLaplaceTransform
        (MeasureTheory.caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))) s := by
  let f : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
  have hcont : ContinuousOn f (Ici 0) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousOn
  have hderiv_pt : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt f ((1 / 2 : ℝ) * t ^ ((1 / 2 : ℝ) - 1)) t := fun t ht ↦ by
    change HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * t ^ ((1 / 2 : ℝ) - 1)) t
    exact Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f t) t := fun t ht ↦ by
    rw [(hderiv_pt t ht).deriv]
    exact hderiv_pt t ht
  have hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0) := by
    simpa [f, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
      integrableOn_exp_neg_mul_rpow_Ioi (β := 3 / 2) (by norm_num) hs
  have hf'_base : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) :=
    integrableOn_exp_neg_mul_rpow_Ioi (β := 1 / 2) (by norm_num) hs
  have hf'_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * deriv f t) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hf'_base.const_mul (1 / 2 : ℝ)) (fun t ht ↦ ?_)
      measurableSet_Ioi
    rw [(hderiv_pt t ht).deriv]
    ring
  have hcap := realLaplaceTransform_caputoDeriv (ν := 1 / 2) (by norm_num) hs hcont hderiv
    hf_int hf'_int
  have hf0 : f 0 = 0 := by simp [f]
  have hLf : realLaplaceTransform f s = Real.Gamma (3 / 2) * s ^ (-(3 / 2 : ℝ)) := by
    rw [realLaplaceTransform_def]
    simpa [f, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
      integral_exp_neg_mul_rpow_Ioi (β := 3 / 2) (by norm_num) hs
  have heval :
      realLaplaceTransform (MeasureTheory.caputoDeriv (1 / 2) 0 f) s = Real.Gamma (3 / 2) / s := by
    rw [hcap, hf0, mul_zero, sub_zero, hLf, ← mul_assoc, mul_comm (s ^ (1 / 2 : ℝ)), mul_assoc,
      ← Real.rpow_add hs, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      ← div_eq_mul_inv]
  refine ⟨heval, ?_⟩
  rw [heval]
  exact div_pos (Real.Gamma_pos_of_pos (by norm_num)) hs

/-- Higher-order Caputo Laplace witness at $n = 2$ and $\nu = 3/2$: for $f(t) = t^2$ and $s > 0$,
$f(0) = f'(0) = 0$ and $\mathcal{L}_{\mathbb{R}}\{{}^C D_{0^+}^{2, 3/2}(t \mapsto t^2)\}(s) =
2 s^{-3/2} > 0$. -/
theorem realLaplaceTransform_caputoDerivOrder_two_witness {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ 2)) s =
        2 * s ^ (-(3 / 2 : ℝ)) ∧
      0 < realLaplaceTransform
        (MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun t : ℝ ↦ t ^ 2)) s := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2
  have hd0 : iteratedDeriv 0 f = f := by ext t; simp [f]
  have hd1 : iteratedDeriv 1 f = fun t ↦ 2 * t := by
    ext t
    rw [iteratedDeriv_one]
    have h : HasDerivAt f (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact h.deriv
  have hd2 : iteratedDeriv 2 f = fun _ ↦ 2 := by
    ext t
    rw [iteratedDeriv_succ, hd1]
    have h : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    exact h.deriv
  have hcont : ∀ k < 2, ContinuousOn (iteratedDeriv k f) (Ici 0) := fun k hk ↦ by
    interval_cases k
    · rw [hd0]; exact (continuous_pow 2).continuousOn
    · rw [hd1]; exact (continuous_const.mul continuous_id).continuousOn
  have hderiv : ∀ k < 2, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := fun k hk t _ ↦ by
    interval_cases k
    · rw [hd0, hd1]
      simpa using hasDerivAt_pow 2 t
    · rw [hd1, hd2]
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
  have hf_int : ∀ k ≤ 2,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * iteratedDeriv k f t) (Ioi 0) := fun k hk ↦ by
    interval_cases k
    · rw [hd0]
      simpa [f, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] using
        integrableOn_exp_neg_mul_rpow_Ioi (β := 3) (by norm_num) hs
    · rw [hd1]
      have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t) (Ioi 0) := by
        simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
          integrableOn_exp_neg_mul_rpow_Ioi (β := 2) (by norm_num) hs
      exact IntegrableOn.congr_fun (hbase.const_mul 2)
        (fun t _ ↦ by dsimp only; ring) measurableSet_Ioi
    · rw [hd2]
      have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ioi 0) := by
        simpa [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero] using
          integrableOn_exp_neg_mul_rpow_Ioi (β := 1) one_pos hs
      exact IntegrableOn.congr_fun (hbase.const_mul 2)
        (fun t _ ↦ by dsimp only; ring) measurableSet_Ioi
  have hcap := realLaplaceTransform_caputoDerivOrder (n := 2) (ν := 3 / 2) (by norm_num) hs
    hcont hderiv hf_int
  have h00 : iteratedDeriv 0 f 0 = 0 := by simp [f]
  have h10 : iteratedDeriv 1 f 0 = 0 := by simp [hd1]
  have hLf : realLaplaceTransform f s = 2 * s ^ (-(3 : ℝ)) := by
    rw [realLaplaceTransform_def]
    have h := integral_exp_neg_mul_rpow_Ioi (β := 3) (by norm_num) hs
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    simpa [f, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two, hG3] using h
  have heval :
      realLaplaceTransform (MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 f) s =
        2 * s ^ (-(3 / 2 : ℝ)) := by
    rw [hcap, Finset.sum_range_succ, Finset.sum_range_one, h00, h10, mul_zero, mul_zero,
      add_zero, sub_zero, hLf, ← mul_assoc, mul_comm (s ^ (3 / 2 : ℝ)), mul_assoc,
      ← Real.rpow_add hs, show (3 / 2 : ℝ) + -(3 : ℝ) = -(3 / 2 : ℝ) by norm_num]
  refine ⟨heval, ?_⟩
  rw [heval]
  exact mul_pos two_pos (Real.rpow_pos_of_pos hs _)

end LaplaceTransform
