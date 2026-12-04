module

public import PaperLib.Analysis.DelayDifferential.FractionalWellPosedness
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.FractionalCalculus.ScaleCaputo
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mittag–Leffler Kernels, Complex Laplace Transforms, and Caputo Variation of Constants

Positivity, $L^1(0, \infty)$ integrability, cumulative mass identities, asymptotic decay,
right-half-plane complex Laplace transforms of the one- and two-parameter Mittag–Leffler kernels
$E_\alpha(-\kappa t^\alpha)$ and $t^{\alpha - 1} E_{\alpha, \alpha}(-\kappa t^\alpha)$, and the
variation-of-constants formula for scalar linear-inhomogeneous Caputo fractional differential
equations of order $\alpha \in (0, 1]$.

## Main declarations

* `FractionalDelayDifferential.mittagLefflerOne_neg_rpow_pos`,
  `FractionalDelayDifferential.rpow_mul_mittagLeffler_self_neg_pos`,
  `FractionalDelayDifferential.integrableOn_rpow_mul_mittagLeffler_self_neg_Ioi`,
  `FractionalDelayDifferential.integral_Icc_rpow_mul_mittagLeffler_self_neg`,
  `FractionalDelayDifferential.mittagLefflerOne_neg_rpow_lt_one`,
  `FractionalDelayDifferential.integral_Icc_rpow_mul_mittagLeffler_self_neg_lt_inv`,
  `FractionalDelayDifferential.tendsto_mittagLefflerOne_neg_rpow_atTop`,
  `FractionalDelayDifferential.tendsto_rpow_mul_mittagLeffler_self_neg_atTop`,
  `FractionalDelayDifferential.integral_Ioi_rpow_mul_mittagLeffler_self_neg`:
  positivity, integrability, cumulative mass, and asymptotic decay of Mittag–Leffler kernels.
* `FractionalDelayDifferential.integrableOn_cexp_neg_mul_rpow_mittagLeffler_self`,
  `FractionalDelayDifferential.integrableOn_cexp_neg_mul_mittagLefflerOne`,
  `FractionalDelayDifferential.integral_Ioi_cexp_neg_mul_rpow_mittagLeffler_self`,
  `FractionalDelayDifferential.integral_Ioi_cexp_neg_mul_mittagLefflerOne`,
  `FractionalDelayDifferential.laplaceTransform_rpow_mul_mittagLeffler_self_neg`,
  `FractionalDelayDifferential.laplaceTransform_mittagLefflerOne_neg`:
  right-half-plane complex Laplace transforms of Mittag–Leffler kernels.
* `FractionalDelayDifferential.eq_add_integral_mittagLeffler_of_hasCaputoDerivAt`:
  variation-of-constants formula for scalar linear-inhomogeneous Caputo equations.
-/

public section

namespace FractionalDelayDifferential

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

private lemma re_cpow_nonneg_ml {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) :
    0 ≤ (z ^ (α : ℂ)).re := by
  rw [Complex.cpow_ofReal_re]
  refine mul_nonneg (Real.rpow_nonneg (norm_nonneg z) α)
    (Real.cos_nonneg_of_mem_Icc <| abs_le.mp ?_)
  rw [abs_mul, abs_of_pos hα0]
  exact (mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi_div_two_iff.mpr hz) hα0.le).trans
    (by nlinarith [Real.pi_pos])

private lemma norm_exp_neg_mul_ofReal_le_one_ml {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]; nlinarith

/-! ### 1. Mittag–Leffler Kernels and Complex Laplace Transforms -/

section MittagLefflerKernels

/-- Strict positivity $E_\alpha(-\kappa t^\alpha) > 0$ for $0 < \alpha \le 1$, $\kappa > 0$,
$t \ge 0$. -/
theorem mittagLefflerOne_neg_rpow_pos {α κ t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (ht : 0 ≤ t) :
    0 < Real.mittagLefflerOne α (-κ * t ^ α) := by
  rw [Real.mittagLefflerOne_def, neg_mul]
  exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 (mul_nonneg hκ.le (Real.rpow_nonneg ht α))

/-- Strict positivity $t^{\alpha - 1} E_{\alpha, \alpha}(-\kappa t^\alpha) > 0$ for
$0 < \alpha \le 1$, $\kappa > 0$, $t > 0$. -/
theorem rpow_mul_mittagLeffler_self_neg_pos {α κ t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (ht : 0 < t) :
    0 < t ^ (α - 1) * Real.mittagLeffler α α (-κ * t ^ α) := by
  rw [neg_mul]
  exact mul_pos (Real.rpow_pos_of_pos ht (α - 1))
    (Real.mittagLeffler_neg_pos hα0 hα1 le_rfl (mul_nonneg hκ.le (Real.rpow_nonneg ht.le α)))

private lemma rpow_mul_mittagLeffler_self_neg_le_div {α κ C t : ℝ}
    (hκ : 0 < κ) (hC : 0 < C) (ht : 0 < t)
    (hbd : |Real.mittagLeffler α α (-(κ * t ^ α))| ≤ C / (1 + κ * t ^ α) ^ 2) :
    t ^ (α - 1) * |Real.mittagLeffler α α (-(κ * t ^ α))| ≤ C / κ ^ 2 * t ^ (-α - 1) := by
  have hξ : 0 < κ * t ^ α := mul_pos hκ (Real.rpow_pos_of_pos ht α)
  calc t ^ (α - 1) * |Real.mittagLeffler α α (-(κ * t ^ α))|
      ≤ t ^ (α - 1) * (C / (1 + κ * t ^ α) ^ 2) :=
        mul_le_mul_of_nonneg_left hbd (Real.rpow_pos_of_pos ht _).le
    _ ≤ t ^ (α - 1) * (C / (κ * t ^ α) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hξ) (by nlinarith))
          (Real.rpow_pos_of_pos ht _).le
    _ = C / κ ^ 2 * t ^ (-α - 1) := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le, Nat.cast_ofNat,
          div_eq_mul_inv, mul_inv, ← Real.rpow_neg ht.le]
        calc t ^ (α - 1) * (C * ((κ ^ 2)⁻¹ * t ^ (-(α * 2))))
            = C / κ ^ 2 * (t ^ (α - 1) * t ^ (-(α * 2))) := by ring
          _ = C / κ ^ 2 * t ^ (-α - 1) := by rw [← Real.rpow_add ht]; congr 2; ring

/-- Half-line $L^1(0, \infty)$ integrability of $t \mapsto t^{\alpha - 1}
E_{\alpha, \alpha}(-\kappa t^\alpha)$ for $0 < \alpha \le 1$ and $\kappa > 0$. -/
theorem integrableOn_rpow_mul_mittagLeffler_self_neg_Ioi {α κ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * Real.mittagLeffler α α (-κ * t ^ α)) (Ioi 0) := by
  rcases hα1.eq_or_lt with rfl | hαlt
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) 0).congr_fun (fun _ _ ↦ by simp)
      measurableSet_Ioi
  · rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    have hmeas : ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Ioi 0 → AEStronglyMeasurable
        (fun t : ℝ ↦ t ^ (α - 1) * Real.mittagLeffler α α (-κ * t ^ α)) (volume.restrict S) :=
      fun hS hsub ↦ ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (mem_Ioi.mp (hsub ht)).ne').mul
        ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun t ht ↦ Or.inl (mem_Ioi.mp (hsub ht)).ne')))).aestronglyMeasurable hS
    refine IntegrableOn.union ?_ ?_
    · refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < α - 1)).1.mono' (hmeas measurableSet_Ioc Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _), neg_mul]
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos ht.1 _).le
        (Real.abs_mittagLeffler_self_neg_le_one hα0 hα1
          (mul_nonneg hκ.le (Real.rpow_nonneg ht.1.le α)))
    · obtain ⟨C, hC, hbd⟩ := Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq hα0 hαlt
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one).const_mul
        (C / κ ^ 2)).mono' (hmeas measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _), neg_mul]
      exact rpow_mul_mittagLeffler_self_neg_le_div hκ hC ht0
        (hbd _ (mul_nonneg hκ.le (Real.rpow_nonneg ht0.le α)))

/-- Finite-interval cumulative mass $\int_0^t u^{\alpha - 1} E_{\alpha, \alpha}(-\kappa u^\alpha)
\,\mathrm{d}u = (1 - E_\alpha(-\kappa t^\alpha)) / \kappa$. -/
theorem integral_Icc_rpow_mul_mittagLeffler_self_neg {α κ t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (ht : 0 ≤ t) :
    (∫ u in Icc (0 : ℝ) t, u ^ (α - 1) * Real.mittagLeffler α α (-κ * u ^ α)) =
      (1 - Real.mittagLefflerOne α (-κ * t ^ α)) / κ := by
  let F : ℝ → ℝ := fun u ↦ (1 - Real.mittagLefflerOne α (-(κ * u ^ α))) / κ
  have hcont : ContinuousOn F (Icc 0 t) :=
    ((continuousOn_const.sub ((Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun _ _ ↦ Or.inr hα0.le)).neg))).div_const κ)
  have hder : ∀ u ∈ Ioo 0 t, HasDerivWithinAt F
      (u ^ (α - 1) * Real.mittagLeffler α α (-κ * u ^ α)) (Ioi u) u := fun u hu ↦ by
    have hd := Real.hasDerivAt_mittagLefflerOne_neg_mul_rpow_comp hα0 κ hu.1 (hasDerivAt_id u)
    refine ((((hasDerivAt_const u (1 : ℝ)).sub hd).div_const κ).congr_deriv ?_).hasDerivWithinAt
    simp only [id_eq, neg_mul]; field_simp [hκ.ne']; ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ u ^ (α - 1) * Real.mittagLeffler α α (-κ * u ^ α)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      ((integrableOn_rpow_mul_mittagLeffler_self_neg_Ioi hα0 hα1 hκ).mono_set Ioc_subset_Ioi_self)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hder hint]
  simp [F, Real.zero_rpow hα0.ne', neg_mul]

/-- Strict upper bound $E_\alpha(-\kappa t^\alpha) < 1$ for $0 < \alpha \le 1$, $\kappa > 0$,
$t > 0$. -/
theorem mittagLefflerOne_neg_rpow_lt_one {α κ t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (ht : 0 < t) :
    Real.mittagLefflerOne α (-κ * t ^ α) < 1 := by
  have hint := (integrableOn_rpow_mul_mittagLeffler_self_neg_Ioi hα0 hα1 hκ).mono_set
    (Ioo_subset_Ioi_self : Ioo 0 t ⊆ Ioi 0)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)]
      fun u : ℝ ↦ u ^ (α - 1) * Real.mittagLeffler α α (-κ * u ^ α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (rpow_mul_mittagLeffler_self_neg_pos hα0 hα1 hκ hu.1).le
  have hpos : 0 < ∫ u in Ioo (0 : ℝ) t, u ^ (α - 1) * Real.mittagLeffler α α (-κ * u ^ α) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht))
      (measure_mono fun (u : ℝ) (hu : u ∈ Ioo 0 t) ↦
        ⟨(rpow_mul_mittagLeffler_self_neg_pos hα0 hα1 hκ hu.1).ne', hu⟩)
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_rpow_mul_mittagLeffler_self_neg hα0 hα1 hκ ht.le, div_pos_iff_of_pos_right hκ]
    at hpos; linarith

/-- Strict cumulative mass bound $\int_0^t u^{\alpha - 1} E_{\alpha, \alpha}(-\kappa u^\alpha)
\,\mathrm{d}u < \kappa^{-1}$. -/
theorem integral_Icc_rpow_mul_mittagLeffler_self_neg_lt_inv {α κ t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) (ht : 0 ≤ t) :
    (∫ u in Icc (0 : ℝ) t, u ^ (α - 1) * Real.mittagLeffler α α (-κ * u ^ α)) < κ⁻¹ := by
  rw [integral_Icc_rpow_mul_mittagLeffler_self_neg hα0 hα1 hκ ht, ← one_div]
  exact div_lt_div_of_pos_right (by linarith [mittagLefflerOne_neg_rpow_pos hα0 hα1 hκ ht]) hκ

/-- Asymptotic decay $\lim_{t \to \infty} E_\alpha(-\kappa t^\alpha) = 0$. -/
theorem tendsto_mittagLefflerOne_neg_rpow_atTop {α κ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-κ * t ^ α)) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0 (by linarith) 1
  have hlim : Tendsto (fun t : ℝ ↦ C / (1 + κ * t ^ α)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_const_nhds.add_atTop ((tendsto_rpow_atTop hα0).const_mul_atTop' hκ))).const_mul C
  refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      (mittagLefflerOne_neg_rpow_pos hα0 hα1 hκ ht).le)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_) hlim
  have h := hbd (κ * t ^ α) (mul_nonneg hκ.le (Real.rpow_nonneg ht α))
  rw [← Real.mittagLefflerOne_def, ← neg_mul] at h; exact (le_abs_self _).trans h

/-- Asymptotic decay $\lim_{t \to \infty} t^{\alpha - 1} E_{\alpha, \alpha}(-\kappa t^\alpha)
= 0$. -/
theorem tendsto_rpow_mul_mittagLeffler_self_neg_atTop {α κ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) :
    Tendsto (fun t : ℝ ↦ t ^ (α - 1) * Real.mittagLeffler α α (-κ * t ^ α)) atTop (𝓝 0) := by
  rcases hα1.eq_or_lt with rfl | hαlt
  · exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hκ))).congr fun _ ↦ by simp
  · obtain ⟨C, hC, hbd⟩ := Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq hα0 hαlt
    have hlim : Tendsto (fun t : ℝ ↦ C / κ ^ 2 * t ^ (-α - 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < α + 1)).congr
        fun t ↦ by congr 1; ring).const_mul (C / κ ^ 2)
    refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦
        (rpow_mul_mittagLeffler_self_neg_pos hα0 hα1 hκ ht).le)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_) hlim
    refine (show t ^ (α - 1) * Real.mittagLeffler α α (-κ * t ^ α) ≤
        t ^ (α - 1) * |Real.mittagLeffler α α (-(κ * t ^ α))| by
      rw [neg_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self _)
        (Real.rpow_pos_of_pos ht _).le).trans
      (rpow_mul_mittagLeffler_self_neg_le_div hκ hC ht
        (hbd _ (mul_nonneg hκ.le (Real.rpow_nonneg ht.le α))))

/-- Total half-line mass $\int_0^\infty u^{\alpha - 1} E_{\alpha, \alpha}(-\kappa u^\alpha)
\,\mathrm{d}u = \kappa^{-1}$. -/
theorem integral_Ioi_rpow_mul_mittagLeffler_self_neg {α κ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) :
    (∫ u in Ioi (0 : ℝ), u ^ (α - 1) * Real.mittagLeffler α α (-κ * u ^ α)) = κ⁻¹ := by
  have htend₂ : Tendsto (fun t : ℝ ↦ (1 - Real.mittagLefflerOne α (-κ * t ^ α)) / κ)
      atTop (𝓝 κ⁻¹) := by
    simpa only [sub_zero, one_div] using ((tendsto_const_nhds (x := (1 : ℝ)).sub
      (tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα1 hκ)).div_const κ)
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_rpow_mul_mittagLeffler_self_neg_Ioi hα0 hα1 hκ) tendsto_id) (htend₂.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [id_eq]
  rw [← integral_Icc_rpow_mul_mittagLeffler_self_neg hα0 hα1 hκ ht,
    intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

/-- Half-line complex Laplace integrability of $t \mapsto \mathrm{e}^{-zt} t^{\alpha - 1}
E_{\alpha, \alpha}(-\kappa t^\alpha)$ for $\mathrm{Re}(z) \ge 0$. -/
theorem integrableOn_cexp_neg_mul_rpow_mittagLeffler_self {α κ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      ((t ^ (α - 1) * Real.mittagLeffler α α (-κ * t ^ α) : ℝ) : ℂ)) (Ioi 0) :=
  (integrableOn_rpow_mul_mittagLeffler_self_neg_Ioi hα0 hα1 hκ).norm.mono'
    (((Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_ofReal.comp_continuousOn
      ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
        ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')))))).aestronglyMeasurable
      measurableSet_Ioi) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (norm_exp_neg_mul_ofReal_le_one_ml (mem_Ioi.mp ht).le hz)

/-- Half-line complex Laplace integrability of $t \mapsto \mathrm{e}^{-zt}
E_\alpha(-\kappa t^\alpha)$ for $\mathrm{Re}(z) > 0$. -/
theorem integrableOn_cexp_neg_mul_mittagLefflerOne {α κ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      (Real.mittagLefflerOne α (-κ * t ^ α) : ℂ)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).mono'
    (((Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_ofReal.comp_continuousOn
      ((Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun _ _ ↦ Or.inr hα0.le))))).aestronglyMeasurable measurableSet_Ioi) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mittagLefflerOne_neg_rpow_pos hα0 hα1 hκ ht0),
      show (-z * (t : ℂ)).re = -z.re * t by simp [neg_mul, Complex.mul_re]]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    rw [Real.mittagLefflerOne_def, neg_mul]
    simpa [Real.Gamma_one] using Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1 hα1
      (mul_nonneg hκ.le (Real.rpow_nonneg ht0 α))

private lemma analytic_laplace_eq_of_real_gt {f : ℝ → ℝ} {g : ℂ → ℂ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_int : ∀ σ > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * |f t|) (Ioi 0))
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re}) (hs₀ : 0 < s₀)
    (heq : ∀ s : ℝ, s₀ < s → LaplaceTransform.laplaceTransform f (s : ℂ) = g (s : ℂ))
    {z : ℂ} (hz : 0 < z.re) :
    LaplaceTransform.laplaceTransform f z = g z := by
  have hL : AnalyticOnNhd ℂ (LaplaceTransform.laplaceTransform f) {w : ℂ | 0 < w.re} := by
    rw [Complex.analyticOnNhd_iff_differentiableOn
      (isOpen_lt continuous_const Complex.continuous_re)]
    intro z₀ hz₀
    let σ₀ : ℝ := z₀.re / 2; have hσ₀ : 0 < σ₀ := half_pos hz₀
    have hσ₂ : 0 < σ₀ / 2 := half_pos hσ₀
    have hf_meas : ∀ w : ℂ, AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (f t : ℂ)) (volume.restrict (Ioi 0)) := fun _ ↦
      ((Continuous.continuousOn (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_continuousOn hf_cont)).aestronglyMeasurable
          measurableSet_Ioi
    have hz₀_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z₀ * (t : ℂ)) * (f t : ℂ)) (Ioi 0) :=
      (hf_int z₀.re hz₀).mono' (hf_meas z₀) <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
          show (-z₀ * (t : ℂ)).re = -z₀.re * t by simp [neg_mul, Complex.mul_re]]
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w t ↦ Complex.exp (-w * (t : ℂ)) * (f t : ℂ))
      (F' := fun w t ↦ -(t : ℂ) * Complex.exp (-w * (t : ℂ)) * (f t : ℂ))
      (bound := fun t ↦ (σ₀ / 2)⁻¹ * (Real.exp (-(σ₀ / 2) * t) * |f t|))
      (Metric.ball_mem_nhds z₀ hσ₀) (Eventually.of_forall hf_meas) hz₀_int
      (((Continuous.continuousOn (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_continuousOn hf_cont)).aestronglyMeasurable
          measurableSet_Ioi)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
        have ht0 : 0 < t := mem_Ioi.mp ht; rw [Metric.mem_ball, dist_eq_norm] at hw
        have hw_re : σ₀ ≤ w.re := by
          have hsub := Complex.abs_re_le_norm (w - z₀)
          rw [Complex.sub_re] at hsub; dsimp only [σ₀] at hw ⊢; linarith [(abs_le.mp hsub).1]
        have htexp : t * Real.exp (-(σ₀ / 2) * t) ≤ (σ₀ / 2)⁻¹ := by
          rw [neg_mul, Real.exp_neg]
          calc t * (Real.exp (σ₀ / 2 * t))⁻¹
              = ((σ₀ / 2) * t) / Real.exp (σ₀ / 2 * t) * (σ₀ / 2)⁻¹ := by field_simp [hσ₂.ne']
            _ ≤ 1 * (σ₀ / 2)⁻¹ := mul_le_mul_of_nonneg_right ((div_le_one (Real.exp_pos _)).mpr
                (by linarith [Real.add_one_le_exp ((σ₀ / 2) * t)])) (inv_nonneg.mpr hσ₂.le)
            _ = (σ₀ / 2)⁻¹ := one_mul _
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le,
          Complex.norm_exp, show (-w * (t : ℂ)).re = -w.re * t by simp [neg_mul, Complex.mul_re],
          Complex.norm_real, Real.norm_eq_abs]
        calc t * Real.exp (-w.re * t) * |f t|
            ≤ t * Real.exp (-σ₀ * t) * |f t| := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) ht0.le)
              (abs_nonneg _)
          _ = (t * Real.exp (-(σ₀ / 2) * t)) * (Real.exp (-(σ₀ / 2) * t) * |f t|) := by
              rw [show -σ₀ * t = -(σ₀ / 2) * t + -(σ₀ / 2) * t by ring, Real.exp_add]; ring
          _ ≤ (σ₀ / 2)⁻¹ * (Real.exp (-(σ₀ / 2) * t) * |f t|) :=
              mul_le_mul_of_nonneg_right htexp (by positivity))
      ((hf_int (σ₀ / 2) hσ₂).const_mul (σ₀ / 2)⁻¹)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
        have h1 : HasDerivAt (fun u : ℂ ↦ -u * (t : ℂ)) (-(t : ℂ)) w := by
          simpa using ((hasDerivAt_id w).neg).mul_const (t : ℂ)
        convert (h1.cexp.mul_const (f t : ℂ)) using 1; ring)
    exact hd.2.differentiableAt.differentiableWithinAt
  have htend : Tendsto (fun n : ℕ ↦ ((s₀ + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (s₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using (tendsto_const_nhds (x := s₀)).add (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))),
      Eventually.of_forall fun n ↦ by
        simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
        exact (lt_add_of_pos_right s₀ (by positivity)).ne'⟩
  exact hL.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (by simpa using hs₀) (htend.frequently <| (Eventually.of_forall fun (n : ℕ) ↦
      heq _ (lt_add_of_pos_right s₀ (by positivity))).frequently) hz

/-- Complex Laplace transform of $t \mapsto t^{\alpha - 1} E_{\alpha, \alpha}(-\kappa t^\alpha)$
on $\mathrm{Re}(z) > 0$. -/
theorem integral_Ioi_cexp_neg_mul_rpow_mittagLeffler_self {α κ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
        ((t ^ (α - 1) * Real.mittagLeffler α α (-κ * t ^ α) : ℝ) : ℂ)) =
      (z ^ (α : ℂ) + (κ : ℂ))⁻¹ := by
  let S₀ : ℝ → ℝ := fun t ↦ t ^ (α - 1) * Real.mittagLeffler α α (-κ * t ^ α)
  have hS₀_cont : ContinuousOn S₀ (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul
      ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')))
  have hS₀_int : ∀ σ > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * |S₀ t|) (Ioi 0) :=
    fun σ hσ ↦ (integrableOn_rpow_mul_mittagLeffler_self_neg_Ioi hα0 hα1 hκ).norm.mono'
      (((Continuous.continuousOn (by fun_prop)).mul hS₀_cont.abs).aestronglyMeasurable
        measurableSet_Ioi) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp ht]))
  refine analytic_laplace_eq_of_real_gt hS₀_cont hS₀_int (fun w hw ↦
      ((analyticAt_id.cpow analyticAt_const (Or.inl hw)).add analyticAt_const).inv fun h0 ↦ by
        simp only [Pi.add_apply, id_eq] at h0
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith [re_cpow_nonneg_ml hα0 hα1 (mem_ofPred.mp hw).le])
    (by positivity : 0 < (κ + 1) ^ (1 / α) + 1) (fun s hs ↦ ?_) hz
  have hs_pos : 0 < s := lt_trans (by positivity) hs
  have hsα : |-κ| < s ^ α := by
    rw [abs_neg, abs_of_pos hκ]
    have hlt := Real.rpow_lt_rpow (by positivity) (by linarith : (κ + 1) ^ (1 / α) < s) hα0
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at hlt
    linarith
  rw [LaplaceTransform.laplaceTransform_ofReal, LaplaceTransform.realLaplaceTransform_def]
  simp only [S₀, Pi.add_apply, Pi.inv_apply, id_eq]
  rw [Real.integral_exp_neg_mul_rpow_mul_mittagLeffler hα0 hα0 hs_pos hsα, sub_self,
    Real.rpow_zero, sub_neg_eq_add, one_div, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_cpow hs_pos.le]

/-- Complex Laplace transform of $t \mapsto E_\alpha(-\kappa t^\alpha)$ on $\mathrm{Re}(z) > 0$. -/
theorem integral_Ioi_cexp_neg_mul_mittagLefflerOne {α κ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
        (Real.mittagLefflerOne α (-κ * t ^ α) : ℂ)) =
      z ^ ((α - 1 : ℝ) : ℂ) / (z ^ (α : ℂ) + (κ : ℂ)) := by
  let R₀ : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne α (-κ * t ^ α)
  have hR₀_cont : ContinuousOn R₀ (Ioi 0) :=
    (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
  have hR₀_int : ∀ σ > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * |R₀ t|) (Ioi 0) :=
    fun σ hσ ↦ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).mono'
      (((Continuous.continuousOn (by fun_prop)).mul hR₀_cont.abs).aestronglyMeasurable
        measurableSet_Ioi) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)),
        abs_of_pos (mittagLefflerOne_neg_rpow_pos hα0 hα1 hκ ht0)]
      refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
      rw [Real.mittagLefflerOne_def, neg_mul]
      simpa [Real.Gamma_one] using Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1 hα1
        (mul_nonneg hκ.le (Real.rpow_nonneg ht0 α))
  refine analytic_laplace_eq_of_real_gt hR₀_cont hR₀_int (fun w hw ↦
      (analyticAt_id.cpow analyticAt_const (Or.inl hw)).div
        ((analyticAt_id.cpow analyticAt_const (Or.inl hw)).add analyticAt_const) fun h0 ↦ by
        simp only [Pi.add_apply, id_eq] at h0
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith [re_cpow_nonneg_ml hα0 hα1 (mem_ofPred.mp hw).le])
    (by positivity : 0 < (κ + 1) ^ (1 / α) + 1) (fun s hs ↦ ?_) hz
  have hs_pos : 0 < s := lt_trans (by positivity) hs
  have hsα : |-κ| < s ^ α := by
    rw [abs_neg, abs_of_pos hκ]
    have hlt := Real.rpow_lt_rpow (by positivity) (by linarith : (κ + 1) ^ (1 / α) < s) hα0
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at hlt
    linarith
  rw [LaplaceTransform.laplaceTransform_ofReal, LaplaceTransform.realLaplaceTransform_def]
  simp only [R₀, Pi.div_apply, Pi.add_apply, id_eq]
  rw [Real.integral_exp_neg_mul_mittagLefflerOne hα0 hs_pos hsα, sub_neg_eq_add,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_cpow hs_pos.le,
    Complex.ofReal_cpow hs_pos.le]

/-- `LaplaceTransform.laplaceTransform` form of
`integral_Ioi_cexp_neg_mul_rpow_mittagLeffler_self`. -/
theorem laplaceTransform_rpow_mul_mittagLeffler_self_neg {α κ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) {z : ℂ} (hz : 0 < z.re) :
    LaplaceTransform.laplaceTransform
      (fun t ↦ t ^ (α - 1) * Real.mittagLeffler α α (-κ * t ^ α)) z =
      (z ^ (α : ℂ) + (κ : ℂ))⁻¹ :=
  integral_Ioi_cexp_neg_mul_rpow_mittagLeffler_self hα0 hα1 hκ hz

/-- `LaplaceTransform.laplaceTransform` form of `integral_Ioi_cexp_neg_mul_mittagLefflerOne`. -/
theorem laplaceTransform_mittagLefflerOne_neg {α κ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hκ : 0 < κ) {z : ℂ} (hz : 0 < z.re) :
    LaplaceTransform.laplaceTransform (fun t ↦ Real.mittagLefflerOne α (-κ * t ^ α)) z =
      z ^ ((α - 1 : ℝ) : ℂ) / (z ^ (α : ℂ) + (κ : ℂ)) :=
  integral_Ioi_cexp_neg_mul_mittagLefflerOne hα0 hα1 hκ hz

end MittagLefflerKernels

/-! ### 2. Caputo Variation of Constants -/

section CaputoVariationOfConstants

private lemma riemannLiouvilleIntegral_mittagLeffler_term {α c₀ x₀ T : ℝ} {h : ℝ → ℝ}
    (hα0 : 0 < α) (hh : ContinuousOn h (Icc 0 T)) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    c₀ * MeasureTheory.riemannLiouvilleIntegral α 0
        (fun s ↦ (c₀ * s ^ α) ^ n / Real.Gamma (α * n + 1) * x₀ +
          c₀ ^ n * MeasureTheory.riemannLiouvilleIntegral (α * n + α) 0 h s) t =
      (c₀ * t ^ α) ^ (n + 1) / Real.Gamma (α * (n + 1 : ℕ) + 1) * x₀ +
        c₀ ^ (n + 1) * MeasureTheory.riemannLiouvilleIntegral (α * (n + 1 : ℕ) + α) 0 h t := by
  have ha_cont : ContinuousOn (fun s : ℝ ↦ (c₀ * s ^ α) ^ n / Real.Gamma (α * n + 1) * x₀)
      (Icc 0 t) := (((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun _ _ ↦ Or.inr hα0.le)).pow n).div_const _).mul continuousOn_const
  have hb_cont : ContinuousOn (fun s : ℝ ↦
      c₀ ^ n * MeasureTheory.riemannLiouvilleIntegral (α * n + α) 0 h s) (Icc 0 t) :=
    continuousOn_const.mul (MeasureTheory.continuousOn_riemannLiouvilleIntegral (by positivity)
      ht.1 (hh.mono (Icc_subset_Icc_right ht.2)))
  change c₀ * MeasureTheory.riemannLiouvilleIntegral α 0
    ((fun s : ℝ ↦ (c₀ * s ^ α) ^ n / Real.Gamma (α * n + 1) * x₀) +
      fun s : ℝ ↦ c₀ ^ n * MeasureTheory.riemannLiouvilleIntegral (α * n + α) 0 h s) t = _
  rw [MeasureTheory.riemannLiouvilleIntegral_add
    (ContinuousOn.riemannLiouvilleIntegrable hα0 ha_cont)
    (ContinuousOn.riemannLiouvilleIntegrable hα0 hb_cont), mul_add]
  congr 1
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [Real.zero_rpow hα0.ne']
    · have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0
          (fun s : ℝ ↦ (c₀ * s ^ α) ^ n / Real.Gamma (α * n + 1) * x₀) t =
          (c₀ ^ n / Real.Gamma (α * n + 1) * x₀) *
            MeasureTheory.riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ (s - 0) ^ (α * n)) t := by
        rw [← smul_eq_mul (a := c₀ ^ n / Real.Gamma (α * n + 1) * x₀),
          ← MeasureTheory.riemannLiouvilleIntegral_const_smul]
        exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ by
          rw [Pi.smul_apply, smul_eq_mul, sub_zero, mul_pow, ← Real.rpow_natCast (s ^ α),
            ← Real.rpow_mul hs.1.le]; ring
      rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα0
          (by
            have h : 0 ≤ α * (n : ℝ) := by positivity
            linarith) ht_pos,
        sub_zero, mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht_pos.le, pow_succ',
        Nat.cast_add, Nat.cast_one, show α * ((n : ℝ) + 1) = α + α * n by ring]
      field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < α * n + 1)).ne']
  · change c₀ * MeasureTheory.riemannLiouvilleIntegral α 0
      (c₀ ^ n • MeasureTheory.riemannLiouvilleIntegral (α * n + α) 0 h) t = _
    rw [MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 (by positivity)
        hh ht, ← mul_assoc, ← pow_succ', Nat.cast_add, Nat.cast_one]
    congr 2; ring

/-- **Mittag–Leffler variation of constants** for scalar linear-inhomogeneous Caputo fractional
differential equations of order $0 < \alpha \le 1$ on $[0, T]$. -/
theorem eq_add_integral_mittagLeffler_of_hasCaputoDerivAt {α c₀ T : ℝ} {x h : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    (hx : ContinuousOn x (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T))
    (hcap : ∀ t ∈ Ioo 0 T, HasCaputoDerivAt α 0 x (c₀ * x t + h t) t) :
    ∀ t ∈ Icc 0 T,
      x t = Real.mittagLefflerOne α (c₀ * t ^ α) * x 0 +
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) *
          Real.mittagLeffler α α (c₀ * (t - s) ^ α) * h s := by
  obtain ⟨Mh₀, hMh₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let Mh : ℝ := max Mh₀ 0
  have hh_bd : ∀ s ∈ Icc 0 T, |h s| ≤ Mh := fun s hs ↦
    (by simpa [Real.norm_eq_abs] using hMh₀ s hs : |h s| ≤ Mh₀).trans (le_max_left _ _)
  let a : ℕ → ℝ → ℝ := fun n t ↦ (c₀ * t ^ α) ^ n / Real.Gamma (α * n + 1) * x 0
  let b : ℕ → ℝ → ℝ := fun n t ↦
    c₀ ^ n * MeasureTheory.riemannLiouvilleIntegral (α * n + α) 0 h t
  let u : ℕ → ℝ → ℝ := fun n t ↦ a n t + b n t
  let U : ℕ → ℝ := fun n ↦ (|c₀| * T ^ α) ^ n / Real.Gamma (α * n + 1) * |x 0| +
    Mh * T ^ α * ((|c₀| * T ^ α) ^ n / Real.Gamma (α * n + (α + 1)))
  have hU_sum : Summable U :=
    ((Real.hasSum_mittagLeffler hα0 1 (|c₀| * T ^ α)).summable.mul_right |x 0|).add
      ((Real.hasSum_mittagLeffler hα0 (α + 1) (|c₀| * T ^ α)).summable.mul_left (Mh * T ^ α))
  have hu_cont : ∀ n : ℕ, ContinuousOn (u n) (Icc 0 T) := fun n ↦
    ((((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun _ _ ↦ Or.inr hα0.le)).pow n).div_const _).mul continuousOn_const).add
      (continuousOn_const.mul
        (MeasureTheory.continuousOn_riemannLiouvilleIntegral (by positivity) hT hh))
  have hu_bd : ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 T → ‖u n t‖ ≤ U n := fun n t ht ↦ by
    have htα : t ^ α ≤ T ^ α := Real.rpow_le_rpow ht.1 ht.2 hα0.le
    have hG1 : 0 < Real.Gamma (α * n + 1) := Real.Gamma_pos_of_pos (by positivity)
    have ha_le : |a n t| ≤ (|c₀| * T ^ α) ^ n / Real.Gamma (α * n + 1) * |x 0| := by
      dsimp only [a]; rw [abs_mul, abs_div, abs_pow, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg ht.1 α), abs_of_pos hG1]
      gcongr; exact mul_nonneg (abs_nonneg c₀) (Real.rpow_nonneg ht.1 α)
    have hb_rl := MeasureTheory.norm_riemannLiouvilleIntegral_le (α := α * n + α) (a := 0) (x := t)
      (M := Mh) (f := h) (by positivity) ht.1 fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hh_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hb_le : |b n t| ≤ Mh * T ^ α * ((|c₀| * T ^ α) ^ n / Real.Gamma (α * n + (α + 1))) := by
      dsimp only [b]; rw [abs_mul, abs_pow,
        ← Real.norm_eq_abs (MeasureTheory.riemannLiouvilleIntegral _ _ _ _)]
      rw [sub_zero] at hb_rl
      have hpow_le : t ^ (α * n + α) ≤ T ^ (α * n + α) :=
        Real.rpow_le_rpow ht.1 ht.2 (by positivity)
      have hG2 : 0 < Real.Gamma (α * n + α + 1) := Real.Gamma_pos_of_pos (by positivity)
      exact (mul_le_mul_of_nonneg_left hb_rl (by positivity)).trans
        ((by gcongr : |c₀| ^ n * (Mh * t ^ (α * n + α) / Real.Gamma (α * n + α + 1)) ≤
          |c₀| ^ n * (Mh * T ^ (α * n + α) / Real.Gamma (α * n + α + 1))).trans_eq <| by
          rw [Real.rpow_add' hT (by positivity), mul_pow, ← Real.rpow_natCast (T ^ α),
            ← Real.rpow_mul hT, show α * (n : ℝ) + α + 1 = α * n + (α + 1) by ring]; ring)
    rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add ha_le hb_le)
  let y : ℝ → ℝ := fun t ↦ ∑' n : ℕ, u n t
  have hy_cont : ContinuousOn y (Icc 0 T) := continuousOn_tsum hu_cont hU_sum hu_bd
  have hy_formula : ∀ t ∈ Icc 0 T,
      y t = Real.mittagLefflerOne α (c₀ * t ^ α) * x 0 +
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) *
          Real.mittagLeffler α α (c₀ * (t - s) ^ α) * h s := fun t ht ↦ by
    have ha_sum : HasSum (fun n : ℕ ↦ a n t) (Real.mittagLefflerOne α (c₀ * t ^ α) * x 0) := by
      rw [Real.mittagLefflerOne_def]; exact (Real.hasSum_mittagLeffler hα0 1 _).mul_right (x 0)
    let G : ℕ → ℝ → ℝ := fun n s ↦
      (t - s) ^ (α - 1) * ((c₀ * (t - s) ^ α) ^ n / Real.Gamma (α * n + α)) * h s
    have hG_eq : ∀ n : ℕ, ∀ s ∈ Ioo 0 t,
        c₀ ^ n * (((t - s) ^ (α * n + α - 1) / Real.Gamma (α * n + α)) • h s) = G n s := by
      intro n s hs; have hts : 0 < t - s := sub_pos.mpr hs.2; dsimp only [G]
      rw [smul_eq_mul, mul_pow, ← Real.rpow_natCast ((t - s) ^ α), ← Real.rpow_mul hts.le,
        show (t - s) ^ (α * (n : ℝ) + α - 1) = (t - s) ^ (α - 1) * (t - s) ^ (α * n) by
          rw [← Real.rpow_add hts]; congr 1; ring]; ring
    have hbn_eq : ∀ n : ℕ, b n t = ∫ s in Ioo 0 t, G n s := fun n ↦ by
      dsimp only [b]; rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo (hG_eq n)
    have hG_int : ∀ n : ℕ, IntegrableOn (G n) (Ioo 0 t) := fun n ↦
      IntegrableOn.congr_fun (Integrable.const_mul
        (ContinuousOn.riemannLiouvilleIntegrable (by positivity : 0 < α * n + α)
          (hh.mono (Icc_subset_Icc_right ht.2))) (c₀ ^ n))
        (hG_eq n) measurableSet_Ioo
    have hG_sum : Summable fun n : ℕ ↦ ∫ s in Ioo 0 t, ‖G n s‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((Real.hasSum_mittagLeffler hα0 α (|c₀| * t ^ α)).summable.mul_left (Mh * (t ^ α / α)))
      refine (setIntegral_mono_on (hG_int n).norm ((Real.integrableOn_sub_rpow_Ioo hα0 t).const_mul
          (Mh * ((|c₀| * t ^ α) ^ n / Real.Gamma (α * n + α)))) measurableSet_Ioo
          fun s hs ↦ ?_).trans_eq
        (by rw [integral_const_mul, Real.integral_sub_rpow_Ioo hα0 ht.1]; ring)
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hts_le : (t - s) ^ α ≤ t ^ α := Real.rpow_le_rpow hts.le (by linarith [hs.1]) hα0.le
      have hGn : 0 < Real.Gamma (α * n + α) := Real.Gamma_pos_of_pos (by positivity)
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos (Real.rpow_pos_of_pos hts _),
        abs_of_pos hGn]
      have hhs : |h s| ≤ Mh := hh_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hp : (|c₀| * (t - s) ^ α) ^ n / Real.Gamma (α * n + α) ≤
          (|c₀| * t ^ α) ^ n / Real.Gamma (α * n + α) := by gcongr
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hp (Real.rpow_pos_of_pos hts _).le) hhs
        (abs_nonneg _) (mul_nonneg (Real.rpow_pos_of_pos hts _).le
          (div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg c₀) (Real.rpow_nonneg ht.1 α)) n)
            hGn.le))).trans_eq (by ring)
    have hb_sum : HasSum (fun n : ℕ ↦ b n t)
        (∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.mittagLeffler α α (c₀ * (t - s) ^ α) * h s) := by
      have htsum := hasSum_integral_of_summable_integral_norm hG_int hG_sum
      have htsum_eq : ∀ s : ℝ, (∑' n : ℕ, G n s) =
          (t - s) ^ (α - 1) * Real.mittagLeffler α α (c₀ * (t - s) ^ α) * h s := fun s ↦ by
        dsimp only [G]
        rw [← (Real.hasSum_mittagLeffler hα0 α (c₀ * (t - s) ^ α)).tsum_eq,
          ← tsum_mul_left, ← tsum_mul_right]
      simpa only [← hbn_eq, htsum_eq] using htsum
    exact (ha_sum.add hb_sum).tsum_eq
  have hy_volterra : ∀ t ∈ Icc 0 T,
      y t = x 0 + MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ c₀ * y s + h s) t := by
    intro t ht
    have hK_int : ∀ n : ℕ, IntegrableOn (fun s : ℝ ↦
        ((t - s) ^ (α - 1) / Real.Gamma α) • u n s) (Ioo 0 t) := fun n ↦
      ContinuousOn.riemannLiouvilleIntegrable hα0 ((hu_cont n).mono (Icc_subset_Icc_right ht.2))
    have hK_sum : Summable fun n : ℕ ↦
        ∫ s in Ioo 0 t, ‖((t - s) ^ (α - 1) / Real.Gamma α) • u n s‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (hU_sum.mul_left (t ^ α / Real.Gamma (α + 1)))
      have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
      refine (setIntegral_mono_on (hK_int n).norm ((Real.integrableOn_sub_rpow_Ioo hα0 t).const_mul
          ((Real.Gamma α)⁻¹ * U n)) measurableSet_Ioo fun s hs ↦ ?_).trans_eq
        (by rw [integral_const_mul, Real.integral_sub_rpow_Ioo hα0 ht.1,
          Real.Gamma_add_one hα0.ne']; field_simp [hα0.ne', hG.ne'])
      rw [norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG]
      exact (mul_le_mul_of_nonneg_left (hu_bd n s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
        (by have := sub_pos.mpr hs.2; positivity)).trans_eq (by ring)
    have htsum_rl := (hasSum_integral_of_summable_integral_norm hK_int hK_sum).mul_left c₀
    rw [show (∫ s in Ioo 0 t, ∑' n : ℕ, ((t - s) ^ (α - 1) / Real.Gamma α) • u n s) =
        MeasureTheory.riemannLiouvilleIntegral α 0 y t by
      rw [MeasureTheory.riemannLiouvilleIntegral_def]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        simp only [smul_eq_mul, y, tsum_mul_left]] at htsum_rl
    have hshift : HasSum (fun n : ℕ ↦ u (n + 1) t)
        ((c₀ * MeasureTheory.riemannLiouvilleIntegral α 0 y t + u 0 t) -
          ∑ i ∈ Finset.range 1, u i t) := by
      simpa only [Finset.sum_range_one, add_sub_cancel_right] using
        htsum_rl.congr_fun fun n ↦ (riemannLiouvilleIntegral_mittagLeffler_term hα0 hh n ht).symm
    have hsum_eq := ((Summable.of_norm_bounded hU_sum fun n ↦ hu_bd n t ht).hasSum).unique
      ((hasSum_nat_add_iff' 1).mp hshift)
    have h0_eq : u 0 t = x 0 + MeasureTheory.riemannLiouvilleIntegral α 0 h t := by simp [u, a, b]
    have hadd_rl : MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ c₀ * y s + h s) t =
        c₀ * MeasureTheory.riemannLiouvilleIntegral α 0 y t +
          MeasureTheory.riemannLiouvilleIntegral α 0 h t := by
      change MeasureTheory.riemannLiouvilleIntegral α 0 ((c₀ • y) + h) t = _
      rw [MeasureTheory.riemannLiouvilleIntegral_add
        (ContinuousOn.riemannLiouvilleIntegrable hα0
          ((continuousOn_const.mul hy_cont).mono (Icc_subset_Icc_right ht.2)) :
            MeasureTheory.RiemannLiouvilleIntegrable α 0 (c₀ • y) t)
        (ContinuousOn.riemannLiouvilleIntegrable hα0 (hh.mono (Icc_subset_Icc_right ht.2))),
        MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    rw [hadd_rl]; linarith
  let hext : ℝ → ℝ := fun t ↦ h (projIcc 0 T hT t)
  have hhext_cont : Continuous hext :=
    (continuousOn_iff_continuous_domRestrict.mp hh).comp continuous_projIcc
  have hhext_eq : ∀ s ∈ Icc 0 T, hext s = h s := fun s hs ↦ by simp [hext, projIcc_of_mem hT hs]
  have hy0 : y 0 = x 0 := by
    rw [hy_formula 0 ⟨le_rfl, hT⟩, Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero,
      one_mul, Ioo_self, setIntegral_empty, add_zero]
  have hx_sol : IsFracDelaySolOn α 0 (fun t z ↦ c₀ * z t + hext t) (fun _ ↦ x 0) T x :=
    (isFracDelaySolOn_iff _ _ _ _ _ _).mpr ⟨by simpa using hx, fun s hs ↦ by
      rw [neg_zero, Icc_self, mem_singleton_iff] at hs; rw [hs],
      fun t ht ↦ by rw [hhext_eq t (Ioo_subset_Icc_self ht)]; exact hcap t ht⟩
  have hy_sol : IsFracDelaySolOn α 0 (fun t z ↦ c₀ * z t + hext t) (fun _ ↦ x 0) T y :=
    (isFracDelaySolOn_iff _ _ _ _ _ _).mpr ⟨by simpa using hy_cont, fun s hs ↦ by
      rw [neg_zero, Icc_self, mem_singleton_iff] at hs; rw [hs, hy0], fun t ht ↦ by
      rw [hhext_eq t (Ioo_subset_Icc_self ht)]
      have hcont_rhs : ContinuousOn (fun s ↦ c₀ * y s + h s) (Icc 0 T) :=
        (continuousOn_const.mul hy_cont).add hh
      exact ((hasCaputoDerivAt_iff_eq_add_riemannLiouvilleIntegral hα0 hα1 hT hy_cont
        hcont_rhs).mpr (by simpa only [hy0] using hy_volterra)) t ht⟩
  have hF_lip : IsLocallyLipschitzCausalField 0 (fun t (z : ℝ → ℝ) ↦ c₀ * z t + hext t) := by
    refine (isLocallyLipschitzCausalField_iff _ _).mpr ⟨(isContinuousCausalField_iff _ _).mpr
      ⟨(isCausalField_iff _ _).mpr fun t ht z₁ z₂ hz ↦ by rw [hz ⟨by linarith, le_rfl⟩],
        fun _ _ _ hz ↦ (continuousOn_const.mul (by simpa using hz)).add hhext_cont.continuousOn⟩,
      fun _ _ _ _ ↦ ⟨|c₀|, abs_nonneg c₀, fun t ht z₁ z₂ _ _ _ _ d _ hz ↦ ?_⟩⟩
    rw [Real.norm_eq_abs, show (c₀ * z₁ t + hext t) - (c₀ * z₂ t + hext t) =
      c₀ * (z₁ t - z₂ t) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using hz t ⟨by linarith [ht.1], le_rfl⟩)
      (abs_nonneg c₀)
  have heq := eqOn_of_isFracDelaySolOn hα0 hα1 le_rfl hT hF_lip hx_sol hy_sol
  intro t ht; rw [heq (by simpa using ht), hy_formula t ht]

end CaputoVariationOfConstants

end FractionalDelayDifferential
