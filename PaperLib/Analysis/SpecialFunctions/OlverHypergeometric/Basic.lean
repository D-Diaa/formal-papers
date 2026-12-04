module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Olver's Regularized Gauss Hypergeometric Function on the Cut Plane

This module constructs and develops the complex-analytic foundation of Olver's regularized Gauss
hypergeometric function `Complex.olverGaussHG a b c w` (`₂𝐅₁(a, b; c; w)`) across the cut complex
plane `ℂ \ [1, ∞) = {w : ℂ | 1 - w ∈ Complex.slitPlane}` for all parameters `a b c : ℂ`:

1. **Cut-plane geometry**: openness (`Complex.isOpen_one_sub_mem_slitPlane`), segment invariance
   (`Complex.one_sub_ofReal_mul_mem_slitPlane`), star-convexity at `0`
   (`Complex.starConvex_one_sub_mem_slitPlane`), and preconnectedness
   (`Complex.isPreconnected_one_sub_mem_slitPlane`) of `{w : ℂ | 1 - w ∈ Complex.slitPlane}`.
2. **Euler's regularized Beta integral**: definition `Complex.olverEulerIntegral`, holomorphicity
   and complex analyticity (`Complex.differentiableOn_olverEulerIntegral`,
   `Complex.analyticOnNhd_olverEulerIntegral`) on `{w : ℂ | 1 - w ∈ Complex.slitPlane}` for
   `0 < b.re` and `0 < (c - b).re`, and agreement on the open unit disk `‖w‖ < 1` with
   `Complex.regularizedGaussHGFun`
   (`Complex.olverEulerIntegral_eq_regularizedGaussHGFun_of_norm_lt_one`).
3. **Pole-free contiguous continuation and global `Complex.olverGaussHG`**: unit-disk contiguous
   relations (`Complex.regularizedGaussHGFun_shift_b`, `Complex.regularizedGaussHGFun_shift_c`),
   recursive contiguous shift `Complex.olverContiguousShift`, global definition
   `Complex.olverGaussHG`, complex analyticity and smoothness (`Complex.analyticOnNhd_olverGaussHG`,
   `Complex.differentiableOn_olverGaussHG`, `Complex.continuousOn_olverGaussHG`,
   `Complex.contDiffOn_olverGaussHG`), unit-disk and terminating-polynomial bridges, upper-parameter
   symmetry (`Complex.olverGaussHG_symm`), global Euler integral identity
   (`Complex.olverGaussHG_eq_euler_integral`), global pole-free contiguous relations
   (`Complex.olverGaussHG_shift_b`, `Complex.olverGaussHG_shift_c`), Gamma bridge to
   `Complex.ordinaryHypergeometric`, and concrete closed-form and branch-point sharpness witnesses.

## Main declarations

* `Complex.isOpen_one_sub_mem_slitPlane`, `Complex.one_sub_ofReal_mul_mem_slitPlane`,
  `Complex.starConvex_one_sub_mem_slitPlane`, `Complex.isPreconnected_one_sub_mem_slitPlane`.
* `Complex.olverEulerIntegral`, `Complex.olverEulerIntegral_def`,
  `Complex.differentiableOn_olverEulerIntegral`, `Complex.analyticOnNhd_olverEulerIntegral`,
  `Complex.olverEulerIntegral_eq_regularizedGaussHGFun_of_norm_lt_one`.
* `Complex.regularizedGaussHGFun_shift_b`, `Complex.regularizedGaussHGFun_shift_c`,
  `Complex.olverContiguousShift`, `Complex.olverGaussHG`, `Complex.olverGaussHG_def`.
* `Complex.olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one`,
  `Complex.olverGaussHG_of_neg_nat_left`, `Complex.olverGaussHG_of_neg_nat_right`,
  `Complex.olverGaussHG_neg_nat_left_eq_sum`, `Complex.olverGaussHG_neg_nat_right_eq_sum`.
* `Complex.analyticOnNhd_olverGaussHG`, `Complex.differentiableOn_olverGaussHG`,
  `Complex.continuousOn_olverGaussHG`, `Complex.contDiffOn_olverGaussHG`.
* `Complex.olverGaussHG_zero`, `Complex.olverGaussHG_zero_left`,
  `Complex.olverGaussHG_zero_right`, `Complex.olverGaussHG_symm`,
  `Complex.olverGaussHG_eq_euler_integral`, `Complex.olverGaussHG_shift_b`,
  `Complex.olverGaussHG_shift_c`, `Complex.ordinaryHypergeometric_div_Gamma_eq_olverGaussHG`.
* `Complex.olverGaussHG_one_one_one`, `Complex.olverGaussHG_one_one_one_neg_one`,
  `Complex.olverGaussHG_one_one_zero`, `Complex.olverGaussHG_one_one_zero_neg_one`,
  `Complex.tendsto_norm_olverGaussHG_one_one_one_nhdsLT_one`.
-/

public section

noncomputable section

namespace Complex

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

/-! ### 1. Cut-Plane Geometry (`ℂ \ [1, ∞)`) -/

/-- The cut complex plane `{w : ℂ | 1 - w ∈ Complex.slitPlane}` (`ℂ \ [1, ∞)`) is open. -/
theorem isOpen_one_sub_mem_slitPlane : IsOpen {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

/-- If `1 - w ∈ Complex.slitPlane` and `t ∈ [0, 1]`, then `1 - t * w ∈ Complex.slitPlane`. -/
theorem one_sub_ofReal_mul_mem_slitPlane {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (t : ℂ) * w ∈ Complex.slitPlane := by
  have h := StarConvex.add_smul_mem starConvex_one_slitPlane
    (show 1 + (-w) ∈ Complex.slitPlane by simpa [sub_eq_add_neg] using hw) ht0 ht1
  simpa [sub_eq_add_neg, Complex.real_smul] using h

/-- The cut plane `{w : ℂ | 1 - w ∈ Complex.slitPlane}` is star-convex over `ℝ` at `0`. -/
theorem starConvex_one_sub_mem_slitPlane :
    StarConvex ℝ 0 {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
  intro w hw u v hu hv huv
  have hv1 : v ≤ 1 := by linarith
  simpa [Complex.real_smul] using one_sub_ofReal_mul_mem_slitPlane hw hv hv1

private lemma one_sub_mem_slitPlane_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ∈ Complex.slitPlane := by
  have hneg : ‖-w‖ < 1 := by simpa using hw
  simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one hneg

private lemma zero_mem_one_sub_slitPlane :
    (0 : ℂ) ∈ {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
  simp [mem_slitPlane_iff]

/-- The cut plane `{w : ℂ | 1 - w ∈ Complex.slitPlane}` is preconnected. -/
theorem isPreconnected_one_sub_mem_slitPlane :
    IsPreconnected {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
  (starConvex_one_sub_mem_slitPlane.isPathConnected
    zero_mem_one_sub_slitPlane).isConnected.isPreconnected

private lemma eqOn_one_sub_slitPlane_of_eq_on_ball {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {w : ℂ | 1 - w ∈ Complex.slitPlane})
    (hg : AnalyticOnNhd ℂ g {w : ℂ | 1 - w ∈ Complex.slitPlane})
    (hball : ∀ w : ℂ, ‖w‖ < 1 → f w = g w) :
    Set.EqOn f g {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_one_sub_mem_slitPlane
    zero_mem_one_sub_slitPlane ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
  exact hball w (by simpa [Metric.mem_ball, dist_zero_right] using hw)

/-! ### 2. Euler's Regularized Beta Integral and Holomorphicity -/

/-- **Euler's regularized Beta integral** for Gauss's hypergeometric function:
`(Γ(b) * Γ(c - b))⁻¹ * ∫ t in 0..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - t * w) ^ (-a)`. -/
def olverEulerIntegral (a b c w : ℂ) : ℂ :=
  (Complex.Gamma b * Complex.Gamma (c - b))⁻¹ *
    ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * w) ^ (-a)

/-- Definitional unfolding of `Complex.olverEulerIntegral`. -/
theorem olverEulerIntegral_def (a b c w : ℂ) :
    olverEulerIntegral a b c w =
      (Complex.Gamma b * Complex.Gamma (c - b))⁻¹ *
        ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * w) ^ (-a) := by
  rw [olverEulerIntegral]

private lemma exists_ball_cpow_slitPlane_bound (a : ℂ) {w₀ : ℂ}
    (hw₀ : 1 - w₀ ∈ Complex.slitPlane) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ Metric.ball w₀ δ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        1 - (t : ℂ) * w ∈ Complex.slitPlane ∧
          ‖(1 - (t : ℂ) * w) ^ (-a - 1)‖ ≤ C := by
  have hopen : IsOpen {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst))
  have hsub : {w₀} ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} := by
    rintro ⟨w, t⟩ ⟨rfl, ht⟩
    exact one_sub_ofReal_mul_mem_slitPlane hw₀ ht.1 ht.2
  obtain ⟨u, v, hu_open, _, hwu, hIccv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hu_open w₀ (hwu rfl)
  let K : Set (ℂ × ℝ) := Metric.closedBall w₀ (r / 2) ×ˢ Set.Icc (0 : ℝ) 1
  have hK_sub : K ⊆ {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    exact huv ⟨hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt
      (half_lt_self hr_pos))), hIccv ht⟩
  have hcont : ContinuousOn (fun p : ℂ × ℝ ↦ ‖(1 - (p.2 : ℂ) * p.1) ^ (-a - 1)‖) K := by
    refine ContinuousOn.norm (continuousOn_of_forall_continuousAt fun p hp ↦ ?_)
    exact ContinuousAt.cpow
      ((continuous_const.sub
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)).continuousAt)
      continuousAt_const (hK_sub hp)
  have hK_comp : IsCompact K := (isCompact_closedBall w₀ (r / 2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hcont
  refine ⟨r / 2, half_pos hr_pos, max C 0, le_max_right _ _, fun w hw t ht ↦ ?_⟩
  have hmem : (w, t) ∈ K := ⟨Metric.ball_subset_closedBall hw, ht⟩
  refine ⟨hK_sub hmem, ?_⟩
  have hb := hC (w, t) hmem
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
  exact hb.trans (le_max_left _ _)

private lemma integrableOn_olverEulerIntegrand {a b c w : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) (hw : 1 - w ∈ Complex.slitPlane) :
    IntegrableOn
      (fun t : ℝ ↦
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * w) ^ (-a))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hbeta := betaIntegral_convergent hb hcb
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * w) ^ (-a)) (Set.uIcc 0 1) := by
    refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
      (one_sub_ofReal_mul_mem_slitPlane hw ht.1 ht.2)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (hbeta.mul_continuousOn hcont)

private lemma continuousOn_olverEulerDerivIntegrand (a b c : ℂ) {w : ℂ}
    (hw : 1 - w ∈ Complex.slitPlane) :
    ContinuousOn
      (fun t : ℝ ↦ (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) *
        (a * (t : ℂ) * (1 - (t : ℂ) * w) ^ (-a - 1)))
      (Set.Ioo (0 : ℝ) 1) := by
  refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
  have ht1 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) ^ (b - 1)) t :=
    ContinuousAt.cpow (by fun_prop) (by fun_prop) (ofReal_mem_slitPlane.mpr ht.1)
  have ht2 : ContinuousAt (fun s : ℝ ↦ (1 - (s : ℂ)) ^ (c - b - 1)) t := by
    have hslit : 1 - (t : ℂ) ∈ Complex.slitPlane := by
      rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2)
    exact ContinuousAt.cpow (by fun_prop) (by fun_prop) hslit
  have ht3 : ContinuousAt (fun s : ℝ ↦ a * (s : ℂ) * (1 - (s : ℂ) * w) ^ (-a - 1)) t :=
    ContinuousAt.mul (by fun_prop)
      (ContinuousAt.cpow (by fun_prop) (by fun_prop)
        (one_sub_ofReal_mul_mem_slitPlane hw ht.1.le ht.2.le))
  exact (ht1.mul ht2).mul ht3

private lemma hasDerivAt_olverEulerIntegral_raw {a b c w₀ : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) (hw₀ : 1 - w₀ ∈ Complex.slitPlane) :
    HasDerivAt (olverEulerIntegral a b c)
      ((Complex.Gamma b * Complex.Gamma (c - b))⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) *
            (a * (t : ℂ) * (1 - (t : ℂ) * w₀) ^ (-a - 1))) w₀ := by
  obtain ⟨δ, hδ, C, hC0, hbound⟩ := exists_ball_cpow_slitPlane_bound a hw₀
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℂ → ℝ → ℂ := fun w t ↦
    (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * w) ^ (-a)
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) *
      (a * (t : ℂ) * (1 - (t : ℂ) * w) ^ (-a - 1))
  let bound : ℝ → ℝ := fun t ↦ ‖a‖ * C * (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1))
  have heq : olverEulerIntegral a b c = fun w ↦
      (Complex.Gamma b * Complex.Gamma (c - b))⁻¹ * ∫ t, F w t ∂μ := by
    ext w
    rw [olverEulerIntegral_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  rw [heq]
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) μ := by
    filter_upwards [Metric.ball_mem_nhds w₀ hδ] with w hw
    have hw_slit : 1 - w ∈ Complex.slitPlane := by
      simpa using (hbound w hw 1 ⟨zero_le_one, le_rfl⟩).1
    exact (integrableOn_olverEulerIntegrand hb hcb hw_slit).aestronglyMeasurable
  have hF_int : Integrable (F w₀) μ := integrableOn_olverEulerIntegrand hb hcb hw₀
  have hF'_meas : AEStronglyMeasurable (F' w₀) μ :=
    (continuousOn_olverEulerDerivIntegrand a b c hw₀).aestronglyMeasurable measurableSet_Ioo
  have hbound_int : Integrable bound μ :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, hcb⟩).const_mul (‖a‖ * C)
  have hdom : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball w₀ δ, ‖F' w t‖ ≤ bound t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with t ht w hw
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_cast : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    have hcpow_le : ‖(1 - (t : ℂ) * w) ^ (-a - 1)‖ ≤ C :=
      (hbound w hw t ⟨ht.1.le, ht.2.le⟩).2
    simp only [F', bound, h1t_cast, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
      norm_cpow_eq_rpow_re_of_pos h1t_pos, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1, sub_re, one_re]
    have htC : ‖a‖ * t * ‖(1 - (t : ℂ) * w) ^ (-a - 1)‖ ≤ ‖a‖ * C := by
      calc ‖a‖ * t * ‖(1 - (t : ℂ) * w) ^ (-a - 1)‖
          ≤ ‖a‖ * 1 * C := by
            gcongr
            exact ht.2.le
        _ = ‖a‖ * C := by ring
    have hbeta_nn : 0 ≤ t ^ (b.re - 1) * (1 - t) ^ (c.re - b.re - 1) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t_pos.le _)
    calc t ^ (b.re - 1) * (1 - t) ^ (c.re - b.re - 1) *
            (‖a‖ * t * ‖(1 - (t : ℂ) * w) ^ (-a - 1)‖)
        ≤ t ^ (b.re - 1) * (1 - t) ^ (c.re - b.re - 1) * (‖a‖ * C) :=
          mul_le_mul_of_nonneg_left htC hbeta_nn
      _ = ‖a‖ * C * (t ^ (b.re - 1) * (1 - t) ^ (c.re - b.re - 1)) := by ring
  have hdiff : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball w₀ δ, HasDerivAt (F · t) (F' w t) w := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with t ht w hw
    have hslit : 1 - (t : ℂ) * w ∈ Complex.slitPlane :=
      (hbound w hw t ⟨ht.1.le, ht.2.le⟩).1
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 - (t : ℂ) * z) (-(t : ℂ)) w :=
      ((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul (t : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hcpow : HasDerivAt (fun z : ℂ ↦ (1 - (t : ℂ) * z) ^ (-a))
        (a * (t : ℂ) * (1 - (t : ℂ) * w) ^ (-a - 1)) w :=
      (hlin.cpow_const hslit).congr_deriv (by ring)
    exact hcpow.const_mul ((t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hδ)
    hF_meas hF_int hF'_meas hdom hbound_int hdiff).2.const_mul _

/-- `Complex.olverEulerIntegral a b c` is complex differentiable on the cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}` whenever `0 < b.re` and `0 < (c - b).re`. -/
theorem differentiableOn_olverEulerIntegral {a b c : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) :
    DifferentiableOn ℂ (olverEulerIntegral a b c) {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
  fun _ hw ↦ (hasDerivAt_olverEulerIntegral_raw hb hcb hw).differentiableAt.differentiableWithinAt

/-- `Complex.olverEulerIntegral a b c` is complex analytic on a neighborhood of every point of
`{w : ℂ | 1 - w ∈ Complex.slitPlane}` whenever `0 < b.re` and `0 < (c - b).re`. -/
theorem analyticOnNhd_olverEulerIntegral {a b c : ℂ} (hb : 0 < b.re)
    (hcb : 0 < (c - b).re) :
    AnalyticOnNhd ℂ (olverEulerIntegral a b c) {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
  (differentiableOn_olverEulerIntegral hb hcb).analyticOnNhd isOpen_one_sub_mem_slitPlane

/-- On the open unit disk `‖w‖ < 1`, Euler's regularized Beta integral coincides with
`Complex.regularizedGaussHGFun a b c w` whenever `0 < b.re` and `0 < (c - b).re`. -/
theorem olverEulerIntegral_eq_regularizedGaussHGFun_of_norm_lt_one {a b c w : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hw : ‖w‖ < 1) :
    olverEulerIntegral a b c w = regularizedGaussHGFun a b c w := by
  have hc_re : 0 < c.re := by
    have hre : (c - b).re = c.re - b.re := sub_re c b
    linarith
  have hc : ∀ k : ℕ, c ≠ -(k : ℂ) := fun k hk ↦ by
    have hre : c.re = -(k : ℝ) := by simpa using congrArg Complex.re hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hGc : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero hc
  rw [← ordinaryHypergeometric_div_Gamma_eq hc,
    ordinaryHypergeometric_eq_gamma_mul_betaIntegral hw hb hcb,
    olverEulerIntegral_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hint_eq :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * w) ^ (-a)) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * w) ^ (-a) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by push_cast; rfl
  rw [hint_eq]
  set J : ℂ := ∫ t in Set.Ioo (0 : ℝ) 1,
    (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) * (1 - (t : ℂ) * w) ^ (-a)
  rw [eq_div_iff hGc, div_eq_inv_mul]
  ring

/-! ### 3. Pole-Free Contiguous Shifts and Global `Complex.olverGaussHG` -/

private lemma hasSum_regularizedGaussHGFun_of_norm_lt_one (a b c : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum
      (fun n : ℕ ↦ ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b) /
        (n ! * Complex.Gamma (c + n)) * w ^ n)
      (regularizedGaussHGFun a b c w) := by
  have hmem : w ∈ Metric.eball (0 : ℂ) (regularizedGaussHGFunSeries a b c).radius :=
    Metric.eball_subset_eball (radius_regularizedGaussHGFunSeries_ge_one a b c) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hw)
  refine ((regularizedGaussHGFunSeries a b c).hasSum hmem).congr_fun fun n ↦ ?_
  rw [regularizedGaussHGFunSeries, regularizedHGFunSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, regularizedHGFunCoeff]
  simp [mul_comm]

/-- **Pole-free upper-parameter contiguous shift** for `Complex.regularizedGaussHGFun` on
`‖w‖ < 1`:
`₂𝐅₁(a, b; c; w) = ₂𝐅₁(a, b + 1; c; w) - a * w * ₂𝐅₁(a + 1, b + 1; c + 1; w)`. -/
theorem regularizedGaussHGFun_shift_b (a b c : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    regularizedGaussHGFun a b c w =
      regularizedGaussHGFun a (b + 1) c w -
        a * w * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w := by
  have hs0 := hasSum_regularizedGaussHGFun_of_norm_lt_one a b c hw
  have hs1 := hasSum_regularizedGaussHGFun_of_norm_lt_one a (b + 1) c hw
  have hs2 := hasSum_regularizedGaussHGFun_of_norm_lt_one (a + 1) (b + 1) (c + 1) hw
  have hs1_shift := (hasSum_nat_add_iff' 1).mpr hs1
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, ascPochhammer_zero, eval_one,
    one_mul, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one] at hs1_shift
  have hcomb := hs1_shift.sub (hs2.mul_left (a * w))
  have htarget : HasSum
      (fun n : ℕ ↦ ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b) /
        (n ! * Complex.Gamma (c + n)) * w ^ n)
      (regularizedGaussHGFun a (b + 1) c w -
        a * w * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, ascPochhammer_zero, eval_one,
      one_mul, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
    have hsum_eq :
        regularizedGaussHGFun a (b + 1) c w - 1 / Complex.Gamma c -
          a * w * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w =
        regularizedGaussHGFun a (b + 1) c w -
          a * w * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w -
          1 / Complex.Gamma c := by ring
    rw [← hsum_eq]
    refine hcomb.congr_fun fun n ↦ ?_
    have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hscale :
        ((ascPochhammer ℂ n).eval (a + 1) * (ascPochhammer ℂ n).eval (b + 1)) /
          ((n ! : ℂ) * Complex.Gamma (c + ((n : ℂ) + 1))) =
        (((n : ℂ) + 1) * (ascPochhammer ℂ n).eval (a + 1) *
          (ascPochhammer ℂ n).eval (b + 1)) /
          (((n : ℂ) + 1) * (n ! : ℂ) * Complex.Gamma (c + ((n : ℂ) + 1))) := by
      rw [mul_assoc ((n : ℂ) + 1) (n ! : ℂ), mul_assoc ((n : ℂ) + 1),
        mul_div_mul_left _ _ hn1_ne]
    rw [Hypergeometric.ascPochhammer_eval_succ_left n a,
      Hypergeometric.ascPochhammer_eval_succ_left n b,
      ascPochhammer_succ_eval n (b + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_succ, show c + 1 + (n : ℂ) = c + ((n : ℂ) + 1) by ring, hscale]
    symm
    calc a * (ascPochhammer ℂ n).eval (a + 1) *
            ((ascPochhammer ℂ n).eval (b + 1) * (b + 1 + (n : ℂ))) /
            (((n : ℂ) + 1) * (n ! : ℂ) * Complex.Gamma (c + ((n : ℂ) + 1))) *
            (w ^ n * w) -
          a * w * ((((n : ℂ) + 1) * (ascPochhammer ℂ n).eval (a + 1) *
            (ascPochhammer ℂ n).eval (b + 1)) /
            (((n : ℂ) + 1) * (n ! : ℂ) * Complex.Gamma (c + ((n : ℂ) + 1))) * w ^ n)
        = (a * (ascPochhammer ℂ n).eval (a + 1) * (ascPochhammer ℂ n).eval (b + 1) *
            (b + 1 + (n : ℂ)) -
            a * (ascPochhammer ℂ n).eval (a + 1) * (ascPochhammer ℂ n).eval (b + 1) *
            ((n : ℂ) + 1)) /
            (((n : ℂ) + 1) * (n ! : ℂ) * Complex.Gamma (c + ((n : ℂ) + 1))) *
            (w ^ n * w) := by ring
      _ = (a * (ascPochhammer ℂ n).eval (a + 1) *
            (b * (ascPochhammer ℂ n).eval (b + 1))) /
            (((n : ℂ) + 1) * (n ! : ℂ) * Complex.Gamma (c + ((n : ℂ) + 1))) *
            (w ^ n * w) := by
          congr 2
          ring
  exact hs0.unique htarget

/-- **Pole-free lower-parameter contiguous shift** for `Complex.regularizedGaussHGFun` on
`‖w‖ < 1`:
`₂𝐅₁(a, b; c; w) = c * ₂𝐅₁(a, b; c + 1; w) + a * b * w * ₂𝐅₁(a + 1, b + 1; c + 2; w)`. -/
theorem regularizedGaussHGFun_shift_c (a b c : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    regularizedGaussHGFun a b c w =
      c * regularizedGaussHGFun a b (c + 1) w +
        a * b * w * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) w := by
  have hs0 := hasSum_regularizedGaussHGFun_of_norm_lt_one a b c hw
  have hs1 := hasSum_regularizedGaussHGFun_of_norm_lt_one a b (c + 1) hw
  have hs2 := hasSum_regularizedGaussHGFun_of_norm_lt_one (a + 1) (b + 1) (c + 2) hw
  have hstep : ∀ m : ℕ,
      (c + m) * (((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b) /
        (m ! * Complex.Gamma (c + 1 + m))) =
      ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b) /
        (m ! * Complex.Gamma (c + m)) := fun m ↦ by
    have hm := mul_regularizedHGFunCoeff_of_mem_right {a, b} m
      (Multiset.mem_singleton_self (c + 1))
    simpa [regularizedHGFunCoeff, add_sub_cancel_right] using hm
  have hs1_shift := (hasSum_nat_add_iff' 1).mpr hs1
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, ascPochhammer_zero, eval_one,
    one_mul, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one] at hs1_shift
  have hcomb := (hs1_shift.mul_left c).add (hs2.mul_left (a * b * w))
  have h0 : c * (1 / Complex.Gamma (c + 1)) = 1 / Complex.Gamma c := by
    simpa using hstep 0
  have htarget : HasSum
      (fun n : ℕ ↦ ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b) /
        (n ! * Complex.Gamma (c + n)) * w ^ n)
      (c * regularizedGaussHGFun a b (c + 1) w +
        a * b * w * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) w) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, ascPochhammer_zero, eval_one,
      one_mul, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
    have hsum_eq :
        c * (regularizedGaussHGFun a b (c + 1) w - 1 / Complex.Gamma (c + 1)) +
          a * b * w * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) w =
        c * regularizedGaussHGFun a b (c + 1) w +
          a * b * w * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) w -
          1 / Complex.Gamma c := by
      linear_combination -h0
    rw [← hsum_eq]
    refine hcomb.congr_fun fun n ↦ ?_
    have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hstep_n := hstep (n + 1)
    have hn1_term :
        ((n : ℂ) + 1) * (((ascPochhammer ℂ (n + 1)).eval a *
            (ascPochhammer ℂ (n + 1)).eval b) /
          (((n + 1)! : ℂ) * Complex.Gamma (c + 1 + ((n + 1 : ℕ) : ℂ)))) =
        a * b * (((ascPochhammer ℂ n).eval (a + 1) * (ascPochhammer ℂ n).eval (b + 1)) /
          ((n ! : ℂ) * Complex.Gamma (c + 2 + (n : ℂ)))) := by
      rw [Hypergeometric.ascPochhammer_eval_succ_left n a,
        Hypergeometric.ascPochhammer_eval_succ_left n b,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        show c + 1 + ((n : ℂ) + 1) = c + 2 + (n : ℂ) by ring]
      calc ((n : ℂ) + 1) * ((a * (ascPochhammer ℂ n).eval (a + 1) *
              (b * (ascPochhammer ℂ n).eval (b + 1))) /
              (((n : ℂ) + 1) * (n ! : ℂ) * Complex.Gamma (c + 2 + (n : ℂ))))
          = (((n : ℂ) + 1) * (a * b * ((ascPochhammer ℂ n).eval (a + 1) *
              (ascPochhammer ℂ n).eval (b + 1)))) /
              (((n : ℂ) + 1) * ((n ! : ℂ) * Complex.Gamma (c + 2 + (n : ℂ)))) := by
            rw [← mul_div_assoc]; congr 1 <;> ring
        _ = a * b * (((ascPochhammer ℂ n).eval (a + 1) * (ascPochhammer ℂ n).eval (b + 1)) /
              ((n ! : ℂ) * Complex.Gamma (c + 2 + (n : ℂ)))) := by
            rw [mul_div_mul_left _ _ hn1_ne, mul_div_assoc]
    have hsplit :
        ((ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b) /
          (((n + 1)! : ℂ) * Complex.Gamma (c + ((n + 1 : ℕ) : ℂ))) =
        c * (((ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b) /
          (((n + 1)! : ℂ) * Complex.Gamma (c + 1 + ((n + 1 : ℕ) : ℂ)))) +
        a * b * (((ascPochhammer ℂ n).eval (a + 1) * (ascPochhammer ℂ n).eval (b + 1)) /
          ((n ! : ℂ) * Complex.Gamma (c + 2 + (n : ℂ)))) := by
      rw [← hstep_n, ← hn1_term, Nat.cast_succ]
      ring
    rw [hsplit, pow_succ]
    ring
  exact hs0.unique htarget

/-- Iterated pole-free contiguous shift of `Complex.olverEulerIntegral`: first shifts `b` upward
`N` times via `F(a, b, c; w) = F(a, b + 1, c; w) - a * w * F(a + 1, b + 1, c + 1; w)`, and then
shifts `c` upward `M` times via
`F(a, b, c; w) = c * F(a, b, c + 1; w) + a * b * w * F(a + 1, b + 1, c + 2; w)`. -/
def olverContiguousShift : ℕ → ℕ → ℂ → ℂ → ℂ → ℂ → ℂ
  | 0, 0, a, b, c, w => olverEulerIntegral a b c w
  | 0, M + 1, a, b, c, w =>
    c * olverContiguousShift 0 M a b (c + 1) w +
      a * b * w * olverContiguousShift 0 M (a + 1) (b + 1) (c + 2) w
  | N + 1, M, a, b, c, w =>
    olverContiguousShift N M a (b + 1) c w -
      a * w * olverContiguousShift N M (a + 1) (b + 1) (c + 1) w

@[simp, grind =]
theorem olverContiguousShift_zero_zero (a b c w : ℂ) :
    olverContiguousShift 0 0 a b c w = olverEulerIntegral a b c w := by
  rw [olverContiguousShift]

@[simp, grind =]
theorem olverContiguousShift_zero_succ (M : ℕ) (a b c w : ℂ) :
    olverContiguousShift 0 (M + 1) a b c w =
      c * olverContiguousShift 0 M a b (c + 1) w +
        a * b * w * olverContiguousShift 0 M (a + 1) (b + 1) (c + 2) w := by
  rw [olverContiguousShift]

@[simp, grind =]
theorem olverContiguousShift_succ (N M : ℕ) (a b c w : ℂ) :
    olverContiguousShift (N + 1) M a b c w =
      olverContiguousShift N M a (b + 1) c w -
        a * w * olverContiguousShift N M (a + 1) (b + 1) (c + 1) w := by
  rw [olverContiguousShift]

private lemma analyticOnNhd_olverContiguousShift_zero (M : ℕ) {a b c : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re + M) :
    AnalyticOnNhd ℂ (olverContiguousShift 0 M a b c) {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
  induction M generalizing a b c with
  | zero =>
    have hfun : olverContiguousShift 0 0 a b c = olverEulerIntegral a b c := by
      ext w; simp
    rw [hfun]
    exact analyticOnNhd_olverEulerIntegral hb (by simpa using hcb)
  | succ M ih =>
    have h1 : AnalyticOnNhd ℂ (olverContiguousShift 0 M a b (c + 1))
        {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
      ih hb (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith)
    have h2 : AnalyticOnNhd ℂ (olverContiguousShift 0 M (a + 1) (b + 1) (c + 2))
        {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
      ih (by simp only [add_re, one_re]; linarith)
        (by simp only [sub_re, add_re, one_re, re_ofNat, Nat.cast_succ] at hcb ⊢; linarith)
    have hfun : olverContiguousShift 0 (M + 1) a b c = fun w ↦
        c * olverContiguousShift 0 M a b (c + 1) w +
          (a * b) * w * olverContiguousShift 0 M (a + 1) (b + 1) (c + 2) w := by
      ext w; simp [mul_assoc]
    rw [hfun]
    exact (analyticOnNhd_const.mul h1).add ((analyticOnNhd_const.mul analyticOnNhd_id).mul h2)

private lemma analyticOnNhd_olverContiguousShift (N M : ℕ) {a b c : ℂ}
    (hb : 0 < b.re + N) (hcb : 0 < (c - b).re - N + M) :
    AnalyticOnNhd ℂ (olverContiguousShift N M a b c) {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
  induction N generalizing a b c with
  | zero =>
    exact analyticOnNhd_olverContiguousShift_zero M (by simpa using hb) (by simpa using hcb)
  | succ N ih =>
    have h1 : AnalyticOnNhd ℂ (olverContiguousShift N M a (b + 1) c)
        {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
      ih (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith)
    have h2 : AnalyticOnNhd ℂ (olverContiguousShift N M (a + 1) (b + 1) (c + 1))
        {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
      ih (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith)
    have hfun : olverContiguousShift (N + 1) M a b c = fun w ↦
        olverContiguousShift N M a (b + 1) c w -
          a * w * olverContiguousShift N M (a + 1) (b + 1) (c + 1) w := by
      ext w; simp
    rw [hfun]
    exact h1.sub ((analyticOnNhd_const.mul analyticOnNhd_id).mul h2)

private lemma olverContiguousShift_zero_eq_regularizedGaussHGFun (M : ℕ) {a b c w : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re + M) (hw : ‖w‖ < 1) :
    olverContiguousShift 0 M a b c w = regularizedGaussHGFun a b c w := by
  induction M generalizing a b c with
  | zero =>
    rw [olverContiguousShift_zero_zero]
    exact olverEulerIntegral_eq_regularizedGaussHGFun_of_norm_lt_one hb (by simpa using hcb) hw
  | succ M ih =>
    rw [olverContiguousShift_zero_succ,
      ih hb (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith),
      ih (by simp only [add_re, one_re]; linarith)
        (by simp only [sub_re, add_re, one_re, re_ofNat, Nat.cast_succ] at hcb ⊢; linarith),
      ← regularizedGaussHGFun_shift_c a b c hw]

private lemma olverContiguousShift_eq_regularizedGaussHGFun (N M : ℕ) {a b c w : ℂ}
    (hb : 0 < b.re + N) (hcb : 0 < (c - b).re - N + M) (hw : ‖w‖ < 1) :
    olverContiguousShift N M a b c w = regularizedGaussHGFun a b c w := by
  induction N generalizing a b c with
  | zero =>
    exact olverContiguousShift_zero_eq_regularizedGaussHGFun M
      (by simpa using hb) (by simpa using hcb) hw
  | succ N ih =>
    rw [olverContiguousShift_succ,
      ih (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith),
      ih (by simp only [add_re, one_re, Nat.cast_succ] at hb ⊢; linarith)
        (by simp only [sub_re, add_re, one_re, Nat.cast_succ] at hcb ⊢; linarith),
      ← regularizedGaussHGFun_shift_b a b c hw]

/-- **Olver's regularized Gauss hypergeometric function** `₂𝐅₁(a, b; c; w)` on the cut plane
`ℂ \ [1, ∞) = {w : ℂ | 1 - w ∈ Complex.slitPlane}`. When `a` or `b` is a nonpositive integer
`-(k : ℂ)` (`k : ℕ`), it equals the terminating entire series `regularizedGaussHGFun a b c w`;
otherwise it is defined globally via `Complex.olverContiguousShift` applied to
`Complex.olverEulerIntegral` with `N = ⌈1 - b.re⌉₊ + 1` and
`M = ⌈1 - (c - b - N).re⌉₊ + 1`. -/
def olverGaussHG (a b c w : ℂ) : ℂ :=
  @ite ℂ (∃ k : ℕ, a = -(k : ℂ) ∨ b = -(k : ℂ)) (Classical.propDecidable _)
    (regularizedGaussHGFun a b c w)
    (olverContiguousShift (Nat.ceil (1 - b.re) + 1)
      (Nat.ceil (1 - (c - b - (Nat.ceil (1 - b.re) + 1 : ℕ)).re) + 1) a b c w)

/-- Definitional unfolding of `Complex.olverGaussHG`. -/
theorem olverGaussHG_def (a b c w : ℂ) :
    olverGaussHG a b c w =
      @ite ℂ (∃ k : ℕ, a = -(k : ℂ) ∨ b = -(k : ℂ)) (Classical.propDecidable _)
        (regularizedGaussHGFun a b c w)
        (olverContiguousShift (Nat.ceil (1 - b.re) + 1)
          (Nat.ceil (1 - (c - b - (Nat.ceil (1 - b.re) + 1 : ℕ)).re) + 1) a b c w) := by
  rw [olverGaussHG]

private lemma shift_params_pos (b c : ℂ) :
    0 < b.re + ((Nat.ceil (1 - b.re) + 1 : ℕ) : ℝ) ∧
      0 < (c - b).re - ((Nat.ceil (1 - b.re) + 1 : ℕ) : ℝ) +
        ((Nat.ceil (1 - (c - b - (Nat.ceil (1 - b.re) + 1 : ℕ)).re) + 1 : ℕ) : ℝ) := by
  set N : ℕ := Nat.ceil (1 - b.re) + 1
  have hN_ge : 1 - b.re ≤ (Nat.ceil (1 - b.re) : ℝ) := Nat.le_ceil (1 - b.re)
  have hM_ge : 1 - (c - b - (N : ℂ)).re ≤
      (Nat.ceil (1 - (c - b - (N : ℂ)).re) : ℝ) :=
    Nat.le_ceil (1 - (c - b - (N : ℂ)).re)
  refine ⟨?_, ?_⟩
  · push_cast [N]
    linarith
  · simp only [sub_re, natCast_re] at hM_ge ⊢
    push_cast
    linarith

/-- On the open unit disk `‖w‖ < 1`, `Complex.olverGaussHG a b c w` agrees unconditionally with
`Complex.regularizedGaussHGFun a b c w` for all `a b c : ℂ`. -/
theorem olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one (a b c : ℂ) {w : ℂ}
    (hw : ‖w‖ < 1) :
    olverGaussHG a b c w = regularizedGaussHGFun a b c w := by
  rw [olverGaussHG_def]
  split_ifs with h
  · rfl
  · obtain ⟨hb, hcb⟩ := shift_params_pos b c
    exact olverContiguousShift_eq_regularizedGaussHGFun _ _ hb hcb hw

/-- When `a = -(k : ℂ)` (`k : ℕ`), `Complex.olverGaussHG (-(k : ℂ)) b c w` equals
`Complex.regularizedGaussHGFun (-(k : ℂ)) b c w` for every `w : ℂ`. -/
theorem olverGaussHG_of_neg_nat_left (k : ℕ) (b c w : ℂ) :
    olverGaussHG (-(k : ℂ)) b c w = regularizedGaussHGFun (-(k : ℂ)) b c w := by
  rw [olverGaussHG_def, ite_eq_left ⟨k, Or.inl rfl⟩]

/-- When `b = -(k : ℂ)` (`k : ℕ`), `Complex.olverGaussHG a (-(k : ℂ)) c w` equals
`Complex.regularizedGaussHGFun a (-(k : ℂ)) c w` for every `w : ℂ`. -/
theorem olverGaussHG_of_neg_nat_right (a : ℂ) (k : ℕ) (c w : ℂ) :
    olverGaussHG a (-(k : ℂ)) c w = regularizedGaussHGFun a (-(k : ℂ)) c w := by
  rw [olverGaussHG_def, ite_eq_left ⟨k, Or.inr rfl⟩]

/-- Terminating polynomial evaluation of `Complex.olverGaussHG (-(k : ℂ)) b c w` for `w : ℂ`. -/
theorem olverGaussHG_neg_nat_left_eq_sum (k : ℕ) (b c w : ℂ) :
    olverGaussHG (-(k : ℂ)) b c w =
      ∑ n ∈ range (k + 1),
        ((ascPochhammer ℂ n).eval (-(k : ℂ)) * (ascPochhammer ℂ n).eval b) /
          (n ! * Complex.Gamma (c + n)) * w ^ n := by
  rw [olverGaussHG_of_neg_nat_left, regularizedGaussHGFun, FormalMultilinearSeries.sum]
  rw [tsum_eq_sum (s := range (k + 1))]
  · refine sum_congr rfl fun n _ ↦ ?_
    rw [regularizedGaussHGFunSeries, regularizedHGFunSeries,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, regularizedHGFunCoeff]
    simp [mul_comm]
  · intro n hn
    have hkn : k < n := by rw [mem_range, not_lt] at hn; omega
    have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) hkn
    rw [regularizedGaussHGFunSeries, regularizedHGFunSeries,
      FormalMultilinearSeries.ofScalars_apply_eq, regularizedHGFunCoeff]
    simp [h0]

/-- Terminating polynomial evaluation of `Complex.olverGaussHG a (-(k : ℂ)) c w` for `w : ℂ`. -/
theorem olverGaussHG_neg_nat_right_eq_sum (a : ℂ) (k : ℕ) (c w : ℂ) :
    olverGaussHG a (-(k : ℂ)) c w =
      ∑ n ∈ range (k + 1),
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (-(k : ℂ))) /
          (n ! * Complex.Gamma (c + n)) * w ^ n := by
  rw [olverGaussHG_of_neg_nat_right, regularizedGaussHGFun_symm,
    ← olverGaussHG_of_neg_nat_left, olverGaussHG_neg_nat_left_eq_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- **Global complex analyticity of `Complex.olverGaussHG`**: for all `a b c : ℂ`,
`w ↦ olverGaussHG a b c w` is complex analytic on a neighborhood of every point of the cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}`. -/
theorem analyticOnNhd_olverGaussHG (a b c : ℂ) :
    AnalyticOnNhd ℂ (olverGaussHG a b c) {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
  by_cases h : ∃ k : ℕ, a = -(k : ℂ) ∨ b = -(k : ℂ)
  · have hfun : olverGaussHG a b c = regularizedGaussHGFun a b c := by
      ext w; rw [olverGaussHG_def, ite_eq_left h]
    rw [hfun]
    have hrad : (regularizedGaussHGFunSeries a b c).radius = ⊤ := by
      rcases h with ⟨k, rfl | rfl⟩
      · exact radius_regularizedGaussHGFunSeries_eq_top_of_left b c k
      · exact radius_regularizedGaussHGFunSeries_eq_top_of_right a c k
    refine (regularizedGaussHGFunSeries a b c).analyticOnNhd.mono ?_
    rw [hrad, Metric.eball_top]
    exact Set.subset_univ _
  · have hfun : olverGaussHG a b c =
        olverContiguousShift (Nat.ceil (1 - b.re) + 1)
          (Nat.ceil (1 - (c - b - (Nat.ceil (1 - b.re) + 1 : ℕ)).re) + 1) a b c := by
      ext w; rw [olverGaussHG_def, ite_eq_right h]
    rw [hfun]
    obtain ⟨hb, hcb⟩ := shift_params_pos b c
    exact analyticOnNhd_olverContiguousShift _ _ hb hcb

/-- `Complex.olverGaussHG a b c` is complex differentiable on the cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}` for all `a b c : ℂ`. -/
theorem differentiableOn_olverGaussHG (a b c : ℂ) :
    DifferentiableOn ℂ (olverGaussHG a b c) {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
  (analyticOnNhd_olverGaussHG a b c).differentiableOn

/-- `Complex.olverGaussHG a b c` is continuous on the cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}` for all `a b c : ℂ`. -/
theorem continuousOn_olverGaussHG (a b c : ℂ) :
    ContinuousOn (olverGaussHG a b c) {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
  (analyticOnNhd_olverGaussHG a b c).continuousOn

/-- `Complex.olverGaussHG a b c` is `C^n` smooth over `ℂ` on the cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}` for all `a b c : ℂ` and `n : WithTop ℕ∞`. -/
theorem contDiffOn_olverGaussHG (a b c : ℂ) {n : WithTop ℕ∞} :
    ContDiffOn ℂ n (olverGaussHG a b c) {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
  ((analyticOnNhd_olverGaussHG a b c).contDiffOn isOpen_one_sub_mem_slitPlane.uniqueDiffOn).of_le
    le_top

/-- At `w = 0`, `Complex.olverGaussHG a b c 0 = (Complex.Gamma c)⁻¹` for all `a b c : ℂ`. -/
@[simp, grind =]
theorem olverGaussHG_zero (a b c : ℂ) :
    olverGaussHG a b c 0 = (Complex.Gamma c)⁻¹ := by
  rw [olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one a b c (by simp),
    regularizedGaussHGFun, regularizedGaussHGFunSeries, ← regularizedHGFun,
    regularizedHGFun_zero, regularizedHGFunCoeff]
  simp

/-- When `a = 0`, `Complex.olverGaussHG 0 b c w = (Complex.Gamma c)⁻¹` for all `b c w : ℂ`. -/
@[simp, grind =]
theorem olverGaussHG_zero_left (b c w : ℂ) :
    olverGaussHG 0 b c w = (Complex.Gamma c)⁻¹ := by
  simpa using olverGaussHG_neg_nat_left_eq_sum 0 b c w

/-- When `b = 0`, `Complex.olverGaussHG a 0 c w = (Complex.Gamma c)⁻¹` for all `a c w : ℂ`. -/
@[simp, grind =]
theorem olverGaussHG_zero_right (a c w : ℂ) :
    olverGaussHG a 0 c w = (Complex.Gamma c)⁻¹ := by
  simpa using olverGaussHG_neg_nat_right_eq_sum a 0 c w

/-- **Upper-parameter symmetry** of `Complex.olverGaussHG` on the cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}`. -/
theorem olverGaussHG_symm (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b c w = olverGaussHG b a c w := by
  refine eqOn_one_sub_slitPlane_of_eq_on_ball (analyticOnNhd_olverGaussHG a b c)
    (analyticOnNhd_olverGaussHG b a c) (fun z hz ↦ ?_) hw
  rw [olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one a b c hz,
    olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one b a c hz,
    regularizedGaussHGFun_symm]

/-- **Global Euler Beta integral representation** of `Complex.olverGaussHG`: whenever `0 < b.re`,
`0 < (c - b).re`, and `1 - w ∈ Complex.slitPlane`,
`olverGaussHG a b c w = olverEulerIntegral a b c w`. -/
theorem olverGaussHG_eq_euler_integral {a b c w : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b c w = olverEulerIntegral a b c w := by
  refine eqOn_one_sub_slitPlane_of_eq_on_ball (analyticOnNhd_olverGaussHG a b c)
    (analyticOnNhd_olverEulerIntegral hb hcb) (fun z hz ↦ ?_) hw
  rw [olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one a b c hz,
    olverEulerIntegral_eq_regularizedGaussHGFun_of_norm_lt_one hb hcb hz]

/-- **Global pole-free upper-parameter contiguous relation** on the cut plane: for all
`a b c : ℂ` and `w` with `1 - w ∈ Complex.slitPlane`,
`₂𝐅₁(a, b; c; w) = ₂𝐅₁(a, b + 1; c; w) - a * w * ₂𝐅₁(a + 1, b + 1; c + 1; w)`. -/
theorem olverGaussHG_shift_b (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b c w =
      olverGaussHG a (b + 1) c w - a * w * olverGaussHG (a + 1) (b + 1) (c + 1) w := by
  have hrhs_an : AnalyticOnNhd ℂ
      (fun z ↦ olverGaussHG a (b + 1) c z - a * z * olverGaussHG (a + 1) (b + 1) (c + 1) z)
      {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    (analyticOnNhd_olverGaussHG a (b + 1) c).sub
      ((analyticOnNhd_const.mul analyticOnNhd_id).mul
        (analyticOnNhd_olverGaussHG (a + 1) (b + 1) (c + 1)))
  refine eqOn_one_sub_slitPlane_of_eq_on_ball (analyticOnNhd_olverGaussHG a b c) hrhs_an
    (fun z hz ↦ ?_) hw
  rw [olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one a b c hz,
    olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one a (b + 1) c hz,
    olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one (a + 1) (b + 1) (c + 1) hz,
    regularizedGaussHGFun_shift_b a b c hz]

/-- **Global pole-free lower-parameter contiguous relation** on the cut plane: for all
`a b c : ℂ` and `w` with `1 - w ∈ Complex.slitPlane`,
`₂𝐅₁(a, b; c; w) = c * ₂𝐅₁(a, b; c + 1; w) + a * b * w * ₂𝐅₁(a + 1, b + 1; c + 2; w)`. -/
theorem olverGaussHG_shift_c (a b c : ℂ) {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG a b c w =
      c * olverGaussHG a b (c + 1) w +
        a * b * w * olverGaussHG (a + 1) (b + 1) (c + 2) w := by
  have hrhs_an : AnalyticOnNhd ℂ
      (fun z ↦ c * olverGaussHG a b (c + 1) z +
        (a * b) * z * olverGaussHG (a + 1) (b + 1) (c + 2) z)
      {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    (analyticOnNhd_const.mul (analyticOnNhd_olverGaussHG a b (c + 1))).add
      ((analyticOnNhd_const.mul analyticOnNhd_id).mul
        (analyticOnNhd_olverGaussHG (a + 1) (b + 1) (c + 2)))
  refine eqOn_one_sub_slitPlane_of_eq_on_ball (analyticOnNhd_olverGaussHG a b c) hrhs_an
    (fun z hz ↦ ?_) hw
  rw [olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one a b c hz,
    olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one a b (c + 1) hz,
    olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one (a + 1) (b + 1) (c + 2) hz,
    regularizedGaussHGFun_shift_c a b c hz]

/-- **Gamma bridge to `Complex.ordinaryHypergeometric`** on the open unit disk: whenever
`∀ k : ℕ, c ≠ -(k : ℂ)` and `‖w‖ < 1`,
`ordinaryHypergeometric a b c w / Complex.Gamma c = olverGaussHG a b c w`. -/
theorem ordinaryHypergeometric_div_Gamma_eq_olverGaussHG (a b : ℂ) {c w : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (hw : ‖w‖ < 1) :
    ordinaryHypergeometric a b c w / Complex.Gamma c = olverGaussHG a b c w := by
  rw [ordinaryHypergeometric_div_Gamma_eq hc,
    olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one a b c hw]

/-! ### 4. Concrete Evaluations and Branch-Cut Sharpness Witnesses -/

/-- Closed-form geometric evaluation `₂𝐅₁(1, 1; 1; w) = (1 - w)⁻¹` across the entire cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}`. -/
theorem olverGaussHG_one_one_one {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG 1 1 1 w = (1 - w)⁻¹ := by
  have han_inv : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 - z)⁻¹) {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    (analyticOnNhd_const.sub analyticOnNhd_id).inv fun _ hz ↦ slitPlane_ne_zero hz
  refine eqOn_one_sub_slitPlane_of_eq_on_ball (analyticOnNhd_olverGaussHG 1 1 1) han_inv
    (fun z hz ↦ ?_) hw
  have hs := hasSum_regularizedGaussHGFun_of_norm_lt_one 1 1 1 hz
  have hgeom : HasSum (fun n : ℕ ↦ z ^ n) ((1 - z)⁻¹) := hasSum_geometric_of_norm_lt_one hz
  rw [olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one 1 1 1 hz]
  refine hs.unique (hgeom.congr_fun fun n ↦ ?_)
  have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ascPochhammer_eval_one, show (1 : ℂ) + (n : ℂ) = ((n : ℂ) + 1) by ring,
    Gamma_nat_eq_factorial]
  field_simp [hfac_ne]

/-- Non-trivial boundary evaluation outside the open unit disk: at `w = -1` (where `‖(-1 : ℂ)‖ = 1`
lies outside `{w | ‖w‖ < 1}` while `1 - (-1) = 2 ∈ Complex.slitPlane`),
`olverGaussHG 1 1 1 (-1) = 2⁻¹ ≠ 0`. -/
theorem olverGaussHG_one_one_one_neg_one :
    olverGaussHG 1 1 1 (-1) = (2 : ℂ)⁻¹ ∧ olverGaussHG 1 1 1 (-1) ≠ 0 := by
  have hslit : (1 : ℂ) - (-1 : ℂ) ∈ Complex.slitPlane := by
    rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring]
    exact ofNat_mem_slitPlane 2
  have hval : olverGaussHG 1 1 1 (-1) = (2 : ℂ)⁻¹ := by
    rw [olverGaussHG_one_one_one hslit]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Closed-form pole-regularized evaluation at the Gamma pole `c = 0`: for every `w` in the cut
plane `{w : ℂ | 1 - w ∈ Complex.slitPlane}`, `₂𝐅₁(1, 1; 0; w) = w * ((1 - w) ^ 2)⁻¹`. -/
theorem olverGaussHG_one_one_zero {w : ℂ} (hw : 1 - w ∈ Complex.slitPlane) :
    olverGaussHG 1 1 0 w = w * ((1 - w) ^ 2)⁻¹ := by
  have h1 := olverGaussHG_shift_b 1 0 0 hw
  rw [olverGaussHG_zero_right, Complex.Gamma_zero, inv_zero] at h1
  norm_num at h1
  have h211 : olverGaussHG 2 1 1 w = ((1 - w) ^ 2)⁻¹ := by
    have han_sq : AnalyticOnNhd ℂ (fun z : ℂ ↦ ((1 - z) ^ 2)⁻¹)
        {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
      ((analyticOnNhd_const.sub analyticOnNhd_id).pow 2).inv fun _ hz ↦
        pow_ne_zero 2 (slitPlane_ne_zero hz)
    refine eqOn_one_sub_slitPlane_of_eq_on_ball (analyticOnNhd_olverGaussHG 2 1 1) han_sq
      (fun z hz ↦ ?_) hw
    set S : ℂ := regularizedGaussHGFun 2 1 1 z
    have hs : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * z ^ n) S := by
      refine (hasSum_regularizedGaussHGFun_of_norm_lt_one 2 1 1 hz).congr_fun fun n ↦ ?_
      have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hp2 : (ascPochhammer ℂ n).eval (2 : ℂ) = ((n : ℂ) + 1) * (n ! : ℂ) := by
        have h := Hypergeometric.ascPochhammer_eval_succ_left (R := ℂ) n (1 : ℂ)
        rw [show (1 : ℂ) + 1 = 2 by norm_num, one_mul] at h
        rw [← h, ascPochhammer_eval_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      rw [hp2, ascPochhammer_eval_one, show (1 : ℂ) + (n : ℂ) = (n : ℂ) + 1 by ring,
        Gamma_nat_eq_factorial]
      field_simp [hfac_ne]
    have hs_shift := (hasSum_nat_add_iff' 1).mpr hs
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, mul_one] at hs_shift
    have hdiff : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (S - 1 - z * S) := by
      refine (hs_shift.sub (hs.mul_left z)).congr_fun fun n ↦ ?_
      rw [Nat.cast_succ, pow_succ]
      ring
    have hgeom : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (z * (1 - z)⁻¹) := by
      refine ((hasSum_geometric_of_norm_lt_one hz).mul_left z).congr_fun fun n ↦ ?_
      rw [pow_succ']
    have heq := hdiff.unique hgeom
    have h1z : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz)
    rw [olverGaussHG_eq_regularizedGaussHGFun_of_norm_lt_one 2 1 1 hz]
    have hS : (1 - z) * S = (1 - z)⁻¹ := by
      have hinv : (1 - z) * (1 - z)⁻¹ = 1 := mul_inv_cancel₀ h1z
      linear_combination heq - hinv
    apply mul_left_cancel₀ h1z
    rw [hS, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h1z, one_mul]
  rw [h211] at h1
  linear_combination -h1

/-- Non-trivial Gamma-pole evaluation outside the open unit disk: at `c = 0` and `w = -1`,
`olverGaussHG 1 1 0 (-1) = -(4 : ℂ)⁻¹ ≠ 0`. -/
theorem olverGaussHG_one_one_zero_neg_one :
    olverGaussHG 1 1 0 (-1) = -(4 : ℂ)⁻¹ ∧ olverGaussHG 1 1 0 (-1) ≠ 0 := by
  have hslit : (1 : ℂ) - (-1 : ℂ) ∈ Complex.slitPlane := by
    rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring]
    exact ofNat_mem_slitPlane 2
  have hval : olverGaussHG 1 1 0 (-1) = -(4 : ℂ)⁻¹ := by
    rw [olverGaussHG_one_one_zero hslit]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Branch-point sharpness at `w = 1`**: `1 - (1 : ℂ) ∉ Complex.slitPlane`, and
`‖olverGaussHG 1 1 1 x‖ → +∞` as `x → 1⁻` along `ℝ`. -/
theorem tendsto_norm_olverGaussHG_one_one_one_nhdsLT_one :
    (1 : ℂ) - 1 ∉ Complex.slitPlane ∧
      Tendsto (fun x : ℝ ↦ ‖olverGaussHG 1 1 1 (x : ℂ)‖) (𝓝[<] 1) atTop := by
  refine ⟨by simp, ?_⟩
  have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    rw [← sub_self (1 : ℝ)]
    exact ((continuous_const.sub continuous_id).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ ↦ (1 - x)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hsub, eventually_nhdsWithin_of_forall fun x (hx : x < 1) ↦ sub_pos.mpr hx⟩)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
  have hslit : 1 - (x : ℂ) ∈ Complex.slitPlane := by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hx)
  simp only [olverGaussHG_one_one_one hslit, norm_inv]
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx)]

end Complex
